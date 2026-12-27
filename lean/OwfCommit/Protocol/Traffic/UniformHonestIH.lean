import OwfCommit.Trees.HonestTapeCost

/-! Instrument the actual triangular sender and Toeplitz hash. The counter
charges Boolean AND and XOR operations in those kernels, while calls to the
external OWF and target hash are separate. -/
namespace OwfCommit.UniformHonestIH

open NativeHonestTree InteractiveHashing NativeIHSource ThresholdParameters
open scoped Classical

structure Metered (α : Type) where
  result : α
  gates : ℕ

/-- A multiply-add in the Boolean dot product uses one AND and one XOR. -/
def inner : {k : ℕ} → Bits k → Bits k → Metered Bool
  | 0, _, _ => ⟨false,0⟩
  | _+1, x, y =>
      let tail := inner (Fin.tail x) (Fin.tail y)
      ⟨xor (x 0 && y 0) tail.result,2+tail.gates⟩

@[simp] theorem inner_result {k : ℕ} (x y : Bits k) :
    (inner x y).result = innerProduct x y := by
  induction k with
  | zero => rfl
  | succ k ih => simp [inner,innerProduct,ih]

@[simp] theorem inner_gates {k : ℕ} (x y : Bits k) : (inner x y).gates = 2*k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [inner,ih,Nat.mul_succ,Nat.add_comm]

open private OwfCommit.NativeIHSource.seedBit from OwfCommit.Extraction.NativeIHSource

/-- Meter the real Toeplitz dot product and affine translation at one bit. -/
def hashBit {u a s : ℕ} (seed : Bits s) (x : Bits u) (i : Fin a) : Metered Bool :=
  let h := inner (fun j => OwfCommit.NativeIHSource.seedBit seed (i.val+(u-1-j.val))) x
  ⟨h.result.xor (OwfCommit.NativeIHSource.seedBit seed (u+a-1+i.val)),h.gates+1⟩

/-- Compute all output bits once, before making the triangular responses. -/
def hash {u a s : ℕ} (seed : Bits s) (x : Bits u) : Metered (Bits a) :=
  let tab := Vector.ofFn (fun i : Fin a => hashBit seed x i)
  ⟨fun (i : Fin a) => (tab[i.val]'i.isLt).result,∑ i : Fin a, (tab[i.val]'i.isLt).gates⟩

@[simp] theorem hash_result {u a s : ℕ} (seed : Bits s) (x : Bits u) :
    (hash (a := a) seed x).result = matrixHash seed x := by
  funext i
  simp [hash,hashBit,matrixHash,Vector.getElem_ofFn]

@[simp] theorem hash_gates {u a s : ℕ} (seed : Bits s) (x : Bits u) :
    (hash (a := a) seed x).gates = a*(2*u+1) := by
  simp [hash,hashBit,Vector.getElem_ofFn]

/-- Run the same row decoder and process the same accepted triangular
prefix as the sender. No dot product is charged for a rejected row. -/
def process : (m k position : ℕ) → Bits (k+m) → Transcript → Metered (Progress m k)
  | 0, _, _, _, [] => ⟨.complete (),0⟩
  | 0, _, _, _, _ :: _ => ⟨.abort,0⟩
  | _+1, _, _, _, [] => ⟨.send [],0⟩
  | m+1, k, position, y, ([],wire) :: rest =>
      match decodeRow (k+m) position wire with
      | none => ⟨.abort,0⟩
      | some row =>
        let answer := inner (cons true row) y
        match rest with
        | [] => ⟨.send [answer.result],answer.gates⟩
        | ([bit],[]) :: tail =>
          if bit = answer.result then
            let next := process m k (position+1) (Fin.tail y) tail
            ⟨match next.result with
              | .send msg => .send msg
              | .abort => .abort
              | .complete t => .complete ((row,answer.result),t),
              answer.gates+next.gates⟩
          else ⟨.abort,answer.gates⟩
        | _ :: _ => ⟨.abort,answer.gates⟩
  | _+1, _, _, _, _ :: _ => ⟨.abort,0⟩

@[simp] theorem process_result (m k position : ℕ) (y : Bits (k+m)) (t : Transcript) :
    (process m k position y t).result = NativeHonestTree.process m k position y t := by
  induction m generalizing position t with
  | zero => cases t <;> rfl
  | succ m ih =>
    cases t with
    | nil => rfl
    | cons head tail =>
      obtain ⟨sent,wire⟩ := head
      cases sent with
      | cons => rfl
      | nil =>
        cases h : decodeRow (k+m) position wire with
        | none => simp [process,NativeHonestTree.process,h]
        | some row =>
          simp only [process,NativeHonestTree.process,h,inner_result]
          cases tail with
          | nil => rfl
          | cons head rest =>
            obtain ⟨b,ack⟩ := head
            cases b with
            | nil => rfl
            | cons b bs =>
              cases bs with
              | cons => rfl
              | nil =>
                cases ack with
                | cons => rfl
                | nil =>
                  by_cases agree : b = innerProduct (cons true row) y <;> simp [agree,ih]
                  cases NativeHonestTree.process m k (position+1) (Fin.tail y) rest <;> rfl

theorem process_gates_le (m k position : ℕ) (y : Bits (k+m)) (t : Transcript) :
    (process m k position y t).gates ≤ 2*m*(k+m) := by
  induction m generalizing position t with
  | zero => cases t <;> simp [process]
  | succ m ih =>
    cases t with
    | nil => simp [process]
    | cons head tail =>
      obtain ⟨sent,wire⟩ := head
      cases sent with
      | cons => simp [process]
      | nil =>
        simp only [process]
        split
        · simp
        · split
          · simp only [inner_gates]
            rw [Nat.mul_assoc]
            exact Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
          · split
            · simp only [inner_gates]
              calc
                _ ≤ 2*(k+(m+1)) + 2*m*(k+(m+1)) :=
                  Nat.add_le_add_left ((ih _ _ _).trans (Nat.mul_le_mul_left _ (by omega))) _
                _ = _ := by ring
            · simp only [inner_gates]
              rw [Nat.mul_assoc]
              exact Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
          · simp only [inner_gates]
            rw [Nat.mul_assoc]
            exact Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))

private theorem label_width (N : NodeSpec) :
    N.outputWidth + N.challenges = N.seedWidth + N.hashWidth := by
  have ho := N.outputFit
  have hh := N.hashFit
  unfold NodeSpec.challenges NodeSpec.seedWidth
  omega

/-- Implement the actual local sender using one materialized Toeplitz
hash and the metered triangular prefix evaluator. -/
def nodeRun (N : NodeSpec) (input : Bits N.inputWidth) (seed : Bits N.seedWidth) (wire : Transcript) :
    Metered (Progress N.challenges N.outputWidth) :=
  let a := hash (a := N.hashWidth) seed input
  let label : Bits (N.outputWidth+N.challenges) := fun j => Fin.append seed a.result (Fin.cast (label_width N) j)
  let p := process N.challenges N.outputWidth 0 label wire
  ⟨p.result,a.gates+p.gates⟩

@[simp] theorem nodeRun_result (N : NodeSpec) (input : Bits N.inputWidth) (seed : Bits N.seedWidth) (wire : Transcript) :
    (nodeRun N input seed wire).result = N.localRun input seed wire := by
  simp only [nodeRun,hash_result,process_result,NodeSpec.localRun]
  rfl

/-- One native job uses a quadratic number of Boolean gates in its
padded input width, even if the received wire prefix is malformed. -/
theorem nodeRun_gates (N : NodeSpec) (input : Bits N.inputWidth) (seed : Bits N.seedWidth) (wire : Transcript) :
    (nodeRun N input seed wire).gates ≤ 104 * (N.inputWidth+1)^2 := by
  simp only [nodeRun,hash_result,hash_gates]
  refine (Nat.add_le_add_left (process_gates_le ..) _).trans ?_
  have total : N.outputWidth + N.challenges = 7*N.inputWidth := by
    have := N.outputFit
    unfold NodeSpec.challenges
    omega
  have m : N.challenges ≤ 7*N.inputWidth := Nat.sub_le ..
  rw [total]
  refine (Nat.add_le_add (Nat.mul_le_mul_right _ N.hashFit)
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 m))).trans ?_
  nlinarith

/-- Compute the opening record produced by a completed local run. The
separate hash evaluation is charged here because the native record
constructor reads the label again. -/
def nodeRecord (N : NodeSpec) (input : Bits N.inputWidth) (seed : Bits N.seedWidth)
    (t : PublicTranscript N.challenges N.outputWidth) : Metered HonestOpening.NodeRecord :=
  let a := hash (a := N.hashWidth) seed input
  let label : Bits (N.outputWidth+N.challenges) := fun j => Fin.append seed a.result (Fin.cast (label_width N) j)
  ⟨{ transcript := encodeFrom 0 t
     index := List.ofFn (privateIndex (m := N.challenges) label)
     seed := List.ofFn seed
     hashLength := N.hashWidth },a.gates⟩

@[simp] theorem nodeRecord_result (N : NodeSpec) (input : Bits N.inputWidth) (seed : Bits N.seedWidth)
    (t : PublicTranscript N.challenges N.outputWidth) :
    (nodeRecord N input seed t).result = N.record input seed t := by
  simp only [nodeRecord,hash_result]
  rfl

theorem nodeRecord_gates (N : NodeSpec) (input : Bits N.inputWidth) (seed : Bits N.seedWidth)
    (t : PublicTranscript N.challenges N.outputWidth) :
    (nodeRecord N input seed t).gates ≤ 5*(N.inputWidth+1)^2 := by
  simp only [nodeRecord,hash_gates]
  exact (Nat.mul_le_mul_right _ N.hashFit).trans (by nlinarith)

/-- Run exactly the native phase interpreter, accumulating the actual local
hash and response gates along the live prefix. -/
def phase : List Job → List Done → Transcript → Metered PhaseResult
  | [], done, [] => ⟨.complete done,0⟩
  | [], _, _ :: _ => ⟨.abort,0⟩
  | j::jobs, done, wire =>
    match (j.input.read done).bind (decodeBits j.spec.inputWidth) with
    | none => ⟨.abort,0⟩
    | some input =>
      let p := nodeRun j.spec input j.seed (wire.take j.spec.rounds)
      match p.result with
      | .abort => ⟨.abort,p.gates⟩
      | .send m => ⟨.send m,p.gates⟩
      | .complete t =>
        let r := nodeRecord j.spec input j.seed t
        let q := phase jobs (done ++ [⟨j.id,r.result⟩]) (wire.drop j.spec.rounds)
        ⟨q.result,p.gates+r.gates+q.gates⟩

@[simp] theorem phase_result (jobs : List Job) (done : List Done) (wire : Transcript) :
    (phase jobs done wire).result = NativeHonestTree.run jobs done wire := by
  induction jobs generalizing done wire with
  | nil => cases wire <;> rfl
  | cons j jobs ih =>
    unfold phase NativeHonestTree.run
    cases h : (j.input.read done).bind (decodeBits j.spec.inputWidth) with
    | none => rfl
    | some input =>
      simp only [nodeRun_result]
      cases run : j.spec.localRun input j.seed (wire.take j.spec.rounds) <;> simp [ih]

/-- The gate bound applies to arbitrary job inputs, prior records, and
wires. The only public bounds are the job count and its input widths. -/
theorem phase_gates (v : ℕ) (jobs : List Job) (done : List Done) (wire : Transcript)
    (fits : ∀ j ∈ jobs, j.spec.inputWidth ≤ v) :
    (phase jobs done wire).gates ≤ 109*(v+1)^2*jobs.length := by
  induction jobs generalizing done wire with
  | nil => cases wire <;> simp [phase]
  | cons j jobs ih =>
    have width := fits j (List.mem_cons_self ..)
    have below : (j.spec.inputWidth+1)^2 ≤ (v+1)^2 :=
      Nat.pow_le_pow_left (Nat.succ_le_succ width) _
    have tail : ∀ j' ∈ jobs, j'.spec.inputWidth ≤ v :=
      fun j' hm => fits j' (List.mem_cons_of_mem _ hm)
    unfold phase
    cases h : (j.input.read done).bind (decodeBits j.spec.inputWidth) with
    | none => exact Nat.zero_le _
    | some input =>
      have here := (nodeRun_gates j.spec input j.seed (List.take j.spec.rounds wire)).trans
        (Nat.mul_le_mul_left _ below)
      have budget : 104*(v+1)^2 ≤ 109*(v+1)^2*(j::jobs).length := by
        simp only [List.length_cons, Nat.mul_succ]
        nlinarith
      cases localRun : (nodeRun j.spec input j.seed (wire.take j.spec.rounds)).result with
      | abort => simpa only [localRun] using here.trans budget
      | send m => simpa only [localRun] using here.trans budget
      | complete t =>
        simp only [localRun]
        have record := (nodeRecord_gates j.spec input j.seed t).trans (Nat.mul_le_mul_left _ below)
        have next := ih (done ++ [⟨j.id,(nodeRecord j.spec input j.seed t).result⟩]) (wire.drop j.spec.rounds) tail
        calc
          _ ≤ 104*(v+1)^2 + 5*(v+1)^2 + 109*(v+1)^2*jobs.length :=
            Nat.add_le_add (Nat.add_le_add here record) next
          _ = _ := by simp only [List.length_cons,Nat.mul_succ]; ring

/-- Meter the native verifier's back substitution. Each triangular row
uses the same Boolean dot product and one additional XOR. -/
def backSub : {m k : ℕ} → PublicTranscript m k → Bits k → Metered (Bits (k+m))
  | 0, _, _, z => ⟨z,0⟩
  | m+1, _, ((row,b),tail), z =>
    let rest := backSub (m := m) tail z
    let h := inner row rest.result
    ⟨cons (xor b h.result) rest.result,rest.gates+h.gates+1⟩

@[simp] theorem backSub_result {m k : ℕ} (t : PublicTranscript m k) (z : Bits k) :
    (backSub t z).result = InteractiveHashing.lookup t z := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rcases t with ⟨⟨row,b⟩,tail⟩
    simp [backSub,InteractiveHashing.lookup,ih]

theorem backSub_gates {m k : ℕ} (t : PublicTranscript m k) (z : Bits k) :
    (backSub t z).gates ≤ m*(2*(k+m)+1) := by
  induction m with
  | zero => simp [backSub]
  | succ m ih =>
    rcases t with ⟨⟨row,b⟩,tail⟩
    simp only [backSub,inner_gates]
    have bound := (ih tail).trans (Nat.mul_le_mul_left m (by omega : 2*(k+m)+1 ≤ 2*(k+(m+1))+1))
    exact (Nat.add_le_add_right (Nat.add_le_add bound
      (show 2*(k+m) ≤ 2*(k+(m+1)) by omega)) 1).trans_eq (by ring)

/-- Meter the public serialized IH lookup, retaining exactly the native
rejection on a malformed transcript or index. -/
def wireLookup (m k : ℕ) (wire : Transcript) (index : Message) : Metered (Option Message) :=
  match decodeFrom m k 0 wire, decodeBits k index with
  | some t, some z =>
    let outcome := backSub t z
    ⟨some (List.ofFn outcome.result),outcome.gates⟩
  | _, _ => ⟨none,0⟩

@[simp] theorem wireLookup_result (m k : ℕ) (wire : Transcript) (index : Message) :
    (wireLookup m k wire index).result = InteractiveHashing.wireLookup m k wire index := by
  unfold wireLookup InteractiveHashing.wireLookup
  cases decodeFrom m k 0 wire <;> cases decodeBits k index <;> simp

theorem wireLookup_gates_le (m k : ℕ) (wire : Transcript) (index : Message) :
    (wireLookup m k wire index).gates ≤ m*(2*(k+m)+1) := by
  unfold wireLookup
  cases t : decodeFrom m k 0 wire <;> cases i : decodeBits k index <;>
    first | exact Nat.zero_le _ | exact backSub_gates _ _

open private OwfCommit.ToeplitzMask.bitHashAt from OwfCommit.Commitment.ToeplitzMask

/-- The same affine kernel evaluates the native one-bit mask. -/
def bitHash (seed word : Message) : Metered Bool :=
  match decodeBits seed.length seed, decodeBits word.length word with
  | some s, some w => hashBit s w (0 : Fin 1)
  | _, _ => ⟨false,0⟩

@[simp] theorem bitHash_result (seed word : Message) :
    (bitHash seed word).result = ToeplitzMask.bitHash seed word := by
  unfold bitHash ToeplitzMask.bitHash OwfCommit.ToeplitzMask.bitHashAt
  cases decodeBits seed.length seed <;> cases decodeBits word.length word <;>
    simp [hashBit,ToeplitzMask.mask,NativeIHSource.matrixHash]

theorem bitHash_gates_le (seed word : Message) : (bitHash seed word).gates ≤ 2*word.length+1 := by
  unfold bitHash
  cases decodeBits seed.length seed <;> cases decodeBits word.length word <;> simp [hashBit]

end OwfCommit.UniformHonestIH

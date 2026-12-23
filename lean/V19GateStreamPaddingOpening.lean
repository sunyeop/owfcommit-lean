import V19SharedOpeningProgram
import V19GateStreamPadding

/-! Keep the actual machine result and its validated gate block at the native
adaptive opening boundary. -/
namespace OwfCommit.V19GateStreamPaddingOpening

open ClassicalInteraction ProverInstruments SimulatorCost V19UniformWordMachine V19SharedOpening V19SharedOpeningProgram

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000

open private OwfCommit.V19SharedOpeningProgram.noGate OwfCommit.V19SharedOpeningProgram.fromBlock
  from V19SharedOpeningProgram

/-- Keep the real output and validate the full three-list block before using its forward list. -/
def loadBlock (M : Machine) (n : ℕ) (query : Message) : Option (Result × V19GateStream.Block) := do
  let out ← M.run n query
  let block ← (V19GateStream.decodeMetered out.output).1
  pure (out,block)

theorem loadBlock_some_iff (M : Machine) (n : ℕ) (query : Message)
    (out : Result) (block : V19GateStream.Block) :
    loadBlock M n query = some (out,block) ↔
      M.run n query = some out ∧ V19GateStream.decode out.output = some block := by
  cases ran : M.run n query with
  | none => simp [loadBlock,ran]
  | some actual =>
    constructor
    · intro loaded
      cases decoded : V19GateStream.decode actual.output with
      | none => simp [loadBlock,ran,decoded] at loaded
      | some parsed =>
        have both : actual = out ∧ parsed = block := by simpa [loadBlock,ran,decoded] using loaded
        obtain ⟨rfl,rfl⟩ := both
        exact ⟨rfl,decoded⟩
    · rintro ⟨same,decoded⟩
      have eq := Option.some.inj same
      subst actual
      simp [loadBlock,ran,decoded]

structure Loaded (d : ℕ) where
  result : Result
  block : V19GateStream.Block
  dim : 2^Nat.clog 2 d = d
  fit : Nat.clog 2 d ≤ block.qubits

/-- The native word acts on the original memory and a fresh zero environment. -/
def Loaded.word {d : ℕ} (L : Loaded d) : Word d d :=
  L.dim ▸ OwfCommit.V19SharedOpeningProgram.fromBlock (Nat.clog 2 d) L.block L.fit

def load (H : Hardware) (n d : ℕ) (query : Message) : Option (Loaded d) := do
  let (result,block) ← loadBlock H.gates n query
  if dim : 2^Nat.clog 2 d = d then
    if fit : Nat.clog 2 d ≤ block.qubits then some ⟨result,block,dim,fit⟩ else none
  else none

theorem adaptive_eq (H : Hardware) (n d : ℕ) (query : Message) :
    adaptive H n d query = (load H n d query).map Loaded.word := by
  cases ran : H.gates.run n query with
  | none => simp [adaptive,load,loadBlock,ran]
  | some out =>
    cases parsed : V19GateStream.decode out.output with
    | none => simp [adaptive,load,loadBlock,ran,parsed]
    | some block =>
      by_cases dim : 2^Nat.clog 2 d = d <;> by_cases fit : Nat.clog 2 d ≤ block.qubits <;>
        simp [adaptive,load,loadBlock,ran,parsed,dim,fit,Loaded.word]

theorem load_some_iff (H : Hardware) (n d : ℕ) (query : Message) (L : Loaded d) :
    load H n d query = some L ↔
      H.gates.run n query = some L.result ∧ V19GateStream.decode L.result.output = some L.block := by
  rcases L with ⟨out,block,dim,fit⟩
  rw [← loadBlock_some_iff]
  cases loaded : loadBlock H.gates n query with
  | none => simp [load,loaded]
  | some pair =>
    obtain ⟨result,parsed⟩ := pair
    change (load H n d query = some ⟨out,block,dim,fit⟩) ↔ some (result,parsed) = some (out,block)
    constructor
    · intro h
      by_cases enough : Nat.clog 2 d ≤ parsed.qubits
      · have same : (⟨result,parsed,dim,enough⟩ : Loaded d) = ⟨out,block,dim,fit⟩ := by
          simpa [load,loaded,dim,enough] using h
        cases same
        rfl
      · simp [load,loaded,dim,enough] at h
    · intro same
      have fields := Option.some.inj same
      cases fields
      simp [load,loaded,dim,fit]

theorem load_some (H : Hardware) (n d : ℕ) (query : Message) {L : Loaded d}
    (loaded : load H n d query = some L) :
    H.gates.run n query = some L.result ∧ V19GateStream.decode L.result.output = some L.block :=
  (load_some_iff H n d query L).mp loaded

theorem loaded_width_le (H : Hardware) (n d : ℕ) (query : Message) {L : Loaded d}
    (loaded : load H n d query = some L) : L.block.qubits ≤ H.gates.fuel n := by
  obtain ⟨ran,decoded⟩ := load_some H n d query loaded
  have size := V19GateStream.decode_size decoded
  have clock := H.gates.run_bounds ran
  unfold V19GateStream.Block.size at size
  omega

theorem load_none_iff (H : Hardware) (n d : ℕ) (query : Message) :
    load H n d query = none ↔ adaptive H n d query = none := by
  rw [adaptive_eq]
  cases load H n d query <;> simp

theorem load_bad_dimension (H : Hardware) (n d : ℕ) (query : Message) (bad : 2^Nat.clog 2 d ≠ d) :
    load H n d query = none := by
  cases h : loadBlock H.gates n query with
  | none => simp [load,h]
  | some x => obtain ⟨out,block⟩ := x; simp [load,h,bad]

theorem load_bad_width (H : Hardware) (n d : ℕ) (query : Message) {out : Result} {block : V19GateStream.Block}
    (parsed : loadBlock H.gates n query = some (out,block)) (bad : block.qubits < Nat.clog 2 d) :
    load H n d query = none := by
  by_cases dim : 2^Nat.clog 2 d = d <;> simp [load,parsed,dim,Nat.not_le_of_lt bad]

private theorem cast_env {a b : ℕ} (h : a = b) (w : Word a a) :
    (h ▸ w : Word b b).env = w.env := by subst b; rfl

private theorem cast_blank {a b : ℕ} (h : a = b) (w : Word a a)
    (blank : ∀ i, w.blank i = finProdFinEquiv (i,0)) (i : Fin b) :
    (h ▸ w : Word b b).blank i = finProdFinEquiv (i,0) := by subst b; exact blank i

private theorem cast_gates {a b : ℕ} (h : a = b) (w : Word a a) :
    ∃ dims : a*2^w.env = b*2^(h ▸ w : Word b b).env, (h ▸ w : Word b b).gates = dims ▸ w.gates := by
  subst b
  exact ⟨rfl,rfl⟩

private theorem cast_cast {a b c : ℕ} (h : a=b) (h' : b=c) (w : List (Step V19FiniteGateSet.gates a)) :
    (h' ▸ (h ▸ w) : List (Step V19FiniteGateSet.gates c)) = (h.trans h') ▸ w := by
  subst b c
  rfl

@[simp] theorem Loaded.word_env {d : ℕ} (L : Loaded d) : L.word.env = L.block.qubits-Nat.clog 2 d :=
  cast_env L.dim (OwfCommit.V19SharedOpeningProgram.fromBlock _ _ L.fit)

theorem Loaded.word_blank {d : ℕ} (L : Loaded d) (i : Fin d) :
    L.word.blank i = finProdFinEquiv (i,0) :=
  cast_blank L.dim (OwfCommit.V19SharedOpeningProgram.fromBlock _ _ L.fit) (fun _ => rfl) i

/-- The actual decoded forward list supplies all of the native gate instructions. -/
theorem Loaded.word_forward {d : ℕ} (L : Loaded d) :
    ∃ dims : 2^L.block.qubits = d*2^L.word.env, L.word.gates = dims ▸ L.block.forward := by
  let w := OwfCommit.V19SharedOpeningProgram.fromBlock _ _ L.fit
  have dims : 2^L.block.qubits = 2^Nat.clog 2 d * 2^w.env := by
    change 2^L.block.qubits = 2^Nat.clog 2 d * 2^(L.block.qubits-Nat.clog 2 d)
    rw [← pow_add,Nat.add_sub_of_le L.fit]
  obtain ⟨h,same⟩ := cast_gates L.dim w
  change (L.dim ▸ w : Word d d).gates = h ▸ (dims ▸ L.block.forward) at same
  exact ⟨dims.trans h,same.trans (cast_cast dims h L.block.forward)⟩

theorem adaptivePhysical_loaded (H : Hardware) (n d : ℕ) (q : Query) {L : Loaded d}
    (loaded : load H n d q.encode = some L) : adaptivePhysical H n d q = (L.word,true::q.encode) := by
  simp [adaptivePhysical,adaptive_eq,loaded]

theorem adaptivePhysical_rejected (H : Hardware) (n d : ℕ) (q : Query)
    (rejected : load H n d q.encode = none) :
    adaptivePhysical H n d q = (OwfCommit.V19SharedOpeningProgram.noGate d,[false]) := by
  simp [adaptivePhysical,adaptive_eq,rejected]

theorem adaptivePhysical_rejected_fields (H : Hardware) (n d : ℕ) (q : Query)
    (rejected : load H n d q.encode = none) :
    let W := adaptivePhysical H n d q
    W.1.env = 0 ∧ W.1.gates = [] ∧ W.2 = [false] := by
  rw [adaptivePhysical_rejected H n d q rejected]
  exact ⟨rfl,rfl,rfl⟩

/-- The common-width block is an additional interpretation of the real output.
The native word and its observer query retain the original environment. -/
def adaptivePhysicalAt (H : Hardware) (n d common : ℕ) (q : Query) :
    (Word d d × Message) × Option V19GateStream.Block :=
  match load H n d q.encode with
  | none => ((OwfCommit.V19SharedOpeningProgram.noGate d,[false]),none)
  | some L => ((L.word,true::q.encode),V19GateStreamPadding.loadAt common L.result.output)

@[simp] theorem adaptivePhysicalAt_native (H : Hardware) (n d common : ℕ) (q : Query) :
    (adaptivePhysicalAt H n d common q).1 = adaptivePhysical H n d q := by
  cases loaded : load H n d q.encode with
  | none => rw [adaptivePhysical_rejected H n d q loaded]; simp [adaptivePhysicalAt,loaded]
  | some L => rw [adaptivePhysical_loaded H n d q loaded]; simp [adaptivePhysicalAt,loaded]

theorem adaptivePhysicalAt_rejected (H : Hardware) (n d common : ℕ) (q : Query)
    (rejected : load H n d q.encode = none) :
    adaptivePhysicalAt H n d common q = ((OwfCommit.V19SharedOpeningProgram.noGate d,[false]),none) := by
  simp [adaptivePhysicalAt,rejected]

theorem adaptivePhysicalAt_loaded (H : Hardware) (n d common : ℕ) (q : Query) {L : Loaded d}
    (loaded : load H n d q.encode = some L) (fit : L.block.qubits ≤ common) :
    adaptivePhysicalAt H n d common q =
      ((L.word,true::q.encode),some (V19GateStreamPaddingModes.padBlock L.block (common-L.block.qubits))) := by
  have decoded := (load_some H n d q.encode loaded).2
  simp [adaptivePhysicalAt,loaded,V19GateStreamPadding.loadAt_of_decode decoded fit]

theorem adaptivePhysicalAt_loaded_fuel (H : Hardware) (n d common : ℕ) (q : Query) {L : Loaded d}
    (loaded : load H n d q.encode = some L) (fit : H.gates.fuel n ≤ common) :
    adaptivePhysicalAt H n d common q =
      ((L.word,true::q.encode),some (V19GateStreamPaddingModes.padBlock L.block (common-L.block.qubits))) :=
  adaptivePhysicalAt_loaded H n d common q loaded ((loaded_width_le H n d q.encode loaded).trans fit)

noncomputable section

theorem adaptivePhysical_rejected_observer (H : Hardware) (n d : ℕ) (q : Query)
    (rejected : load H n d q.encode = none) (ρ : State d) :
    let W := adaptivePhysical H n d q
    (W.1.send (guarded H.observer) n W.2).run ρ = PMF.pure none :=
  adaptivePhysical_abort H n d q ((load_none_iff H n d q.encode).mp rejected) ρ

/-- The actual emitted forward gates acquire an identity spectator. The
observer retains the native environment width and guarded query prefix. -/
theorem adaptivePhysicalAt_forward (H : Hardware) (n d s : ℕ) (q : Query) {L : Loaded d}
    (loaded : load H n d q.encode = some L) :
    adaptivePhysicalAt H n d (L.block.qubits+s) q =
      ((L.word,true::q.encode),some (V19GateStreamPaddingModes.padBlock L.block s)) ∧
    (V19GateStreamPadding.interpretAt V19GateStream.Block.forward (L.block.qubits+s) L.result.output).map run =
      some (V19CHVStartupWirePadding.extendMatrix (s := s) (run L.block.forward)) ∧
    L.word.env = L.block.qubits-Nat.clog 2 d ∧
    (∀ i : Fin d, L.word.blank i = finProdFinEquiv (i,0)) ∧
    (∀ i : Fin (2^L.word.env),
      report (guarded H.observer) n (true::q.encode) i =
        decodeReport (observe (guarded H.observer) n
          ((true::q.encode) ++ List.ofFn ((V19FiniteGateSet.basis L.word.env).symm i))).val) := by
  have decoded := (load_some H n d q.encode loaded).2
  refine ⟨?_,V19GateStreamPadding.run_forward_add decoded s,L.word_env,L.word_blank,fun _ => rfl⟩
  simpa only [Nat.add_sub_cancel_left] using
    adaptivePhysicalAt_loaded H n d (L.block.qubits+s) q loaded (Nat.le_add_right L.block.qubits s)

end
end OwfCommit.V19GateStreamPaddingOpening

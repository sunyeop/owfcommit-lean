import OwfCommit.Arguments.Implementation.Table

/-! One pair of finite machines executes initialization, intermediate
sends, and the terminal test. The first bit of the encoded round
distinguishes the zero round from all later calls. -/
namespace OwfCommit.StringController

open ClassicalInteraction
open StackProgramCode (Word)
open WordAlgorithmCalc WordAlgorithmJoin WordAlgorithmGrowth
open NPRowCodec (encodeNat)
open WordAlgorithmTotal (output)
open SenderMachine (Query)
open SharedOpeningProgram (Hardware)
open SharedOpening (decodeReport)
open ArgumentImplementationCode (Block Boot Last)
open ArgumentImplementationBuilt (FirstReady LastReady seen)
open ArgumentImplementationPhysical (action select response)
open ArgumentImplementationFields (natural)
open ArgumentImplementationSelect (Job)
open ArgumentImplementationDispatch (Tag mark merge)
open ArgumentImplementationInstall (guard_observe eval_output)
open ArgumentImplementationJobs
open UniformWordMachine (Machine)
open private OwfCommit.SenderMachine.Query.payload from OwfCommit.Model.SenderMachine
open private OwfCommit.NPRowCodec.unary from OwfCommit.Arguments.Provers.RowCodec

set_option quotPrecheck false
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 2400

structure Move (p : ℕ) where
  block : Block p
  reply : Fin (2^block.env) → Message

structure WritesMove {X : Type} (n j : X → ℕ) (t : X → Transcript)
    (c : X → Message) {p : X → ℕ} (m : ∀ x, Move (p x)) : Prop where
  send : Computes n (gateBytes n t c) (fun x => (m x).block.encode)
  report : Computes (fun i : Outcome (fun x => (m x).block.env) => n i.1)
    (readBytes (gateBytes n t c) _) (fun i => (m i.1).reply i.2)

structure MoveReady (A : Hardware) (n j : ℕ) (t : Transcript) (c : Message)
    {p : ℕ} (m : Move p) : Prop where
  send : output (A.gates.run n (Query.send n j t c).encode) = m.block.encode
  report : ∀ i : Fin (2^m.block.env), seen A n (.send n j t c) i.val = m.reply i

theorem MoveReady.run {A : Hardware} {n j p : ℕ} {t : Transcript} {c : Message}
    {m : Move p} (H : MoveReady A n j t c m) :
    action A n (select A n (2^p) (.send n j t c)) = m.block.send m.reply := by
  rw [ArgumentImplementationBuilt.load H.send,ArgumentImplementationPhysical.record]
  exact congrArg (m.block.word.record (C := Word))
    (funext fun i => congrArg decodeReport (H.report i))

open StackProgramCompose (Outputs)
open WordAlgorithmSlice (drop)

private def request (j : ℕ) (u : Word) : Word := false::true::false::(encodeNat j ++ u)

private theorem later {j : ℕ} (h : 0 < j) (u : Word) :
    (request j u).take 4 = mark := by
  have size := Nat.le_pow_clog Nat.one_lt_two (j+1)
  simp only [request, encodeNat, OwfCommit.NPRowCodec.unary]
  cases e : Nat.clog 2 (j+1) with
  | zero =>
    rw [e, pow_zero] at size
    omega
  | succ => rfl

private theorem includeMoves {X : Type} {n j : X → ℕ} {u v : X → Word}
    (pos : ∀ x, 0 < j x) (input : Fits n u) (size : Poly n j) (write : Computes n u v)
    (rest : Job) (apart : ∀ y, (rest.bytes y).take 4 ≠ mark) :
    ∃ M : Machine, (∀ x, Outputs M (n x) (request (j x) (u x)) (v x)) ∧
      ∀ y, Outputs M (rest.n y) (rest.bytes y) (rest.answer y) := by
  let data := fun x => request (j x) (u x)
  have room : Fits n data := by
    apply ((((const n 2).mul size).add (const n 4)).add input).mono
    intro x
    have h : Nat.clog 2 (j x+1) ≤ j x := Nat.clog_le_of_le_pow Nat.lt_two_pow_self
    simp only [data,request,List.length_cons,List.length_append,NPRowCodec.encodeNat_length]
    omega
  have strip : Computes n data (fun x => encodeNat (j x) ++ u x) :=
    (drop room (identity n data) (number room 3)).output (fun _ => rfl)
  exact merge room rest.room (fun x => later (pos x) (u x)) apart
    ((natural room strip).2.seq write) rest.work

private theorem gates {X : Type} {n j : X → ℕ} {u v : X → Word}
    (pos : ∀ x, 0 < j x) (input : Fits n u) (size : Poly n j) (write : Computes n u v)
    (S F P R : Job) :
    ∃ M : Machine, (∀ x, Outputs M (n x) (request (j x) (u x)) (v x)) ∧
      S.Emits .source M ∧ F.Emits .first M ∧ P.Emits .prepare M ∧ R.Emits .read M := by
  let PR := P.cons (R.mark .read) .prepare (by intro x; simp [Job.mark,Tag.bits])
  let FPR := F.cons PR .first (by rintro (x|x) <;> simp [PR,Job.cons,Job.mark,Tag.bits])
  let rest := S.cons FPR .source
    (by rintro (x|x|x) <;> simp [FPR,PR,Job.cons,Job.mark,Tag.bits])
  have apart : ∀ y, (rest.bytes y).take 4 ≠ mark := by
    rintro (x|x|x|x) <;> simp [rest,FPR,PR,Job.cons,Job.mark,Tag.bits,mark]
  obtain ⟨M,B,H⟩ := includeMoves pos input size write rest apart
  exact ⟨M,B,fun x => H (.inl x),fun x => H (.inr (.inl x)),
    fun x => H (.inr (.inr (.inl x))),fun x => H (.inr (.inr (.inr x)))⟩

private theorem observer {X : Type} {n j : X → ℕ} {u v : X → Word}
    (pos : ∀ x, 0 < j x) (input : Fits n u) (size : Poly n j) (write : Computes n u v)
    (F R L : Job) :
    ∃ M : Machine, (∀ x, Outputs M (n x) (request (j x) (u x)) (v x)) ∧
      F.Emits .first M ∧ R.Emits .read M ∧ L.Emits .label M := by
  let RL := R.cons (L.mark .label) .read (by intro x; simp [Job.mark,Tag.bits])
  let rest := F.cons RL .first (by rintro (x|x) <;> simp [RL,Job.cons,Job.mark,Tag.bits])
  have apart : ∀ y, (rest.bytes y).take 4 ≠ mark := by
    rintro (x|x|x) <;> simp [rest,RL,Job.cons,Job.mark,Tag.bits,mark]
  obtain ⟨M,B,H⟩ := includeMoves pos input size write rest apart
  exact ⟨M,B,fun x => H (.inl x),fun x => H (.inr (.inl x)),fun x => H (.inr (.inr x))⟩

theorem controller {X Y Z : Type} {n p : X → ℕ} {b : ∀ x, Boot (p x)}
    {r j q : Y → ℕ} {t : Y → Transcript} {c : Y → Message} {m : ∀ y, Move (q y)}
    {s w : Z → ℕ} {v : Z → Transcript} {d : Z → Message} {z : ∀ i, Last (w i)}
    (boot : WritesBoot n b) (moves : WritesMove r j t c m) (pos : ∀ y, 0 < j y)
    (input : Fits r (gateBytes r t c)) (size : Poly r j)
    (last : WritesLast s v d z) (finalInput : Fits s (gateBytes s v d)) :
    ∃ A : Hardware, (∀ x, FirstReady A (n x) (b x)) ∧
      (∀ y, MoveReady A (r y) (j y) (t y) (c y) (m y)) ∧
      (∀ i, LastReady A (s i) (v i) (d i) (z i)) := by
  obtain ⟨G,M,S,F,P,R⟩ := gates pos input size moves.send boot.seed boot.send
    (last.prepare finalInput) (last.distinguish finalInput)
  let e := fun y => (m y).block.env
  have read := read_room input (block_room (a := fun y => (m y).block) input moves.send).2
  obtain ⟨O,N,B,E,L⟩ := observer (j := fun i : Outcome e => j i.1)
    (fun i => pos i.1) read (size.restrict Sigma.fst) moves.report boot.reply
    (last.report finalInput) (last.classify finalInput)
  refine ⟨⟨G,O⟩,fun x => ⟨eval_output (S x),?_,?_⟩,fun y => ⟨eval_output (M y),?_⟩,
    fun i => ⟨eval_output (P i),eval_output (R i),?_,?_⟩⟩
  · apply eval_output
    have zero : encodeNat 0 = [false] := rfl
    simpa [WritesBoot.send,attach,Query.encode,OwfCommit.SenderMachine.Query.payload,
      Tag.bits,zero,fence,List.append_assoc] using F x
  · intro i
    apply guard_observe
    have zero : encodeNat 0 = [false] := rfl
    simpa [WritesBoot.reply,attach,Query.encode,OwfCommit.SenderMachine.Query.payload,
      Tag.bits,zero,fence,List.append_assoc] using B ⟨x,i⟩
  · intro i
    apply guard_observe
    simpa [request,readBytes,gateBytes,Query.encode,OwfCommit.SenderMachine.Query.payload,
      ArgumentImplementationCode.payload,List.append_assoc] using N ⟨y,i⟩
  · intro a
    exact guard_observe (E ⟨i,a⟩)
  · intro a
    exact guard_observe (L ⟨i,a⟩)

end OwfCommit.StringController

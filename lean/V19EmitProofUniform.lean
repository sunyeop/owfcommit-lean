import V19EmitProofRequest
import V19RoutineProofData

/-! Uniform serialization of addressed sign calls. The list
representation also gives each required workspace width, so all
calls can be compiled before a common suffix is allocated. -/
namespace OwfCommit.V19EmitProofUniform

open V19StackProofCode (Word)
open V19StackProofUnary (ones)
open V19RoutineProofCalc V19RoutineProofGrowth V19RoutineProofJoin
open V19RoutineProofLoop V19RoutineProofBit V19RoutineProofTable
open V19RoutineProofList (concatenate)
open V19RoutineProofSequence (Data serial)
open V19CircuitProofTable (room lift index extended source)
open V19ProbeProofLoad (Address code)
open V19EmitProofPacket (Packet)
open V19EmitProofRequest (Request)
open V19ProbeProofUniform (SignMachine)
open V19RoutineProofRelease (literal)
open V19DecodeProofList (Commands)
open V19GateStream (rawStep)
open V19RoutineProofSum (numEq)
open scoped Classical
noncomputable section
set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false

variable {X : Type} {r d n m k pad : X → ℕ} {u : X → Word}

def Table (r : X → ℕ) (u : X → Word) (p : ∀ x, Packet (d x)) :=
  Data r u (fun _ => ones) (fun x => (p x).map code)

variable (input : Fits r u) {p t : ∀ x, Packet (d x)}
  {a : ∀ x, Address (d x)}

include input

theorem append (P : Table r u p) (T : Table r u t) :
    Table r u (fun x => p x ++ t x) := by
  unfold Table
  simp only [List.map_append]
  exact concatenate input P T

theorem cons (A : Computes r u (digits fun x => code (a x))) (P : Table r u p) :
    Table r u (fun x => a x :: p x) :=
  V19RoutineProofSequence.push (e := fun _ => ones) (a := fun x => code (a x)) input P A

theorem one (A : Computes r u (digits fun x => code (a x))) :
    Table r u (fun x => [a x]) :=
  cons input A (show Table r u (fun x => ([] : Packet (d x))) from literal input [false])

theorem count (P : Table r u p) : Computes r u (digits fun x => (p x).length) :=
  numEq (V19RoutineProofSequence.count input P) (fun _ => List.length_map _)

theorem batch {f : ∀ x, Fin (n x) → Address (d x)}
    (N : Computes r u (digits n))
    (F : Given r u n (fun x i => ones (code (f x i)))) :
    Table r u (fun x => List.ofFn (f x)) := by
  unfold Table
  simp only [List.map_ofFn]
  exact V19RoutineProofData.vector (e := fun _ => ones) (b := fun x i => code (f x i)) input N F

theorem field {f : ∀ x, Fin (n x) → Fin (d x)}
    (N : Computes r u (digits n)) (F : Given r u n (fun x i => ones (f x i).val)) :
    Table r u (fun x => V19EmitProofPacket.field (f x)) := by
  refine batch (f := fun x i => Sum.inr (f x i)) input N ?_
  exact plus (room input N) (a := fun i : Range n => (f i.1 i.2).val) F (number (room input N) 2)

omit input in
theorem bit {b : X → Bool} (B : Computes r u (fun x => [b x])) :
    Computes r u (digits fun x => code (d := d x) (Sum.inl (b x))) := by
  apply numEq (toCount B)
  intro x
  cases b x <;> rfl

theorem constant (b : Bool) :
    Computes r u (digits fun x => code (d := d x) (Sum.inl b)) := by
  cases b
  · exact number input 0
  · exact number input 1

theorem literals {v : X → Word} (V : Computes r u v) :
    Table r u (fun x => V19EmitProofPacket.literals (d := d x) (v x)) := by
  let l := fun x => (v x).length
  have N : Computes r u (digits l) := V19HonestProofBits.len input V
  let f := fun x i => ((v x).get i)
  let a := fun x i => (Sum.inl (f x i) : Address (d x))
  have h := room input N
  have X' := (V19RoutineProofPair.tail h).seq (V.restrict (fun i : Range l => i.1))
  have J : Computes (source l r) (extended l u)
      (fun i => List.ofFn (f i.1)) := X'.output (fun _ => (List.ofFn_get _).symm)
  have K : Given r u l (fun x i => ones (code (a x i))) :=
    bit (d := fun i : Range l => d i.1) (b := fun i => f i.1 i.2)
      (readBit (n := fun i : Range l => l i.1) (v := fun i => f i.1) (i := fun i => i.2)
        h J (index input N))
  have eq : (fun x => List.ofFn (a x)) =
      (fun x => V19EmitProofPacket.literals (d := d x) (v x)) := by
    funext x
    exact (List.map_ofFn (f := (v x).get)
      (g := (Sum.inl : Bool → Address (d x)))).symm.trans (by rw [List.ofFn_get]; rfl)
  rw [← eq]
  exact batch (f := a) input N K

theorem pack (N : Computes r u (digits n)) (P : Table r u p) :
    Table r u (fun x => V19EmitProofPacket.pack (n x) (p x)) :=
  append input (literals input N) (cons input (constant input false) P)

theorem join (P : Table r u p) (T : Table r u t) :
    Table r u (fun x => V19EmitProofPacket.join (p x) (t x)) :=
  pack input (count input P) (append input P T)

theorem control {b : ∀ x, Address (d x)} (active : Bool)
    (A : Computes r u (digits fun x => code (a x)))
    (B : Computes r u (digits fun x => code (b x))) (P : Table r u p) :
    Table r u (fun x => V19EmitProofPacket.control active (a x) (b x) (p x)) :=
  join input (one input A) (join input (one input B) (join input (one input (constant input active)) P))

theorem space (M : SignMachine) (P : Table r u p) :
    Computes r u (digits fun x => (Request.mk M (p x)).space) :=
  (V19ProbeProofEmit.full M.machine input (count input P)).qubits

theorem emit (M : SignMachine) (D : Computes r u (digits d))
    (P : Table r u p) (W : Computes r u (digits pad))
    (h : ∀ x, (Request.mk M (p x)).space ≤ pad x) :
    Commands r u (fun x => ((Request.mk M (p x)).word (pad x)).map rawStep) := by
  have A : Data r u (fun _ => ones) (fun x => List.ofFn (fun i => code ((p x).get i))) := by
    apply Computes.output P
    intro x
    exact congrArg (serial ones) ((show (p x).map code =
      (List.ofFn (p x).get).map code by rw [List.ofFn_get]).trans
      (List.map_ofFn (f := (p x).get) (g := code)))
  have Q := V19ProbeProofLoad.padded_serialized (address := fun x => (p x).get) M input D A W h
  apply Q.forward.output
  intro x
  have eq : (Request.mk M (p x)).word (pad x) =
      V19ProbeProofLoad.padded M (p x).get (h x) := by rw [Request.word,dite_eq_left (h x)]
  exact congrArg (fun w => serial V19GateStream.encodeStep (w.map rawStep)) eq.symm

end
end OwfCommit.V19EmitProofUniform

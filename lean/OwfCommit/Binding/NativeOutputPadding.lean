import OwfCommit.Binding.NativeSenderEncoding

/-! Relabel the output coordinates of a sender with actual binary addresses.
The new instrument keeps each old Kraus outcome and rejects on the unused
subspace. This works also if the sender retains coherence between addresses. -/
namespace OwfCommit.NativeOutputPadding
open Matrix ClassicalInteraction NativeSenderOpening ProverInstruments NativeSenderEncoding
open scoped Classical
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
open private OwfCommit.NativeResponseSectors.insert_gram from OwfCommit.Extraction.NativeResponseSectors

variable {d w : ℕ} (e : Fin d ↪ Fin w)
local notation "V" => ProverResponseLaw.insert e
local notation "push" => CHVBranchTransport.embed

private theorem gram : Vᴴ * V = 1 := OwfCommit.NativeResponseSectors.insert_gram e

private theorem compress (A B : Operator d) : push V A * push V B = push V (A * B) := by
  simp only [CHVBranchTransport.embed, Matrix.mul_assoc]
  simp only [← Matrix.mul_assoc Vᴴ V, gram, Matrix.one_mul]

private theorem adjoint (A : Operator d) : (push V A)ᴴ = push V Aᴴ := by
  simp [CHVBranchTransport.embed,Matrix.mul_assoc]

private def unused : Operator w := 1 - V * Vᴴ

private theorem unused_gram : (unused e)ᴴ * unused e = unused e := by
  have proj : (V * Vᴴ) * (V * Vᴴ) = V * Vᴴ := by
    simp only [Matrix.mul_assoc, ← Matrix.mul_assoc Vᴴ V,gram,Matrix.one_mul]
  simp only [unused,Matrix.conjTranspose_sub,Matrix.conjTranspose_one,Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose,Matrix.mul_sub,Matrix.sub_mul,Matrix.one_mul,Matrix.mul_one,proj,sub_self,sub_zero]

def prepare {m : ℕ} (C : OutputChannel.Channel m d) : OutputChannel.Channel m w where
  rank := C.rank
  kraus j := V * C.kraus j
  complete := by
    simpa only [Matrix.conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc Vᴴ V,gram,Matrix.one_mul]
      using C.complete

private def index (k : ℕ) : Fin (k+1) ≃ Option (Fin k) := finSuccEquiv' (Fin.last k)

private def kOp (I : Instrument Bool d) (b : Bool) : Option (Fin (I.rank b)) → Operator w
  | none => if b then 0 else unused e
  | some j => push V (I.kraus b j)

private theorem branch (I : Instrument Bool d) (b : Bool) :
    (∑ j, (kOp e I b (index _ j))ᴴ * kOp e I b (index _ j)) =
      (if b then 0 else unused e) + push V (readEffect I b) := by
  rw [(index _).sum_comp (fun j => (kOp e I b j)ᴴ * kOp e I b j),Fintype.sum_option]
  simp only [kOp,adjoint,compress,readEffect,CHVBranchTransport.embed_sum]
  cases b <;> simp [unused_gram]

/-- A spare Kraus outcome implements rejection on unused binary addresses. -/
def instrument (I : Instrument Bool d) : Instrument Bool w where
  rank b := I.rank b + 1
  kraus b j := kOp e I b (index _ j)
  complete := by
    simp only [branch,Fintype.sum_bool,Bool.false_eq_true,ite_false,ite_true,zero_add]
    have total := I.complete
    change (∑ b, readEffect I b) = 1 at total
    rw [Fintype.sum_bool] at total
    have add := congrArg (push V) total
    simp only [CHVBranchTransport.embed,Matrix.mul_add,Matrix.add_mul,Matrix.mul_one] at add
    unfold unused CHVBranchTransport.embed
    abel_nf at add ⊢
    rw [← add]
    abel

theorem read (I : Instrument Bool d) : readEffect (instrument e I) true = push V (readEffect I true) := by
  change (∑ j, (kOp e I true (index _ j))ᴴ * kOp e I true (index _ j)) = _
  simpa only [ite_true,zero_add] using branch e I true

variable (C : Circuit) {out : ℕ} (place : Fin C.output ↪ Fin out) (lookup : Fin out → Option (Fin C.output))

def circuit : Circuit where
  memory := C.memory
  output := out
  Control := C.Control
  control := C.control
  initial := C.initial
  send := C.send
  prepare t c := prepare place (C.prepare t c)
  bit t c a := (lookup a).elim false (C.bit t c)
  witness t c a := (lookup a).elim [] (C.witness t c)
  distinguish t c := instrument place (C.distinguish t c)

def encoding (roundtrip : ∀ i, lookup (place i) = some i) : Encoding C (circuit C place lookup) where
  memory := (Encoding.refl C).memory
  isometry := (Encoding.refl C).isometry
  control := id
  output := place
  initial := (Encoding.refl C).initial
  start := rfl
  send := (Encoding.refl C).send
  prepare t c ρ := by
    apply prepare_of_kraus (C.prepare t c) (prepare place (C.prepare t c)) 1 _
      (Equiv.refl _) (fun i => by simp [prepare])
  bit t c i := by change (lookup (place i)).elim _ _ = _; rw [roundtrip]; rfl
  witness t c i := by change (lookup (place i)).elim _ _ = _; rw [roundtrip]; rfl
  read t c := by
    change readEffect (instrument place (C.distinguish t c)) true * ProverResponseLaw.insert place = _
    rw [read]
    simp only [CHVBranchTransport.embed,Matrix.mul_assoc,gram,Matrix.mul_one]

end
end OwfCommit.NativeOutputPadding

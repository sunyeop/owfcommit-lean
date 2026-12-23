import V19NPLeafWidth
import V19NPRegisteredOpening

/-! Before allocating a response register, reject any classical row whose
native response exceeds its capacity. The security argument needs a size
bound only on executions of the original prover. -/
namespace OwfCommit.V19NPResponseCapacity
open ClassicalInteraction ArgumentReduction ProverInstruments V19NPRowRegister
open scoped Classical
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

variable {R : Relation} (U : Family R) (A : U.Program) (P : BitProtocol) (n : ℕ)
  (T : Register (U.Control A n)) (bits : ℕ)

/-- Admission checks the row codec before consulting the response size. -/
def fits (r : V19NPReachableRows.Row (U.Control A n)) : Prop :=
  ∃ h : T.admits r, V19NPLeafWidth.rowWorkspace U A P n T ⟨r,h⟩ ≤ 2^bits

private def decideFits (r : V19NPReachableRows.Row (U.Control A n)) : Decidable (fits U A P n T bits r) :=
  @dite _ (T.admits r) (T.check r) (fun h =>
    if ok : V19NPLeafWidth.rowWorkspace U A P n T ⟨r,h⟩ ≤ 2^bits then isTrue ⟨h,ok⟩
    else isFalse (fun ⟨_,v⟩ => ok v)) (fun missing => isFalse (fun ⟨h,_⟩ => missing h))

def register : Register (U.Control A n) where
  admits := fits U A P n T bits
  check := decideFits U A P n T bits
  indices := Fintype.ofInjective (fun r : {r // fits U A P n T bits r} => (⟨r.val,r.property.choose⟩ : T.Key))
    (fun _ _ h => Subtype.ext (congrArg (fun q : T.Key => q.val) h))
  dim_pos r h := T.dim_pos r h.choose

local notation "Q" => register U A P n T bits

def forget (r : (Q).Key) : T.Key := ⟨r.val,r.property.choose⟩

theorem workspace (r : (Q).Key) : V19NPLeafWidth.rowWorkspace U A P n Q r ≤ 2^bits :=
  r.property.choose_spec

theorem fits_of_reached (r : V19NPReachableRows.Row (U.Control A n)) (h : T.admits r)
    (size : V19NPLeafWidth.rowWorkspace U A P n T ⟨r,h⟩ ≤ 2^bits) : (Q).admits r :=
  ⟨h,size⟩

end
end OwfCommit.V19NPResponseCapacity

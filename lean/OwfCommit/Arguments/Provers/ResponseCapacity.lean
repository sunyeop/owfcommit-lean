import OwfCommit.Arguments.Provers.LeafWidth
import OwfCommit.Arguments.Provers.RegisteredOpening

/-! Before allocating a response register, reject any classical row whose
native response exceeds its capacity. The security argument needs a size
bound only on executions of the original prover. -/
namespace OwfCommit.NPResponseCapacity
open ClassicalInteraction ArgumentReduction ProverInstruments NPRowRegister
open scoped Classical
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

variable {R : Relation} (U : Family R) (A : U.Program) (P : BitProtocol) (n : ℕ)
  (T : Register (U.Control A n)) (bits : ℕ)

/-- Admission checks the row codec before consulting the response size. -/
def fits (r : NPReachableRows.Row (U.Control A n)) : Prop :=
  ∃ h : T.admits r, NPLeafWidth.rowWorkspace U A P n T ⟨r,h⟩ ≤ 2^bits

private def decideFits (r : NPReachableRows.Row (U.Control A n)) : Decidable (fits U A P n T bits r) :=
  @dite _ (T.admits r) (T.check r) (fun h =>
    if ok : NPLeafWidth.rowWorkspace U A P n T ⟨r,h⟩ ≤ 2^bits then isTrue ⟨h,ok⟩
    else isFalse (fun ⟨_,v⟩ => ok v)) (fun missing => isFalse (fun ⟨h,_⟩ => missing h))

def register : Register (U.Control A n) where
  admits := fits U A P n T bits
  check := decideFits U A P n T bits
  indices := Fintype.ofInjective (fun r : {r // fits U A P n T bits r} => (⟨r.val,r.property.choose⟩ : T.Key))
    (fun _ _ h => Subtype.ext (congrArg (fun q : T.Key => q.val) h))
  dim_pos r h := T.dim_pos r h.choose

local notation "Q" => register U A P n T bits

def forget (r : (Q).Key) : T.Key := ⟨r.val,r.property.choose⟩

theorem workspace (r : (Q).Key) : NPLeafWidth.rowWorkspace U A P n Q r ≤ 2^bits :=
  r.property.choose_spec

theorem fits_of_reached (r : NPReachableRows.Row (U.Control A n)) (h : T.admits r)
    (size : NPLeafWidth.rowWorkspace U A P n T ⟨r,h⟩ ≤ 2^bits) : (Q).admits r :=
  ⟨h,size⟩

end
end OwfCommit.NPResponseCapacity

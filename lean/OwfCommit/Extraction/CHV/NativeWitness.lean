import OwfCommit.Extraction.CHV.WireOracle
import OwfCommit.Extraction.SourceTerminal
import OwfCommit.Extraction.CHV.SharedTerminal

/-! Read the preimage which the recorder actually stores on the active
basis branch, including basis vectors created by rewinding. -/
namespace OwfCommit.CHVNativeWitness

open NativeSenderOpening PublicHashKey OperationalPooledCHV InteractiveHashing
open NativeIHSource PrivateStopping
open scoped Classical
noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 3000
set_option maxHeartbeats 800000

open private OwfCommit.HeavyValidOpenings.valueAt from OwfCommit.Recording.HeavySources.ValidOpenings
open private OwfCommit.OperationalPooledCHV.contextCut from OwfCommit.Extraction.CHV.OperationalPooledCHV
open private OwfCommit.HeavyCapturedCut.recording from OwfCommit.Recording.HeavySources.CapturedCut

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} {I : Index F} {f : FunctionFamily d}
  {n : ℕ} {normal : (ProtocolGrid.schedule I.wire f).normal n = true} {sign : Bool} {accuracy b : ℕ}
  (X : Native I f n normal sign accuracy b)
local notation "Q" => X.recorder
local notation "N₀" => (Q).circuit

/-- The second field checks by definitional reduction that this is the
preimage used to compute the stored image. -/
def basisWitness (i : Fin ((ProtocolGrid.schedule I.wire f).copies.count n)) (t : Transcript)
    (ctrl : (N₀).Control) (site : Fin (ProtectedMiss.sitesAt I f n)) (w : Fin (N₀).memory) :
    {x : Bits n // f n x = ((Q).ops i t ctrl).image site w} := by
  change {x : Bits n // f n x = f n (OwfCommit.HeavyValidOpenings.valueAt I f n _ site).2}
  exact ⟨_,rfl⟩

variable (c : Fin ((ProtocolGrid.schedule I.wire f).componentsPred n+1))
  (j : Fin ((ProtocolGrid.schedule I.wire f).repetitionsPred n+1))
  {contexts : ℕ} (law : PMF (Fin contexts)) (θ : Fin contexts)
local notation "cut₀" => (OwfCommit.OperationalPooledCHV.contextCut (normal := normal) c j)
local notation "fp" => (TreeSourceExtraction.fingerprints (d n) b)
local instance : Nonempty (Fin (fp).experiment.seeds) :=
  ⟨⟨0,by change 0 < 2 ^ TreeSourceExtraction.fingerprintBits (d n) b; positivity⟩⟩
local notation "D₀" => (OwfCommit.HeavyCapturedCut.recording I f N₀ n normal
  (Q).ops (Q).initial (Q).base (W := (Q).W) c)
local notation "P₀" => (OperationalPooledCHV.program X c j law)
local notation "fit₀" => ((ProtocolGrid.normal_iff I.wire f n).mp normal)
local notation "copy₀" => (MarkedDecomposition.componentCopies (ProtocolGrid.schedule I.wire f) n c j)

private abbrev Pick := NativeIHSource.Choice (Q).T (ProtectedMiss.sitesAt I f n) (Q).padded
private abbrev SourceRow := Row D₀
variable (pick : Pick X)
variable (τ : PublicTranscript (TreeSourceExtraction.pivots n (d n)) (ThresholdParameters.output n 0))
variable (p : SourceRow X c)
local notation "B" => (CHVWireOracle.ready X c j law θ pick τ p)
local notation "R" => ((B).operationsAt pick.site (P₀).index τ)


theorem image_eq (w : Fin (N₀).memory) :
    (R).image pick.site w = f n (basisWitness X copy₀ p.transcript p.control pick.site w).val :=
  (basisWitness X copy₀ p.transcript p.control pick.site w).property.symm

/-- The built-in source check certifies the decoded native preimage and
source seed on every accepted basis coordinate of the last oracle. -/
theorem accepted_wire (v : (TreeSourceExtraction.schedule (d := d n) cut₀ law).Context)
    (same : v.1 = θ) (w : Fin (N₀).memory) (ok : (R).accepted w = true) :
    SourceTerminal.wireValid cut₀ law (f n) fit₀ fp (Equiv.refl _) v τ ((R).index pick.site w)
      (basisWitness X copy₀ p.transcript p.control pick.site w).val (same.symm ▸ (B).sourceSeed w) := by
  subst θ
  apply (TreeSourceExtraction.checkSource_wire cut₀ law (f n) fit₀ fp (Equiv.refl _) v.1 (P₀).index τ _ _ _).mp
  have checked := (Bool.and_eq_true_iff.mp ok).2
  rw [← image_eq X c j law v.1 pick τ p w]
  exact checked

local notation "S" => (TreeSourceExtraction.schedule (d := d n) cut₀ law)
local notation "target₀" => (TreeSourceExtraction.target cut₀ law (f n) fit₀ fp (Equiv.refl _))

/-- The checked native oracle returns the preimage used in its active
opening. Its hash under the challenge seed equals the challenge tag. -/
theorem returned_tag (v : (S).Context)
    (o : (CHVSharedTerminal.readyChecked P₀ (v.1,pick) τ
      (CHVWireOracle.ready X c j law v.1 pick τ p) (target₀ v)).Path)
    (e : Fin (Q).estimates) (g : Fin (fp).experiment.seeds) (w : Fin (N₀).memory)
    (reported : (CHVSharedTerminal.readyChecked P₀ (v.1,pick) τ
      (CHVWireOracle.ready X c j law v.1 pick τ p) (target₀ v)).report o = some (e,g,w)) :
    (S).label v.1 v.2.1 (f n (basisWitness X copy₀ p.transcript p.control pick.site w).val) = v.2.2 := by
  let ready := CHVWireOracle.ready X c j law v.1 pick τ p
  let ops := ready.operationsAt pick.site (P₀).index τ
  have accepted := CHVSharedTerminal.checked_accepted ops pick.site
    (fun z => decide (lookupIndex (P₀).index τ z = target₀ v)) ready.start.alive
    pick.schedule pick.slots.1 pick.slots.2 o e g w reported
  exact TreeSourceExtraction.returned_tag cut₀ law (f n) fit₀ fp (Equiv.refl _)
    v (P₀).index τ (ops.index pick.site w) (ready.sourceSeed w) _
    (of_decide_eq_true accepted.2) (accepted_wire X c j law v.1 pick τ p v rfl w accepted.1)

end
end OwfCommit.CHVNativeWitness

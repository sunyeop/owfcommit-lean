import OwfCommit.Extraction.Tags.Context
import OwfCommit.Circuits.EffectBounds.Challenge

/-! Exact public target for the singleton context. The cut only retypes
the target. Its serialized bits stay in seed-then-tag order, independent
of the stopping depth and the later fingerprint width. -/
namespace OwfCommit.SourceTag
open StackProgramCode WordAlgorithmCalc WordAlgorithmGrowth WordAlgorithmJoin
open GateArithmeticPacket (cat)
open PublicHashKey ThresholdParameters
open TreeSourceExtraction (pivots labelWidth)
open private OwfCommit.CHVIdealStrategy.targetFor from OwfCommit.Extraction.CHV.IdealStrategy
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 240000
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 2400
attribute [local irreducible] ProtocolGrid.schedule

theorem cast_target {w m : ℕ} (cut : Fin (m+1)) (y : Bits (w+m)) :
    List.ofFn (OwfCommit.CHVIdealStrategy.targetFor cut y) = List.ofFn y := by
  have e : w+m = (w+(m-cut.val))+cut.val := by
    rw [Nat.add_assoc,Nat.sub_add_cancel (Nat.le_of_lt_succ cut.isLt)]
  exact (List.ofFn_congr e y).symm

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} {I : Index F} {f : FunctionFamily d}

section One
variable {m : ℕ} (ok : (ProtocolGrid.schedule I.wire f).normal m = true)
    (i : Fin ((ProtocolGrid.schedule I.wire f).componentsPred m+1))
    (l : Fin ((ProtocolGrid.schedule I.wire f).repetitionsPred m+1))
    (b : ℕ) (y : Bits (d m)) (s : Bits ((@single d F I f m ok i l).seedWidth (0 : Fin 1)))

def publicTarget : Bits (labelWidth m (d m)) :=
  CHVPrefixExecution.target (I := I) (f := f) (n := m) (normal := ok) (b := b)
    i l (PMF.pure (0 : Fin 1)) ⟨(0 : Fin 1),s,(@single d F I f m ok i l).label (0 : Fin 1) s y⟩

theorem target_wire :
    List.ofFn (@publicTarget d F I f m ok i l b y s) =
      List.ofFn s ++ List.ofFn ((@single d F I f m ok i l).label (0 : Fin 1) s y) :=
  TreeSourceExtraction.target_wire (@cuts d F I f m ok i l) (PMF.pure (0 : Fin 1)) (f m)
    ((ProtocolGrid.normal_iff I.wire f m).mp ok) (TreeSourceExtraction.fingerprints (d m) b)
    (Equiv.refl _) ⟨(0 : Fin 1),s,(@single d F I f m ok i l).label (0 : Fin 1) s y⟩

end One

variable {X : Type} {r n : X → ℕ} {u : X → Word}
    (normal : ∀ x, (ProtocolGrid.schedule I.wire f).normal (n x) = true)
    (c : ∀ x, Fin ((ProtocolGrid.schedule I.wire f).componentsPred (n x)+1))
    (j : ∀ x, Fin ((ProtocolGrid.schedule I.wire f).repetitionsPred (n x)+1))
    (K : IndexedWireHash.Code I) (input : Fits r u)
    (N : Computes r u (digits n)) (C : Computes r u (digits fun x => (c x).val))
local notation "S" => fun x => @single d F I f (n x) (normal x) (c x) (j x)
variable {y : ∀ x, Bits (d (n x))}
    {s : ∀ x, Bits ((@single d F I f (n x) (normal x) (c x) (j x)).seedWidth (0 : Fin 1))}
    (Y : Computes r u (fun x => List.ofFn (y x))) (G : Computes r u (fun x => List.ofFn (s x)))
local notation "targetAt" => fun (b : X → ℕ) x =>
  @publicTarget d F I f (n x) (normal x) (c x) (j x) (b x) (y x) (s x)

include normal c j K input N C Y G

theorem serialized (b : X → ℕ) :
    Computes r u (fun x => List.ofFn ((targetAt) b x)) := by
  have L := label normal c j K input N C (y := y) (s := s) Y G
  exact (cat input G L).output fun x =>
    (@target_wire d F I f (n x) (normal x) (c x) (j x) (b x) (y x) (s x)).symm

theorem rows (b : X → ℕ) (cut : ∀ x, Fin (pivots (n x) (d (n x))+1)) :
    Computes r u (fun x => List.ofFn (OwfCommit.CHVIdealStrategy.targetFor
      (cut x) ((targetAt) b x))) :=
  (serialized normal c j K input N C (y := y) (s := s) Y G b).output fun x =>
    (cast_target (cut x) ((targetAt) b x)).symm

theorem combined (cfg : CHVDiscreteCut.Parameters) (a : ℕ) (b : X → ℕ) :
    let m := fun x => pivots (n x) (d (n x))
    let stop := fun x => CHVDiscreteCut.depth (m x) (n x) a cfg.cutoff
    Computes r u (digits fun x => ((S) x).seedWidth (0 : Fin 1)) ∧
    Computes r u (fun x => List.ofFn (((S) x).label (0 : Fin 1) (s x) (y x))) ∧
    Computes r u (fun x => List.ofFn ((targetAt) b x)) ∧
    Computes r u (digits m) ∧ Computes r u (digits fun x => (stop x).val) ∧
    Computes r u (digits fun x => output (n x) 0 + (m x - (stop x).val)) ∧
    Computes r u (fun x => List.ofFn (OwfCommit.CHVIdealStrategy.targetFor
      (stop x) ((targetAt) b x))) := by
  intro m stop
  have D := HonestImplementationBits.width (y := y) input Y
  have H := stopping_depth cfg a input N D
  exact ⟨seed normal c j K input N D C,label normal c j K input N C (y := y) (s := s) Y G,
    serialized normal c j K input N C (y := y) (s := s) Y G b,pivots_code input N D,H,
    stopped_width input N D H,rows normal c j K input N C (y := y) (s := s) Y G b stop⟩

end
end OwfCommit.SourceTag

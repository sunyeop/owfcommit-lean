import OwfCommit.Circuits.Printing.Native

/-!
# Adding a genuine initialization circuit to the same emitted word

The initialization operates on the live prefix. The trace over the
fresh work register still takes place only once, after all the gates.
-/
namespace OwfCommit.PrintedCircuit.Flat

open ClassicalInteraction Matrix
open VerifierInputWalk (Steps)
open CHVStartupWirePadding (pairBasis padWord run_pad_entry padStep_raw)
open CircuitSimulatorSource (act act_mul)
open GateStream (rawStep)
open WordAlgorithmCalc (Fits Computes)
open VerifierInputList (Commands)
open WordAlgorithmPair (head tail pair)
open WordAlgorithmSequence (serial)
open WordAlgorithmJoin (digits)
open WordAlgorithmFlush (fits_of_computes)
open GateStream (encodeStep)
open SimulatorCost (run_append)

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 540000

variable {q r : ℕ}

def preface (g : Steps q) (U : Flat q) : Flat q :=
  ⟨U.extra,padWord U.extra g ++ U.word⟩

theorem preface_raw (g : Steps q) (U : Flat q) :
    (preface g U).word.map rawStep = g.map rawStep ++ U.word.map rawStep := by
  simp only [preface,List.map_append,padWord,List.map_map,Function.comp_def,padStep_raw]

theorem preface_K (g : Steps q) (U : Flat q) (b : Fin (2^U.extra)) :
    (preface g U).K b = U.K b * SimulatorCost.run g := by
  ext i k : 1
  change SimulatorCost.run (padWord U.extra g ++ U.word)
      (pairBasis q U.extra (i,b)) (pairBasis q U.extra (k,0)) = _
  rw [run_append,Matrix.mul_apply,← (pairBasis q U.extra).sum_comp,Fintype.sum_prod_type]
  simp only [run_pad_entry,mul_ite,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,ite_true,
    Matrix.mul_apply,K,kraus]

theorem preface_apply (g : Steps q) (U : Flat q) (ρ : JointOperator (2^q) r) :
    (preface g U).apply ρ = U.apply (act (SimulatorCost.run g) ρ) := by
  change (∑ b : Fin (2^U.extra), act ((preface g U).K b) ρ) = _
  simp only [preface_K,act_mul,apply]

theorem preface_code {X : Type} {q r : X → ℕ} {u : X → Message}
    {g : ∀ x, Steps (q x)} {U : ∀ x, Flat (q x)}
    (F : Fits r u) (G : Commands r u (fun x => (g x).map rawStep))
    (Y : Computes r u (fun x => (U x).packet.code)) :
    Computes r u (fun x => (preface (g x) (U x)).packet.code) := by
  let v := fun x => serial encodeStep ((U x).word.map rawStep)
  let a := fun x => q x+(U x).extra
  change Computes r u (pair a v) at Y
  have R := fits_of_computes Y F
  have A : Computes r u (digits a) := Y.seq (head R)
  have V : Commands r u (fun x => (U x).word.map rawStep) := Y.seq (tail R)
  have C : Commands r u (fun x => (preface (g x) (U x)).word.map rawStep) :=
    (WordAlgorithmList.concatenate F G V).output fun x =>
      congrArg (serial encodeStep) (preface_raw (g x) (U x)).symm
  exact WordAlgorithmPair.mk F A C

end
end OwfCommit.PrintedCircuit.Flat

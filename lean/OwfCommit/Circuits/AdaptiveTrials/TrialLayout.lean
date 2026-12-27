import OwfCommit.Circuits.AdaptiveTrials.TrialStage
import OwfCommit.Simulation.BranchWeights.Layout

/-! The output code occupies consecutive wires in the terminal workspace.
The unreduced history remains visible, so two fine histories with the same
coarse report still have distinct labels. -/
namespace OwfCommit.AdaptiveTrialLayout

open ClassicalInteraction FiniteGateSet
open UniformWordMachine (Machine)
open CoherentSimulationShape (Setup workspace input traceWord trace_length bits of_bits work work_eq
  zeroes zeroes_len bank outputs reads input_length)
open CoherentSimulationReport (payload payload_list)
open RoundSchedulePlan (Plan bytes)
open SimulationBranchSpec (Realization)
open SimulationBranchLayout (W)
open CoherentSimulationStage (Bounded state)
open AdaptiveTrialStage (Controls one verdict)
open CoherentSimulationLayout (stage conclude)
open SimulatorCoinsInitShape (prepare)
open SimulationBranchLayoutCode (forward)
open private OwfCommit.SimulationBranchLayoutLabel.bytes_injective from OwfCommit.Simulation.BranchWeights.LayoutLabel
open scoped Classical
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1100000
set_option maxRecDepth 2200
set_option backward.isDefEq.respectTransparency false

variable {d : ℕ} (B : Setup) (M : Machine) (P : Bits B.c → Plan d B.k)
    (Z : List (Bits B.k) → Bits (bank B))

def label (x : Bits B.c) (h : List (Bits B.k)) : Fin (2^workspace B M) :=
  let a := (P x).accept h
  basis (workspace B M) (bits (workspace B M) (traceWord B M a x B.t h (payload B a (Z h))))

theorem flag (x : Bits B.c) (h : List (Bits B.k)) (pos : 0 < workspace B M) :
    (PermutationDecoder.binary (workspace B M)).symm (label B M P Z x h) ⟨0,pos⟩ =
      (P x).accept h := by
  rw [← NPFastBinary.binary_eq]
  simp only [label,basis,Equiv.symm_apply_apply]
  rfl

theorem injective (x y : Bits B.c) (h g : List (Bits B.k))
    (hh : h.length = B.t) (hg : g.length = B.t)
    (eq : label B M P Z x h = label B M P Z y g) : x = y ∧ h = g := by
  have raw := congrArg List.ofFn ((basis (workspace B M)).injective eq)
  rw [of_bits (trace_length B M _ le_rfl x hh.le _),
    of_bits (trace_length B M _ le_rfl y hg.le _)] at raw
  have records := (List.cons.inj raw).2
  rw [List.append_cancel_right_eq] at records
  have words := (List.append_inj records (by
    rw [List.length_append,List.length_append,input_length B le_rfl x hh.le,
      input_length B le_rfl y hg.le])).1
  simp only [List.append_cancel_right_eq,input,hh,hg] at words
  obtain ⟨front,tail⟩ := List.append_inj words (by simp)
  rw [List.append_cancel_left_eq] at front
  exact ⟨List.ofFn_injective front,OwfCommit.SimulationBranchLayoutLabel.bytes_injective
    (hh.trans hg.symm) tail⟩

def base := 2 + (reads B + work B M)

def line : Fin (bank B) ↪ Fin (workspace B M) where
  toFun i := ⟨base B M + i.val,by rw [work_eq]; unfold base outputs; omega⟩
  inj' := fun _ _ h => Fin.ext (Nat.add_left_cancel (congrArg Fin.val h))

private theorem lookup {q : ℕ} (s t : Message) (x : Bits q) (i : Fin q) :
    (s ++ (List.ofFn x ++ t))[s.length+i.val]? = some (x i) := by
  rw [List.getElem?_append_right (Nat.le_add_right _ _),Nat.add_sub_cancel_left,
    List.getElem?_append_left (by simp),
    List.getElem?_eq_getElem (by simp),List.getElem_ofFn]

theorem code (x : Bits B.c) (h : List (Bits B.k)) (len : h.length = B.t) :
    (PermutationDecoder.binary (workspace B M)).symm (label B M P Z x h) ∘ line B M = Z h := by
  let a := (P x).accept h
  let s := a :: ((input B x B.t h ++ zeroes (work B M)) ++ [a])
  have size : s.length = base B M := by
    simp only [s,base,List.length_cons,List.length_append,List.length_nil,
      zeroes_len,input_length B le_rfl x len.le]
    omega
  have words : traceWord B M a x B.t h (payload B a (Z h)) =
      s ++ (List.ofFn (Z h) ++ [false,false]) := by
    simp only [traceWord,payload_list,s,List.cons_append,List.append_assoc,List.nil_append]
  rw [← NPFastBinary.binary_eq]
  simp only [label,basis,Equiv.symm_apply_apply]
  funext i
  change (traceWord B M a x B.t h (payload B a (Z h)))[base B M+i.val]?.getD false = Z h i
  rw [words,← size,lookup]
  rfl

def realization (width : B.p = Nat.clog 2 d) (dim : 2^B.p = d)
    (size : Bounded B P) (ok : Controls B M P Z) :
    Realization (W B M width) P B.t := by
  obtain ⟨p,k,t,c,header⟩ := B
  change p = Nat.clog 2 d at width
  subst p
  let S : Setup := ⟨Nat.clog 2 d,k,t,c,header⟩
  refine {
    f := state S M dim
    labels := label S M P Z
    init := prepare S M
    step := stage S M
    done := conclude S M
    forward_eq := ?_
    start_eq := ?_
    step_eq := fun x h lt => one S M dim P Z x h lt ok size
    done_eq := ?_
    labels_inj := injective S M P Z
    flag := fun x h _ => flag S M P Z x h (Nat.succ_pos _)
    fits := fun x h lt V hv => (size.bound x h lt V hv).2.1
  }
  · exact (List.append_assoc (prepare S M) ((List.finRange t).flatMap (stage S M))
      (conclude S M)).symm
  · exact SimulatorCoinsInitShape.canonical M dim k t c header (forward S M)
  · intro x h len
    rw [state,len]
    exact verdict S M dim x len _ (Z h) (ok.done x h len)

theorem labels (width : B.p = Nat.clog 2 d) (dim : 2^B.p = d)
    (size : Bounded B P) (ok : Controls B M P Z) :
    (realization B M P Z width dim size ok).labels = label B M P Z := by
  obtain ⟨p,k,t,c,header⟩ := B
  change p = Nat.clog 2 d at width
  subst p
  rfl

end
end OwfCommit.AdaptiveTrialLayout

import OwfCommit.Opening.Framing.Transfer
import OwfCommit.Opening.OpeningReached
import OwfCommit.Model.SenderMachine
import OwfCommit.Opening.UniformOpeningReduction

/-! Transfer the graph opening advantage using only the actual finite
sender tables on reached calls inside the public round clock. -/
namespace OwfCommit.OpeningFramingHardware

open Filter ArgumentReduction ProverInstruments NativeSenderOpening PrefixExecution
open OpeningReached OpeningFramingTransfer SharedOpeningProgram
open scoped Classical
noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
set_option maxRecDepth 2000

/-- Both clocks, both stack counts and both instruction tables are
bounded. Neither the qubit count nor the actual words have to be bounded
independently of the security length. -/
def Bounded (cap : ℕ) (u : SenderMachine.Program) : Prop :=
  Fits cap u.gates ∧ Fits cap u.observer

theorem finite_hardware (cap : ℕ) : Finite {u : SenderMachine.Program // Bounded cap u} := by
  let Table := {m : UniformWordMachine.Machine // Fits cap m}
  let _ : Finite Table := finite_tables cap
  let code (x : {u : SenderMachine.Program // Bounded cap u}) : Table × Table :=
    (⟨x.val.gates,x.property.1⟩,⟨x.val.observer,x.property.2⟩)
  apply Finite.of_injective code
  intro x y eq
  apply Subtype.ext
  have gate := congrArg (fun p : Table × Table => p.1.val) eq
  have obs := congrArg (fun p : Table × Table => p.2.val) eq
  exact congrArg₂ Hardware.mk gate obs

section Calls

variable {C B : Circuit} {P : BitProtocol} {n : ℕ} {live : Transcript → Bool}
  {scale err : ℝ}

/-- Match calls with the same initial receiver tape. Only actually
reached histories inside the public round budget need an implementation.
The relation may change with the call index, including on the first send. -/
structure Calls (C B : Circuit) (P : BitProtocol) (n : ℕ) (live : Transcript → Bool)
    (scale err : ℝ) where
  rel : ℕ → Position C P n → Position B P n → Prop
  initial : ∀ r, rel 0 (start C P n r) (start B P n r)
  send : ∀ j, j < P.rounds n → ∀ p q, Reached C P n live j p → Reached B P n live j q →
    rel j p q → Coupling ((C.send j p.transcript p.control).run p.state)
      ((B.send j q.transcript q.control).run q.state)
      (fun x y => lift (rel (j+1)) (reply C P n live p x) (reply B P n live q y))
  terminal : ∀ p q, Reached C P n live (P.rounds n) p → Reached B P n live (P.rounds n) q →
    rel (P.rounds n) p q → Nonempty (CrossCheck P n (localTest C P n p) (localTest B P n q) scale err)

def Calls.prefix (H : Calls C B P n live scale err) (j : ℕ) (hj : j ≤ P.rounds n) :
    Coupling ((process C P n live).run j) ((process B P n live).run j) (lift (H.rel j)) := by
  induction j with
  | zero =>
    let law := PMF.uniformOfFintype (Bits (P.receiverCoins n))
    refine ⟨law.map (fun r => (some (start C P n r),some (start B P n r))),?_,?_,?_⟩
    · simp only [Process.run,process,PMF.map_comp]; rfl
    · simp only [Process.run,process,PMF.map_comp]; rfl
    · intro z hz
      obtain ⟨r,_,rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hz
      exact H.initial r
  | succ j ih =>
    let K := ih (Nat.le_of_succ_le hj)
    apply K.bind ((process C P n live).advance j) ((process B P n live).advance j)
      (lift (H.rel (j+1)))
    rintro ⟨x,y⟩ mem
    have same := K.agrees (x,y) mem
    have src := K.source_mem (x,y) mem
    have dst := K.target_mem (x,y) mem
    cases x <;> cases y
    · refine ⟨PMF.pure (none,none),?_,?_,?_⟩
      · simp [Process.advance,PMF.pure_map]
      · simp [Process.advance,PMF.pure_map]
      · intro z hz
        obtain rfl := (PMF.mem_support_pure_iff _ _).mp hz
        trivial
    · exact False.elim same
    · exact False.elim same
    · rename_i p q
      let step := H.send j hj p q ((reached_iff_support C P n live j p).mpr src)
        ((reached_iff_support B P n live j q).mpr dst) same
      exact step.map (reply C P n live p) (reply B P n live q) (lift (H.rel (j+1))) (fun _ _ h => h)

open private OwfCommit.NativeSenderOpening.abortTest from OwfCommit.Binding.NativeSenderOpening

private def abort (P : BitProtocol) (n : ℕ) (scale err : ℝ) :
    CrossCheck P n OwfCommit.NativeSenderOpening.abortTest OwfCommit.NativeSenderOpening.abortTest
      scale err where
  map := 0
  cross := by
    ext i j : 1
    simp [OpeningTest.validCrossBitTerms,OwfCommit.NativeSenderOpening.abortTest]
  row i := by simp [OwfCommit.NativeSenderOpening.abortTest]

theorem Calls.compatible (H : Calls C B P n live scale err) : Compatible C B P n live scale err := by
  let K := H.prefix (P.rounds n) le_rfl
  refine ⟨K.law,K.source,K.target,?_⟩
  rintro ⟨x,y⟩ mem
  have same := K.agrees (x,y) mem
  have src := K.source_mem (x,y) mem
  have dst := K.target_mem (x,y) mem
  cases x <;> cases y
  · exact ⟨abort P n scale err⟩
  · exact False.elim same
  · exact False.elim same
  · exact H.terminal _ _ ((reached_iff_support C P n live _ _).mpr src)
      ((reached_iff_support B P n live _ _).mpr dst) same

end Calls

section Reduction

variable {K : ReductionModel} {R : Relation} {d : ℕ → ℕ} {F : NativeTargetHash.Family}
  (D : WitnessPreservingReduction K R) (key : ProtocolGrid.KeyWire F) (f : FunctionFamily d)
local notation "wire" => PublicTheorem.protocol key f
local notation "stopping" => UniformPublicStop.live key f wire
local notation "J" => SenderMachine.interpreter
local notation "ref" => UniformOpeningReduction.binarySource D key f
local notation "U" => uniformFamily R
local notation "gen" => @uniformGenerators R
local notation "len" => @uniformGenerator_polynomial R

/-- The source is the actual binary graph reduction. The concrete sender
may depend arbitrarily on the input length within a fixed description
bound. The output is one fixed sender witnessing frequent transfer. -/
theorem binary_transfer
    (compiled : ∀ (A : Program R) t, ∃ cap loss : ℕ, ∀ᶠ m in atTop,
      ∃ u : SenderMachine.Program, Bounded cap u ∧ Nonempty (Calls (ref A m)
        ((J).circuit wire u m) wire m (stopping m) (inversePower m loss) (inversePower m (loss+t+1)))) :
    OpeningAdvantage.FrequentlyTransfers D U gen len J key f := by
  apply fixed_of_finite D U gen len J key f ref _ Bounded finite_hardware
  · intro A t
    obtain ⟨cap,loss,ok⟩ := compiled A t
    refine ⟨cap,loss,?_⟩
    filter_upwards [ok] with m hit
    obtain ⟨u,fit,⟨localCalls⟩⟩ := hit
    exact ⟨u,fit,localCalls.compatible⟩
  · intro A m
    apply NPBinarySender.gap U D gen len key f A m
      (UniformOpeningReduction.widths (d := d) key A m) (uniformWorkspace A m)
    · exact uniformCodecBounds (D := D) key f A m _
        (fun r t b _ _ => HonestReplyWidth.reply_length key f m r t b)
    · exact uniformReachedFits (D := D) key f A m _

end Reduction
end
end OwfCommit.OpeningFramingHardware

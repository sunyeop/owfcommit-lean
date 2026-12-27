import OwfCommit.Opening.TerminalCircuit.Output
import OwfCommit.Opening.TerminalCircuit.Send
import OwfCommit.Opening.TerminalCircuit.Paths

/-! A measured script followed by an outcome-dependent terminal test can
be emitted with a single reserve for each security parameter. The score
identity holds on every input state, with no restriction on the outcome
type or the choice of public transcript. -/
namespace OwfCommit.StringLast

open ClassicalInteraction ProverInstruments
open StackProgramCode (Word)
open WordAlgorithmCalc WordAlgorithmGrowth WordAlgorithmJoin
open GateStream (unary)
open ProverInitializationScript (Script History)
open ProverInitializationTape (Tape)
open VerifierInputList (Commands)
open VerifierInputLoad (gatesOf)
open TerminalCircuitTicket (Fields Ticket scale key)
open TerminalCircuitArm (Arm)
open TerminalCircuitUniform (Generated)
open TerminalCircuitRelease (header)
open TerminalCircuitPlan (Job)
open TerminalCircuitFamily (shape zTest)
open TerminalCircuitEmit (Writes)
open ArgumentImplementationCode (Last)
open ArgumentImplementationJobs (gateBytes WritesLast)
open ArgumentImplementationPad (extend)
open NPStreamGraphScore (scoreMean)
open SimulationBranchTree (traces)
open CHVBranchTransport (embed)
open scoped Classical

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000
set_option maxRecDepth 2600

variable {X : Type} {n p e t : X → ℕ} {v : X → Transcript} {c : X → Message}
    {Y : X → Type} (S : ∀ i, Script (2^p i) (e i) (Y i)) (A : ∀ i, Y i → Arm (p i))

/-- Uniform access to the script commands on any encoded history. -/
def Reads (n : X → ℕ) (u : X → Word) : Prop :=
  ∀ {Z : Type} (s : Z → X) {b : Z → ℕ} {w : Z → Word} (h : ∀ z, History (e (s z))),
    Fits b w → Poly b (fun z => n (s z)) → Computes b w (fun z => u (s z)) →
    Tape b w h → Commands b w (fun z => gatesOf ((S (s z)).plan.word (h z)))

private theorem quarters (r : ℝ) : (∑ _ : Bits 2, (1/4 : ℝ) * r) = r := by
  have card : Fintype.card (Bits 2) = 4 := by simp [Bits]
  rw [Finset.sum_const, Finset.card_univ, card, nsmul_eq_mul]
  norm_num
  ring

theorem realize (D : Fields n (gateBytes n v c) p e t) (legal : ∀ i, (S i).Valid)
    (reads : Reads S n (gateBytes n v c))
    (G : Generated (scale n) (key (gateBytes n v c))
      (fun z : Ticket e t => A z.i ((S z.i).value z.h.val))) :
    ∃ k : ℕ → ℕ, Computes id unary (digits k) ∧
      ∃ z : ∀ i, Last (p i + k (n i)), WritesLast n v c z ∧
        ∀ i (P : BitProtocol) b (ρ : State (2^p i)),
          OpeningMixture.score ((z i).test (v i) (extend (p i) (k (n i)) ρ)) P (n i) b =
            scoreMean ((S i).run (t i) ρ)
              (fun y => (A i y.1).score P (n i) (v i) b y.2.density) := by
  let u := gateBytes n v c
  let branch := fun z : Ticket e t => A z.i ((S z.i).value z.h.val)
  obtain ⟨M, ready⟩ := TerminalCircuitRelease.issue branch D.fit G D.large
  let jobs : ∀ i, Job (p i) (e i) (t i) := fun i =>
    { calls := (S i).plan
      test := fun x h => TerminalCircuitLocal.test (branch ⟨i,x,h⟩) M
        (header (key u (⟨i,x,h⟩ : Ticket e t))) }
  have w : Writes (scale n) (key u) (zTest jobs) := TerminalCircuitEmit.write M D.fit G
  obtain ⟨a,k,B⟩ := TerminalCircuitFamily.reserve jobs D w legal
  obtain ⟨L,ok⟩ := TerminalCircuitFamily.machine jobs D w B reads
  let T := TerminalCircuitSend.test jobs B L
  have generated := TerminalCircuitSend.write jobs D w B L
  obtain ⟨r, R, z, write, score⟩ := TerminalCircuitOutput.realize
    (n := n) (t := v) (c := c) (p := p) T D.input D.security D.width generated
  refine ⟨r, R, z, write, ?_⟩
  intro i P b ρ
  refine (score i P b ρ).trans ?_
  refine (TerminalCircuitExact.score (jobs i) (B.covers i)
    (ProverInitializationPanel.header (shape n u p a k t) i) L (ok i) P (n i) (v i) b ρ.density).trans ?_
  let f := fun y σ => (A i y).score P (n i) (v i) b σ
  refine Eq.trans ?_ (TerminalCircuitPaths.scores (S i) f
    (fun y => (A i y).scale P (n i) (v i) b) (t i) [] ρ).symm
  apply Finset.sum_congr rfl
  intro y _
  refine Eq.trans ?_ (quarters _)
  apply Finset.sum_congr rfl
  intro x _
  let ticket : Ticket e t := ⟨i,x,⟨TerminalCircuitColumns.history (jobs i) (x,y),
    (TerminalCircuitColumns.history_len (jobs i) (x,y)).le⟩⟩
  exact congrArg ((1/4 : ℝ) * ·) (TerminalCircuitLocal.score (branch ticket) M
    (header (key u ticket)) (ready ticket) P (n i) (v i) b
    (embed ((traces (S i).plan (t i) []).product y) ρ.density))

end
end OwfCommit.StringLast

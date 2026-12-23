import V19OpeningFairCoins

/-! Execute the graph opening reduction's random choices with measured
Hadamards. The original prover register is retained through all previous
rounds, the chosen external edge, and the remaining edges. -/
namespace OwfCommit.V19OpeningCoinExecution
open ClassicalInteraction ArgumentReduction RelationExecution ProverInstruments GraphInteraction
open HamiltonianProtocol SequentialSoundness V19HeavyParentInstrument NativeSenderOpening
open V19NPStreamSource (Frame)
open V19NPStreamRounds (bindLive relabel)
open V19OpeningFairCoins (bit tape countdown)
open scoped Classical

noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 150000

private theorem bind_congr {d : ℕ} {X Y : Type} {p q : Program (Option X) d}
    {f g : X → Program (Option Y) d} (ρ : State d) (first : p.run ρ = q.run ρ)
    (next : ∀ x σ, (f x).run σ = (g x).run σ) :
    (bindLive p f).run ρ = (bindLive q g).run ρ := by
  rw [bindLive,bindLive,Program.run_continueWith,Program.run_continueWith,first]
  apply congrArg (PMF.bind _)
  funext ⟨o,σ⟩
  cases o with
  | none => rfl
  | some x => exact next x σ

variable {C : Type} {h d : ℕ} (V : Circuits C h d) (P : BitProtocol) (n : ℕ)

def edges (j : ℕ) : List (Edge h) → Commitments h → C → Program (Option (Commitments h × C)) d
  | [],t,c => Program.pure (some (t,c)) d
  | e::es,t,c => tape (P.receiverCoins n) fun r =>
      bindLive (V19NPStreamRounds.rounds V P n j e t r (P.rounds n) [] c) fun (u,c') =>
        edges j es (Function.update t e u) c'

theorem edges_run (j : ℕ) (es : List (Edge h)) (t : Commitments h) (c : C) (ρ : State d) :
    (edges V P n j es t c).run ρ = (V19NPStreamRounds.edges V P n j es t c).run ρ := by
  induction es generalizing t c ρ with
  | nil => rfl
  | cons e es ih =>
    rw [edges,V19NPStreamRounds.edges,V19OpeningFairCoins.tape_run,V19NPStreamRounds.draw_law]
    apply congrArg (PMF.bind _)
    funext r
    exact bind_congr _ rfl (fun ⟨_,_⟩ σ => ih _ _ σ)

variable (check : Commitments h → Bool → Message → Bool)
def round (j : ℕ) (c : C) : Program (Option C) d := bit fun b =>
  bindLive (edges V P n j (edgeOrder h) (fun _ => []) c) fun (t,c') =>
    V19NPStreamRounds.answer V check j t b c'

theorem round_run (j : ℕ) (c : C) (ρ : State d) :
    (round V P n check j c).run ρ = (V19NPStreamRounds.round V P n check j c).run ρ := by
  rw [round,V19NPStreamRounds.round,V19OpeningFairCoins.bit_run,V19NPStreamRounds.draw_law]
  apply congrArg (PMF.bind _)
  funext b
  exact bind_congr _ (edges_run ..) (fun _ _ => rfl)

def rounds (c : C) : ℕ → Program (Option C) d
  | 0 => Program.pure (some c) d
  | k+1 => bindLive (rounds c k) (round V P n check k)

theorem rounds_run (c : C) (k : ℕ) (ρ : State d) :
    (rounds V P n check c k).run ρ = (V19NPStreamRounds.runRounds V P n check c k).run ρ := by
  induction k with
  | zero => rfl
  | succ k ih => exact bind_congr _ ih (round_run V P n check k)

section Source
variable {K : ReductionModel} {R : Relation} (U : Family R) (D : WitnessPreservingReduction K R)
  (A : U.Program) (P : BitProtocol) (n : ℕ)
local notation "Ctrl" => U.Control A n

def earlier (x : Message) (slot j : ℕ) (c : Ctrl) : Program (Option (Frame Ctrl)) d :=
  let G := D.target n x
  match (edgeOrder G.vertices)[slot]? with
  | none => Program.pure none d
  | some e => relabel (edges (U.circuits A P n x G d) P n j ((edgeOrder G.vertices).take slot) (fun _ => []) c)
      (Option.map fun (t,c') => ⟨x,G,j,e,t,(edgeOrder G.vertices).drop (slot+1),c'⟩)

theorem earlier_run (x : Message) (slot j : ℕ) (c : Ctrl) (ρ : State d) :
    (earlier U D A P n x slot j c).run ρ = (V19NPStreamSource.earlier U D A P n x slot j c).run ρ := by
  cases tag : (edgeOrder (D.target n x).vertices)[slot]? <;>
    simp only [earlier,V19NPStreamSource.earlier,tag,V19NPStreamRounds.relabel_run,edges_run]

private def chosen (x : Message) (slot j : ℕ) : Program (Option (Frame Ctrl)) d :=
  let G := D.target n x
  bindLive (rounds (U.circuits A P n x G d) P n (WireSoundness.verifier P n G) (U.start A n x G) j)
    (earlier U D A P n x slot j)

def prior (x : Message) (slot : ℕ) : Program (Option (Frame Ctrl)) d :=
  countdown (fun o => o.elim (Program.pure none d) (chosen U D A P n x slot)) (logSquaredRounds n)

open private OwfCommit.V19NPStreamSource.body OwfCommit.V19NPStreamSource.branch
  OwfCommit.V19NPStreamSource.chosen from V19NPStreamSource

private theorem prior_run (x : Message) (slot : ℕ) (ρ : State d) :
    (prior U D A P n x slot).run ρ = (OwfCommit.V19NPStreamSource.body U D A P n x slot).run ρ := by
  rw [prior,V19OpeningFairCoins.countdown_run,← V19NPOnlineSchedule.pick_tape,PMF.bind_map,
    OwfCommit.V19NPStreamSource.body,V19NPStreamRounds.draw_law]
  apply congrArg (PMF.bind _)
  funext r
  cases tag : V19NPOnlineSchedule.decode (logSquaredRounds n) r with
  | none => simp [Function.comp_apply,tag,OwfCommit.V19NPStreamSource.branch]
  | some j =>
    simp only [Function.comp_apply,tag,Option.elim_some,OwfCommit.V19NPStreamSource.branch]
    exact bind_congr _ (rounds_run ..) (earlier_run U D A P n x slot j)

variable (gens : U.Program → ℕ → V19NPGenerator.Generator R)
    (lengths : ∀ A, ∃ c k : ℕ, ∀ n, (gens A n).width ≤ c*(n+1)^k)

def source : Program (Option (Frame Ctrl)) (gens A n).memory :=
  let k := V19NPGenerator.coinCount U gens D lengths A n
  tape k fun r => (gens A n).program.continueWith fun word =>
    prior U D A P n (V19NPGenerator.statement word) (PermutationDecoder.binary k r).val

theorem source_run (ρ : State (gens A n).memory) :
    (source U D A P n gens lengths).run ρ = (V19NPStreamWire.uniformProgram U D A P n gens lengths).run ρ := by
  rw [source,V19NPStreamWire.uniformProgram,V19OpeningFairCoins.tape_run,V19NPStreamRounds.draw_law]
  apply congrArg (PMF.bind _)
  funext r
  rw [V19NPStreamSource.program,Program.run_continueWith,Program.run_continueWith]
  exact congrArg (PMF.bind _) (funext fun ⟨_,_⟩ => prior_run ..)

def finish (f : Frame Ctrl) (t : Transcript) (ρ : State d) :=
  ((edges (U.circuits A P n f.statement f.graph d) P n f.repetition f.remaining
    (Function.update f.earlier f.edge t) f.control).run ρ).map
      (V19NPStreamRounds.read fun (row,c) σ =>
        (ProverResponseLaw.Prepared.live f.statement f.graph f.repetition row ⟨d,c,σ⟩ :
          ProverResponseLaw.Prepared (U.machines.Memory A n) P n))

theorem finish_eq (f : Frame Ctrl) (t : Transcript) (ρ : State d) :
    finish U A P n f t ρ = V19NPStreamWire.finish U A P n f t ρ := by
  unfold finish V19NPStreamWire.finish V19NPStreamWire.suffix
  rw [edges_run]

def sender : Circuit :=
  V19NPStreamSender.circuit (source U D A P n gens lengths) (gens A n).initial
    (V19NPStreamControl.send U A P n)

open private OwfCommit.V19NPStreamSender.act from V19NPStreamSender

private theorem bootSend_run {X : Type} {dim : ℕ} (p q : Program (Option X) dim)
    (initial ρ : State dim) (send : ℕ → Transcript → X → Action X dim)
    (eq : p.run ρ = q.run ρ) (j : ℕ) (t : Transcript) (c : Option X) :
    ((V19NPStreamSender.circuit p initial send).send j t c).run ρ =
      ((V19NPStreamSender.circuit q initial send).send j t c).run ρ := by
  cases c with
  | some c => rfl
  | none =>
    let next := OwfCommit.V19NPStreamSender.act send j t
    change (V19NPStreamSender.asAction (bindLive p next)).run ρ =
      (V19NPStreamSender.asAction (bindLive q next)).run ρ
    rw [V19NPStreamSender.asAction_run,V19NPStreamSender.asAction_run]
    exact congrArg (PMF.map _) (bind_congr _ eq (fun _ _ => rfl))

/-- Equality of observed sends, including the first send that runs the boot.
No bijection between the internal measurement records is needed. -/
theorem send_run (j : ℕ) (t : Transcript) (c : Option (Frame Ctrl)) (ρ : State (gens A n).memory) :
    ((sender U D A P n gens lengths).send j t c).run ρ =
      ((V19NPStreamWire.uniformCircuit U D A P n gens lengths).send j t c).run ρ :=
  bootSend_run _ _ _ ρ (V19NPStreamControl.send U A P n) (source_run U D A P n gens lengths ρ) j t c

variable (valid : PublicStop.Rule)
def experiment : PMF (Option (ProverResponseLaw.Prepared (U.machines.Memory A n) P n)) :=
  (run (sender U D A P n gens lengths) P n (valid.valid n)).bind fun o =>
    o.elim (PMF.pure none) fun p => p.control.elim (PMF.pure none) fun f =>
      finish U A P n f p.transcript p.state

open private OwfCommit.V19NPStreamWire.experiment_eq from V19NPStreamWire

theorem experiment_eq (positive : 0 < P.rounds n) :
    experiment U D A P n gens lengths valid =
      V19NPStreamWire.experiment U A P n valid (V19NPStreamWire.uniformProgram U D A P n gens lengths)
        (gens A n).initial := by
  calc
    _ = V19NPStreamWire.experiment U A P n valid (source U D A P n gens lengths) (gens A n).initial := by
      unfold experiment V19NPStreamWire.experiment sender
      simp only [finish_eq]
    _ = _ := by
      rw [OwfCommit.V19NPStreamWire.experiment_eq _ _ _ _ _ _ _ positive,
        OwfCommit.V19NPStreamWire.experiment_eq _ _ _ _ _ _ _ positive,source_run]

/-- This is the selected-edge law used by the graph opening reduction,
with the physical draws on both sides of the external interaction. -/
theorem selected_law (positive : 0 < P.rounds n) :
    letI : NeZero (V19NPGenerator.slots U gens D lengths A n) := ⟨(V19NPGenerator.slots_pos U gens D lengths A n).ne'⟩
    experiment U D A P n gens lengths valid =
      (PMF.uniformOfFintype (Fin (V19NPGenerator.slots U gens D lengths A n))).bind fun e =>
        (V19NPSelectedWire.selected (V19NPGenerator.install U gens) D A P n valid e.val).map
          V19NPPreEdge.forgetLive := by
  let _ : NeZero (V19NPGenerator.slots U gens D lengths A n) :=
    ⟨(V19NPGenerator.slots_pos U gens D lengths A n).ne'⟩
  rw [experiment_eq U D A P n gens lengths valid positive]
  exact V19NPStreamWire.uniform_law U D A P n valid gens lengths positive

end Source
end
end OwfCommit.V19OpeningCoinExecution

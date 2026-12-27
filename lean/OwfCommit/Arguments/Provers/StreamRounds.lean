import OwfCommit.Arguments.Provers.PreEdge
import OwfCommit.Recording.HeavySources.ParentInstrument

/-! Measured graph rounds on a single prover register. Branches use the
observed word and classical control. The conditional density occurs only
in the statement of the execution law. -/
namespace OwfCommit.NPStreamRounds
open HeavyParentInstrument ProverInstruments GraphInteraction HamiltonianProtocol PrefixExecution
open scoped Classical
noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

variable {X Y Z W C : Type} {d h : ℕ}

def read (f : X → State d → Y) (out : Option X × State d) : Option Y :=
  out.1.map (fun x => f x out.2)

def pair (v : X × C) (σ : State d) := (v.1,v.2,σ)

def bindLive (Q : Program (Option X) d) (next : X → Program (Option Y) d) :=
  Q.continueWith fun o => o.elim (Program.pure none d) next

theorem bindLive_law (Q : Program (Option X) d) (next : X → Program (Option Y) d)
    (g : X → State d → Z) (f : Y → State d → W) (ρ : State d) (μ : PMF (Option Z))
    (ν : Z → PMF (Option W))
    (first : (Q.run ρ).map (read g) = μ)
    (later : ∀ x σ, ((next x).run σ).map (read f) = ν (g x σ)) :
    ((bindLive Q next).run ρ).map (read f) =
      μ.bind (fun o => o.elim (PMF.pure none) ν) := by
  rw [bindLive,Program.run_continueWith,PMF.map_bind,← first,PMF.bind_map]
  apply congrArg (PMF.bind _)
  funext ⟨o,σ⟩
  cases o with
  | none => simp [read,PMF.pure_map]
  | some x => exact later x σ

def relabel (Q : Program X d) (f : X → Y) : Program Y d := { Q with report := f ∘ Q.report }

theorem relabel_run (Q : Program X d) (f : X → Y) (ρ : State d) :
    (relabel Q f).run ρ = (Q.run ρ).map (fun x => (f x.1,x.2)) := by
  rw [Program.run,Program.run,PMF.map_comp]
  rfl

def draw {T : Type} [Fintype T] (μ : PMF T) (next : T → Program X d) :=
  (Program.draw μ d).continueWith next

theorem draw_law {T : Type} [Fintype T] (μ : PMF T) (next : T → Program X d) (ρ : State d) :
    ((draw μ next).run ρ) = μ.bind (fun t => (next t).run ρ) := by
  rw [draw,Program.run_continueWith,Program.run_draw,PMF.bind_map]
  rfl

variable (V : Circuits C h d) (P : BitProtocol) (n : ℕ)

def rounds (j : ℕ) (e : Edge h) (earlier : Commitments h) (r : Bits (P.receiverCoins n)) :
    ℕ → Transcript → C → Program (Option (Transcript × C)) d
  | 0,t,c => Program.pure (some (t,c)) d
  | k+1,t,c => bindLive (Program.send (V.send j e earlier t c)) fun (w,c') =>
      rounds j e earlier r k (t ++ [(w,P.reply n r t w)]) c'

theorem rounds_law (j : ℕ) (e : Edge h) (earlier : Commitments h) (r : Bits (P.receiverCoins n))
    (k : ℕ) (t : Transcript) (c : C) (ρ : State d) :
    ((rounds V P n j e earlier r k t c).run ρ).map (read pair) =
      V.toProver.bitRounds P n j e earlier r k t (c,ρ) := by
  induction k generalizing t c ρ with
  | zero => rw [rounds,Program.run_pure,PMF.pure_map]; rfl
  | succ k ih =>
    rw [rounds,Prover.bitRounds]
    refine (bindLive_law _ _ pair pair ρ _
      (fun (w,s) => V.toProver.bitRounds P n j e earlier r k (t ++ [(w,P.reply n r t w)]) s)
      (Program.run_send _ _) (by rintro ⟨w,c'⟩ σ; exact ih _ _ _)).trans ?_
    apply congrArg (PMF.bind _)
    funext o
    rcases o with _ | ⟨w,s⟩ <;> rfl

def edges (j : ℕ) : List (Edge h) → Commitments h → C → Program (Option (Commitments h × C)) d
  | [],t,c => Program.pure (some (t,c)) d
  | e::es,t,c => draw (PMF.uniformOfFintype (Bits (P.receiverCoins n))) fun r =>
      bindLive (rounds V P n j e t r (P.rounds n) [] c) fun (u,c') =>
        edges j es (Function.update t e u) c'

theorem edges_law (j : ℕ) (es : List (Edge h)) (t : Commitments h) (c : C) (ρ : State d) :
    ((edges V P n j es t c).run ρ).map (read pair) =
      V.toProver.commitEdges P n j es t (c,ρ) := by
  induction es generalizing t c ρ with
  | nil => rw [edges,Program.run_pure,PMF.pure_map]; rfl
  | cons e es ih =>
    rw [edges,draw_law,PMF.map_bind,Prover.commitEdges]
    apply congrArg (PMF.bind _)
    funext r
    refine (bindLive_law _ _ pair pair ρ _
      (fun (u,s) => V.toProver.commitEdges P n j es (Function.update t e u) s)
      (rounds_law ..) (by rintro ⟨u,c'⟩ σ; exact ih _ _ _)).trans ?_
    apply congrArg (PMF.bind _)
    funext o
    rcases o with _ | ⟨u,s⟩ <;> rfl

variable (check : Commitments h → Bool → Message → Bool)

def answer (j : ℕ) (t : Commitments h) (b : Bool) (c : C) : Program (Option C) d :=
  relabel (Program.send (V.answer j t b c)) (fun o => o.bind (fun (w,c') => if check t b w then some c' else none))

theorem answer_law (j : ℕ) (t : Commitments h) (b : Bool) (c : C) (ρ : State d) :
    ((answer V check j t b c).run ρ).map (read Prod.mk) =
      V.toProver.openRound check j b (some (t,c,ρ)) := by
  rw [answer,relabel_run,PMF.map_comp,Prover.openRound,show V.toProver.answer j t b (c,ρ) = (V.answer j t b c).run ρ from rfl,
    ← Program.run_send (V.answer j t b c) ρ,PMF.map_comp]
  apply congrArg (PMF.map · _)
  funext ⟨o,σ⟩
  rcases o with _ | ⟨w,c'⟩
  · rfl
  · cases hh : check t b w <;> simp [Function.comp_apply,read,hh]

def round (j : ℕ) (c : C) : Program (Option C) d := draw (PMF.uniformOfFintype Bool) fun b =>
  bindLive (edges V P n j (edgeOrder h) (fun _ => []) c) fun (t,c') => answer V check j t b c'

theorem round_law (j : ℕ) (c : C) (ρ : State d) :
    ((round V P n check j c).run ρ).map (read Prod.mk) = V.toProver.round P n check j (c,ρ) := by
  rw [round,draw_law,PMF.map_bind,Prover.round_eq_uniform_forced]
  apply congrArg (PMF.bind _)
  funext b
  unfold Prover.forced
  rw [bindLive_law _ _ pair Prod.mk ρ _ (fun (t,c',σ) => V.toProver.openRound check j b (some (t,c',σ)))
    (edges_law ..) (by rintro ⟨t,c'⟩ σ; exact answer_law ..)]
  apply congrArg (PMF.bind _)
  funext o
  cases o <;> rfl

def runRounds (c : C) : ℕ → Program (Option C) d
  | 0 => Program.pure (some c) d
  | k+1 => bindLive (runRounds c k) (round V P n check k)

theorem prefix_law (c : C) (ρ : State d) (k : ℕ) :
    ((runRounds V P n check c k).run ρ).map (read Prod.mk) =
      (V.toProver.process P n check (PMF.pure (c,ρ))).run k := by
  induction k with
  | zero => rw [runRounds,Program.run_pure,PMF.pure_map,Process.run]; simp [Prover.process,PMF.pure_map,read]
  | succ k ih =>
    rw [runRounds,Process.run]
    rw [bindLive_law _ _ Prod.mk Prod.mk ρ _ (fun (c',σ) => V.toProver.round P n check k (c',σ))
        ih (fun c' σ => round_law ..)]
    apply congrArg (PMF.bind _)
    funext o
    cases o <;> rfl

end
end OwfCommit.NPStreamRounds

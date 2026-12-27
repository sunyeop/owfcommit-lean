import OwfCommit.Arguments.Provers.Generator
import OwfCommit.Binding.NativeSenderOpening
import OwfCommit.Commitment.PublicStop

/-! Use the actual commitment receiver for one chosen graph edge. Other
receivers keep their own random tapes. Surviving public records include
the private quantum state that is used for the rest of the graph round. -/
namespace OwfCommit.NPChallengerWire
open ClassicalInteraction PrefixExecution NativeSenderOpening ProverInstruments HamiltonianProtocol GraphInteraction
open scoped Classical
noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

variable {S : Type} (F : Process S)

private def future (start : ℕ) : ℕ → Option S → PMF (Option S)
  | 0, x => PMF.pure x
  | k+1, x => (F.advance start x).bind (future (start+1) k)

private theorem future_add (start k : ℕ) (x : Option S) :
    future F start (k+1) x = (future F start k x).bind (F.advance (start+k)) := by
  induction k generalizing start x with
  | zero => simp [future]
  | succ k ih =>
    rw [future,future,PMF.bind_bind]
    apply congrArg (PMF.bind _)
    funext v
    simpa only [Nat.add_assoc,Nat.add_comm 1 k] using ih (start+1) v

private theorem future_dead (start k : ℕ) : future F start k none = PMF.pure none := by
  induction k generalizing start with
  | zero => rfl
  | succ k ih => simp [future,Process.advance,ih]

private theorem run_future (k : ℕ) :
    F.run k = F.initial.bind (fun x => future F 0 k (some x)) := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [Process.run,ih,PMF.bind_bind,future_add,Nat.zero_add]

variable (R : PublicStop.Rule) (P : BitProtocol) (n : ℕ)
  (C : Circuit) {h : ℕ} (V : Circuits C.Control h C.memory) (j : ℕ) (e : Edge h) (earlier : Commitments h)
local notation "Mem" => C.Control × State C.memory
local notation "Valid" => R.valid n

/-- The current graph prover supplies each sender message. Its private
state is exactly the state reached at the selected edge. -/
def atEdge (s : Mem) : Circuit :=
  { C with initial := s.2, control := s.1, send := fun _ t ctrl => V.send j e earlier t ctrl }

private def screen {X : Type} (u : Option (Transcript × X)) : Option (Transcript × X) := do
  let (t,x) ← u
  if Valid t then some (t,x) else none

private theorem invalid_future {X : Type} (A : Prover X h) (r : Bits (P.receiverCoins n))
    (count : ℕ) (t : Transcript) (s : X) (invalid : Valid t = false) :
    ((A.bitRounds P n j e earlier r count t s).map (screen R n)) = PMF.pure none := by
  induction count generalizing t s with
  | zero => simp [Prover.bitRounds,PMF.pure_map,screen,invalid]
  | succ count ih =>
    rw [Prover.bitRounds,PMF.map_bind]
    trans (A.send j e earlier t s).bind (fun _ => PMF.pure none)
    · apply congrArg (PMF.bind _)
      funext out
      rcases out with _ | ⟨word,s'⟩
      · exact PMF.pure_map _ _
      · exact ih _ s' (by rw [PublicStop.Rule.valid_snoc,invalid]; rfl)
    · exact PMF.bind_const _ _

variable (s : C.Control × State C.memory)
local notation "node" => atEdge C V j e earlier s
local notation "proc" => process node P n Valid

def observable (D : Circuit) (out : Option (Position D P n)) : Option (Transcript × (D.Control × State D.memory)) :=
  out.map (fun pos => (pos.transcript,pos.control,pos.state))

private theorem edge_future (count start : ℕ) (pos : Position node P n) (ok : Valid pos.transcript = true) :
    (future proc start count (some pos)).map (observable P n node) =
      (V.toProver.bitRounds P n j e earlier pos.tape count pos.transcript (pos.control,pos.state)).map (screen R n) := by
  induction count generalizing start pos with
  | zero => simp [future,Prover.bitRounds,PMF.pure_map,observable,screen,ok]
  | succ count ih =>
    rw [future,Prover.bitRounds,PMF.map_bind,PMF.map_bind]
    change (((V.send j e earlier pos.transcript pos.control).run pos.state).map (reply node P n Valid pos)).bind _ = _
    rw [PMF.bind_map]
    apply congrArg (PMF.bind _)
    funext out
    simp only [Function.comp_apply]
    rcases out with _ | ⟨word,c,ρ⟩
    · rw [show reply node P n Valid pos none = none from rfl,future_dead,PMF.pure_map]
      change PMF.pure none = PMF.map (screen R n) (PMF.pure none)
      rw [PMF.pure_map]; rfl
    · let t := pos.transcript ++ [(word,P.reply n pos.tape pos.transcript word)]
      by_cases live : Valid t = true
      · have next : reply node P n Valid pos (some (word,c,ρ)) = some ⟨pos.tape,t,c,ρ⟩ := ite_eq_left live
        rw [next]
        exact ih _ _ live
      · have dead : reply node P n Valid pos (some (word,c,ρ)) = none := ite_eq_right live
        rw [dead,future_dead,PMF.pure_map]
        exact (invalid_future R P n j e earlier V.toProver pos.tape count t (c,ρ) (Bool.eq_false_iff.mpr live)).symm

/-- Averaging over the external receiver's private tape gives the
ordinary graph-edge execution, stopped exactly on invalid transcripts. -/
theorem edge_run :
    (run node P n Valid).map (observable P n node) =
    (PMF.uniformOfFintype (Bits (P.receiverCoins n))).bind (fun r =>
      (V.toProver.bitRounds P n j e earlier r (P.rounds n) [] s).map (screen R n)) := by
  rw [NativeSenderOpening.run,run_future,PMF.map_bind]
  change ((PMF.uniformOfFintype (Bits (P.receiverCoins n))).map (NativeSenderOpening.start node P n)).bind _ = _
  rw [PMF.bind_map]
  apply congrArg (PMF.bind _)
  funext r
  exact edge_future R P n C V j e earlier s _ _ (NativeSenderOpening.start node P n r) rfl


section Surrounding
variable {X : Type} (A : Prover X h)

def screenEdge (u : Option (Commitments h × X)) : Option (Commitments h × X) := do
  let (t,x) ← u
  if Valid (t e) then some (t,x) else none

private theorem tail_unchanged (es : List (Edge h)) (t : Commitments h) (s : X)
    {u : Commitments h} {x : X} (outside : e ∉ es)
    (arrives : some (u,x) ∈ (A.commitEdges P n j es t s).support) : u e = t e := by
  induction es generalizing t s with
  | nil =>
    rw [Prover.commitEdges,PMF.mem_support_pure_iff] at arrives
    cases arrives
    rfl
  | cons k ks ih =>
    rw [Prover.commitEdges,PMF.mem_support_bind_iff] at arrives
    obtain ⟨r,_,arrives⟩ := arrives
    rw [PMF.mem_support_bind_iff] at arrives
    obtain ⟨out,_,arrives⟩ := arrives
    rcases out with _ | ⟨tk,sk⟩
    · simp only [PMF.mem_support_pure_iff,reduceCtorEq] at arrives
    · have notK : e ≠ k := fun eq => outside (eq ▸ List.mem_cons_self)
      exact (ih _ sk (fun z => outside (List.mem_cons_of_mem _ z)) arrives).trans (Function.update_of_ne notK _ _)

private theorem tail_screen (es : List (Edge h)) (outside : e ∉ es) (t : Commitments h) (s : X) :
    (A.commitEdges P n j es t s).map (screenEdge R n e) =
      if Valid (t e) then A.commitEdges P n j es t s else PMF.pure none := by
  let μ := A.commitEdges P n j es t s
  have map_eq (f : Option (Commitments h × X) → Option (Commitments h × X))
      (eq : ∀ out ∈ μ.support, screenEdge R n e out = f out) :
      μ.map (screenEdge R n e) = μ.map f := by
    rw [PMF.map,PMF.map,← PMF.bindOnSupport_eq_bind,← PMF.bindOnSupport_eq_bind]
    exact congrArg μ.bindOnSupport (funext fun out => funext fun h => congrArg PMF.pure (eq out h))
  by_cases valid : Valid (t e) = true
  · rw [ite_eq_left valid]
    refine (map_eq id ?_).trans (PMF.map_id _)
    rintro (_ | ⟨u,x⟩) hu
    · rfl
    · simp [screenEdge,tail_unchanged P n j e A es t s outside hu,valid]
  · rw [ite_eq_right valid]
    refine (map_eq (fun _ => none) ?_).trans (PMF.map_const _ none)
    rintro (_ | ⟨u,x⟩) hu
    · rfl
    · simp [screenEdge,tail_unchanged P n j e A es t s outside hu,valid]

private theorem commit_append (first last : List (Edge h)) (t : Commitments h) (s : X) :
    A.commitEdges P n j (first++last) t s =
      (A.commitEdges P n j first t s).bind (fun
        | none => PMF.pure none
        | some (u,x) => A.commitEdges P n j last u x) := by
  induction first generalizing t s with
  | nil => simp only [List.nil_append,Prover.commitEdges,PMF.pure_bind]
  | cons head rest ih =>
    simp only [List.cons_append,Prover.commitEdges,PMF.bind_bind]
    apply congrArg (PMF.bind _)
    funext r
    apply congrArg (PMF.bind _)
    funext out
    rcases out with _ | ⟨u,x⟩
    · dsimp only
      rw [PMF.pure_bind]
    · exact ih _ x

end Surrounding

/-- Simulate earlier and later commitments, giving only the selected
edge to the external receiver. The external tape is never passed to
the prover or to either simulated portion. -/
def relay (first last : List (Edge h)) (t : Commitments h) (s : Mem) :
    PMF (Option (Commitments h × Mem)) :=
  (V.toProver.commitEdges P n j first t s).bind fun
    | none => PMF.pure none
    | some (earlier,prior) =>
      let L := atEdge C V j e earlier prior
      (run L P n Valid).bind fun
        | none => PMF.pure none
        | some p => V.toProver.commitEdges P n j last (Function.update earlier e p.transcript) (p.control,p.state)

theorem relay_eq (first last : List (Edge h)) (outside : e ∉ last) (t : Commitments h) (s : Mem) :
    relay R P n C V j e first last t s =
      (V.toProver.commitEdges P n j (first++e::last) t s).map (screenEdge R n e) := by
  rw [relay,commit_append,PMF.map_bind]
  apply congrArg (PMF.bind _)
  funext out
  rcases out with _ | ⟨earlier,prior⟩
  · dsimp only
    rw [PMF.pure_map]; rfl
  · dsimp only
    let L := atEdge C V j e earlier prior
    let finish : Option (Transcript × Mem) → PMF (Option (Commitments h × Mem))
          | none => PMF.pure none
          | some (u,x) => V.toProver.commitEdges P n j last (Function.update earlier e u) x
    trans (((run L P n Valid).map (observable P n L)).bind finish)
    · rw [PMF.bind_map]
      apply congrArg (PMF.bind _)
      funext o
      cases o <;> rfl
    · rw [edge_run,PMF.bind_bind,Prover.commitEdges,PMF.map_bind]
      apply congrArg (PMF.bind _)
      funext r
      rw [PMF.bind_map,PMF.map_bind]
      apply congrArg (PMF.bind _)
      funext o
      rcases o with _ | ⟨u,x⟩
      · dsimp only [Function.comp_apply]
        rw [PMF.pure_map]; rfl
      · dsimp only [Function.comp_apply]
        rw [tail_screen R P n j e V.toProver last outside,Function.update_self]
        cases valid : Valid u <;> simp [screen,finish,valid]

/-- Use the real edge schedule. Its no-duplicate property guarantees
that later receivers cannot overwrite the challenged public record. -/
theorem scheduled (first last : List (Edge h)) (schedule : edgeOrder h = first++e::last) (s : Mem) :
    relay R P n C V j e first last (fun _ => []) s =
    (V.toProver.commit P n j s).map (screenEdge R n e) := by
  have nd := ProtocolCost.edgeOrder_nodup h
  rw [schedule] at nd
  have distinct := (List.nodup_append.mp nd).2.1
  rw [Prover.commit,schedule]
  exact relay_eq R P n C V j e first last (List.nodup_cons.mp distinct).1 _ s

/-- The first graph challenge checks every edge opening. An invalid
challenged transcript therefore rules out every full answer. -/
theorem full_rejects {g : Graph h} {t : Commitments h} (bad : Valid (t e) = false) (word : Message) :
    GraphWire.checkWire (R.protocol P) n g t false word = false := by
  cases out : GraphWire.decode h word with
  | none => simp [GraphWire.checkWire,out,check]
  | some a =>
    cases a with
    | cycle c => simp [GraphWire.checkWire,out,check]
    | full a =>
      simp only [GraphWire.checkWire,out,check,checkFull,decide_eq_false_iff_not]
      intro accept
      have he := accept e
      simp [PublicStop.Rule.protocol,bad] at he

theorem scheduled_full (first last : List (Edge h)) (schedule : edgeOrder h = first++e::last)
    (g : Graph h) (s : Mem) :
    (relay R (R.protocol P) n C V j e first last (fun _ => []) s).bind
        (V.toProver.openRound (GraphWire.checkWire (R.protocol P) n g) j false) =
      V.toProver.forced (R.protocol P) n (GraphWire.checkWire (R.protocol P) n g) j s false := by
  rw [scheduled R (R.protocol P) n C V j e first last schedule,PMF.bind_map,Prover.forced]
  apply congrArg (PMF.bind _)
  funext out
  rcases out with _ | ⟨t,x⟩
  · rfl
  · by_cases good : Valid (t e) = true
    · simp [Function.comp_apply,screenEdge,good]
    · have bad := Bool.eq_false_iff.mpr good
      have dead : screenEdge R n e (some (t,x)) = none := by simp [screenEdge,good]
      simp only [Function.comp_apply,dead]
      change PMF.pure none = (V.toProver.answer j t false x).map _
      trans (V.toProver.answer j t false x).map (fun _ => none)
      · exact (PMF.map_const _ _).symm
      · apply congrArg (fun f => (V.toProver.answer j t false x).map f)
        funext out
        rcases out with _ | ⟨w,x'⟩
        · rfl
        · simp [full_rejects R P n e bad w]

open ResponseMeasurement EdgeDephasing

/-- Masking an invalid target-edge transcript before the first check
preserves the entire unnormalized accepted matrix, including off-diagonal
entries. This also covers an absent padded edge, whose transcript is empty. -/
theorem accepted_matrix {d M : ℕ} (L : Layout d M) (slot : Fin M) (ρ : Operator d) :
    selection (L.flag (R.protocol P) n false)
        (selection (fun i => Valid (L.full.labels.transcript slot i)) ρ) =
      selection (L.flag (R.protocol P) n false) ρ := by
  have valid (i : Fin d) (pass : L.flag (R.protocol P) n false i = true) :
      Valid (L.full.labels.transcript slot i) = true := by
    cases presence : L.full.slot i slot with
    | none =>
      change Valid (((L.full.slot i slot).map _).getD []) = true
      rw [presence]
      rfl
    | some a =>
      have present : L.full.labels.present slot i = true := by
        change (L.full.slot i slot).isSome = true
        rw [presence]
        rfl
      exact (Bool.and_eq_true_iff.mp
        (L.full.local_valid (R.protocol P) n slot i (L.full_valid (R.protocol P) n i pass) present)).1
  ext i k : 1
  cases hi : L.flag (R.protocol P) n false i <;> cases hk : L.flag (R.protocol P) n false k <;>
    simp only [selection,hi,hk,Bool.false_and,Bool.and_false,Bool.true_and,Bool.false_eq_true,
      ite_false,ite_true]
  simp only [valid i hi, valid k hk,Bool.true_and,ite_true]

end
end OwfCommit.NPChallengerWire

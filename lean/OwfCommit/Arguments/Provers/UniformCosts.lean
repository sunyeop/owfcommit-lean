import OwfCommit.Arguments.Provers.PreEdge
import OwfCommit.Arguments.Provers.Generator
import OwfCommit.Arguments.HonestArgumentCost

/-! Branchwise operation counts for the selected graph interaction.
The meter charges the original actions and stops on the original aborts. -/
namespace OwfCommit.NPUniformCosts

open ArgumentReduction GraphInteraction HamiltonianProtocol ProverInstruments
open PrefixExecution SequentialSoundness
open scoped Classical

noncomputable section

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

open private OwfCommit.NPPreEdge.support_select_live from OwfCommit.Arguments.Provers.PreEdge

private abbrev Meter (α : Type) := PMF (α × ℕ)

private def output {α : Type} (μ : Meter α) : PMF α := μ.map Prod.fst

private def charge {α : Type} (μ : PMF α) (work : ℕ) : Meter α := μ.map fun x => (x,work)

private def thenMeter {α β : Type} (μ : Meter α) (next : α → Meter β) : Meter β :=
  μ.bind fun x => (next x.1).map fun y => (y.1,x.2+y.2)

private def bounded {α : Type} (μ : Meter α) (work : ℕ) : Prop :=
  ∀ x ∈ μ.support, x.2 ≤ work

private theorem output_charge {α : Type} (μ : PMF α) (work : ℕ) : output (charge μ work) = μ := by
  rw [output,charge,PMF.map_comp]
  exact PMF.map_id μ

private theorem output_then {α β : Type} (μ : Meter α) (next : α → Meter β) :
    output (thenMeter μ next) = (output μ).bind fun x => output (next x) := by
  simp only [output,thenMeter,PMF.map_bind,PMF.map_comp,PMF.bind_map]
  rfl

private theorem charge_bound {α : Type} (μ : PMF α) (work : ℕ) : bounded (charge μ work) work := by
  intro x live
  obtain ⟨_,_,rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp live
  exact le_rfl

private theorem then_bound {α β : Type} (μ : Meter α) (next : α → Meter β) {a b : ℕ}
    (before : bounded μ a) (after : ∀ x, bounded (next x) b) : bounded (thenMeter μ next) (a+b) := by
  intro y live
  obtain ⟨x,hx,hy⟩ := (PMF.mem_support_bind_iff _ _ _).mp live
  obtain ⟨z,hz,rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hy
  exact Nat.add_le_add (before x hx) (after x.1 z hz)

private theorem bound_mono {α : Type} {μ : Meter α} {a b : ℕ} (h : bounded μ a) (le : a ≤ b) :
    bounded μ b := fun x hx => (h x hx).trans le

/-- Supplied worst-case costs in table-operation units. These must cover
the original gates, all encodings reached along the branch, and the
implementation of the native opening register operations. -/
structure Primitives where
  /-- Generation, reduction and initialization of the private memory. -/
  setup : ℕ → ℕ
  /-- One original sender, receiver, stop, answer or verification call,
  or one supplied forward, inverse or controlled response gate. -/
  call : ℕ → ℕ
  /-- Width of raw words and classical outcome labels, including
  malformed input to the graph decoder. -/
  width : ℕ → ℕ
  /-- Local workspace and arithmetic, including exact posterior replay,
  the response-gate completion and the retained terminal lookup. -/
  openingRegisters : ℕ → ℕ

def exchange (C : Primitives) (P : BitProtocol) (n : ℕ) : ℕ :=
  2 * C.call n + 6 * (P.rounds n+1) * (C.width n+1) + 1

def edge (C : Primitives) (P : BitProtocol) (n : ℕ) : ℕ :=
  P.receiverCoins n + 1 + P.rounds n * exchange C P n

/-- Table cost for the manuscript's degree and reachability check,
wire parsing and canonical re-encoding, and the complete edge scan. -/
def graphCheck (C : Primitives) (n h : ℕ) : ℕ :=
  HonestArgumentCost.cycleWork h + 8*(h+1)^4 + 8*(C.width n+1) +
    (edgeOrder h).length * (C.call n+1)

/-- Evaluate the actual graph-opening predicate and count how many local
verification positions its decoded response can visit. -/
def decodedCheck {h : ℕ} (P : BitProtocol) (n : ℕ) (G : Graph h) (t : Commitments h)
    (b : Bool) (word : Message) : Bool × ℕ :=
  match b, GraphWire.decode h word with
  | false, some (.full ans) => (checkFull P n G t ans, (edgeOrder h).length)
  | true, some (.cycle ans) =>
      let checked := HonestArgumentCost.cycleMetered ans.cycle
      (checked.1 && decide (∀ e : ↥ans.cycle, P.verify n (t e.val) true (ans.witness e) = true),
        if checked.1 then ans.cycle.card else 0)
  | _, _ => (false,0)

theorem decodedCheck_verdict {h : ℕ} (P : BitProtocol) (n : ℕ) (G : Graph h) (t : Commitments h)
    (b : Bool) (word : Message) :
    (decodedCheck P n G t b word).1 = GraphWire.checkWire P n G t b word := by
  cases hword : GraphWire.decode h word with
  | none => cases b <;> simp [decodedCheck,GraphWire.checkWire,check,hword]
  | some ans =>
    cases b <;> cases ans <;> simp [decodedCheck,GraphWire.checkWire,check,checkCycle,hword,
      HonestArgumentCost.cycleMetered_correct]

theorem decodedCheck_calls {h : ℕ} (P : BitProtocol) (n : ℕ) (G : Graph h) (t : Commitments h)
    (b : Bool) (word : Message) :
    (decodedCheck P n G t b word).2 ≤ (edgeOrder h).length := by
  cases hword : GraphWire.decode h word with
  | none => cases b <;> simp [decodedCheck,hword]
  | some ans =>
    cases b <;> cases ans <;> simp only [decodedCheck,hword]
    all_goals try exact le_rfl
    all_goals try exact Nat.zero_le _
    split
    · rw [ProtocolCost.edgeOrder_length]
      exact Finset.card_le_univ _
    · exact Nat.zero_le _

def completedRound (C : Primitives) (P : BitProtocol) (n h : ℕ) : ℕ :=
  (edgeOrder h).length * edge C P n + (1 + (C.call n + graphCheck C n h))

private theorem edgeCount_mono {h v : ℕ} (small : v ≤ h) : (edgeOrder v).length ≤ (edgeOrder h).length := by
  simp only [ProtocolCost.edgeOrder_length,ProtocolCost.card_edges]
  exact Nat.choose_le_choose _ small

private theorem graphCheck_mono (C : Primitives) (n : ℕ) {h v : ℕ} (small : v ≤ h) :
    graphCheck C n v ≤ graphCheck C n h := by
  have schedule := edgeCount_mono small
  unfold graphCheck HonestArgumentCost.cycleWork HonestArgumentCost.reachWork
  gcongr

private theorem round_mono (C : Primitives) (P : BitProtocol) (n : ℕ) {h v : ℕ} (small : v ≤ h) :
    completedRound C P n v ≤ completedRound C P n h := by
  have schedule := edgeCount_mono small
  have checked := graphCheck_mono C n small
  unfold completedRound
  gcongr

section Commitments

variable {σ : Type} {h : ℕ} (C : Primitives) (A : Prover σ h) (P : BitProtocol) (n : ℕ)

private def bitMeter (j : ℕ) (e : Edge h) (earlier : Commitments h) (r : Bits (P.receiverCoins n)) :
    ℕ → Transcript → σ → Meter (Option (Transcript × σ))
  | 0,t,s => charge (PMF.pure (some (t,s))) 0
  | k+1,t,s => thenMeter (charge (A.send j e earlier t s) (exchange C P n)) fun
    | none => charge (PMF.pure none) 0
    | some (w,s') => bitMeter j e earlier r k (t ++ [(w,P.reply n r t w)]) s'

private theorem bitMeter_output (j : ℕ) (e : Edge h) (earlier : Commitments h) (r : Bits (P.receiverCoins n))
    (k : ℕ) (t : Transcript) (s : σ) :
    output (bitMeter C A P n j e earlier r k t s) = A.bitRounds P n j e earlier r k t s := by
  induction k generalizing t s with
  | zero => exact output_charge _ _
  | succ k ih =>
    rw [bitMeter,Prover.bitRounds,output_then,output_charge]
    apply congrArg (PMF.bind _)
    funext o
    rcases o with _ | ⟨w,s'⟩
    · exact output_charge _ _
    · exact ih _ _

private theorem bitMeter_bound (j : ℕ) (e : Edge h) (earlier : Commitments h) (r : Bits (P.receiverCoins n))
    (k : ℕ) (t : Transcript) (s : σ) :
    bounded (bitMeter C A P n j e earlier r k t s) (k * exchange C P n) := by
  induction k generalizing t s with
  | zero => simpa only [bitMeter,zero_mul] using (charge_bound (PMF.pure (some (t,s))) 0)
  | succ k ih =>
    rw [bitMeter,Nat.succ_mul,Nat.add_comm]
    refine then_bound _ _ (charge_bound _ _) ?_
    rintro (_ | ⟨w,s'⟩)
    · exact bound_mono (charge_bound _ _) (Nat.zero_le _)
    · exact ih _ _

private def edgeMeter (j : ℕ) : List (Edge h) → Commitments h → σ → Meter (Option (Commitments h × σ))
  | [],t,s => charge (PMF.pure (some (t,s))) 0
  | e :: es,t,s => thenMeter (charge (PMF.uniformOfFintype (Bits (P.receiverCoins n))) (P.receiverCoins n+1)) fun r =>
      thenMeter (bitMeter C A P n j e t r (P.rounds n) [] s) fun
      | none => charge (PMF.pure none) 0
      | some (u,s') => edgeMeter j es (Function.update t e u) s'

private theorem edgeMeter_output (j : ℕ) (es : List (Edge h)) (t : Commitments h) (s : σ) :
    output (edgeMeter C A P n j es t s) = A.commitEdges P n j es t s := by
  induction es generalizing t s with
  | nil => exact output_charge _ _
  | cons e es ih =>
    rw [edgeMeter,Prover.commitEdges,output_then,output_charge]
    apply congrArg (PMF.bind _)
    funext r
    rw [output_then,bitMeter_output]
    apply congrArg (PMF.bind _)
    funext o
    rcases o with _ | ⟨u,s'⟩
    · exact output_charge _ _
    · exact ih _ _

private theorem edgeMeter_bound (j : ℕ) (es : List (Edge h)) (t : Commitments h) (s : σ) :
    bounded (edgeMeter C A P n j es t s) (es.length * edge C P n) := by
  induction es generalizing t s with
  | nil => simpa only [edgeMeter,List.length_nil,zero_mul] using (charge_bound (PMF.pure (some (t,s))) 0)
  | cons e es ih =>
    rw [edgeMeter,List.length_cons,Nat.succ_mul]
    have charges : P.receiverCoins n+1 + (P.rounds n * exchange C P n + es.length * edge C P n) =
        es.length * edge C P n + edge C P n := by unfold edge; omega
    rw [← charges]
    refine then_bound _ _ (charge_bound _ _) (fun r => then_bound _ _ (bitMeter_bound C A P n j e t r _ _ _) ?_)
    rintro (_ | ⟨u,s'⟩)
    · exact bound_mono (charge_bound _ _) (Nat.zero_le _)
    · exact ih _ _

private def roundMeter (G : Graph h) (j : ℕ) (s : σ) : Meter (Option σ) :=
  thenMeter (edgeMeter C A P n j (edgeOrder h) (fun _ => []) s) fun history =>
    thenMeter (charge (PMF.uniformOfFintype Bool) 1) fun b =>
      match history with
      | none => charge (PMF.pure none) 0
      | some (t,s') => thenMeter (charge (A.answer j t b s') (C.call n)) fun
        | none => charge (PMF.pure none) 0
        | some (w,s'') => charge
            (PMF.pure (if (decodedCheck P n G t b w).1 then some s'' else none)) (graphCheck C n h)

private theorem roundMeter_output (G : Graph h) (j : ℕ) (s : σ) :
    output (roundMeter C A P n G j s) = A.round P n (GraphWire.checkWire P n G) j s := by
  rw [roundMeter,Prover.round,Prover.commit,output_then,edgeMeter_output]
  apply congrArg (PMF.bind _)
  funext history
  rw [output_then,output_charge]
  apply congrArg (PMF.bind _)
  funext b
  rcases history with _ | ⟨t,s'⟩
  · exact output_charge _ _
  · rw [output_then,output_charge,Prover.openRound,← PMF.bind_pure_comp]
    apply congrArg (PMF.bind _)
    funext o
    rcases o with _ | ⟨w,s''⟩
    · exact output_charge _ _
    · rw [output_charge,decodedCheck_verdict]
      rfl

private theorem roundMeter_bound (G : Graph h) (j : ℕ) (s : σ) :
    bounded (roundMeter C A P n G j s) (completedRound C P n h) := by
  refine then_bound _ _ (edgeMeter_bound C A P n j _ _ _) (fun history => then_bound _ _ (charge_bound _ _) ?_)
  intro b
  rcases history with _ | ⟨t,s'⟩
  · exact bound_mono (charge_bound _ _) (Nat.zero_le _)
  · refine then_bound _ _ (charge_bound _ _) ?_
    rintro (_ | ⟨w,s''⟩)
    · exact bound_mono (charge_bound _ _) (Nat.zero_le _)
    · exact charge_bound _ _

end Commitments

section Schedule

variable {σ α : Type} (initial : Meter σ) (step : ℕ → σ → Meter (Option σ))

private def runMeter : ℕ → Meter (Option σ)
  | 0 => thenMeter initial (fun s => charge (PMF.pure (some s)) 0)
  | k+1 => thenMeter (runMeter k) fun
    | none => charge (PMF.pure none) 0
    | some s => step k s

private def forgetProcess : Process σ :=
  ⟨output initial,fun j s => output (step j s)⟩

private theorem runMeter_output (k : ℕ) :
    output (runMeter initial step k) = (forgetProcess initial step).run k := by
  induction k with
  | zero =>
    rw [runMeter,output_then,Process.run,forgetProcess,← PMF.bind_pure_comp]
    exact congrArg (PMF.bind _) (funext fun _ => output_charge _ _)
  | succ k ih =>
    rw [runMeter,output_then,ih,Process.run]
    apply congrArg (PMF.bind _)
    funext o
    cases o with
    | none => exact output_charge _ _
    | some s => rfl

private theorem runMeter_bound {a b : ℕ} (start : bounded initial a)
    (perStep : ∀ j s, bounded (step j s) b) (k : ℕ) :
    bounded (runMeter initial step k) (a+k*b) := by
  induction k with
  | zero => rw [runMeter,zero_mul]; exact then_bound _ _ start (fun _ => charge_bound _ _)
  | succ k ih =>
    rw [runMeter,Nat.succ_mul,← Nat.add_assoc]
    refine then_bound _ _ ih ?_
    rintro (_ | s)
    · exact bound_mono (charge_bound _ _) (Nat.zero_le _)
    · exact perStep _ _

variable (failed : Meter α) (live : ℕ → σ → Meter α)

private def selectMeter : ℕ → Meter α
  | 0 => failed
  | k+1 => thenMeter (charge (PMF.uniformOfFintype Bool) 1) fun head => if head then
      thenMeter (runMeter initial step k) fun
      | none => failed
      | some s => live k s
    else selectMeter k

private theorem selectMeter_output (k : ℕ) :
    output (selectMeter initial step failed live k) =
      SelectedWire.select (forgetProcess initial step) (output failed) (fun j s => output (live j s)) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [selectMeter,output_then,output_charge,SelectedWire.select]
    apply congrArg (PMF.bind _)
    funext head
    cases head with
    | false => exact ih
    | true =>
      simp only [ite_true,output_then,runMeter_output]
      apply congrArg (PMF.bind _)
      funext o
      cases o <;> rfl

private theorem selectMeter_bound {a b c : ℕ} (start : bounded initial a)
    (perStep : ∀ j s, bounded (step j s) b) (stop : bounded failed c)
    (selected : ∀ j s, bounded (live j s) c) (k : ℕ) :
    bounded (selectMeter initial step failed live k) (a+k*(b+1)+c) := by
  induction k with
  | zero => exact bound_mono stop (by omega)
  | succ k ih =>
    rw [selectMeter]
    refine bound_mono
      (then_bound _ _ (charge_bound _ _) (a := 1) (b := a+k*(b+1)+c) ?_) ?_
    · intro head
      cases head with
      | false => simpa only [Bool.false_eq_true,ite_false] using ih
      | true =>
        simp only [ite_true]
        refine bound_mono (then_bound _ _ (runMeter_bound initial step start perStep k) (b := c) ?_) ?_
        · rintro (_ | s)
          · exact stop
          · exact selected _ _
        · rw [Nat.mul_add]
          omega
    · rw [Nat.succ_mul]
      omega

end Schedule

open ArgumentReduction ProverResponseLaw RelationExecution

variable {K : ReductionModel} {R : Relation} (C : Primitives) (U : Family R)
  (D : WitnessPreservingReduction K R) (A : U.Program) (P : BitProtocol) (n : ℕ)

local notation "Mem" => U.machines.Memory A n
local notation "Frame" => NPPreEdge.Checkpoint U D A n

private def localPriorMeter (sample : FalseSample R) (slot j : ℕ) : Mem → Meter (Option Frame)
  | ⟨d,s⟩ =>
    let G := D.target n sample.statement
    match (edgeOrder G.vertices)[slot]? with
    | none => charge (PMF.pure none) 0
    | some e => thenMeter
        (edgeMeter C ((U.circuits A P n sample.statement G d).toProver) P n j
          ((edgeOrder G.vertices).take slot) (fun _ => []) s) fun
      | none => charge (PMF.pure none) 0
      | some (t,v) => charge (PMF.pure (some
          ⟨sample.statement,sample.falseInstance,G,rfl,j,e,t,d,v.1,v.2,
            (edgeOrder G.vertices).drop (slot+1)⟩)) 0

private theorem localPriorMeter_output (sample : FalseSample R) (slot j : ℕ) (s : Mem) :
    output (localPriorMeter C U D A P n sample slot j s) = NPPreEdge.localPrior U D A P n sample slot j s := by
  rcases s with ⟨d,s⟩
  simp only [localPriorMeter,NPPreEdge.localPrior]
  cases (edgeOrder (D.target n sample.statement).vertices)[slot]?
  · exact output_charge _ _
  · dsimp only
    rw [output_then,edgeMeter_output,← PMF.bind_pure_comp]
    apply congrArg (PMF.bind _)
    funext o
    cases o <;> exact output_charge _ _

private theorem localPriorMeter_bound (sample : FalseSample R) (slot j : ℕ) (s : Mem) :
    bounded (localPriorMeter C U D A P n sample slot j s)
      ((edgeOrder (D.target n sample.statement).vertices).length * edge C P n) := by
  rcases s with ⟨d,s⟩
  simp only [localPriorMeter]
  cases (edgeOrder (D.target n sample.statement).vertices)[slot]?
  · exact bound_mono (charge_bound _ _) (Nat.zero_le _)
  · refine bound_mono (then_bound _ _ (edgeMeter_bound C _ P n _ _ _ s) (b := 0) ?_) ?_
    · rintro (_ | ⟨t,v⟩) <;> exact charge_bound _ _
    · rw [Nat.add_zero]
      exact Nat.mul_le_mul_right _ (by rw [List.length_take]; exact Nat.min_le_right _ _)

private def samplePriorMeter (sample : FalseSample R) (slot : ℕ) : Meter (Option Frame) :=
  let F := U.machines.sampleRun D WireSoundness.verifier A P n sample
  let G := D.target n sample.statement
  selectMeter (charge F.initial (C.setup n))
    (roundMeter C (U.machines.prover A P n sample.statement G) P n G.graph)
    (charge (PMF.pure none) 0) (localPriorMeter C U D A P n sample slot) (logSquaredRounds n)

private theorem samplePriorMeter_output (sample : FalseSample R) (slot : ℕ) :
    output (samplePriorMeter C U D A P n sample slot) =
      SelectedWire.select (U.machines.sampleRun D WireSoundness.verifier A P n sample)
        (PMF.pure none) (NPPreEdge.localPrior U D A P n sample slot) (logSquaredRounds n) := by
  rw [samplePriorMeter,selectMeter_output,output_charge]
  simp only [localPriorMeter_output]
  congr 1
  unfold forgetProcess
  rw [output_charge]
  apply congrArg (fun step => Process.mk (U.machines.sampleRun D WireSoundness.verifier A P n sample).initial step)
  funext j s
  exact roundMeter_output C _ P n _ j s

/-- Meter the real selected prefix, including the false-instance
generator. Missing slots and fallback stop before entering the receiver. -/
def meteredPrefix (slot : ℕ) : PMF (Option Frame × ℕ) :=
  thenMeter (charge (U.generate A n) (C.setup n)) (fun sample => samplePriorMeter C U D A P n sample slot)

theorem prefix_output (slot : ℕ) :
    (meteredPrefix C U D A P n slot).map Prod.fst = NPPreEdge.prior U D A P n slot := by
  change output (meteredPrefix C U D A P n slot) = _
  rw [meteredPrefix,output_then,output_charge,NPPreEdge.prior]
  exact congrArg (PMF.bind _) (funext fun sample => samplePriorMeter_output C U D A P n sample slot)

theorem prefix_bound (slot h : ℕ)
    (graph : ∀ sample ∈ (U.generate A n).support, (D.target n sample.statement).vertices ≤ h)
    (result : Option Frame × ℕ) (reached : result ∈ (meteredPrefix C U D A P n slot).support) :
    result.2 ≤ 2*C.setup n + logSquaredRounds n*(completedRound C P n h+1) +
      (edgeOrder h).length*edge C P n := by
  obtain ⟨⟨sample,paid⟩,picked,rest⟩ := (PMF.mem_support_bind_iff _ _ _).mp reached
  obtain ⟨orig,live,eq⟩ := (PMF.mem_support_map_iff _ _ _).mp picked
  obtain ⟨r,hr,equality⟩ := (PMF.mem_support_map_iff _ _ _).mp rest
  have same := congrArg Prod.fst eq
  have fee := congrArg Prod.snd eq
  change orig = sample at same
  change C.setup n = paid at fee
  subst orig
  subst paid
  let v := (D.target n sample.statement).vertices
  have meters : bounded (samplePriorMeter C U D A P n sample slot)
      (C.setup n+logSquaredRounds n*(completedRound C P n v+1)+(edgeOrder v).length*edge C P n) := by
    apply selectMeter_bound
    · exact charge_bound _ _
    · exact roundMeter_bound C _ P n _
    · exact bound_mono (charge_bound _ _) (Nat.zero_le _)
    · exact localPriorMeter_bound C U D A P n sample slot
  have smaller := graph sample live
  have schedule := edgeCount_mono smaller
  have round := round_mono C P n smaller
  have bound := meters r hr
  have upper :
      C.setup n+logSquaredRounds n*(completedRound C P n v+1)+(edgeOrder v).length*edge C P n ≤
        C.setup n+logSquaredRounds n*(completedRound C P n h+1)+(edgeOrder h).length*edge C P n := by
    gcongr
  have time := (congrArg Prod.snd equality).symm
  change result.2 = C.setup n+r.2 at time
  have all := bound.trans upper
  omega

/-- The external edge plus public-stop checks. The same budget covers
the dummy circuit when the selected prefix has no usable edge. -/
def externalEdge (C : Primitives) (P : BitProtocol) (n : ℕ) : ℕ :=
  P.senderCoins n + (P.receiverCoins n+1 + P.rounds n*(exchange C P n + C.call n+1))

/-- Count the original action descriptions reconstructed from the outcome
log. The cost of the supplied exact posterior arithmetic is included. -/
def replayWork (C : Primitives) (P : BitProtocol) (n : ℕ) : ℕ :=
  P.rounds n * (exchange C P n + C.openingRegisters n + 1)

/-- The terminal call starts with the full-response dilation. Either
opening arm uses at most two forward or inverse response rotations.
Each rotation comprises two response gates. Register operations include
computing the retained layout and implementing its projectors. -/
def terminalWork (C : Primitives) (n h : ℕ) : ℕ :=
  5*C.call n + 2*graphCheck C n h + 4*(h+1)^2 + 2*(C.call n+1) + C.openingRegisters n + 1

def suffixWork (C : Primitives) (P : BitProtocol) (n h : ℕ) : ℕ :=
  externalEdge C P n + ((edgeOrder h).length*edge C P n + (replayWork C P n + terminalWork C n h))

def totalWork (C : Primitives) (P : BitProtocol) (n h slotBits : ℕ) : ℕ :=
  slotBits + (2*C.setup n + logSquaredRounds n*(completedRound C P n h+1) +
    (edgeOrder h).length*edge C P n) + suffixWork C P n h

private theorem suffix_mono (C : Primitives) (P : BitProtocol) (n : ℕ) {h v : ℕ} (small : v ≤ h) :
    suffixWork C P n v ≤ suffixWork C P n h := by
  have slots := edgeCount_mono small
  have guard := graphCheck_mono C n small
  unfold suffixWork terminalWork
  gcongr

private theorem prior_graph (slot : ℕ) (q : Frame)
    (live : some q ∈ (NPPreEdge.prior U D A P n slot).support) :
    ∃ sample ∈ (U.generate A n).support, q.graph = D.target n sample.statement := by
  rw [NPPreEdge.prior,PMF.mem_support_bind_iff] at live
  obtain ⟨sample,hs,present⟩ := live
  obtain ⟨j,memory,selected⟩ := OwfCommit.NPPreEdge.support_select_live
    (U.machines.sampleRun D WireSoundness.verifier A P n sample)
    (NPPreEdge.localPrior U D A P n sample slot) _ q present
  obtain ⟨d,s⟩ := memory
  rw [NPPreEdge.localPrior] at selected
  dsimp only at selected
  split at selected
  · simp only [PMF.mem_support_pure_iff, reduceCtorEq] at selected
  · rw [PMF.mem_support_map_iff] at selected
    obtain ⟨o,_,out⟩ := selected
    cases o
    · cases out
    · cases out
      exact ⟨sample,hs,rfl⟩

section Resume

variable (valid : PublicStop.Rule)
local notation "Prepared₀" => Prepared Mem P n

private def externalMeter (B : NativeSenderOpening.Circuit) :=
  let F := NativeSenderOpening.process B P n (valid.valid n)
  runMeter (charge F.initial (P.receiverCoins n+1))
    (fun j s => charge (F.step j s) (exchange C P n + C.call n+1)) (P.rounds n)

private theorem externalMeter_output (B : NativeSenderOpening.Circuit) :
    output (externalMeter C P n valid B) = NativeSenderOpening.run B P n (valid.valid n) := by
  rw [externalMeter,runMeter_output]
  congr 1
  unfold forgetProcess
  simp only [output_charge]

private theorem externalMeter_bound (B : NativeSenderOpening.Circuit) :
    bounded (externalMeter C P n valid B) (externalEdge C P n) :=
  bound_mono (runMeter_bound _ _ (charge_bound _ _) (fun _ _ => charge_bound _ _) _)
    (Nat.le_add_left _ _)

/-- The original external sender reaches at most one transcript entry per
interaction round. Replay traverses that same completed transcript. -/
theorem completed_external_length (B : NativeSenderOpening.Circuit) (p : NativeSenderOpening.Position B P n)
    (present : some p ∈ (NativeSenderOpening.run B P n (valid.valid n)).support) :
    p.transcript.length = P.rounds n :=
  ((NativeSenderOpening.reached_iff_support B P n (valid.valid n) _ p).mpr present).length

private def resumemeter : Option Frame → Meter (Option Prepared₀)
  | none => charge (PMF.pure none) (externalEdge C P n)
  | some q => thenMeter (externalMeter C P n valid (NPPreEdge.edgeCircuit U D A P n q)) fun
    | none => charge (PMF.pure none) 0
    | some p => thenMeter
        (edgeMeter C ((U.circuits A P n q.statement q.graph q.dim).toProver) P n q.repetition
          q.remaining (Function.update q.earlier q.edge p.transcript) (p.control,p.state)) fun
      | none => charge (PMF.pure none) (replayWork C P n)
      | some (t,s) =>
        charge (PMF.pure (some (.live q.statement q.graph q.repetition t ⟨q.dim,s⟩)))
          (replayWork C P n + terminalWork C n q.graph.vertices)

private theorem resumemeter_output (q : Option Frame) :
    output (resumemeter C U D A P n valid q) = NPPreEdge.resume U D A P n valid q := by
  cases q with
  | none => exact output_charge _ _
  | some q =>
    rw [resumemeter,NPPreEdge.resume,output_then,externalMeter_output,PMF.map_bind]
    apply congrArg (PMF.bind _)
    funext pos
    rcases pos with _ | p
    · rw [output_charge,PMF.pure_map]
      rfl
    · rw [output_then,edgeMeter_output,← PMF.bind_pure_comp]
      apply congrArg (PMF.bind _)
      funext o
      rcases o with _ | ⟨t,s⟩ <;> exact output_charge _ _

private theorem resumemeter_bound (q : Frame) (length : q.remaining.length ≤ (edgeOrder q.graph.vertices).length) :
    bounded (resumemeter C U D A P n valid (some q)) (suffixWork C P n q.graph.vertices) := by
  rw [resumemeter,suffixWork]
  refine then_bound _ _ (externalMeter_bound C P n valid _) ?_
  rintro (_ | p)
  · exact bound_mono (charge_bound _ _) (Nat.zero_le _)
  · refine bound_mono (then_bound _ _ (edgeMeter_bound C _ P n _ _ _ _)
      (b := replayWork C P n + terminalWork C n q.graph.vertices) ?_) ?_
    · rintro (_ | ⟨t,s⟩)
      · exact bound_mono (charge_bound _ _) (Nat.le_add_right _ _)
      · exact charge_bound _ _
    · exact Nat.add_le_add_right (Nat.mul_le_mul_right _ length) _

/-- Meter the original selected prefix and suffix for a fixed edge slot.
The output forgets the zero-contribution fallback as in the attack. -/
def meteredAtSlot (slot : ℕ) : PMF (Option Prepared₀ × ℕ) :=
  thenMeter (meteredPrefix C U D A P n slot) (resumemeter C U D A P n valid)

theorem atSlot_output (slot : ℕ) :
    (meteredAtSlot C U D A P n valid slot).map Prod.fst =
      (NPSelectedWire.selected U D A P n valid slot).map NPPreEdge.forgetLive := by
  change output (meteredAtSlot C U D A P n valid slot) = _
  rw [meteredAtSlot,output_then,NPPreEdge.selected_eq,show output (meteredPrefix C U D A P n slot) =
    NPPreEdge.prior U D A P n slot from prefix_output C U D A P n slot]
  exact congrArg (PMF.bind _) (funext fun q => resumemeter_output C U D A P n valid q)

theorem atSlot_bound (slot h : ℕ)
    (graph : ∀ sample ∈ (U.generate A n).support, (D.target n sample.statement).vertices ≤ h)
    (result : Option Prepared₀ × ℕ) (reached : result ∈ (meteredAtSlot C U D A P n valid slot).support) :
    result.2 ≤ totalWork C P n h 0 := by
  obtain ⟨q,hq,tail⟩ := (PMF.mem_support_bind_iff _ _ _).mp reached
  have before := prefix_bound C U D A P n slot h graph q hq
  obtain ⟨p,hp,ident⟩ := (PMF.mem_support_map_iff _ _ _).mp tail
  have after : p.2 ≤ suffixWork C P n h := by
    cases hc : q.1 with
    | none =>
      rw [hc] at hp
      exact bound_mono (charge_bound _ _) (Nat.le_add_right _ _) p hp
    | some frame =>
      have present : some frame ∈ (NPPreEdge.prior U D A P n slot).support := by
        rw [← prefix_output C U D A P n slot,PMF.mem_support_map_iff]
        exact ⟨q,hq,hc⟩
      obtain ⟨sample,hs,same⟩ := prior_graph U D A P n slot frame present
      have size : frame.graph.vertices ≤ h := same ▸ graph sample hs
      have suffix := (NPPreEdge.prior_support_schedule U D A P n slot frame present).2
      have len : frame.remaining.length ≤ (edgeOrder frame.graph.vertices).length := by
        rw [suffix,List.length_drop]
        exact Nat.sub_le _ _
      rw [hc] at hp
      exact (resumemeter_bound C U D A P n valid frame len p hp).trans (suffix_mono C P n size)
  have paid := (congrArg Prod.snd ident).symm
  change result.2 = q.2+p.2 at paid
  rw [paid,totalWork,zero_add]
  exact Nat.add_le_add before after

end Resume

section Polynomial

open HonestArgumentCost (Polynomial)

private theorem poly_const (c : ℕ) : Polynomial (fun _ => c) :=
  ⟨c,0,by simp⟩

private theorem poly_le {g h : ℕ → ℕ} (hg : Polynomial h) (le : ∀ n, g n ≤ h n) : Polynomial g := by
  obtain ⟨c,k,bound⟩ := hg
  exact ⟨c,k,fun n => (le n).trans (bound n)⟩

private theorem poly_add {g h : ℕ → ℕ} (hg : Polynomial g) (hh : Polynomial h) :
    Polynomial (fun n => g n+h n) := by
  obtain ⟨c,k,lg⟩ := hg
  obtain ⟨d,j,lh⟩ := hh
  refine ⟨c+d,max k j, fun n => ?_⟩
  rw [Nat.add_mul]
  exact Nat.add_le_add
    ((lg n).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_left ..))))
    ((lh n).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_right ..))))

private theorem poly_mul {g h : ℕ → ℕ} (hg : Polynomial g) (hh : Polynomial h) :
    Polynomial (fun n => g n*h n) := by
  obtain ⟨c,k,lg⟩ := hg
  obtain ⟨d,j,lh⟩ := hh
  refine ⟨c*d,k+j,fun n => (Nat.mul_le_mul (lg n) (lh n)).trans_eq ?_⟩
  rw [pow_add]
  ac_rfl

private theorem poly_pow {g : ℕ → ℕ} (hg : Polynomial g) (k : ℕ) : Polynomial (fun n => g n^k) := by
  obtain ⟨c,j,lg⟩ := hg
  refine ⟨c^k,j*k,fun n => (Nat.pow_le_pow_left (lg n) k).trans_eq ?_⟩
  rw [mul_pow,pow_mul]

/-- Substitute worst-case polynomial bounds for each primitive. The
coefficient and degree may depend on the original prover program. -/
theorem totalWork_polynomial (C : Primitives) (P : BitProtocol) (vertices slotBits : ℕ → ℕ)
    (setup : Polynomial C.setup) (call : Polynomial C.call) (width : Polynomial C.width)
    (registers : Polynomial C.openingRegisters) (rounds : Polynomial P.rounds)
    (sender : Polynomial P.senderCoins) (receiver : Polynomial P.receiverCoins)
    (graph : Polynomial vertices) (slots : Polynomial slotBits) :
    Polynomial (fun n => totalWork C P n (vertices n) (slotBits n)) := by
  have one := poly_const 1
  have edges : Polynomial (fun n => (edgeOrder (vertices n)).length) :=
    poly_le (poly_pow graph 2) (fun n =>
      (ProtocolCost.edgeOrder_length _).le.trans (ProtocolCost.card_edges_le _))
  have repeats : Polynomial logSquaredRounds :=
    ⟨1,2,fun n => by simpa only [Nat.one_mul] using logSquaredRounds_le n⟩
  have vertices' := poly_add graph one
  have rounds' := poly_add rounds one
  have width' := poly_add width one
  have step : Polynomial (fun n => exchange C P n) :=
    poly_add (poly_add (poly_mul (poly_const 2) call)
      (poly_mul (poly_mul (poly_const 6) rounds') width')) one
  have commit : Polynomial (fun n => edge C P n) :=
    poly_add (poly_add receiver one) (poly_mul rounds step)
  have cycle : Polynomial (fun n => HonestArgumentCost.cycleWork (vertices n)) := by
    apply poly_le (poly_mul (poly_const 7) (poly_pow vertices' 4))
    intro n
    unfold HonestArgumentCost.cycleWork HonestArgumentCost.reachWork
    nlinarith only
  have check : Polynomial (fun n => graphCheck C n (vertices n)) :=
    poly_add (poly_add (poly_add cycle (poly_mul (poly_const 8) (poly_pow vertices' 4)))
      (poly_mul (poly_const 8) width')) (poly_mul edges (poly_add call one))
  have repetition : Polynomial (fun n => completedRound C P n (vertices n)) :=
    poly_add (poly_mul edges commit) (poly_add one (poly_add call check))
  have outer : Polynomial (fun n => externalEdge C P n) :=
    poly_add sender (poly_add (poly_add receiver one) (poly_mul rounds (poly_add (poly_add step call) one)))
  have replay : Polynomial (fun n => replayWork C P n) :=
    poly_mul rounds (poly_add (poly_add step registers) one)
  have terminal : Polynomial (fun n => terminalWork C n (vertices n)) :=
    poly_add (poly_add (poly_add (poly_add (poly_add (poly_mul (poly_const 5) call)
      (poly_mul (poly_const 2) check)) (poly_mul (poly_const 4) (poly_pow vertices' 2)))
      (poly_mul (poly_const 2) (poly_add call one))) registers) one
  exact poly_add (poly_add slots
    (poly_add (poly_add (poly_mul (poly_const 2) setup) (poly_mul repeats (poly_add repetition one)))
      (poly_mul edges commit)))
    (poly_add outer (poly_add (poly_mul edges commit) (poly_add replay terminal)))

end Polynomial

section Generator

open NPGenerator
open HonestArgumentCost (Polynomial)
open private OwfCommit.NPGenerator.vertexBound from OwfCommit.Arguments.Provers.Generator

variable (gens : U.Program → ℕ → Generator R)
  (width : ∀ A, ∃ c k : ℕ, ∀ n, (gens A n).width ≤ c*(n+1)^k)

local notation "family" => NPGenerator.install U gens
local notation "height" => NPGenerator.vertices U gens D width
local notation "coin" => NPGenerator.coinCount U gens D width

theorem generator_graph_bound
    (sample : FalseSample R) (live : sample ∈ ((family).generate A n).support) :
    (D.target n sample.statement).vertices ≤ height A n := by
  refine ((OwfCommit.NPGenerator.vertexBound U gens D width A).property n sample live).trans ?_
  unfold NPGenerator.vertices
  exact Nat.mul_le_mul_right _ (Nat.le_succ _)

theorem generator_work_polynomial
    (setup : Polynomial C.setup) (call : Polynomial C.call) (wire : Polynomial C.width)
    (registers : Polynomial C.openingRegisters) (rounds : Polynomial P.rounds)
    (sender : Polynomial P.senderCoins) (receiver : Polynomial P.receiverCoins) :
    Polynomial (fun n => totalWork C P n (height A n) (coin A n)) := by
  let v := (OwfCommit.NPGenerator.vertexBound U gens D width A).val
  have graph : Polynomial (height A) := ⟨v.1+1,v.2,fun _ => le_rfl⟩
  have coins : Polynomial (coin A) := by
    apply poly_le (poly_pow graph 2)
    intro n
    exact (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr (Nat.lt_pow_self (by decide : 1 < 2)).le
  exact totalWork_polynomial C P _ _ setup call wire registers rounds sender receiver graph coins

variable (valid : PublicStop.Rule)

/-- Sample the actual public slot bits first, then execute the metered
selected attack on that slot and retain its measured work. -/
def meteredGenerator : PMF (Option (Prepared ((family).machines.Memory A n) P n) × ℕ) :=
  thenMeter (charge (PMF.uniformOfFintype (Bits (coin A n))) (coin A n))
    (fun bits => meteredAtSlot C family D A P n valid (PermutationDecoder.binary _ bits).val)

theorem generator_bound
    (result : Option (Prepared ((family).machines.Memory A n) P n) × ℕ)
    (reached : result ∈ (meteredGenerator C U D A P n gens width valid).support) :
    result.2 ≤ totalWork C P n (height A n) (coin A n) := by
  have cost := then_bound _ _ (charge_bound (PMF.uniformOfFintype (Bits (coin A n))) (coin A n))
    (fun bits result live => atSlot_bound C family D A P n valid (PermutationDecoder.binary _ bits).val
      (height A n) (generator_graph_bound U D A n gens width) result live)
  have point := cost result reached
  unfold totalWork at point ⊢
  omega

theorem generator_output :
    letI : NeZero (NPGenerator.slots U gens D width A n) := ⟨(slots_pos U gens D width A n).ne'⟩
    (meteredGenerator C U D A P n gens width valid).map Prod.fst =
      (PMF.uniformOfFintype (Fin (NPGenerator.slots U gens D width A n))).bind
        (fun slot => (NPSelectedWire.selected family D A P n valid slot.val).map NPPreEdge.forgetLive) := by
  change output (meteredGenerator C U D A P n gens width valid) = _
  rw [meteredGenerator,output_then,output_charge]
  let suffixLaw (s : Fin (2 ^ coin A n)) :=
    (NPSelectedWire.selected family D A P n valid s.val).map NPPreEdge.forgetLive
  let tapes := PMF.uniformOfFintype (Bits (coin A n))
  let addr := PermutationDecoder.binary (coin A n)
  calc
    _ = tapes.bind (suffixLaw ∘ addr) := congrArg (PMF.bind tapes)
      (funext fun bits => atSlot_output C family D A P n valid (addr bits).val)
    _ = (tapes.map addr).bind suffixLaw := (PMF.bind_map _ _ _).symm
    _ = _ := congrArg (fun law => law.bind suffixLaw) (uniform_slot U gens D width A n)

end Generator

end
end OwfCommit.NPUniformCosts

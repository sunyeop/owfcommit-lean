import OwfCommit.Simulation.RoundSchedule.Plan
import OwfCommit.Simulation.Randomness.Trial
import OwfCommit.Simulation.VerifierInput.Endpoint

/-! Classical control for one fixed draw. After each edge the controller stores
its completed transcript in an idle slot. Aborting saves the unfinished message,
skips the challenge and runs the abort word. A mismatch has no accepting mass. -/
namespace OwfCommit.RoundScheduleControl

open ClassicalInteraction GuessCircuitCost HamiltonianProtocol MatrixGuess
open AdaptivePath AdaptiveVerifierProgram AdaptiveVerifierTree
open AdaptiveVerifierQuery (Phase Query)
open InputSizedVerifier (reclock)
open VerifierInputEndpoint (loaded observed)
open FiniteGateSet (basis)
open RoundSchedulePlan (Plan pad eval)
open scoped Classical

noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

structure Draw (P : BitProtocol) (J : Round) where
  guess : Bool
  perm : Relabeling J.h
  tapes : TapeVector P J.n J.h

variable {P : BitProtocol} {J : Round}

def Draw.bit (D : Draw P J) (i : Fin (entries J.h)) : Bool :=
  SimulatorCoinsTrial.graph J D.guess D.perm ((edgeOrder J.h).get i)

def Draw.tape (D : Draw P J) (i : Fin (entries J.h)) : Bits (P.senderCoins J.n) :=
  D.tapes ((edgeOrder J.h).get i)

def Draw.incoming (D : Draw P J) (i : Fin (entries J.h)) (t : Transcript) :=
  P.send J.n (D.bit i) (D.tape i) t

def Draw.message (D : Draw P J) (H : History J.h) :=
  if D.guess then cycleMessage P J (orderedCycle D.perm) (fun e => D.tapes e.val) H
  else fullMessage P J D.perm Finset.univ (fun e => D.tapes e.val) H

structure State (J : Round) where
  cursor : ℕ
  saved : History J.h
  current : Transcript
  result : Option Bool

def start (J : Round) : State J := ⟨0,History.start J.h,[],none⟩

def steps (P : BitProtocol) (J : Round) := entries J.h * (P.rounds J.n + 1) + 2

abbrev Report := Option (Message × Message)

structure Instruction (J : Round) where
  phase : Option Phase
  next : Report → State J

def receive (i : Fin (entries J.h)) (H : History J.h) (t : Transcript) (m : Message) :
    Report → State J
  | none => ⟨entries J.h,H.advance i (t,some m),[],none⟩
  | some (v,_) => ⟨i.val,H,t ++ [(m,v)],none⟩

def lastPhase (D : Draw P J) (H : History J.h) : Option Bool → Option Phase
  | none => some .abort
  | some b => if b = D.guess then some (.deliver (D.message H)) else none

def command (D : Draw P J) (s : State J) : Instruction J :=
  if h : s.cursor < entries J.h then
    let i : Fin (entries J.h) := ⟨s.cursor,h⟩
    if s.current.length < P.rounds J.n then
      let m := D.incoming i s.current
      ⟨some (.reply i.val s.current m),receive i s.saved s.current m⟩
    else ⟨none,fun _ => ⟨s.cursor+1,s.saved.advance i (s.current,none),[],none⟩⟩
  else if s.cursor = entries J.h then
    ⟨if s.saved.stopped.isSome then none else some .challenge,
      fun o => ⟨entries J.h+1,s.saved,[],challengeBit o⟩⟩
  else if s.cursor = entries J.h+1 then
    ⟨lastPhase D s.saved s.result,fun _ => ⟨entries J.h+2,s.saved,[],s.result⟩⟩
  else ⟨none,fun _ => s⟩

def slot (A : Program) (J : Round) := A.gates.fuel J.size

def selected (A : Program) (H : History J.h) (p : Option Phase) :
    Option (SharedOpening.Word J.d J.d) :=
  p.bind fun ph => loaded A (request J H ph)

def read (A : Program) (q : Query) (b : Bits (slot A q.round)) : Report :=
  (loaded A q).bind fun W => observed A q (w := W) (basis W.env (pad W.env b))

def report (A : Program) (H : History J.h) (p : Option Phase) (b : Bits (slot A J)) : Report :=
  p.bind fun ph => read A (request J H ph) b

def next (A : Program) (D : Draw P J) (s : State J) (b : Bits (slot A J)) : State J :=
  let c := command D s
  c.next (report A s.saved c.phase b)

def replay (A : Program) (D : Draw P J) (hist : List (Bits (slot A J))) :=
  hist.foldl (next A D) (start J)

@[simp] theorem replay_append (A : Program) (D : Draw P J) (hist : List (Bits (slot A J)))
    (b : Bits (slot A J)) : replay A D (hist ++ [b]) = next A D (replay A D hist) b := by
  simp [replay]

def success (D : Draw P J) (s : State J) := decide (s.result.getD false = D.guess)

def build (A : Program) (D : Draw P J) : Plan J.d (slot A J) where
  word hist :=
    let s := replay A D hist
    selected (J := J) A s.saved (command D s).phase
  accept hist := success D (replay A D hist)

def plan (A : Program) (P : BitProtocol) (J : Round) (guess : Bool) (π : Relabeling J.h)
    (t : TapeVector P J.n J.h) : Plan J.d (slot A J) :=
  build A ⟨guess,π,t⟩

theorem source (A : Program) (D : Draw P J) (hist : List (Bits (slot A J)))
    {W : SharedOpening.Word J.d J.d} (h : (build A D).word hist = some W) :
    ∃ (H : History J.h) (ph : Phase), loaded A (request J H ph) = some W := by
  let s := replay A D hist
  change selected (J := J) A s.saved (command D s).phase = some W at h
  unfold selected at h
  cases e : (command D s).phase with
  | none => simp [e] at h
  | some ph => exact ⟨s.saved,ph,by simpa only [e,Option.bind_some] using h⟩

theorem loaded_fits (A : Program) (q : Query) {W : SharedOpening.Word q.round.d q.round.d}
    (h : loaded A q = some W) : W.env ≤ slot A q.round := by
  have le := load_size _ _ h
  rw [InputSizedVerifier.gate_fuel] at le
  exact (Nat.le_add_right _ _).trans le

theorem read_pad (A : Program) (q : Query) {W : SharedOpening.Word q.round.d q.round.d}
    (h : loaded A q = some W) (i : Fin (2^W.env)) :
    read A q (pad (slot A q.round) ((basis W.env).symm i)) = observed A q (w := W) i := by
  rw [read,h,Option.bind_some,RoundSchedulePlan.pad_read (loaded_fits A q h),Equiv.apply_symm_apply]

end
end OwfCommit.RoundScheduleControl

import OwfCommit.Circuits.Interactions.ContinuationAction
import OwfCommit.Circuits.Participants.VerifierCompile
import OwfCommit.Circuits.Frontier.Device

/-!
# Adaptive verifier ports on the supported input domain

The source uses an explicit polynomial input limit and the actual
binary private dimension. Inspecting one bit beyond the limit suffices
to reject an oversized query. Invalid dimensions and rejected queries
invoke the idle action and report no message. There is no source circuit
or observer to evaluate on that part of the domain.
-/
namespace OwfCommit.AdaptiveVerifier

open AdaptiveVerifierQuery (Query)
open CircuitModel (Interface Network NandVerifier call machine)
open FrontierCircuit (Device)
open CircuitDefer (Program Valid Uniform Observer Compiled action)
open CircuitContinuation (Equivalent idle disabled deferred)
open SharedOpeningProgram (Hardware)
open SharedOpening (decodeReport)
open WordAlgorithmCalc (Fits)
open CircuitAlphabet (Agree)
open ProverInstruments (Action)

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
set_option maxRecDepth 2600

def limit (c k n : ℕ) := c * (n+1)^k

def Active (c k : ℕ) (q : Query) : Prop :=
  (q.encode.take (limit c k q.round.size + 1)).length ≤ limit c k q.round.size ∧
    2^Nat.clog 2 q.round.d = q.round.d

instance (c k : ℕ) (q : Query) : Decidable (Active c k q) := by
  unfold Active
  infer_instance

theorem active_iff (c k : ℕ) (q : Query) :
    Active c k q ↔ q.encode.length ≤ limit c k q.round.size ∧
      2^Nat.clog 2 q.round.d = q.round.d := by
  unfold Active
  rw [List.length_take]
  omega

abbrev Input (c k : ℕ) := {q : Query // Active c k q}

variable {c k : ℕ}

def size (x : Input c k) := x.val.round.size
def input (x : Input c k) := x.val.encode
def width (x : Input c k) := Nat.clog 2 x.val.round.d

theorem small (x : Input c k) : (input x).length ≤ limit c k (size x) :=
  ((active_iff c k x.val).mp x.property).1

theorem dimension (x : Input c k) : 2^width x = x.val.round.d := x.property.2

theorem fits (c k : ℕ) : Fits (size (c := c) (k := k)) input :=
  ⟨c,k,small⟩

/-- The program and the final classical observer are the only actions
specified by the source. The data register already holds the private
state of the preceding invocation. -/
structure Source where
  coefficient : ℕ
  degree : ℕ
  records : Input coefficient degree → ℕ
  program : ∀ x, Program (width x) (records x)
  valid : ∀ x, Valid (program x)
  output : ∀ x, Bits (records x) → Message

def transport {a b : ℕ} (e : a = b) (S : Action Message a) : Action Message b := e ▸ S

theorem transport_equiv {a b : ℕ} (e : a = b) (S : Action Message a) (I : Interface)
    (n : ℕ) (w : Message) (h : Equivalent S (I.act n a w)) :
    Equivalent (transport e S) (I.act n b w) := by
  subst b
  exact h

theorem agree_act {I J : Interface} (h : Agree I J) (q : Query) :
    I.act q.round.size q.round.d q.encode = J.act q.round.size q.round.d q.encode := by
  rw [Interface.act,Interface.act,Interface.select,Interface.select,← h.load q]
  cases ok : I.load q.round.size q.round.d q.encode with
  | none => rfl
  | some W => exact h.measure q W ok

def device (N : NandVerifier) := Device.ofNetwork (Network.ofHardware N.toHardware)

theorem device_act (N : NandVerifier) (q : Query) :
    (device N).denote.act q.round.size q.round.d q.encode =
      N.denote.act q.round.size q.round.d q.encode := by
  rw [device,Device.hardware]
  exact (agree_act N.correct q).symm

theorem invalid_dimension (Q d : ℕ) (w : Option Message) (bad : 2^Nat.clog 2 d ≠ d) :
    call Q d w = none := by
  cases w with
  | none => rfl
  | some u => simp [call,bad]

theorem inactive_load (N : NandVerifier) (q : Query)
    (bad : ¬ Active N.coefficient N.degree q) :
    N.denote.load q.round.size q.round.d q.encode = none := by
  rw [active_iff] at bad
  simp only [NandVerifier.denote]
  split
  · rfl
  · rename_i le
    exact invalid_dimension _ _ _ (fun h => bad ⟨Nat.le_of_not_lt le,h⟩)

namespace Source

variable (A : Source)

abbrev Domain := Input A.coefficient A.degree

def Ready : Prop := Uniform size input A.program ∧ Observer size input A.output

def measured (x : A.Domain) :=
  action (A.program x) (A.valid x) (decodeReport ∘ A.output x)

def act (q : Query) : Action Message q.round.d :=
  if h : Active A.coefficient A.degree q then
    transport h.2 (A.measured ⟨q,h⟩)
  else idle q.round.d

theorem active (x : A.Domain) :
    A.act x.val = transport (dimension x) (A.measured x) := by
  rw [act,dite_eq_left x.property]

theorem oversized (q : Query) (bad : limit A.coefficient A.degree q.round.size < q.encode.length) :
    A.act q = idle q.round.d := by
  rw [act,dite_eq_right]
  exact fun h => Nat.not_le_of_gt bad (((active_iff _ _ _).mp h).1)

theorem unsupported (q : Query) (bad : 2^Nat.clog 2 q.round.d ≠ q.round.d) :
    A.act q = idle q.round.d := by
  rw [act,dite_eq_right]
  exact fun h => bad h.2

def guarded (M : Hardware) : NandVerifier :=
  ⟨Network.ofHardware M,A.coefficient,A.degree⟩

abbrev Implements (M : Hardware) :=
  Compiled size input A.program A.valid A.output M

variable {A} {M : Hardware}

theorem valid_call (H : A.Implements M) (x : A.Domain) :
    Equivalent (A.act x.val)
      ((A.guarded M).denote.act (size x) x.val.round.d (input x)) := by
  rw [active]
  apply transport_equiv
  apply deferred (A.program x) (A.valid x) _ _ _ (A.output x)
  · have len : ¬ (A.guarded M).limit (size x) < (input x).length :=
      Nat.not_lt.mpr (small x)
    simp only [NandVerifier.denote,ite_eq_right len]
    exact H.network.load x
  · exact H.network.read x

theorem all_calls (H : A.Implements M) (q : Query) :
    Equivalent (A.act q)
      ((device (A.guarded M)).denote.act q.round.size q.round.d q.encode) := by
  rw [device_act]
  by_cases h : Active A.coefficient A.degree q
  · exact valid_call H ⟨q,h⟩
  · rw [act,dite_eq_right h]
    exact disabled _ _ _ _ (inactive_load (A.guarded M) q h)

theorem Ready.install (H : A.Ready) :
    ∃ M : Hardware, A.Implements M ∧ ∀ q : Query,
      Equivalent (A.act q)
        ((device (A.guarded M)).denote.act q.round.size q.round.d q.encode) := by
  obtain ⟨M,ok⟩ := CircuitDefer.compile_uniform H.1 (fits _ _) A.valid H.2
  exact ⟨M,ok,all_calls ok⟩

end Source
end
end OwfCommit.AdaptiveVerifier

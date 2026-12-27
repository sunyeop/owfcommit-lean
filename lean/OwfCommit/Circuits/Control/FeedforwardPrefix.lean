import OwfCommit.Circuits.Control.FeedforwardDecode
import OwfCommit.Circuits.Control.Feedforward

/-!
# Parsing a complete adaptive circuit

The parser uses just the indicated fields even if a second message
follows. The validating decoder requires the whole tape. A polynomial
generator accepted by this decoder is equivalent to a printer of
canonical adaptive circuits.
-/
namespace OwfCommit.CircuitFrames

open WordAlgorithmPair (pack)
open WordAlgorithmFields (guess fields nth)

theorem unpack_append (n : ℕ) (v w : Message) : unpack (pack n v ++ w) = (n,v ++ w) := by
  have h : pack n v ++ w = pack n (v ++ w) := by simp [pack,List.append_assoc]
  rw [h,unpack_pack]

theorem entries_suffix {n : ℕ} (v : Fin n → Message) (t : Message) :
    entries n (fields v ++ t) = List.ofFn v := by
  have h : guess n (fields v ++ t) = v := funext fun i => nth v t i
  exact congrArg List.ofFn h

end OwfCommit.CircuitFrames

namespace OwfCommit.CircuitFeedforward

open CircuitFrames (unpack unpack_append entries_suffix)
open CircuitDefer (Program Valid Observer)
open UniformTuringMachine (Polynomial)
open WordAlgorithmCalc (Fits)

set_option maxHeartbeats 770000
set_option backward.isDefEq.respectTransparency false

theorem parse_append {q s : ℕ} (a : Program q s) (t : Message) :
    parse q s (encode a ++ t) = a := by
  simp only [parse,encode,unpack_append,body,entries_suffix,List.map_ofFn,
    Function.comp_def,recover_eq,List.ofFn_get]

theorem trailing {q s : ℕ} (a : Program q s) (b : Bool) (t : Message) :
    decode (encode a ++ b :: t) = none := by
  have Q : (unpack (encode a ++ b :: t)).1 = q := by simp only [encode,unpack_append]
  have S : (unpack (unpack (encode a ++ b :: t)).2).1 = s := by simp only [encode,unpack_append]
  rw [decode,Q,S,readAt,parse_append,accept]
  split
  · apply ite_eq_right
    intro e
    have h := congrArg List.length e
    simp at h
  · rfl

variable {X : Type} {r : X → ℕ} {u : X → Message} {q s : X → ℕ}
  {A : ∀ x, Program (q x) (s x)} {out : ∀ x, Bits (s x) → Message}

def Delivered (r : X → ℕ) (u : X → Message) (A : ∀ x, Program (q x) (s x))
    (v : ∀ x, Valid (A x)) : Prop :=
  ∃ code, Polynomial r u code ∧ ∀ x, decode (code x) = some ⟨q x,s x,A x,v x⟩

theorem delivered_iff (v : ∀ x, Valid (A x)) :
    Delivered r u A v ↔ Polynomial r u (fun x => encode (A x)) := by
  constructor
  · rintro ⟨code,g,w⟩
    have h : code = fun x => encode (A x) := funext fun x => decode_iff.mp (w x)
    exact h ▸ g
  · exact fun g => ⟨_,g,fun x => decode_encode (A x) (v x)⟩

theorem delivered_observed (fit : Fits r u) (v : ∀ x, Valid (A x)) :
    Delivered r u A v ∧ Observer r u out ↔ Generated r u A out := by
  rw [delivered_iff,encode_iff fit,generated_iff fit]

end OwfCommit.CircuitFeedforward

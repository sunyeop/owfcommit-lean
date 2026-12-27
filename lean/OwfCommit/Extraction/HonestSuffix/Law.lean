import OwfCommit.Extraction.HonestSuffix.Loop
import OwfCommit.Extraction.HonestSuffix.Tape

/-! A continuation sees the same ordered transcript after the adaptive
loop as after the native right-recursive honest suffix. -/
namespace OwfCommit.HonestSuffixLaw

open ClassicalInteraction InteractiveHashing NativeSenderOpening
open CHVWireOracle (Coordinate)
open MeasuredProgramPlan (Plan eval Bounded)
open ResponseSamplerLocal (map eval_bind eval_map)
open HeavyParentInstrument (Program)
open ResponseSamplerLink (Relation Live)
open ResponseSamplerEmbed (route pull_route pull_constant)
open EffectBound (pull pull_continueWith)
open HonestSuffixLoop (Stage State act emit run front halted)
open HonestSuffixTape (pack unpack unpack_pack)
open scoped Classical
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false

def Mix {d D : ℕ} (R : Relation d D) : Prop :=
  ∀ (c : ℕ) (E : Bits c → Operator d) (F : Bits c → Operator D),
    (∀ x, R (E x) (F x)) →
      R (∑ b, ((PMF.uniformOfFintype (Bits c)) b).toReal • E b)
        (∑ b, ((PMF.uniformOfFintype (Bits c)) b).toReal • F b)

theorem mix_eq {d : ℕ} : Mix (fun A B : Operator d => A = B) := by
  intro _ _ _ h
  rw [funext h]

variable {Q : Type} {p k : ℕ} (B : Stage Q p k)

def finish (m w : ℕ) : State Q → Option (PublicTranscript m w × Q) :=
  Option.map (fun a => (unpack m w a.1,a.2))

def program (m w pos : ℕ) (q : Q) :
    Plan (Option (PublicTranscript m w × Q)) (2^p) k :=
  map (run B m w pos (some ([],q))) (finish m w)

theorem bounded (m w pos : ℕ) (q : Q) (cap : w+m ≤ k)
    (size : ∀ i q row, Bounded (B i q row) 2) :
    Bounded (program B m w pos q) (m*3) :=
  HonestSuffixLoop.bounded B m w pos _ cap size

variable {C : Circuit} {guard : Transcript → Bool} {offset : ℕ} {R : Relation C.memory (2^p)}
    (f : Coordinate C → Q)
    (bit : ∀ i q row, Live R R (fun a => (a.1,f a.2)) (B i (f q) row) 2
      (CHVWireOracle.bit C guard offset i q row))
    (mix : Mix R)

include bit mix

theorem advance (m w pos : ℕ) (cap : w+m ≤ k) (q : Coordinate C) (s : Message)
    (E : Option (PublicTranscript m w × Coordinate C) → Operator C.memory)
    (F : State Q → Operator (2^p)) (nilE : E none = 0) (nilF : F none = 0)
    (h : ∀ t u, R (E (some (t,u))) (F (some (s ++ pack t,f u)))) :
    R (pull (CHVWireOracle.honest C guard offset m w pos q) E)
      (eval (run B m w pos (some (s,f q))) (m*3) [] F) := by
  induction m generalizing pos q s with
  | zero =>
    rw [CHVWireOracle.honest,pull_constant]
    change R (E (some ((),q))) (F (some (s,f q)))
    simpa only [pack,List.append_nil] using h () q
  | succ m ih =>
    rw [CHVWireOracle.honest,pull_continueWith,HonestSuffixCoins.native,front,act,
      show 3 = 1+2 by rfl,eval_bind,HonestSuffixCoins.law _ _ _ (by omega)]
    apply mix
    intro x
    rw [pull_continueWith,eval_map]
    apply bit pos q (encodeRow pos x)
    · exact (pull_constant _ E).trans nilE
    · exact (halted B m w (pos+1) F).trans nilF
    · rintro ⟨b,u⟩
      let add := Option.map (fun z : PublicTranscript m w × Coordinate C =>
        (show PublicTranscript (m+1) w from ((x,b),z.1),z.2))
      change R (pull (CHVWireOracle.honest C guard offset m w (pos+1) u) (E ∘ add))
        (eval (run B m w (pos+1) (some (s ++ (List.ofFn x ++ [b]),f u))) (m*3) [] F)
      refine ih (pos+1) (by omega) u _ _ nilE ?_
      intro t a
      change R (E (some (((x,b),t),a))) _
      simpa only [pack,List.append_assoc,List.singleton_append] using h ((x,b),t) a

theorem live (m w pos : ℕ) (cap : w+m ≤ k) (q : Coordinate C) :
    Live R R (fun a => (a.1,f a.2)) (program B m w pos (f q)) (m*3)
      (CHVWireOracle.honest C guard offset m w pos q) := by
  intro E F e g h
  rw [program,eval_map]
  apply advance B f bit mix m w pos cap q [] E _ e g
  intro t u
  simpa only [Function.comp_apply,finish,List.nil_append,Option.map_some,unpack_pack] using h (t,u)

end
end OwfCommit.HonestSuffixLaw

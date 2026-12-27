import OwfCommit.Circuits.GateLists.RoutingUniformShift
import OwfCommit.Circuits.Interactions.ExchangeBase
import OwfCommit.Simulation.VerifierInput.Block

/-!
# Uniform generation of a block exchange

Generate three CNOTs for each pair of wires. The loop receives a unary
offset and the original input. Its two addresses are computed by adding
that offset to the respective starts of the blocks.
-/
namespace OwfCommit.CircuitExchange

open WordAlgorithmCalc (Computes Fits)
open WordAlgorithmJoin (digits plus)
open WordAlgorithmRelease (literal)
open GateArithmeticTable (room lift index)
open VerifierInputList (Commands)
open GateStream (Block rawStep)
open VerifierInputBlock (Fields)
open GateStreamCodeCommands (one cons cnot flat)

set_option backward.isDefEq.respectTransparency false

theorem triple_uniform {X : Type} {r p : X → ℕ} {u : X → Message}
    (F : Fits r u) (i j : ∀ x, Fin (p x)) (ne : ∀ x, i x ≠ j x)
    (I : Computes r u (digits fun x => (i x).val))
    (J : Computes r u (digits fun x => (j x).val)) :
    Commands r u (fun x => (triple (i x) (j x) (ne x)).map rawStep) := by
  have forward := cnot F (f := fun _ => false) (literal F [false]) I J
  have backward := cnot F (f := fun _ => false) (literal F [false]) J I
  exact cons F forward (cons F backward (one F forward))

variable {X : Type} {r p a b l : X → ℕ} {u : X → Message}

/-- The gate codes themselves depend only on the two starts and the
number of pairs. The outer width is needed for the block header. -/
theorem addresses_uniform (F : Fits r u)
    (A : Computes r u (digits a)) (B : Computes r u (digits b))
    (L : Computes r u (digits l)) (left : ∀ x, a x + l x ≤ b x)
    (right : ∀ x, b x + l x ≤ p x) :
    Commands r u (fun x => (word (p x) (a x) (b x) (l x) (left x) (right x)).map rawStep) := by
  let low (x : X) := lo (p x) (a x) (b x) (l x) (left x) (right x)
  let high (x : X) := hi (p x) (a x) (b x) (l x) (left x) (right x)
  have sep (x : X) := apart (p x) (a x) (b x) (l x) (left x) (right x)
  simp only [word,List.map_flatMap]
  apply flat F L (f := fun x j => (triple (low x j) (high x j) (sep x j)).map rawStep)
  have h := room F L
  have n := index F L
  exact triple_uniform h (fun z => low z.1 z.2) (fun z => high z.1 z.2)
    (fun z => sep z.1 z.2) (plus h (lift F L A) n) (plus h (lift F L B) n)

def exchangeBlock (p a b l : ℕ) (left : a + l ≤ b) (right : b + l ≤ p) : Block :=
  ⟨p,word p a b l left right,[],[]⟩

theorem fields_uniform (F : Fits r u) (P : Computes r u (digits p))
    (A : Computes r u (digits a)) (B : Computes r u (digits b))
    (L : Computes r u (digits l)) (left : ∀ x, a x + l x ≤ b x)
    (right : ∀ x, b x + l x ≤ p x) :
    Fields r u (fun x => exchangeBlock (p x) (a x) (b x) (l x) (left x) (right x)) :=
  ⟨P,addresses_uniform F A B L left right,literal F [false],literal F [false]⟩

theorem uniform (F : Fits r u) (P : Computes r u (digits p))
    (A : Computes r u (digits a)) (B : Computes r u (digits b))
    (L : Computes r u (digits l)) (left : ∀ x, a x + l x ≤ b x)
    (right : ∀ x, b x + l x ≤ p x) :
    Commands r u (fun x => (word (p x) (a x) (b x) (l x) (left x) (right x)).map rawStep) :=
  (fields_uniform F P A B L left right).forward

end OwfCommit.CircuitExchange

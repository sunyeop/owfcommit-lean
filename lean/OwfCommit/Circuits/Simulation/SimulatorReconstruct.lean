import OwfCommit.Circuits.Simulation.SimulatorGraph

/-!
# Recovering the entire circuit family from two finite generators

No advice can be encoded in the dependent arrays of a simulator. Its
shape and mask can be reconstructed from its controller and the public
input, and the controller itself is determined by two finite programs.
-/
namespace OwfCommit.CircuitSimulatorDriver

open UniformWordMachine (Machine)
open WordAlgorithmFrame (leading leading_pack)
open VerifierInputField (after after_pack)
open CircuitGates (Circuit)
open CircuitSimulatorMask (request)
open CircuitBoolean (Layout)

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

theorem Decoder.generator_injective : Function.Injective Decoder.generator := by
  rintro ⟨L,M,F⟩ ⟨L',M',G⟩ eq
  change M = M' at eq
  subst M'
  have same : L = L' := by
    funext n
    apply Layout.encode_injective
    obtain ⟨u,e,h⟩ := F n
    obtain ⟨v,e',h'⟩ := G n
    obtain rfl := Option.some.inj (e.symm.trans e')
    exact h.symm.trans h'
  subst L'
  rfl

def Driver.program (D : Driver) : Machine × Machine :=
  (D.shape.generator,D.enable.generator)

theorem Driver.program_injective : Function.Injective Driver.program := by
  rintro ⟨p,q⟩ ⟨p',q'⟩ eq
  have a : p = p' := Decoder.generator_injective (congrArg Prod.fst eq)
  have b : q = q' := Decoder.generator_injective (congrArg Prod.snd eq)
  subst p' q'
  rfl

/-- At fixed width and depth, both the NAND layout lengths and the
quantum schedule charges are independent of the public input bits. -/
theorem Driver.charge_eq (D : Driver) {u v : Message} {p q : ℕ}
    (A : Circuit p) (B : Circuit q) (len : u.length = v.length)
    (w : p = q) (t : A.depth = B.depth) :
    D.charge u A = D.charge v B := by
  subst q
  obtain ⟨i,a⟩ := A
  obtain ⟨j,b⟩ := B
  change i = j at t
  subst j
  unfold Driver.charge Circuit.size Driver.sweepCost
  simp only [request,WordAlgorithmPair.pack_len,WordAlgorithmSlice.joinedLen,len]

def Driver.build (D : Driver) (w : Message) (q t : ℕ) : Circuit q where
  depth := t
  enabled i g b := (D.enable.run (request w i.val g b)).headD false

def Driver.reconstruct (D : Driver) (w : Message) : (q : ℕ) × Circuit q :=
  let s := D.shape.run w
  ⟨leading s,D.build w (leading s) (after s).length⟩

variable {X : Type} {D : Driver} {u : X → Message} {q : X → ℕ}
  {C : ∀ x, Circuit (q x)}

theorem Describes.reconstruct (H : Describes D u C) (x : X) :
    D.reconstruct (u x) = ⟨q x,C x⟩ := by
  unfold Driver.reconstruct
  rw [H.shape]
  dsimp only
  rw [leading_pack,after_pack,StackProgramUnary.ones,List.length_replicate]
  apply congrArg (Sigma.mk (β := Circuit) (q x))
  have h : (D.build (u x) (q x) (C x).depth).enabled = (C x).enabled := by
    funext i g b
    exact congrArg (fun t : Message => t.headD false) (H.enable x i (g,b))
  exact congrArg (Circuit.mk (C x).depth) h

end OwfCommit.CircuitSimulatorDriver

namespace OwfCommit.CircuitSimulator.Algorithm

open CircuitSimulatorDriver
open UniformWordMachine (Machine)
open GuessCircuitCost (Round)

def program (B : Algorithm) : Machine × Machine := B.driver.program

theorem reconstruct (B : Algorithm) (J : Round) :
    B.driver.reconstruct (publicInput J) = ⟨B.qubits J,B.array J⟩ :=
  B.uniform.reconstruct J

theorem time_fixed (B : Algorithm) (J K : Round) (h : extent J = extent K) :
    B.time J = B.time K := by
  obtain ⟨w,t⟩ := B.fixed J K h
  exact congrArg₂ Nat.add h (B.driver.charge_eq _ _ h w t)

theorem program_injective : Function.Injective program := by
  rintro ⟨w,C,D,p,_⟩ ⟨w',C',D',p',_⟩ eq
  have same : D = D' := Driver.program_injective eq
  subst D'
  have work : w = w' := by
    funext J
    have widths := congrArg Sigma.fst ((p.reconstruct J).symm.trans (p'.reconstruct J))
    exact Nat.add_left_cancel (Nat.add_right_cancel widths)
  subst w'
  have family : C = C' := by
    funext J
    exact eq_of_heq (Sigma.mk.inj ((p.reconstruct J).symm.trans (p'.reconstruct J))).2
  subst C'
  rfl

end OwfCommit.CircuitSimulator.Algorithm

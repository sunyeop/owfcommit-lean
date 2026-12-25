import V19ProbeProofUniform
import V19ProbeProofMatrix

/-! A common reversible predicate machine with an enable bit and a
selector. Both selector polarities are available. -/
namespace OwfCommit.V19ProbeProofEnable
open V19StackProofCode V19StackProofCompose V19UniformWordMachine
open V19RoutineProofCalc V19RoutineProofGrowth V19RoutineProofJoin
open V19RoutineProofFlush (fits_of_computes)
open V19RoutineProofSlice (joinWords)
open V19HonestProofBits (both neg)
open V19ProbeProofFields (words)
open V19ProbeProofUniform V19ProbeProofPhase V19ProbeProofMatrix
open V19EmitProofMoments (phase)
open V19CHVStartupWirePadding (padWord)
open SimulatorCost Matrix
open scoped Classical
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 550000
set_option backward.isDefEq.respectTransparency false

def packet (active : Bool) (z : Bool × Bool) (u : Word) :=
  joinWords [z.1] (joinWords [z.2] (joinWords [active] u))

def enable (active : Bool) (z : Bool × Bool) := z.1 && (z.2 == active)

theorem packet_length (active : Bool) (z : Bool × Bool) (u : Word) :
    (packet active z u).length = u.length + 9 := by
  simp only [packet,V19RoutineProofSlice.joinedLen,List.length_cons,List.length_nil]
  omega

theorem packet_inj (active : Bool) {a b : Bool × Bool} {u v : Word}
    (e : packet active a u = packet active b v) : a = b ∧ u = v := by
  unfold packet at e
  obtain ⟨i,t⟩ := join_inj (by simp) e
  obtain ⟨j,h⟩ := join_inj (by simp) t
  exact ⟨Prod.ext (List.cons.inj i).1 (List.cons.inj j).1,(join_inj rfl h).2⟩

structure Request (S : SignMachine) where
  input : Word
  sign : Bool
  ok : S.Reads input sign
  active : Bool
  z : Bool × Bool

def Controls (S T : SignMachine) :=
  ∀ (u : Word) (b : Bool), S.Reads u b → ∀ (active : Bool) (z : Bool × Bool),
    T.Reads (packet active z u) (enable active z && b)

theorem guarded (S : SignMachine) : ∃ T : SignMachine, Controls S T := by
  let u := fun x : Request S => packet x.active x.z x.input
  let r := span u
  have fit : Fits r u := self _
  have packed : Computes r u (fun x => joinWords [x.z.1]
      (joinWords [x.z.2] (joinWords [x.active] x.input))) := identity r u
  obtain ⟨B,L⟩ := words fit packed
  obtain ⟨K,R⟩ := words fit L
  obtain ⟨A,U⟩ := words fit R
  have f := fits_of_computes U fit
  have call : Computes r u (fun x => [x.sign]) :=
    U.seq (V19RoutineProofInvoke.computes S.machine f f (fun x => x.ok))
  have E : Computes r u (fun x => [enable x.active x.z]) := by
    apply (both fit B (neg fit (V19RoutineProofBit.xor fit K A))).output
    intro x
    unfold enable
    cases x.z.2 <;> cases x.active <;> rfl
  obtain ⟨T,t⟩ := V19ProbeProofUniform.machine u
    (fun x => enable x.active x.z && x.sign) (both fit E call)
  exact ⟨T,fun v b h a z => t ⟨v,b,h,a,z⟩⟩

variable {ι : Type} [DecidableEq ι]

def controlled (D : Matrix ι ι ℂ) (active : Bool) : Matrix (ι × (Bool × Bool)) (ι × (Bool × Bool)) ℂ :=
  Matrix.blockDiagonal (fun z => if enable active z then D else 1)

structure Diagonal (S : SignMachine) (m s : ℕ) (u : ι → Word)
    (label : ι → Fin (2^s)) (D : Matrix ι ι ℂ) : Prop where
  len : ∀ x, (u x).length = m
  inj : ∀ x y, u x = u y → label x = label y → x = y
  entries : ∃ sign : ι → Bool, (∀ x, S.Reads (u x) (sign x)) ∧
    ∀ x y, D x y = if x = y then (phase (sign x) : ℂ) else 0

variable {S T : SignMachine} {m s : ℕ} {u : ι → Word} {label : ι → Fin (2^s)}
    {D : Matrix ι ι ℂ}

theorem Diagonal.control (H : Diagonal S m s u label D) (C : Controls S T) (active : Bool) :
    Diagonal T (m+9) s (fun x => packet active x.2 (u x.1)) (fun x => label x.1)
      (controlled D active) := by
  obtain ⟨sign,reads,diag⟩ := H.entries
  refine ⟨fun x => (packet_length ..).trans (congrArg (· + 9) (H.len x.1)),?_,
    fun x => enable active x.2 && sign x.1,fun x => C _ _ (reads _) _ _,?_⟩
  · intro x y p l
    obtain ⟨a,b⟩ := packet_inj active p
    exact Prod.ext (H.inj _ _ b l) a
  · rintro ⟨i,a⟩ ⟨j,b⟩
    by_cases e : a = b
    · subst b
      by_cases t : i = j
      · subst j
        cases h : enable active a <;> simp [controlled,Matrix.blockDiagonal_apply,h,diag,phase]
      · cases h : enable active a <;> simp [controlled,Matrix.blockDiagonal_apply,h,diag,t]
    · simp [controlled,Matrix.blockDiagonal_apply,e]

theorem Diagonal.exact_action [Fintype ι] (H : Diagonal S m s u label D) :
    (embed S.machine m s u label)ᴴ * embed S.machine m s u label = 1 ∧
    run (padWord s (circuit S.machine m)) * embed S.machine m s u label =
      embed S.machine m s u label * D := by
  obtain ⟨sign,reads,diag⟩ := H.entries
  refine ⟨isometry S.machine m s u label H.len H.inj,
    action S.machine m s u label H.len sign ?_ D diag⟩
  intro x
  rw [← H.len x]
  exact reads x

end
end OwfCommit.V19ProbeProofEnable

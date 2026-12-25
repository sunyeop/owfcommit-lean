import V19SendProofUniform
import V19ResponderProofData

/-! The one-step sender interfaces remain computable on any accessible
controller input. The initial step returns the empty word. -/
namespace OwfCommit.V19SendProofServe

open ClassicalInteraction
open V19StackProofCode (Word)
open V19RoutineProofCalc V19RoutineProofJoin
open V19RoutineProofTrace (record)
open V19RoutineProofRelease (literal)
open V19UniformSender (Program)
open V19ResponderProofData (Serves)
open V19SendProofObserver (encode)
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

variable {X : Type} {r n j k : X → ℕ} {u c : X → Word} {t : X → Transcript}

theorem initial (A : Program) (_input : Fits r u) (N : Computes r u (digits n)) :
    Serves r u (fun x => V19SendProofPlan.initial A (n x) (k x))
      (fun _ => 1) (fun _ _ => []) where
  command a h D _ _ :=
    V19SendProofUniform.initial A h (n := fun i => n (a i)) D.fit (D.get N)
  output _ _ D _ _ := literal D.fit []

theorem send (A : Program) (_input : Fits r u)
    (N : Computes r u (digits n)) (K : Computes r u (digits k)) (J : Computes r u (digits j))
    (T : Computes r u (fun x => record (t x))) (C : Computes r u c) :
    Serves r u (fun x => V19SendProofPlan.send A (n x) (k x) (j x) (t x) (c x))
      (fun _ => 1) (fun _ => encode) where
  command a _ D _ _ :=
    (V19SendProofCode.send A (n := fun i => n (a i)) (j := fun i => j (a i))
      (t := fun i => t (a i)) D.fit (D.get N) (D.get J) (D.get T) (D.get C)).2.1
  output a h D H _ :=
    (V19SendProofUniform.send A h (n := fun i => n (a i)) (j := fun i => j (a i))
      (t := fun i => t (a i)) D.fit (D.get N) (D.get K) (D.get J) (D.get T) (D.get C) H.data).2

end OwfCommit.V19SendProofServe

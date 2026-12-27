import OwfCommit.Circuits.Printing.TraceCost

/-!
# Native verifier costs on repeated attempts

The private register can carry arbitrary quantum memory between attempts.
Each attempt is charged with a new circuit generator run on every active
query. The final bound grows linearly in the number of attempts.
-/
namespace OwfCommit.PrintedCircuit.Static.Verifier

open ArgumentReduction ClassicalInteraction HamiltonianProtocol MatrixGuess
open SequentialSoundness SequentialVerifier
open CircuitContinuation (programs)
open CircuitVerifierCost (calls)
open WordAlgorithmGrowth (Poly)
open scoped Classical

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 470000
set_option maxRecDepth 3200

open private OwfCommit.CompiledViews.sourceInstrument
  OwfCommit.CompiledViews.identityInstrument from OwfCommit.Simulation.CompiledViews

variable {K : ReductionModel} {R : Relation} (V : Verifier) (G : Panel V.circuit)
  (D : WitnessPreservingReduction K R) (P : BitProtocol)

def run (n : ℕ) (x w : Message) (d : ℕ) : Instrument Unit d :=
  match D.translate n x w with
  | none => OwfCommit.CompiledViews.identityInstrument d
  | some π => OwfCommit.CompiledViews.sourceInstrument x d
      (SequentialVerifier.sequence (List.ofFn (SampledHonest.realRound programs V.port P n
        (D.target n x).vertices (D.target n x).graph (orderedCycle π)
        (d * StatementRegister.width x))))

theorem run_eq (n : ℕ) (x w : Message) (d : ℕ) :
    V.run D P n x w d = V.adaptive.execute D P n x w d := by
  unfold run
  rw [port_eq]
  rfl

def trials (n : ℕ) (x : Message) (d : ℕ) (ws : List Message) :=
  SequentialVerifier.sequence (ws.map fun w => V.run D P n x w d)

def budget (n : ℕ) (x : Message) (d : ℕ) :=
  let t := V.adaptive.effort D P n x d
  t + t * V.reserve G t

theorem polynomial (p : Poly id P.rounds) :
    ∃ c k : ℕ, ∀ n x d, V.budget G D P n x d ≤ c * (n + x.length + Nat.clog 2 d + 1)^k := by
  obtain ⟨c,k,h⟩ := V.adaptive.effort_poly D P p
  let r := fun y : ℕ × Message × ℕ => y.1 + y.2.1.length + Nat.clog 2 y.2.2
  let t := fun y : ℕ × Message × ℕ => V.adaptive.effort D P y.1 y.2.1 y.2.2
  have e : Poly r t := ⟨c,k,fun y => h y.1 y.2.1 y.2.2⟩
  obtain ⟨a,b,z⟩ := e.add (e.mul ((V.reserve_poly G).compose (a := t) e))
  exact ⟨a,b,fun n x d => z (n,x,d)⟩

theorem single (n : ℕ) (x w : Message) (d : ℕ) :
    ∀ j, ∃ a t b, V.Trace G ((V.run D P n x w d).kraus () j) a t b ∧
      a ≤ calls P n (D.target n x).vertices ∧
      K.graphTime D.program n x + t + b ≤ V.budget G D P n x d := by
  rw [run_eq]
  intro j
  obtain ⟨a,t,f,k,l⟩ := V.adaptive.execution D P n x w d j
  obtain ⟨b,e,le⟩ := V.track G f
  have u := (Nat.le_add_left _ _).trans l
  exact ⟨a,t,b,e,k,Nat.add_le_add l (le.trans (Nat.mul_le_mul u (V.reserve_mono G u)))⟩

theorem attempts (n : ℕ) (x : Message) (d : ℕ) (ws : List Message) :
    ∀ j, ∃ a t b, V.Trace G ((V.trials D P n x d ws).kraus () j) a t b ∧
      a ≤ ws.length * calls P n (D.target n x).vertices ∧
      ws.length * K.graphTime D.program n x + t + b ≤ ws.length * V.budget G D P n x d := by
  induction ws with
  | nil =>
    intro j
    exact ⟨0,0,0,.idle d,Nat.zero_le _,by simp⟩
  | cons w ws ih =>
    intro j
    let B := V.run D P n x w d
    let I := V.trials D P n x d ws
    let ij : Fin (B.rank ()) × Fin (I.rank ()) := finProdFinEquiv.symm j
    obtain ⟨a,t,b,pl,bl,ql⟩ := V.single G D P n x w d ij.1
    obtain ⟨a',t',b',pr,br,qr⟩ := ih ij.2
    refine ⟨a+a',t+t',b+b',.mul pl pr,?_,?_⟩
    · rw [List.length_cons,Nat.succ_mul,Nat.add_comm]
      exact Nat.add_le_add br bl
    · rw [List.length_cons,Nat.succ_mul,Nat.succ_mul]
      omega

/--
Every branch of the repeated verifier experiment has a trace whose cost
grows at most linearly in the number of attempts and polynomially in the
security parameter, statement length and private dimension's bit length.
-/
def Cost : Prop :=
  ∃ c k : ℕ, ∀ (n : ℕ) (x : Message) (d : ℕ) (ws : List Message) j,
    ∃ a t b, V.Trace G ((V.trials D P n x d ws).kraus () j) a t b ∧
      a ≤ ws.length * calls P n (D.target n x).vertices ∧
      ws.length * K.graphTime D.program n x + t + b ≤
        ws.length * (c * (n + x.length + Nat.clog 2 d + 1)^k)

theorem cost (p : Poly id P.rounds) : V.Cost G D P := by
  obtain ⟨c,k,h⟩ := V.polynomial G D P p
  refine ⟨c,k,fun n x d ws j => ?_⟩
  obtain ⟨a,t,b,f,l,u⟩ := V.attempts G D P n x d ws j
  exact ⟨a,t,b,f,l,u.trans (Nat.mul_le_mul_left _ (h n x d))⟩

end
end OwfCommit.PrintedCircuit.Static.Verifier

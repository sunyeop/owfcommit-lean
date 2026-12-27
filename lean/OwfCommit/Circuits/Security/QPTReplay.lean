import OwfCommit.Circuits.GateLists.ClassicalXor
import OwfCommit.Circuits.Uniform.Canonical

/-!
# Coherent evaluation and replay with a supplied string length

One circuit family handles every schedule, even when the schedule
itself is not computable. Its input contains the actual count and the
honest tapes. The generator sees only the total input width. This is a
claim about replay, independent of the security question for schedules.
-/
namespace OwfCommit.UniformCircuitSecurity

open FrontierCircuit.Control (Static encode)
open CircuitClassical (data Correct XorOracle compile_xor law)
open UniformTuringMachine (Polynomial Runs)
open WordAlgorithmGrowth (Poly const self)
open WordAlgorithmPair (pack)
open StackProgramUnary (ones)
open CanonicalCircuit (OWF)
open ProtocolConstructionEndpoint (protocol)
open LengthBridge (publicInput publicInput_length publicWidth)
open CircuitHonest (Batch)
open Turing

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 780000
set_option maxRecDepth 2500

variable {d : ℕ → ℕ} {f : FunctionFamily d}

structure Implementation (F : Message → Message) where
  capacity : ℕ → ℕ
  block : Static (data capacity)
  correct : Correct F capacity block
  xor : XorOracle F capacity block
  generation : ℕ → ℕ
  time : Poly id generation
  writer : ∃ (Λ : Type) (_ : Inhabited Λ) (M : TM0.Machine (Option Bool) Λ),
    Finite Λ ∧ ∀ n, Runs M (ones n)
      (pack (data capacity n) (pack (block.extra n) (encode (block.code n)))) (generation n)

namespace Implementation

variable {F : Message → Message} (A : Implementation F)

theorem compile (h : Polynomial List.length id F) : Nonempty (Implementation F) := by
  obtain ⟨c,B,v,x⟩ := compile_xor _ h
  obtain ⟨Λ,I,M,fin,t,k,run⟩ := B.writer
  exact ⟨⟨c,B,v,x,fun n => t*(n+1)^k,⟨t,k,fun _ => le_rfl⟩,Λ,I,M,fin,run⟩⟩

def charge (n : ℕ) := A.generation n + A.block.size n + A.block.wires n

theorem cost : Poly id A.charge :=
  (A.time.add A.correct.polynomial).add (A.correct.polynomial.mono fun _ => Nat.le_add_right _ _)

def output (w : Message) : PMF Message := law A.block w.length w.get

theorem exact_output (w : Message) : A.output w = PMF.pure (F w) := by
  rw [output,A.correct.law_eq,List.ofFn_get]

end Implementation

def Evaluation (f : FunctionFamily d) : Prop :=
  ∃ (F : Message → Message) (A : Implementation F), Polynomial List.length id F ∧
    ∀ n x, F (List.ofFn x) = List.ofFn (f n x) ∧
      A.output (List.ofFn x) = PMF.pure (List.ofFn (f n x))

theorem evaluation_iff : Evaluation f ↔ CanonicalCircuit.Evaluated f := by
  constructor
  · rintro ⟨F,_,h,e⟩
    exact ⟨F,h,fun n x => (e n x).1⟩
  · rintro ⟨F,h,e⟩
    obtain ⟨A⟩ := Implementation.compile h
    exact ⟨F,A,h,fun n x => ⟨e n x,by rw [A.exact_output,e]⟩⟩

def Replay (P : BitProtocol) : Prop :=
  ∃ (F : Message → Message) (A : Implementation F), Polynomial List.length id F ∧
    (∀ m (z : Batch P m), F (publicInput z) = z.output ∧
      A.output (publicInput z) = PMF.pure z.output) ∧
    (∀ (m : ℕ → ℕ) (Y : Type) (p : PMF (Batch P m)) (keep : Batch P m → Y),
      (p.bind fun z => (A.output (publicInput z)).map fun w => (keep z,w)) =
        p.map fun z => (keep z,z.output)) ∧
    ∀ L, Poly id L → ∃ b, Poly id b ∧
      ∀ n l, l ≤ L n → A.charge (publicWidth P n l) ≤ b n

open private OwfCommit.LengthBridge.BatchNetwork.width_poly from OwfCommit.Strings.External.BridgeCircuit

theorem replay (h : OWF f) : Replay (protocol h.secure) := by
  obtain ⟨E⟩ := (FixedExecution.commitment h.secure).1
  obtain ⟨F,a,e⟩ := LengthBridge.public_direct E (StringCommitment.public_protocol h.secure).rounds
  have g := (UniformTuringMachine.nand_iff F).mpr a
  obtain ⟨A⟩ := Implementation.compile g
  refine ⟨F,A,g,fun m z => ⟨e m z,by rw [A.exact_output,e]⟩,?_,?_⟩
  · intro m Y p keep
    simp only [A.exact_output,e,PMF.pure_map]
    rfl
  · intro L poly
    have w := OwfCommit.LengthBridge.BatchNetwork.width_poly E poly
    obtain ⟨c,k,t⟩ := A.cost
    refine ⟨_,(const id c).mul ((w.add (const id 1)).pow k),fun n l le => ?_⟩
    apply (t _).trans
    have u : publicWidth (protocol h.secure) n l ≤ publicWidth (protocol h.secure) n (L n) := by
      unfold publicWidth
      gcongr
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.succ_le_succ u) _)

end
end OwfCommit.UniformCircuitSecurity

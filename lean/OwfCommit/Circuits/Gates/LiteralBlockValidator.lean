import OwfCommit.Circuits.Gates.LiteralGateLanguage
import OwfCommit.Machines.ReversibleTransducerStream

/-! Five states suffice at each possible declared width. Every transition
consumes at least one bit, and all address checks are performed at that
declared width before any widening of the data register. -/
namespace OwfCommit.LiteralBlockValidator

open ClassicalInteraction SimulatorCost FiniteGateSet GateStream
open LiteralGateLanguage (Edge Path)
open AdaptiveInstructionLayerDictionary (instructions instructions_complete)
open OpeningControlledGate (Word)

private abbrev E := Edge (Fin 5)

private def command {q : ℕ} (s : Step gates (2^q)) := true :: encodeStep (rawStep s)

private def loopEdges {q : ℕ} (s : Step gates (2^q)) : List E :=
  [⟨1,1,command s⟩,⟨2,2,command s⟩,⟨3,3,command s⟩]

def edges (q : ℕ) : List E :=
  [⟨0,1,unary q⟩,⟨1,2,[false]⟩,⟨2,3,[false]⟩,⟨3,4,[false]⟩] ++ (instructions q).flatMap loopEdges

private def program {q : ℕ} (s : Word q) := encodeWord (s.map rawStep)

private def loops {q : ℕ} (u : Fin 5) (s : Step gates (2^q)) : E := ⟨u,u,command s⟩

private theorem word_path {q : ℕ} (u v : Fin 5) (stop : (⟨u,v,[false]⟩ : E) ∈ edges q)
    (loop : ∀ s : Step gates (2^q), loops u s ∈ edges q) (w : Word q) : Path (edges q) u v (program w) := by
  induction w with
  | nil => exact .cons stop (.nil v)
  | cons s w ih => exact .cons (loop s) ih

private theorem loop_member {q : ℕ} (u : Fin 5) (active : u=1 ∨ u=2 ∨ u=3) (s : Step gates (2^q)) :
    loops u s ∈ edges q := by
  apply List.mem_append_right
  apply List.mem_flatMap.mpr
  refine ⟨s,instructions_complete s,?_⟩
  rcases active with rfl | rfl | rfl <;> simp [loops,loopEdges]

theorem encoded_path (b : Block) : Path (edges b.qubits) 0 4 (encode b) := by
  let q := b.qubits
  have header : (⟨0,1,unary q⟩ : E) ∈ edges q := by simp [edges]
  have forward := word_path 1 2 (q := q) (by simp [edges]) (loop_member 1 (Or.inl rfl)) b.forward
  have mid := word_path 2 3 (q := q) (by simp [edges]) (loop_member 2 (Or.inr (Or.inl rfl))) b.matchPhase
  have last := word_path 3 4 (q := q) (by simp [edges]) (loop_member 3 (Or.inr (Or.inr rfl))) b.zeroPhase
  simpa only [q,encode,encodeRaw,Block.raw,program,List.append_assoc] using
    Path.cons header (forward.append (mid.append last))

private def suffix (q : ℕ) (v : Fin 5) (bytes : Message) : Prop :=
  match v.val with
  | 0 => ∃ f m z : Word q, bytes = unary q ++ (program f ++ (program m ++ program z))
  | 1 => ∃ f m z : Word q, bytes = program f ++ (program m ++ program z)
  | 2 => ∃ m z : Word q, bytes = program m ++ program z
  | 3 => ∃ z : Word q, bytes = program z
  | _ => bytes = []

private theorem extend {q : ℕ} {e : E} {rest : Message} (inside : e ∈ edges q)
    (tail : suffix q e.target rest) : suffix q e.source (e.label ++ rest) := by
  simp only [edges,List.mem_append,List.mem_cons,List.not_mem_nil,or_false,List.mem_flatMap] at inside
  rcases inside with (rfl|rfl|rfl|rfl) | ⟨s,_,member⟩
  · obtain ⟨f,m,z,rfl⟩ := tail
    exact ⟨f,m,z,rfl⟩
  · obtain ⟨m,z,rfl⟩ := tail
    exact ⟨[],m,z,rfl⟩
  · obtain ⟨z,rfl⟩ := tail
    exact ⟨[],z,rfl⟩
  · exact ⟨[],by rw [show rest = [] from tail]; rfl⟩
  · simp only [loopEdges,List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl|rfl|rfl
    · obtain ⟨f,m,z,rfl⟩ := tail
      exact ⟨s::f,m,z,by simp [program,command,encodeWord,List.append_assoc]⟩
    · obtain ⟨m,z,rfl⟩ := tail
      exact ⟨s::m,z,by simp [program,command,encodeWord,List.append_assoc]⟩
    · obtain ⟨z,rfl⟩ := tail
      exact ⟨s::z,by simp [program,command,encodeWord]⟩

theorem path_iff {q : ℕ} {input : Message} :
    Path (edges q) 0 4 input ↔ ∃ b : Block, GateStream.decode input = some b ∧ b.qubits = q := by
  constructor
  · intro path
    have general {u v : Fin 5} {raw : Message} (p : Path (edges q) u v raw) :
        v=4 → suffix q u raw := by
      induction p with
      | nil => rintro rfl; rfl
      | cons inside _ ih => exact fun e => extend inside (ih e)
    obtain ⟨f,m,z,h⟩ := general path rfl
    let b : Block := ⟨q,f,m,z⟩
    refine ⟨b,CanonicalGateStream.decode_iff.mpr ?_,rfl⟩
    simpa only [b,encode,Block.raw,encodeRaw,program,List.append_assoc] using h
  · rintro ⟨b,ok,rfl⟩
    rw [CanonicalGateStream.encode_of_decode ok]
    exact encoded_path b

theorem count (q : ℕ) : (edges q).length ≤ 4+3*(2*(3*q+q*q+q*(q*q))) := by
  have length (l : List (Step gates (2^q))) : (l.flatMap loopEdges).length = 3*l.length := by
    induction l with
    | nil => rfl
    | cons s rest ih => simp [loopEdges,List.flatMap_cons,ih,Nat.mul_add]
  simp only [edges,List.length_append,List.length_cons,List.length_nil,length]
  have := AdaptiveInstructionLayerDictionary.instructions_length q
  omega

theorem label_bounds {q : ℕ} {e : E} (inside : e ∈ edges q) :
    0 < e.label.length ∧ e.label.length ≤ 5+3*q := by
  simp only [edges,List.mem_append,List.mem_cons,List.not_mem_nil,or_false,List.mem_flatMap] at inside
  rcases inside with (rfl|rfl|rfl|rfl) | ⟨s,_,member⟩
  · simp [unary]; omega
  · simp; omega
  · simp; omega
  · simp; omega
  · have size := ReversibleTransducerStream.encodeStep_length_le s
    simp only [loopEdges,List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl|rfl|rfl <;> simp [command] <;> omega

theorem target_ne_start {q : ℕ} {e : E} (inside : e ∈ edges q) : e.target ≠ 0 := by
  simp only [edges,List.mem_append,List.mem_cons,List.not_mem_nil,or_false,List.mem_flatMap] at inside
  rcases inside with (rfl|rfl|rfl|rfl) | ⟨s,_,member⟩
  · exact of_decide_eq_true rfl
  · exact of_decide_eq_true rfl
  · exact of_decide_eq_true rfl
  · exact of_decide_eq_true rfl
  · simp only [loopEdges,List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl|rfl|rfl <;> exact of_decide_eq_true rfl

end OwfCommit.LiteralBlockValidator

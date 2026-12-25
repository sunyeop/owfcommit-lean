import V19ReversibleTransducerSchedule
import V19CircuitProofLogic
import V19PhaseProofBits

/-! A bit-level description of the complete compiler, including reverse execution and all terminators. -/
namespace OwfCommit.V19CircuitProofSchedule

open V19FiniteGateSet V19PhaseProofBits V19GateStream
open V19ReversibleTransducerSchedule (Network size)
open V19CircuitProofLogic
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

open private OwfCommit.V19ReversibleTransducerSchedule.firstLayout
  OwfCommit.V19ReversibleTransducerSchedule.lastLayout
  OwfCommit.V19ReversibleTransducerSchedule.roundLayout
  OwfCommit.V19ReversibleTransducerSchedule.rounds
  OwfCommit.V19ReversibleTransducerSchedule.body
  OwfCommit.V19ReversibleTransducerSchedule.reverseWord from V19ReversibleTransducerSchedule

variable {m d k : ℕ}

def Arity (N : Network m d k) :=
  (∀ j t, t ∈ N.initial j → t.literals.length ≤ 4) ∧
  (∀ j t, t ∈ N.advance j → t.literals.length ≤ 4) ∧
  (∀ j t, t ∈ N.result j → t.literals.length ≤ 4)

def outputBase (m d fuel : ℕ) := m+(fuel+1)*d

def spare (m d k fuel : ℕ) := outputBase m d fuel+k

def start (N : Network m d k) (fuel : ℕ) :=
  layer 0 m (spare m d k fuel) N.initial

def step (N : Network m d k) (fuel i : ℕ) :=
  layer (m+i*d) (m+(i+1)*d) (spare m d k fuel) N.advance

def steps (N : Network m d k) (fuel t : ℕ) :=
  (List.finRange t).flatMap fun i => step N fuel i.val

def history (N : Network m d k) (fuel : ℕ) := start N fuel ++ steps N fuel fuel

def result (N : Network m d k) (fuel : ℕ) :=
  layer (m+fuel*d) (outputBase m d fuel) (spare m d k fuel) N.result

theorem prior (N : Network m d k) (arity : Arity N) (fuel t : ℕ) (ht : t ≤ fuel) :
    (OwfCommit.V19ReversibleTransducerSchedule.rounds N fuel t ht).map rawStep = (steps N fuel t).map direct := by
  induction t with
  | zero => simp [OwfCommit.V19ReversibleTransducerSchedule.rounds,steps]
  | succ t ih =>
    have eq : steps N fuel (t+1) = steps N fuel t ++ step N fuel t := by
      rw [steps,List.finRange_succ_last,List.flatMap_append,List.flatMap_map,List.flatMap_singleton]
      rfl
    rw [OwfCommit.V19ReversibleTransducerSchedule.rounds,List.map_append,ih (by omega),eq,List.map_append]
    congr 1
    exact exact_layer (OwfCommit.V19ReversibleTransducerSchedule.roundLayout m d k fuel ⟨t,ht⟩) (m+t*d)
      (m+(t+1)*d) (spare m d k fuel) (fun _ => rfl) (fun _ => rfl) rfl N.advance arity.2.1

theorem prefix_eq (N : Network m d k) (arity : Arity N) (fuel : ℕ) :
    (OwfCommit.V19ReversibleTransducerSchedule.body N fuel fuel le_rfl).map rawStep = (history N fuel).map direct := by
  rw [OwfCommit.V19ReversibleTransducerSchedule.body,List.map_append,prior N arity,history,List.map_append]
  congr 1
  apply exact_layer (OwfCommit.V19ReversibleTransducerSchedule.firstLayout m d k fuel) 0 m (spare m d k fuel) _ _ rfl N.initial arity.1
  · intro i
    change i.val = 0+i.val
    omega
  · intro j
    change m+0*d+j.val = m+j.val
    simp

theorem suffix_eq (N : Network m d k) (arity : Arity N) (fuel : ℕ) :
    (V19ReversibleTransducerLogic.word (OwfCommit.V19ReversibleTransducerSchedule.lastLayout m d k fuel) N.result).map rawStep =
    (result N fuel).map direct :=
  exact_layer (OwfCommit.V19ReversibleTransducerSchedule.lastLayout m d k fuel) (m+fuel*d) (outputBase m d fuel)
    (spare m d k fuel) (fun _ => rfl) (fun _ => rfl) rfl N.result arity.2.2

def inverse (g : Raw) : RawStep := ⟨g,true⟩

theorem adjoint {q : ℕ} (w : V19OpeningControlledGate.Word q) (l : List Raw)
    (h : w.map rawStep = l.map direct) :
    (OwfCommit.V19ReversibleTransducerSchedule.reverseWord w).map rawStep = l.reverse.map inverse := by
  have e := congrArg (fun a : List RawStep =>
    a.reverse.map (fun g => (⟨g.gate,!g.inverse⟩ : RawStep))) h
  simp only [← List.map_reverse,List.map_map] at e
  simp only [OwfCommit.V19ReversibleTransducerSchedule.reverseWord,List.map_map]
  exact e

theorem exact_compile (N : Network m d k) (arity : Arity N) (fuel : ℕ) :
    (V19ReversibleTransducerSchedule.compile N fuel).map rawStep =
    (history N fuel).map direct ++ (result N fuel).map direct ++
    (history N fuel).reverse.map inverse := by
  unfold V19ReversibleTransducerSchedule.compile
  rw [List.map_append,List.map_append,adjoint _ _ (prefix_eq N arity fuel),
    prefix_eq N arity fuel,suffix_eq N arity fuel]

def block (N : Network m d k) (fuel : ℕ) : Block :=
  ⟨size m d k fuel,V19ReversibleTransducerSchedule.compile N fuel,[],[]⟩

theorem encoding (N : Network m d k) (arity : Arity N) (fuel : ℕ) :
    encode (block N fuel) =
    unary (size m d k fuel) ++ traceBits false (history N fuel) ++
    traceBits false (result N fuel) ++ traceBits true (history N fuel) ++ [false,false,false] := by
  simp only [encode,encodeRaw,Block.raw,block,exact_compile N arity,encode_flat,List.flatMap_append,
    List.flatMap_map,List.map_nil,List.flatMap_nil,List.nil_append,List.append_assoc]
  rfl

end OwfCommit.V19CircuitProofSchedule

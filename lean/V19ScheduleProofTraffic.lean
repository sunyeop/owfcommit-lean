import V19ScheduleProofObserve
import V19QueryProofSize

/-! Bounds hold for arbitrary strings in every padded slot. Valid prefixes
have a bounded sender input, invalid prefixes elicit the empty message, and
each reply fits the original observer clock. -/
namespace OwfCommit.V19ScheduleProofTraffic

open ClassicalInteraction GuessCircuitCost HamiltonianProtocol MatrixGuess
open V19StackProofCode V19StackProofUnary V19StackProofCompose
open V19RoutineProofCalc V19RoutineProofGrowth V19RoutineProofFlush V19RoutineProofRelease
open V19RoutineProofJoin V19RoutineProofMul V19RoutineProofSub V19RoutineProofChoose
open V19RoutineProofLoop V19RoutineProofPair V19RoutineProofSlice V19RoutineProofCompare
open V19RoutineProofTable V19RoutineProofBit
open V19CircuitProofPacket (cat)
open V19HonestProofBits (len)
open V19RoutineProofPredicate (Checks branch natEq natLt iteWord transfer)
open V19RoutineProofSum (numEq)
open V19RoutineProofEqual (words)
open V19RoutineProofScan (wrap project)
open V19RoutineProofSequence (serial Data)
open V19RoutineProofTrace (record)
open V19RoutineProofFind (Found tag present recover)
open V19HonestProofCases (Bit byTest casesOf defaultCase flag)
open V19AdaptiveVerifierProgram (History request Program challengeBit)
open V19AdaptiveVerifierQuery (Phase Query)
open V19DecodeProofEndpoint (loaded observed)
open V19DecodeProofLoad (Description gatesOf)
open V19DecodeProofList (Commands)
open V19DecodeProofReport (save)
open V19FiniteGateSet (basis)
open V19ScheduleProofPlan (Plan pad bytes)
open V19ScheduleProofControl
open V19QueryProofWire (phase)
open V19QueryProofHistory (Stored)
open V19PublicKey (Index)
open V19IndexedWireHash (Code)
open V19FairTapeMachine (WidthCode)
open V19DrawProofBits (width)
open GraphWire (frame)
open scoped Classical

noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
set_option maxRecDepth 2400
attribute [local irreducible] V19Grid.schedule

structure Small (U B L : ℕ) (t : Transcript) : Prop where
  length : t.length ≤ L
  widths : ∀ p, p ∈ t → p.1.length ≤ U ∧ p.2.length ≤ B

structure Table {h : ℕ} (U B L : ℕ) (H : History h) : Prop where
  small : ∀ e, Small U B L (H.commitments e)
  failure : ∀ i m, H.stopped = some (i,m) → i < entries h ∧ m.length ≤ U

structure Within {J : Round} (U B L : ℕ) (s : State J) : Prop where
  cursor : s.cursor ≤ entries J.h + 2
  saved : Table U B L s.saved
  current : Small U B L s.current

variable {P : BitProtocol} {J : Round} {U B L : ℕ}

theorem empty : Small U B L [] := ⟨Nat.zero_le _,by simp⟩

theorem initial : Within U B L (start J) :=
  ⟨Nat.zero_le _,⟨fun _ => empty,by simp [start,History.start]⟩,empty⟩

theorem Table.update {h : ℕ} {H : History h} (S : Table U B L H)
    (i : Fin (entries h)) {t : Transcript} (T : Small U B L t) (o : Option Message)
    (width : ∀ m, o = some m → m.length ≤ U) :
    Table U B L (H.advance i (t,o)) := by
  constructor
  · intro e
    by_cases eq : e = (edgeOrder h).get i
    · rw [eq,History.advance_commitment]
      exact T
    · simp only [History.advance,Function.update_of_ne eq]
      exact S.small e
  · intro j m
    simp only [History.advance]
    cases stop : H.stopped with
    | some z => exact fun eq => S.failure j m (stop.trans eq)
    | none =>
      cases o with
      | none => simp
      | some v =>
        intro eq
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj eq)
        exact ⟨i.isLt,width v rfl⟩

def Guard (P : BitProtocol) (n U : ℕ) := ∀ b s (t : Transcript), t.length ≤ P.rounds n → (P.send n b s t).length ≤ U

def budget (A : Program) (J : Round) := (V19UniformSender.observer A).fuel J.size

theorem reply_bound (A : Program) (H : History J.h) (ph : Option Phase)
    (b : Bits (slot A J)) {m c : Message}
    (ok : report A H ph b = some (m,c)) : m.length ≤ budget A J := by
  cases ph with
  | none => contradiction
  | some ph =>
    simp only [report,Option.bind_some,V19ScheduleProofControl.read] at ok
    cases w : loaded A (request J H ph) with
    | none => simp [w] at ok
    | some W =>
      rw [w,Option.bind_some] at ok
      have h := V19AdaptiveVerifierProgram.report_width _ _ _ _ ok
      simpa only [V19AdaptiveVerifierProgram.bound,V19InputSizedVerifier.observer_fuel,budget,request] using h

theorem preserve (A : Program) (D : Draw P J) (h : Guard P J.n U)
    (s : State J) (Q : Within U (budget A J) (P.rounds J.n) s) (b : Bits (slot A J)) :
    Within U (budget A J) (P.rounds J.n) (next A D s b) := by
  have obs := @reply_bound J A s.saved (command D s).phase b
  dsimp only [next]
  generalize report A s.saved (command D s).phase b = o at obs ⊢
  simp only [command]
  split
  · rename_i hi
    let i : Fin (entries J.h) := ⟨s.cursor,hi⟩
    have m := h (D.bit i) (D.tape i) s.current Q.current.length
    split
    · rename_i live
      rcases o with _ | ⟨v,c⟩
      · exact ⟨by simp [receive],Q.saved.update i Q.current (some (D.incoming i s.current)) (by
          intro z e
          rw [← Option.some.inj e]
          exact m),empty⟩
      · refine ⟨Q.cursor,Q.saved,⟨?_,?_⟩⟩
        · simp only [receive,List.length_append,List.length_cons,List.length_nil]
          omega
        · intro p hp
          simp only [receive,List.mem_append,List.mem_singleton] at hp
          rcases hp with hp|rfl
          · exact Q.current.widths p hp
          · exact ⟨m,obs rfl⟩
    · exact ⟨by dsimp only; omega,Q.saved.update i Q.current _ (by simp),empty⟩
  · split
    · exact ⟨by simp,Q.saved,empty⟩
    · split
      · exact ⟨le_rfl,Q.saved,empty⟩
      · exact Q

theorem history (A : Program) (D : Draw P J) (h : Guard P J.n U)
    (hist : List (Bits (slot A J))) :
    Within U (budget A J) (P.rounds J.n) (replay A D hist) := by
  induction hist using List.reverseRecOn with
  | nil => exact initial
  | append_singleton l b ih =>
    rw [replay_append]
    exact preserve A D h _ ih b

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} {I : Index F} {f : FunctionFamily d}

theorem guard (hf : IsPostQuantumOWF (V19FairTapeMachine.original V19UniformInverter.backend d) f)
    (C : Code I) (W : WidthCode d) :
    ∃ U : ℕ → ℕ, Poly id U ∧ ∀ n, Guard (V19PublicTheorem.protocol I.wire f) n (U n) := by
  obtain ⟨E,L⟩ := V19HonestProofEndpoint.live hf C W
  refine ⟨_,V19HonestProofRuntime.poly_allowance E.scale E.code,?_⟩
  intro n b s t ht
  cases h : (V19Abort.rule I.wire f).valid n t with
  | true =>
    exact (V19HonestProofRuntime.send E.scale E.code n t b s (L n t h ht).1).2
  | false =>
    change (if (V19Abort.rule I.wire f).valid n t then _ else ([] : Message)).length ≤ _
    rw [h]
    exact Nat.zero_le _

end
end OwfCommit.V19ScheduleProofTraffic

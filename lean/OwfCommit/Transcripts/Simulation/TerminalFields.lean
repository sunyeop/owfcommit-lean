import OwfCommit.Transcripts.Simulation.TerminalRows
import OwfCommit.Circuits.Participants.RoundSize

/-!
# A polynomial routine for the complete final query

The only decoded binary counts are the number of vertices, the lengths
of table rows and the optional stopped edge index. The graph matrix
bounds the first, the row bytes bound the second, and the well-indexed
terminal condition bounds the third. The private dimension is skipped.
-/
namespace OwfCommit.TranscriptBridge.Terminal.Code
open ClassicalInteraction TranscriptBuffer MatrixGuess
open StackProgramCode (Word)
open WordAlgorithmCalc WordAlgorithmGrowth
open WordAlgorithmJoin (digits size number)
open WordAlgorithmFlush (fits_of_computes)
open WordAlgorithmRelease (literal)
open ArgumentImplementationFields (natural prefixOf pastVector)
open NPRowCodec (encodeNat encodeTranscript)
open RoundInputCodeBinary (number_of_repr)
open GateArithmeticPacket (cat)
open WordAlgorithmPredicate (Checks branch iteWord transfer)
open WordAlgorithmEqual (words)
open WordAlgorithmSlice (drop take)
open WordAlgorithmScan (project)
open WordAlgorithmFrame (value)
open AdaptiveVerifierQuery (Query Phase)
open AdaptiveVerifierProgram (History)
open VerifierQueryHistory (stopped)
open VerifierQueryWire (phase)
open GraphWire (encodeVector frame)

open private OwfCommit.GraphWire.edgeVector from OwfCommit.Arguments.Graph.GraphWire
open private OwfCommit.CircuitRoundSize.skip_phase from OwfCommit.Circuits.Participants.RoundSize

set_option maxHeartbeats 730000
set_option maxRecDepth 3100
set_option backward.isDefEq.respectTransparency false

variable {X : Type} {r h : X → ℕ} {u y : X → Word} {o : X → Option (ℕ × Message)}
  {p : X → Phase} {q : X → Query}

private theorem empty (F : Fits r u) (S : Computes r u (fun x => stopped (o x))) :
    Checks r u (fun x => o x = none) := by
  apply transfer (words F S (literal F [false]))
  intro x
  rcases o x with _ | ⟨i,w⟩
  · exact iff_of_true rfl rfl
  · change true :: _ = [false] ↔ some (i,w) = none
    simp

private theorem stop_bytes (F : Fits r u)
    (S : Computes r u (fun x => stopped (o x))) (bound : Poly r (fun x => entries (h x)))
    (safe : ∀ x, Limited (h x) (o x)) :
    Computes r u (fun x => encode (stop (o x))) := by
  apply branch F (empty F S)
  · let j := Subtype.val (p := fun x => o x = none)
    apply (literal (Poly.restrict F j) []).output
    intro x
    change [] = encode (stop (o (j x)))
    rw [show o (j x) = none from x.property]
    rfl
  · let Y := {x // o x ≠ none}
    let j : Y → X := Subtype.val
    have somePair (x : Y) : ∃ v, o (j x) = some v :=
      Option.ne_none_iff_exists'.mp x.property
    choose v eq using somePair
    have G := Poly.restrict F j
    have idx : Poly (fun x : Y => r (j x)) (fun x => (v x).1) :=
      (bound.restrict j).mono (fun x => (safe _ _ _ (eq x)).le)
    have T : Computes (fun x : Y => r (j x)) (fun x => u (j x))
        (fun x => encodeNat (v x).1 ++ (frame (v x).2 ++ [])) := by
      apply (drop G (S.restrict j) (number G 1)).output
      intro x
      rw [eq,List.append_nil]
      rfl
    obtain ⟨I,B⟩ := natural G T
    have D := number_of_repr G I idx
    have A := (project G B).1
    have packetCode : TranscriptBuffer.Program.Ready _ _
        (fun x : Y => fields (.exchange (v x).1 (v x).2 none)) :=
      ⟨literal G [false,false,false],D,A,literal G []⟩
    apply (packetCode.encode G).output
    intro x
    change _ = encode (stop (o (j x)))
    rw [show o (j x) = some (v x) from eq x]
    exact (List.append_nil _).symm

private theorem challenge (F : Fits r u) (Y : Computes r u y) :
    Computes r u (fun x => packet (.challenge (y x).head?)) := by
  have first := take F Y (number F 1)
  have yes := words F first (literal F [true])
  have no := words F first (literal F [false])
  apply (iteWord F yes (literal F (packet (.challenge (some true))))
    (iteWord F no (literal F (packet (.challenge (some false))))
      (literal F (packet (.challenge none))))).output
  intro x
  cases y x with
  | nil => rfl
  | cons b _ => cases b <;> rfl

private theorem delivered (F : Fits r u) (Y : Computes r u y) :
    Computes r u (fun x => encode [.challenge (y x).head?,.deliver (y x)]) := by
  have R : TranscriptBuffer.Program.Ready _ _ (fun x => fields (.deliver (y x))) :=
    ⟨literal F [true,false,true],literal F [],Y,literal F []⟩
  exact (cat F (challenge F Y) (R.encode F)).output (fun _ => by
    rw [encode_cons,encode_cons,encode_nil,List.append_nil]
    rfl)

private def last (s : Option (ℕ × Message)) : Phase → List Event
  | .abort => if s.isSome then [.abort] else [.challenge none,.abort]
  | .deliver w => [.challenge w.head?,.deliver w]
  | _ => []

private theorem last_bytes (F : Fits r u) (S : Computes r u (fun x => stopped (o x)))
    (P : Computes r u (fun x => phase (p x)))
    (final : ∀ x, p x = .abort ∨ ∃ w, p x = .deliver w) :
    Computes r u (fun x => encode (last (o x) (p x))) := by
  have tag := words F P (literal F [true,true])
  have abort := iteWord F (empty F S) (literal F (encode [.challenge none,.abort]))
    (literal F (encode [.abort]))
  have Y := (WordAlgorithmScan.read F (drop F P (number F 2))).1
  apply (iteWord F tag abort (delivered F Y)).output
  intro x
  rcases final x with e | ⟨w,e⟩
  · rw [e]
    cases o x <;> rfl
  · rw [e]
    have bit : phase (.deliver w) ≠ [true,true] := by
      change true :: false :: frame w ≠ [true,true]
      simp
    rw [ite_eq_right bit]
    have eq : value ((phase (.deliver w)).drop 2) = w := by
      change value (frame w) = w
      exact (congrArg value (List.append_nil _).symm).trans (WordAlgorithmScan.left w [])
    rw [eq]
    rfl

private theorem vertices (F : Fits r u)
    (R : Computes r u (fun x => RoundInput.input (q x).round)) :
    Computes r u (digits fun x => (q x).round.h) := by
  have B : Poly r (fun x => (q x).round.h) := (fits_of_computes R F).mono (by
    intro x
    change (q x).round.h ≤ (RoundInput.input (q x).round).length
    rw [RoundInput.input_length]
    exact (Nat.le_mul_self _).trans (Nat.le_add_left ..))
  simp only [RoundInput.input] at R
  exact number_of_repr F (natural F (natural F R).2).1 B

private theorem combine (q : Query) :
    encode (read q) = (encode ((List.finRange (entries q.round.h)).flatMap
      (fun i => exchanges i.val ((OwfCommit.GraphWire.edgeVector q.history) i))) ++
      encode (stop q.stopped)) ++ encode (last q.stopped q.phase) := by
  unfold read
  cases q.phase <;> simp only [events,history,encode_append,last] <;> rfl

theorem convert (F : Fits r u) (Z : Computes r u (fun x => (q x).encode))
    (final : ∀ x, Final (q x)) :
    Computes r u (fun x => encode (read (q x))) := by
  let table := fun x => OwfCommit.GraphWire.edgeVector (q x).history
  let tail := fun x => stopped (q x).stopped
  let rest := fun x =>
    frame (RoundInput.input (q x).round) ++ (encodeVector encodeTranscript (table x) ++ tail x)
  have E : Computes r u (fun x => phase (q x).phase ++ rest x) := Z
  have V : Computes r u rest :=
    OwfCommit.CircuitRoundSize.skip_phase (p := fun x => (q x).phase) F E
  have P := prefixOf F E V
  obtain ⟨R,T⟩ := project (v := fun x => RoundInput.input (q x).round)
    (w := fun x => encodeVector encodeTranscript (table x) ++ tail x) F V
  have N := VerifierQueryBinary.count F (vertices (q := q) F R)
  have C := rows (v := table) F N T
  have S := pastVector (a := table) F N T
  have O := stop_bytes (o := fun x => (q x).stopped) (h := fun x => (q x).round.h) F S
    (size F N) (fun x => (final x).1)
  have L := last_bytes (o := fun x => (q x).stopped) (p := fun x => (q x).phase)
    F S P (fun x => (final x).2)
  exact (cat F (cat F C O) L).output fun x => (combine (q x)).symm

end OwfCommit.TranscriptBridge.Terminal.Code

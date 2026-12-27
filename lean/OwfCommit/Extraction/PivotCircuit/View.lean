import OwfCommit.Simulation.Coherent.Machine
import OwfCommit.Extraction.PivotCircuit.Plan
import OwfCommit.Protocol.HonestImplementation.Stop

/-! Parse the fixed classical input to a pivot step. During cleanup the
fresh slot can be nonempty, so the unary clock determines the operation. -/
namespace OwfCommit.PivotCircuitView

open ClassicalInteraction
open StackProgramCode (Word)
open StackProgramUnary StackProgramCompose
open WordAlgorithmCalc WordAlgorithmGrowth WordAlgorithmJoin
open WordAlgorithmFlush (fits_of_computes)
open WordAlgorithmPair (pack pair pack_len)
open WordAlgorithmScan (wrap project)
open WordAlgorithmTrace (record)
open GateArithmeticPacket (cat)
open RoundSchedulePlan (bytes bytes_length)
open CoherentSimulationShape (Setup reads input input_length clock clock_length zeroes)
open CoherentSimulationPad (zeros)
open SenderMachine (Program width)
open PivotCircuitPlan (config)
open WordAlgorithmHistory (History)
open scoped Classical
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 950000
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 2200

structure Fields where
  n : ℕ
  offset : ℕ
  pos : ℕ
  w : ℕ
  t : Transcript
  ctrl : Message

variable (A : Program) (f : Fields)

abbrev cap := A.gates.fuel f.n
abbrev mem := width A f.n

def info := pack f.n (pack f.offset (pack f.pos (pack f.w (pack (mem A f)
  (pack (cap A f) (GraphWire.frame (record f.t) ++ f.ctrl))))))

def header := GraphWire.frame (info A f)

def setup := config (mem A f) (cap A f) f.w (header A f)

section Coding

variable {X : Type} {r n : X → ℕ} {u l : X → Word}

theorem unpair (h : Fits r u) (L : Computes r u (pair n l)) :
    Computes r u (digits n) ∧ Computes r u l :=
  ⟨L.seq (WordAlgorithmPair.head (fits_of_computes L h)),
    L.seq (WordAlgorithmPair.tail (fits_of_computes L h))⟩

theorem header_code (F : X → Fields) (h : Fits r u)
    (N : Computes r u (digits fun x => (F x).n))
    (O : Computes r u (digits fun x => (F x).offset))
    (P : Computes r u (digits fun x => (F x).pos))
    (W : Computes r u (digits fun x => (F x).w))
    (M : Computes r u (digits fun x => mem A (F x)))
    (K : Computes r u (digits fun x => cap A (F x)))
    (T : History r u (fun x => (F x).t))
    (C : Computes r u (fun x => (F x).ctrl)) :
    Computes r u (fun x => header A (F x)) :=
  wrap h (WordAlgorithmPair.mk h N (WordAlgorithmPair.mk h O
    (WordAlgorithmPair.mk h P (WordAlgorithmPair.mk h W
      (WordAlgorithmPair.mk h M (WordAlgorithmPair.mk h K (cat h (wrap h T) C)))))))

end Coding

structure View (A : Program) where
  f : Fields
  x : Bits f.w
  hist : List (Bits (cap A f))
  extra : List (Bits (cap A f))
  bound : (hist ++ extra).length ≤ 2

variable {A} (z : View A)

abbrev B := setup A z.f
abbrev r := reads (B z)
def bank := z.hist ++ z.extra
def pad := zeroes ((2-(bank z).length) * cap A z.f)
def tape := input (B z) z.x z.hist.length (bank z)
def u := GateStream.unary (r z) ++ tape z

theorem valid : z.hist.length ≤ 2 := by
  have h := z.bound
  rw [List.length_append] at h
  exact (Nat.le_add_right _ _).trans h

theorem tape_size : (tape z).length = r z :=
  input_length (B z) (valid z) z.x z.bound

theorem wrap_tape : u z = pack (r z) (tape z) := VerifierInputField.unary_append ..

def slot₀ := (bank z).headD (zeros _)
def slot₁ := (bank z).tail.headD (zeros _)

theorem padded :
    bytes (bank z) ++ pad z = List.ofFn (slot₀ z) ++ List.ofFn (slot₁ z) := by
  have h : (bank z).length ≤ 2 := z.bound
  unfold slot₀ slot₁ pad
  generalize bank z = b at h ⊢
  rcases b with _ | ⟨a,_ | ⟨b,_ | ⟨_,_⟩⟩⟩
  · simp [bytes,CoherentSimulationShape.of_zero,two_mul,CoherentSimulationShape.zeroes_add]
  · simp [bytes,CoherentSimulationShape.of_zero]
  · simp [bytes,zeroes]
  · simp at h

def suffix := List.ofFn z.x ++ (List.ofFn (slot₀ z) ++ List.ofFn (slot₁ z))

theorem split :
    tape z = GraphWire.frame (info A z.f) ++ (clock (B z) z.hist.length ++ suffix z) := by
  change header A z.f ++ clock (B z) z.hist.length ++ List.ofFn z.x ++
    bytes (bank z) ++ pad z = _
  simp only [header,List.append_assoc,padded,suffix]

theorem tick :
    clock (B z) z.hist.length ++ suffix z =
      pack z.hist.length (zeroes (2-z.hist.length) ++ suffix z) := by
  have h := valid z
  have eq : 2 + 1 - z.hist.length = (2-z.hist.length)+1 := by omega
  change (List.replicate _ true ++ zeroes (2+1-z.hist.length)) ++ suffix z = _
  simp only [eq,List.append_assoc,List.cons_append,pack,ones,zeroes,List.replicate_succ]

variable (A)

theorem fits : Fits (@r A) u := by
  apply ((self _).add ((self _).add (const _ 1))).mono
  intro z
  rw [wrap_tape,pack_len,tape_size]

structure Decoded : Prop where
  N : Computes (@r A) u (digits fun z => z.f.n)
  O : Computes (@r A) u (digits fun z => z.f.offset)
  P : Computes (@r A) u (digits fun z => z.f.pos)
  W : Computes (@r A) u (digits fun z => z.f.w)
  M : Computes (@r A) u (digits fun z => mem A z.f)
  K : Computes (@r A) u (digits fun z => cap A z.f)
  T : History (@r A) u (fun z => z.f.t)
  C : Computes (@r A) u (fun z => z.f.ctrl)
  L : Computes (@r A) u (digits fun z => z.hist.length)
  X : Computes (@r A) u (fun z => List.ofFn z.x)
  Y : Computes (@r A) u (fun z => List.ofFn (slot₀ z))
  Z : Computes (@r A) u (fun z => List.ofFn (slot₁ z))

private theorem drop {n : ℕ} (x : Bits n) (tail : Word) :
    (List.ofFn x ++ tail).drop n = tail := by
  simpa only [List.length_ofFn] using
    (show (List.ofFn x ++ tail).drop (List.ofFn x).length = tail from List.drop_left)

private theorem take {n : ℕ} (x : Bits n) (tail : Word) :
    (List.ofFn x ++ tail).take n = List.ofFn x := by
  simpa only [List.length_ofFn] using
    (show (List.ofFn x ++ tail).take (List.ofFn x).length = List.ofFn x from List.take_left)

theorem decoded : Decoded A := by
  have F := fits A
  have a : Computes (@r A) u (pair r tape) := (identity _ _).output wrap_tape
  have b := (unpair F a).2
  have e : Computes (@r A) u (fun z =>
      GraphWire.frame (info A z.f) ++ (clock (B z) z.hist.length ++ suffix z)) := b.output split
  obtain ⟨g,s⟩ := project F e
  unfold info at g
  obtain ⟨N,d⟩ := unpair F g
  obtain ⟨O,d⟩ := unpair F d
  obtain ⟨P,d⟩ := unpair F d
  obtain ⟨W,d⟩ := unpair F d
  obtain ⟨M,d⟩ := unpair F d
  obtain ⟨K,d⟩ := unpair F d
  obtain ⟨T,C⟩ := project F d
  have S : Computes (@r A) u suffix := by
    apply (WordAlgorithmSlice.drop F s (number F 3)).output
    intro z
    have sz : (clock (B z) z.hist.length).length = 3 := clock_length (B z) (valid z)
    rw [← sz,List.drop_left]
  have rest : Computes (@r A) u (fun z => List.ofFn (slot₀ z) ++ List.ofFn (slot₁ z)) := by
    apply (WordAlgorithmSlice.drop F S W).output
    intro z
    exact drop z.x _
  refine ⟨N,O,P,W,M,K,T,C,?_,?_,?_,?_⟩
  · apply (WordAlgorithmScan.prefixLen F s).output
    intro z
    simp only [digits,tick,WordAlgorithmFrame.leading_pack]
  · apply (WordAlgorithmSlice.take F S W).output
    intro z
    exact take z.x _
  · apply (WordAlgorithmSlice.take F rest K).output
    intro z
    exact take (slot₀ z) _
  · apply (WordAlgorithmSlice.drop F rest K).output
    intro z
    exact drop (slot₀ z) _

end
end OwfCommit.PivotCircuitView

import OwfCommit.Circuits.Printing.List

/-!
# Uniform generation of the single concatenated gate word

Recover each width and each command list from a stage packet. Sum the
widths in unary and use the suffix sums for addressing. No information
about the input state is needed when emitting any command.
-/
namespace OwfCommit.PrintedCircuit

open WordAlgorithmCalc (Fits Computes)
open WordAlgorithmJoin (digits plus)
open WordAlgorithmPair (pair head tail)
open WordAlgorithmLoop (Range)
open WordAlgorithmTable (Given)
open WordAlgorithmFlush (fits_of_computes)
open WordAlgorithmSequence (serial)
open GateArithmeticTable (room lift source extended)
open VerifierInputList (Commands)
open GateStream (rawStep encodeStep)
open CanonicalCircuit (Packet)
open CircuitSimulator (Algorithm)
open CircuitSimulatorTrace (wires)
open UniformTuringMachine (computes_iff)
open WordAlgorithmGrowth (Poly)

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 450000
set_option maxRecDepth 3000

def Flat.packet {p : ℕ} (U : Flat p) : Packet := ⟨p+U.extra,U.word⟩

def Block.packet {p : ℕ} (C : Block p) : Packet := ⟨C.width,C.array.word⟩

namespace Block

variable {X : Type} {r p n : X → ℕ} {u : X → Message}
    {f : ∀ x, Fin (n x) → Block (p x)}

theorem fields {g : ∀ x, Block (p x)} (F : Fits r u)
    (Y : Computes r u (fun x => (g x).packet.code)) :
    Computes r u (digits fun x => (g x).width) ∧
    Commands r u (fun x => (g x).array.word.map rawStep) := by
  let v := fun x => serial encodeStep ((g x).array.word.map rawStep)
  let a := fun x => (g x).width
  change Computes r u (pair a v) at Y
  have R := fits_of_computes Y F
  exact ⟨Y.seq (head R),Y.seq (tail R)⟩

def widths (f : ∀ x, Fin (n x) → Block (p x)) := fun x i => (f x i).width

theorem layout (F : Fits r u) (P : Computes r u (digits p)) (N : Computes r u (digits n))
    (Q : Given r u n (fun x i => StackProgramUnary.ones (widths f x i)))
    (A : Commands (source n r) (extended n u) (fun i => (f i.1 i.2).array.word.map rawStep)) :
    Commands (source n r) (extended n u) (fun i => part (f i.1) i.2) := by
  have T := tails F N (q := widths f) Q
  exact compile_slot (p := fun i : Range n => p i.1)
    (C := fun i => f i.1 i.2) (l := fun i => rest (f i.1) i.2)
    (room F N) (lift F N P) T Q A

theorem all_steps (F : Fits r u) (N : Computes r u (digits n))
    (E : Commands (source n r) (extended n u) (fun i => part (f i.1) i.2)) :
    Commands r u (fun x =>
      (combine ((List.finRange (n x)).map (f x))).word.map rawStep) := by
  have h := GateStreamCodeCommands.flat F N (f := fun x => part (f x)) E
  exact h.output (fun x => congrArg (serial encodeStep) (commands (f x)).symm)

theorem full_width (F : Fits r u) (P : Computes r u (digits p)) (N : Computes r u (digits n))
    (Q : Given r u n (fun x i => StackProgramUnary.ones (widths f x i))) :
    Computes r u (digits fun x =>
      p x + (combine ((List.finRange (n x)).map (f x))).extra) := by
  have W := plus F P (totals F N (q := widths f) Q)
  apply W.output
  intro x
  simp only [digits,extra,List.map_map,Function.comp_def]
  rfl

theorem uniform (F : Fits r u) (P : Computes r u (digits p)) (N : Computes r u (digits n))
    (U : Given r u n (fun x i => (f x i).packet.code)) :
    Computes r u (fun x => (combine ((List.finRange (n x)).map (f x))).packet.code) := by
  obtain ⟨Q,A⟩ := fields (p := fun i : Range n => p i.1)
    (g := fun i => f i.1 i.2) (room F N) U
  have steps := all_steps (f := f) F N (layout (f := f) F P N Q A)
  exact WordAlgorithmPair.mk F (full_width (f := f) F P N Q) steps

end Block

variable (B : Algorithm)

def blocks (x : Instance) (i : Fin x.rounds) : Block (wires x.d) :=
  ⟨B.work (x.stage i),B.array (x.stage i)⟩

def flat (x : Instance) : Flat (wires x.d) :=
  Block.combine ((List.finRange x.rounds).map (blocks B x))

def single (x : Instance) : Message := (flat B x).packet.code

theorem single_code : Instance.ComputesOn (single B) := by
  apply Block.uniform (f := blocks B) Instance.room_input Instance.width Instance.count
  unfold Given
  have H := stage_words B
  unfold Given at H
  apply H.output
  intro i
  change tape B (i.1.stage i.2) = _
  rw [tape,emit,described _ B.uniform]
  rfl

theorem single_fit : Poly Instance.size (fun x => (single B x).length) :=
  (fits_of_computes (single_code B) Instance.room_input).raise Instance.input_size

theorem single_writer : ∃ W : Writer, ∀ x, W.output (Instance.input x) = single B x := by
  obtain ⟨f,h,eq⟩ := CircuitSimulatorMask.total (single_code B)
  exact ⟨⟨f,(computes_iff f).mpr h⟩,eq⟩

end
end OwfCommit.PrintedCircuit

import OwfCommit.Arguments.Reduction.MachineNPBase

/-! Decode a padded certificate on a finite stack machine. The clock is
bounded in the joint input length, including on noncanonical certificates. -/
namespace OwfCommit.MachineNP

open ArgumentReduction (Relation)
open StackProgramCode StackProgramUnary StackProgramCompose
open UniformWordMachine (Machine)
open WordAlgorithmCalc WordAlgorithmGrowth
open WordAlgorithmFlush (fits_of_computes)
open WordAlgorithmSlice (joinWords joinBound join)

set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false

namespace Prepare

/-- On the reversed input, consume leading zeros and the first one.
An empty stack exits immediately. -/
def scan (s : ℕ) : Proc :=
  StackProgramCode.unit (.read s (fun b => if b = some false then some () else none))

def suffix (w : Word) := (w.dropWhile (fun b => !b)).drop 1

theorem scan_run {σ : Mem} {s : ℕ} {w : Word} (src : σ s = w) :
    Runs (scan s) σ (wr σ s (suffix w)) [] (w.length+1) := by
  induction w generalizing σ with
  | nil =>
    change Runs (scan s) σ (wr σ s []) [] 1
    rw [same_empty src]
    refine ⟨1,le_rfl,Path.more (bits := []) ?_ (.done _)⟩
    simp [scan,StackProgramCode.unit,Op.act,src]
  | cons b w ih =>
    cases b with
    | true =>
      change Runs (scan s) σ (wr σ s w) [] (w.length+1+1)
      refine ⟨1,by omega,Path.more (bits := []) ?_ (.done _)⟩
      simp [scan,StackProgramCode.unit,Op.act,src,wr]
    | false =>
      obtain ⟨k,le,path⟩ := ih (σ := wr σ s w) (wr_self ..)
      rw [wr_twice] at path
      change Runs (scan s) σ (wr σ s (suffix w)) [] (w.length+1+1)
      refine ⟨k+1,Nat.succ_le_succ le,Path.more (bits := []) ?_ path⟩
      simp [scan,StackProgramCode.unit,Op.act,src,wr]

variable {X : Type} {r : X → ℕ} {u w : X → Word}

theorem strip (fit : Fits r w) : Computes r w (fun i => suffix (w i)) :=
  ⟨_,Poly.add fit (const r 1),fun s _ _ => ⟨scan s,fun _ _ src _ => scan_run src⟩⟩

theorem decode (input : Fits r u) (W : Computes r u w) :
    Computes r u (fun i => CircuitNP.decode (w i)) := by
  have A := W.seq (WordAlgorithmLength.reverse (fits_of_computes W input))
  have B := A.seq (strip (fits_of_computes A input))
  exact B.seq (WordAlgorithmLength.reverse (fits_of_computes B input))

end Prepare

/-- The same finite machine decides the decoded relation for every length
of the second word, using the actual sum of the two lengths for its clock. -/
theorem prepare_all {R : Relation} (D : Verifier R) :
    ∃ M : Machine, ∀ x y : Message, ∃ b t,
      M.run (x.length+y.length) (joinWords x y) = some ⟨[b],t⟩ ∧
      (b = true ↔ R x (CircuitNP.decode y)) := by
  let r := fun p : Message × Message => p.1.length+p.2.length
  have L : Fits r Prod.fst := (self r).mono (fun _ => Nat.le_add_right _ _)
  have T : Fits r Prod.snd := (self r).mono (fun _ => Nat.le_add_left _ _)
  have F := joinBound L T
  have P := WordAlgorithmSlice.split F
  have A := Prepare.decode F P.2
  have B := join F P.1 A
  have scale := Poly.add L (fits_of_computes A F)
  choose b t ok correct using fun p : Message × Message => D.decides p.1 (CircuitNP.decode p.2)
  have E := WordAlgorithmInvoke.computes (v := fun p => [b p]) D.machine
    (fits_of_computes B F) scale (fun p => ⟨⟨[b p],t p⟩,ok p,rfl⟩)
  have H := B.seq E
  obtain ⟨M,success⟩ := WordAlgorithmRelease.machine H (fits_of_computes H F)
  refine ⟨M,fun x y => ?_⟩
  obtain ⟨⟨out,k⟩,run,eq⟩ := success (x,y)
  change out = [b (x,y)] at eq
  subst out
  exact ⟨b (x,y),k,run,correct (x,y)⟩

/-- Compose the decoder with the original verifier and use the padded pair length as the new
clock parameter. -/
theorem prepare {R : Relation} (D : Verifier R) : Nonempty (Prepared D) := by
  obtain ⟨M,decides⟩ := prepare_all D
  refine ⟨⟨M,fun x y hy => ?_⟩⟩
  rw [← hy]
  exact decides x y

end OwfCommit.MachineNP

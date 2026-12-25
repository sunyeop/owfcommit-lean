import V19EmitProofLayout
import V19EmitProofPost

/-! Uniform recovery of sender and public records from the same
measurement. Ticket decoding uses the bounded dyadic cardinality. -/
namespace OwfCommit.V19EmitProofLookup

open V19StackProofCode (Word)
open V19RoutineProofCalc V19RoutineProofJoin
open V19RoutineProofBit (readBit)
open V19RoutineProofSlice (take drop)
open V19RoutineProofPredicate (Checks natLt transfer)
open V19RoutineProofTable (bits)
open V19CircuitProofTable (room source extended)
open V19RoutineProofLoop (Range)
open V19EmitProofLayout
open V19EmitProofReform (env)
open V19EmitProofField (more after)
open V19EmitProofPost (fields workspace selected)
open V19EmitProofLabels (label label_serial)
open V19EmitProofFrames (active)
open V19EmitProofCoin (Coin)
open V19EmitProofProjection (Label)
open scoped Classical
noncomputable section
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 2300

variable {X : Type} {r n m j t b : X → ℕ} {u : X → Word}

theorem fetch {f : ∀ x, Fin (n x) ↪ Fin (m x)} {v : ∀ x, Bits (m x)}
    (input : Fits r u) (M : Offset r u f) (V : Computes r u (fun x => List.ofFn (v x))) :
    Computes r u (fun x => List.ofFn (v x ∘ f x)) := by
  let i := fun p : Range n => f p.1 p.2
  have I : Num (source n r) (extended n u) (fun p => (i p).val) := M.table input
  exact bits (g := fun x => v x ∘ f x) input M.width
    (readBit (n := fun p : Range n => m p.1) (v := fun p => v p.1) (i := i)
      (room input M.width) (under input M.width V) I)

theorem parts {v : ∀ x, Bits (env (j x) (t x) (b x))}
    (input : Fits r u) (J : Num r u j) (T : Num r u t)
    (V : Computes r u (fun x => List.ofFn (v x))) :
    Computes r u (fun x => List.ofFn (workspace (j x) (t x) (b x) (v x))) ∧
    Computes r u (fun x => List.ofFn (fields (j x) (t x) (b x) (v x))) := by
  let f := fun x => (more (j x) (t x)).trans ((more _ 2).trans (more _ (b x)))
  let g := fun x => (after (j x) (t x)).trans ((more _ 2).trans (more _ (b x)))
  have F : Offset r u f := ⟨J,_,number input 0,fun _ i => (Nat.zero_add i.val).symm⟩
  have G : Offset r u g := ⟨T,_,J,fun _ _ => rfl⟩
  exact ⟨fetch input F V,fetch input G V⟩

variable {z : X → Design} (S : Sizes r u z) {u₀ : ∀ x, Bits (z x).t}

def mark (z : Design) (v : Bits z.t) :=
  selected z.w z.c z.n z.k v

theorem label_eq (z : Design) (v : Bits z.t) :
    label z.w z.c (mark z v) = v ∘ active z.w z.b z.n z.k :=
  (label z.w z.c).apply_symm_apply _

theorem valid (c : Coin) (q : c.Ticket) :
    (¬ (c.rank q).val < c.flips) ∧ (c.rank q).val < c.total ↔ q.1 = some false := by
  rw [← c.decode_rank q,Coin.decode]
  split_ifs <;> simp_all

include S

theorem row (V : Computes r u (fun x => List.ofFn (u₀ x))) :
    Computes r u (fun x => List.ofFn (mark (z x) (u₀ x)).1) := by
  apply (take S.input (fetch S.input S.activePos V) S.row).output
  intro x
  rw [← label_eq,label_serial,List.take_left' List.length_ofFn]

theorem ticket (V : Computes r u (fun x => List.ofFn (u₀ x))) :
    Checks r u (fun x => (mark (z x) (u₀ x)).2.1 = some false) := by
  let a := fun x => (z x).c.rank (mark (z x) (u₀ x)).2
  have B : Computes r u (fun x => V19ProbeProofFields.serial (z x).b (a x)) := by
    apply (drop S.input (fetch S.input S.activePos V) S.row).output
    intro x
    rw [← label_eq,label_serial,List.drop_left' List.length_ofFn]
  have power := (V19ProbeProofCompute.ticketBits (c := fun x => (z x).c) S.input S.total).2
  have A := V19ProbeProofFields.unpack S.input B (size S.input power)
  exact transfer (V19RoutineProofPredicate.and S.input
    (V19RoutineProofPredicate.not S.input (natLt S.input A S.flips))
    (natLt S.input A S.total)) (fun _ => valid _ _)

end
end OwfCommit.V19EmitProofLookup

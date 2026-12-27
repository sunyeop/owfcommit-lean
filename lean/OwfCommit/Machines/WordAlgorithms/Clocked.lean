import OwfCommit.Machines.WordAlgorithms.Snapshot

/-! Iterate a fixed machine on an arbitrary computed argument for a computed clock, without assuming successful termination. -/
namespace OwfCommit.WordAlgorithmClocked

open StackProgramCode StackProgramUnary StackProgramCompose
open WordAlgorithmCalc WordAlgorithmGrowth WordAlgorithmFlush WordAlgorithmRelease
open WordAlgorithmJoin WordAlgorithmMul WordAlgorithmSub WordAlgorithmChoose
open WordAlgorithmLoop WordAlgorithmPair WordAlgorithmSlice WordAlgorithmCompare
open WordAlgorithmTable WordAlgorithmBit
open FairTapeMachine (WidthCode WidthProgram)
open GateArithmeticTable (room lift index source extended)
open WordAlgorithmVector (eqWord finite_select)
open UniformWordMachine ReversibleTransducerSemantics
open GateArithmeticPacket (cat)
open WordAlgorithmArray (array)
open WordAlgorithmSnapshot
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

variable {P : Program} {X : Type} {r a : X → ℕ} {u v w : X → Word} {S : X → Snapshot P}

theorem store (input : Fits r u) (P : Program) (q : Option (Loc P))
    (A : Computes r u (digits a)) (V : Computes r u v) (W : Computes r u w) :
    Computes r u (fun x => state P q (a x) (v x) (w x)) :=
  WordAlgorithmPair.mk input (number input (tag P q)) (WordAlgorithmPair.mk input A (join input V W))

theorem single (h : Fits r (fun x => dump (S x))) (op : Instruction (Bank P) (Loc P)) :
    Computes r (fun x => dump (S x)) (fun x => dispatch (S x) op) := by
  obtain ⟨_,time,rev,mem,get⟩ := components h
  have step := plus h time (number h 1)
  have replace {z : X → Word} (i : Bank P) (Z : Computes r (fun x => dump (S x)) z) :
      Computes r (fun x => dump (S x)) (fun x => changed (S x) i (z x)) :=
    WordAlgorithmArray.update (f := fun x => cells (S x)) h get i Z
  cases op with
  | halt => exact store h P none step rev mem
  | jump j => exact store h P (some j) step rev mem
  | push i b j => exact store h P (some j) step rev (replace i (cat h (literal h [b]) (get i)))
  | emit b j => exact store h P (some j) step (cat h (literal h [b]) rev) mem
  | pop i e z o =>
    have C := get i
    have first := WordAlgorithmArray.front h C
    have last := replace i (C.seq (discard _ _))
    have n := byBit h first (store h P (some o) step rev last) (store h P (some z) step rev last)
    exact WordAlgorithmArray.test h C (store h P (some e) step rev mem) n

theorem tick (h : Fits r (fun x => dump (S x))) :
    Computes r (fun x => dump (S x)) (fun x => dump (Snapshot.tick P (S x))) := by
  have ops (j : Option (Loc P)) :
      Computes r (fun x => dump (S x)) (fun x => execute (S x) j) := by
    cases j with
    | none => exact identity _ _
    | some j => exact single h _
  have choose := finite_select (v := fun j x => execute (S x) j)
    (idx := fun x => (S x).label) h (tag_inj P) (components h).1 ops
  exact choose.output (fun _ => exact_tick _)

theorem init (input : Fits r u) (P : Program) :
    Computes r u (fun x => dump (Snapshot.start P (u x))) := by
  have bank : Computes r u (fun x => contents (Snapshot.start P (u x))) := by
    apply WordAlgorithmArray.assemble input
    intro j
    by_cases eq : j = 0
    · simp only [cells,Snapshot.start,Snapshot.ofConfig,Program.start,Vector.getElem_ofFn,ite_eq_left eq]
      exact identity _ _
    · simp only [cells,Snapshot.start,Snapshot.ofConfig,Program.start,Vector.getElem_ofFn,ite_eq_right eq]
      exact literal input []
  exact store input P (some 0) (number input 0) (literal input []) bank

def atTime (P : Program) (input : Word) (t : ℕ) :=
  (Snapshot.tick P)^[t] (Snapshot.start P input)

theorem run (input : Fits r u) (P : Program) (V : Computes r u v) (A : Computes r u (digits a)) :
    Computes r u (fun x => dump (atTime P (v x) (a x))) := by
  let stage := fun x t => dump (atTime P (v x) t)
  apply WordAlgorithmLoop.iterate (state := stage) input (V.seq (init (fits_of_computes V input) P)) A
  let f := fun i : Range a => i.1
  let snap := fun i : Range a => atTime P (v i.1) i.2.val
  have U := Poly.restrict (fits_of_computes V input) f
  have T := within (size input A)
  have H : Fits (source a r) (fun i => dump (snap i)) :=
    bound (S := snap)
      (fun j => (U.add T).mono fun i => (Snapshot.iterate_bounds P i.2.val (v i.1)).1 j)
      (T.mono fun i => let s := (Snapshot.iterate_bounds P i.2.val (v i.1)).2; s.1.trans s.2)
      (T.mono fun i => (Snapshot.iterate_bounds P i.2.val (v i.1)).2.2)
  apply (tick H).output
  intro i
  simp only [stage,snap,atTime,Function.iterate_succ_apply']

end OwfCommit.WordAlgorithmClocked

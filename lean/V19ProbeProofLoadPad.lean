import V19ProbeProofLoad

/-! One clean suffix can be reused across different sign machines.
Every addressed sign acts exactly on each admitted data column for any
suffix width at least the machine's required scratch width. -/
namespace OwfCommit.V19ProbeProofLoad
open V19ProbeProofUniform (SignMachine)
open V19ProbeProofPhase (q)
open V19WireProof (rename run_rename)
open V19DecodeProofWalk (Steps)
open V19FiniteGateSet (basis)
open V19EmitProofMoments (phase)
open V19GateStream (Block)
open V19DecodeProofBlock (Fields)
open V19StackProofCode V19StackProofUnary V19RoutineProofCalc V19RoutineProofJoin
open V19RoutineProofSequence (Data)
open V19RoutineProofTable (Given)
open SimulatorCost Matrix
open scoped Classical
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false

section
variable {d m n pad : ℕ}

def keep (d : ℕ) (room : n ≤ pad) : Fin (d+n) ↪ Fin (d+pad) where
  toFun i := ⟨i.val,by omega⟩
  inj' := fun _ _ h => Fin.ext (congrArg (@Fin.val (d+pad)) h)

theorem blank_keep (x : Bits d) (room : n ≤ pad) :
    blank x pad ∘ keep d room = blank x n := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · have h : keep d room (Fin.castAdd n j) = Fin.castAdd pad j := rfl
    simp [h,blank]
  · let k : Fin pad := ⟨j.val,by omega⟩
    have h : keep d room (Fin.natAdd d j) = Fin.natAdd d k := rfl
    simp [h,blank]

variable (S : SignMachine) (address : Fin m → Address d) (room : q S.machine m ≤ pad)

def padded : Steps (d+pad) := rename (keep d room) (stage S address)

def paddedBlock : Block := ⟨d+pad,padded S address room,[],[]⟩

theorem padded_entry (x : Bits d) {b : Bool} (h : S.Reads (packet address x) b)
    (i : Fin (2^(d+pad))) :
    run (padded S address room) i (basis _ (blank x pad)) =
      if i = basis _ (blank x pad) then (phase b : ℂ) else 0 := by
  obtain ⟨y,rfl⟩ := (basis (d+pad)).surjective i
  simp only [padded,run_rename,blank_keep,entry S address x h,(basis _).injective.eq_iff]
  by_cases e : y = blank x pad
  · subst y
    simp [blank_keep]
  · rw [ite_eq_right e]
    split
    · rename_i outside
      apply ite_eq_right
      intro inside
      apply e
      funext j
      by_cases k : j ∈ Set.range (keep d room)
      · obtain ⟨l,rfl⟩ := k
        exact congrFun (inside.trans (blank_keep x room).symm) l
      · exact outside j k
    · rfl

end

variable {X : Type} {r d pad m : X → ℕ} {u : X → Word}
    {address : ∀ x, Fin (m x) → Address (d x)} (S : SignMachine)

theorem extend (input : Fits r u) (D : Computes r u (digits d))
    (F : Fields r u (fun x => block S (address x))) (P : Computes r u (digits pad))
    (room : ∀ x, q S.machine (m x) ≤ pad x) :
    Fields r u (fun x => paddedBlock S (address x) (room x)) := by
  have K : Computes r u (digits fun x => d x + q S.machine (m x)) := F.qubits
  exact ⟨plus input D P,V19WireProofCommands.commands (fun x => keep (d x) (room x))
    (fun x => stage S (address x)) input K (plus input D P) (V19CircuitProofTable.index input K)
    F.forward,F.matchPhase,F.zeroPhase⟩

theorem padded_uniform (input : Fits r u) (D : Computes r u (digits d))
    (M : Computes r u (digits m)) (A : Given r u m (fun x i => ones (code (address x i))))
    (P : Computes r u (digits pad)) (room : ∀ x, q S.machine (m x) ≤ pad x) :
    Fields r u (fun x => paddedBlock S (address x) (room x)) :=
  extend S input D (uniform S input D M A) P room

theorem padded_serialized (input : Fits r u) (D : Computes r u (digits d))
    (A : Data r u (fun _ => ones) (fun x => List.ofFn (fun i => code (address x i))))
    (P : Computes r u (digits pad)) (room : ∀ x, q S.machine (m x) ≤ pad x) :
    Fields r u (fun x => paddedBlock S (address x) (room x)) :=
  extend S input D (serialized S input D A) P room

end
end OwfCommit.V19ProbeProofLoad

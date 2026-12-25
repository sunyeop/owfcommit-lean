import V19ProbeProofZero
import V19ProbeProofSingle
import V19EmitProofDiagonal

/-! One fixed set of uniformly emitted sign circuits for every coin,
probe count, workspace and reply. The plain circuits support both single
and double controls via Diagonal.single_control and Diagonal.control.
Diagonal.exact_action lifts each result to an isometry and intertwiner. -/
namespace OwfCommit.V19ProbeProofEndpoint
open V19ProbeProofPredicate V19ProbeProofFields V19ProbeProofUniform V19ProbeProofEnable
open V19EmitProofCoin V19EmitProofMark V19EmitProofProjection V19EmitProofBudget
open V19HeavyParentInstrument (Program)
open V19ProbeProofMatrix (grid_inj project_inj join_inj)
open V19EmitProofDiagonal (reply sign)
open Matrix
open scoped Classical
noncomputable section
set_option maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

structure Paired where
  plain : SignMachine
  enabled : SignMachine
  controls : Controls plain enabled

def paired (S : SignMachine) : Paired :=
  ⟨S,(guarded S).choose,(guarded S).choose_spec⟩

structure Suite where
  voteMachine : Paired
  gridMachine : Paired
  projectionMachine : Paired
  twistMachine : Paired
  zeroMachine : Paired
  vote_ok : ∀ n (h : Bits n), voteMachine.plain.Reads (List.ofFn h) (vote h ())
  grid_ok : ∀ (c : Coin) (k n : ℕ) (h : Bits n) (z : Fin (2^k) × Bool),
    gridMachine.plain.Reads (gridPacket c k h z) (testSign c (2^k) h z)
  projection_ok : ∀ (c : Coin) (w : ℕ) (y : Bits (w+1)) (h : Bits w) (t : c.Ticket) (b : Bool),
    projectionMachine.plain.Reads (projectPacket c y h t b) (reject c y h t b)
  twist_ok : ∀ (w : ℕ) (y : Bits (w+1)) (h : Bits w) (b : Bool),
    twistMachine.plain.Reads (twistPacket y h b) (twist y h b)
  zero_ok : ∀ n (h : Bits n), zeroMachine.plain.Reads (List.ofFn h) (V19ProbeProofZero.sign h)

theorem exists_suite : Nonempty Suite := by
  obtain ⟨A,a⟩ := ballot
  obtain ⟨B,b⟩ := gridSign
  obtain ⟨C,c⟩ := projection
  obtain ⟨D,d⟩ := fourier
  obtain ⟨E,e⟩ := V19ProbeProofZero.uniform
  exact ⟨⟨paired A,paired B,paired C,paired D,paired E,a,b,c,d,e⟩⟩

def suite : Suite := Classical.choice exists_suite

attribute [local irreducible] SignMachine.Reads

variable (S : Suite) {A : Type} [DecidableEq A]

theorem Suite.vote_diagonal (n s : ℕ) (label : A ↪ Fin (2^s)) :
    Diagonal S.voteMachine.plain n s (fun x : (A × Bits n) × Unit => List.ofFn x.1.2)
      (fun x => label x.1.1) (mark A (@vote n)) := by
  refine ⟨fun _ => List.length_ofFn,?_,fun x => vote x.1.2 x.2,
    fun x => S.vote_ok n x.1.2,V19EmitProofDiagonal.mark_entry _⟩
  intro x y eq l
  exact Prod.ext (Prod.ext (label.injective l) (List.ofFn_injective eq)) (Subsingleton.elim ..)

def gridLength (c : Coin) (k n : ℕ) := c.total+c.flips+2^k+2*n+2*k+6

theorem Suite.grid_diagonal (c : Coin) (k n s : ℕ) (label : A ↪ Fin (2^s)) :
    Diagonal S.gridMachine.plain (gridLength c k n) s
      (fun x : (A × Bits n) × (Fin (2^k) × Bool) => gridPacket c k x.1.2 x.2)
      (fun x => label x.1.1) (mark A (@testSign n c (2^k))) := by
  refine ⟨?_,?_,fun x => testSign c (2^k) x.1.2 x.2,
    fun x => S.grid_ok c k n x.1.2 x.2,V19EmitProofDiagonal.mark_entry _⟩
  · intro x
    simp only [gridPacket,gridLength,V19RoutineProofPair.pack_len,V19RoutineProofSlice.joinedLen,
      List.length_ofFn,serial_length,List.length_cons,List.length_nil]
    omega
  · intro x y eq l
    obtain ⟨h,z⟩ := grid_inj c k eq
    exact Prod.ext (Prod.ext (label.injective l) h) z

theorem Suite.probe_diagonal (c : Coin) (r s : ℕ) (label : A ↪ Fin (2^s)) :
    Diagonal S.gridMachine.plain (gridLength c (width c r) (probes c r)) s
      (fun x : (A × Bits (probes c r)) × (Fin (grid c r) × Bool) =>
        gridPacket c (width c r) x.1.2 x.2)
      (fun x => label x.1.1) (mark A (@testSign (probes c r) c (grid c r))) :=
  S.grid_diagonal c (width c r) (probes c r) s label

theorem Suite.zero_diagonal [Fintype A] (n s : ℕ) (label : A ↪ Fin (2^s)) :
    Diagonal S.zeroMachine.plain n s (fun x : A × Bits n => List.ofFn x.2)
      (fun x => label x.1)
      (V19EmitProofProbe.reflect (V19EmitProofHadamard.blank A (V19EmitProofRepeat.zero n))) :=
  V19ProbeProofZero.realize S.zeroMachine.plain S.zero_ok n s label

variable {w d : ℕ} {Q : Type} (P : Bits w → Program (Option (Bool × Q)) d)
local notation "D" => V19CHVFullSpaceNode.dim P

def projectLength (c : Coin) (w : ℕ) := c.total+c.flips+4*w+2*c.bits+8

theorem Suite.project_diagonal (c : Coin) (y : Bits (w+1)) (s : ℕ) (label : Fin D ↪ Fin (2^s)) :
    Diagonal S.projectionMachine.plain (projectLength c w) s
      (fun x : Fin D × Label w c => projectPacket c y x.2.1 x.2.2 (reply P x.1))
      (fun x => label x.1) (accept P c y + accept P c y - 1) := by
  refine ⟨?_,?_,fun x => reject c y x.2.1 x.2.2 (reply P x.1),
    fun x => S.projection_ok c w y x.2.1 x.2.2 (reply P x.1),V19EmitProofDiagonal.accept_entry P c y⟩
  · intro x
    simp only [projectPacket,projectLength,V19RoutineProofPair.pack_len,V19RoutineProofSlice.joinedLen,
      List.length_ofFn,serial_length,List.length_cons,List.length_nil]
    omega
  · intro x z eq l
    obtain ⟨a,b⟩ := project_inj c y eq
    exact Prod.ext (label.injective l) (Prod.ext a b)

theorem Suite.twist_diagonal (y : Bits (w+1)) (h : Bits w) (s : ℕ) (label : Fin D ↪ Fin (2^s)) :
    Diagonal S.twistMachine.plain (4*w+5) s
      (fun x => twistPacket y h (reply P x)) label (sign P y h) := by
  refine ⟨?_,fun _ _ _ e => label.injective e,fun x => twist y h (reply P x),
    fun x => S.twist_ok w y h (reply P x),V19EmitProofDiagonal.sign_entry P y h⟩
  intro x
  simp only [twistPacket,V19RoutineProofSlice.joinedLen,List.length_ofFn,List.length_cons,List.length_nil]
  omega

theorem Suite.twist_rows (y : Bits (w+1)) (s : ℕ) (label : Fin D ↪ Fin (2^s)) :
    Diagonal S.twistMachine.plain (4*w+5) s
      (fun x : Fin D × Bits w => twistPacket y x.2 (reply P x.1)) (fun x => label x.1)
      (Matrix.blockDiagonal (sign P y)) := by
  refine ⟨fun x => (S.twist_diagonal P y x.2 s label).len x.1,?_,
    fun x => twist y x.2 (reply P x.1),fun x => S.twist_ok w y x.2 (reply P x.1),?_⟩
  · intro x z eq l
    obtain ⟨_,tail⟩ := join_inj rfl eq
    exact Prod.ext (label.injective l) (List.ofFn_injective (join_inj (by simp) tail).1)
  · rintro ⟨i,h⟩ ⟨j,k⟩
    by_cases e : h = k
    · subst k
      simp [Matrix.blockDiagonal_apply,V19EmitProofDiagonal.sign_entry]
    · simp [Matrix.blockDiagonal_apply,e]

end
end OwfCommit.V19ProbeProofEndpoint

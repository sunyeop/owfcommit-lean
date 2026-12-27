import OwfCommit.Binding.Reduction.SenderPreKey

/-! Two-stage challenge injection with a target sampled from the actual
pre-key interaction. A measurement at the cut can change the retained state. -/
namespace OwfCommit.SenderStages
open SenderPreKey KeyInjection NativeSenderOpening PublicHashKey
open scoped Classical
noncomputable section
variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} (I : Index F) (f : FunctionFamily d)
  (C : Circuit) (R : PublicStop.Rule) (n : ℕ)
private abbrev S := ProtocolGrid.schedule I.wire f
private abbrev P := R.protocol (S I f).copies.protocol
variable (i : Fin ((S I f).copies.count n))

/-- A classical target and a retained workspace sampled before the key. The
complete posterior on each live transcript is the input to the selection operation. -/
abbrev View := Option (Transcript × SenderPreKey.Private C)
private abbrev cut := PreKeyExecution.boundary (S I f) n i
private abbrev cutView (r : Tape (S I f) n) : PMF (View C) :=
  ((onTape C (P I f R) n (R.valid n) r).run (cut I f n i)).map (observe C (P I f R) n)

variable {M O : Type} (choose : View C → PMF (Bits (F.width n) × M))
private abbrev fixed := fun _ : Fin ((S I f).setup n).keyWidth => false
abbrev Saved := Rest (S I f) n i × M

def first : PMF (Bits (F.width n) × Saved I f n i (M := M)) :=
  (PMF.uniformOfFintype (Rest (S I f) n i)).bind fun z =>
    (cutView I f C R n i (inject (S I f) n i (fixed I f n) z)).bind fun view =>
      (choose view).map fun am => (am.1,z,am.2)

variable (afterKey : Tape (S I f) n → Bits (F.width n) → M → PMF O)

def second (key : Index.Keys F n) (a : Bits (F.width n)) (mem : Saved I f n i (M := M)) : PMF O :=
  afterKey (inject (S I f) n i (KeyInjection.send I f n key) mem.1) a mem.2

/-- The two-stage native experiment, including its change of private state
at the cut, has the physical output law on the honest receiver's full tape. -/
theorem game (normal : (S I f).normal n = true) :
    ((first I f C R n i choose).bind fun am => (Index.keys F n).bind fun key =>
      second I f n i afterKey key am.1 am.2) =
    ((PMF.uniformOfFintype (Tape (S I f) n)).bind fun r =>
      (cutView I f C R n i r).bind fun view =>
        (choose view).bind fun am => afterKey r am.1 am.2) := by
  let pre := fun z => cutView I f C R n i (inject (S I f) n i (fixed I f n) z)
  have independent (r : Tape (S I f) n) : cutView I f C R n i r = pre (layout (S I f) n i r).2 := by
    let pair := layout (S I f) n i r
    have same : inject (S I f) n i pair.1 pair.2 = r := (layout (S I f) n i).symm_apply_apply _
    calc
      _ = cutView I f C R n i (inject (S I f) n i pair.1 pair.2) := congrArg (cutView I f C R n i) same.symm
      _ = _ := SenderPreKey.run_before C n (S I f) R i normal pair.1 (fixed I f n) pair.2 _ le_rfl
  let sample := fun z => (pre z).bind choose
  have replay := KeyInjection.native_replay I f n i sample (fun am r => afterKey r am.1 am.2)
  simp only [sample,PMF.bind_bind] at replay
  refine Eq.trans ?_ replay.symm |>.trans ?_
  · simp only [first,PMF.bind_bind,PMF.bind_map,Function.comp_def,second,pre]
  · congr 1
    funext r
    rw [independent r]

section Recorded
variable {W : ℕ} [NeZero W]
abbrev Record := (Fin W → Option (Bits (F.width n))) × M
variable (record : View C → PMF (Record (F := F) (n := n) (W := W) (M := M)))
  (dummy : Bits (F.width n))

/-- Read the target from a uniformly sampled prefix-list position, using a
dummy target at empty entries. Recording may update the quantum workspace. -/
def selectSlot (v : View C) : PMF (Bits (F.width n) × Record (F := F) (n := n) (W := W) (M := M) × Fin W) :=
  (record v).bind fun s => (PMF.uniformOfFintype (Fin W)).map fun l => ((s.1 l).getD dummy,s,l)

/-- The continuation receives the post-recording private state and the
actual tape. The list position is read only by the subsequent scorer. -/
theorem recorded_game {Y : Type} (normal : (S I f).normal n = true)
    (suffix : Tape (S I f) n → M → PMF Y)
    (read : Bits (F.width n) → Option (Bits (F.width n)) → Y → PMF O) :
    let choose := selectSlot C n record dummy
    let afterKey := fun tape a (saved : Record (F := F) (n := n) (W := W) (M := M) × Fin W) =>
      (suffix tape saved.1.2).bind (read a (saved.1.1 saved.2))
    ((first I f C R n i choose).bind fun am => (Index.keys F n).bind fun key =>
      second I f n i afterKey key am.1 am.2) =
    ((PMF.uniformOfFintype (Tape (S I f) n)).bind fun r =>
      (cutView I f C R n i r).bind fun v => (record v).bind fun s =>
        (suffix r s.2).bind fun y => (PMF.uniformOfFintype (Fin W)).bind fun l =>
          read ((s.1 l).getD dummy) (s.1 l) y) := by
  dsimp only
  rw [game I f C R n i _ _ normal]
  simp only [selectSlot, PMF.bind_bind, PMF.bind_map, Function.comp_def]
  congr 1
  funext r
  congr 1
  funext v
  congr 1
  funext s
  exact PMF.bind_comm _ _ _

end Recorded
end
end OwfCommit.SenderStages

import OwfCommit.Recording.Coverage.FirstIdentification
import OwfCommit.Recording.Coverage.PlannedNative

/-! The serialized sender tape supplies the widths, roots and clocks
needed for the deterministic comparison with the selected schedule. -/
namespace OwfCommit.SelectedData
open ThresholdParameters RecursiveTape RootReplay NativeHonestTree
open NativeTape (Reader)
open scoped Classical
noncomputable section

variable {D : ℕ → ℕ} {F : NativeTargetHash.Family} (K : ProtocolGrid.KeyWire F)
  (f : FunctionFamily D) {n : ℕ} (normal : output n 0 < n) (A : TreeThresholds (f n) (depth n))

private abbrev N := rootCount K f (n := n)
private abbrev hN : 0 < N K f (n := n) := Nat.zero_lt_succ _
private abbrev width := widths (D n) (selected A (N K f (n := n))) normal
private abbrev child (i : Fin (N K f (n := n))) := Shape.regular (width K f normal A) (depth n) (1+i.val*subtreeSize (depth n))

theorem level_fits (l : ℕ) : 7*(firstSpec A (N K f (n := n)) normal l).inputWidth ≤
    FirstIdentification.bound K f (n := n) := by
  unfold FirstIdentification.bound ExchangeCost.nodeWidthBound
  cases l with
  | zero =>
    change 7 * max n (D n) ≤ _
    have h : max n (D n) ≤ n + D n := max_le (by omega) (by omega)
    omega
  | succ l =>
    change 7*(7*output n l) ≤ _
    have h := Nat.sub_le (depth n) l
    unfold output at normal ⊢
    omega

theorem first_rounds (s : SenderTape K f (n := n)) :
    (ProtocolGrid.schedule K f).firstRounds n =
      rounds ((MembershipTape.nativeTape K f normal A s).firstTree (image (f n))).firstOrder := by
  let t := MembershipTape.nativeTape K f normal A s
  have shape := PlannedVisits.nativeTape_shape K f normal A s
  obtain ⟨sources,parents⟩ := Reader.firstMetadata (image (f n)) t
  change Reader.shapeOf t = _ at shape
  rw [shape] at sources parents
  rw [ProtocolGrid.firstRounds_selected K f n normal (selected A (N K f (n := n))), NativeTreeProtocol.clock_jobs]
  exact congrArg NativeTreeProtocol.clock ((List.map_append ..).trans (congrArg₂ List.append sources parents)).symm

private theorem reader_parent {m d ar : ℕ} (p q : NodeSpec) (cs : Fin ar → Shape) (bits :
    Bits (Reader.tree (pad (m := m) (inputWidth m d)) (.parent 0 p q ar cs)).width) :
    ∃ (g : Bits p.seedWidth) (z : NodeTape) (ch : Fin ar → TwoPhaseTape),
      (Reader.tree (pad (m := m) (inputWidth m d)) (.parent 0 p q ar cs)).read bits =
        .parent 0 ⟨p,g⟩ z ar ch ∧
      ∀ i, Reader.shapeOf (ch i) = cs i ∧ PlannedNative.PaddedSources m d (ch i) := by
  let code := pad (m := m) (inputWidth m d)
  let each := fun i => Reader.tree code (cs i)
  let children := Reader.vec ar each
  let seed := (Reader.seed p).pair (Reader.seed q)
  let pair := TwoPhaseCommitment.splitTape children.width seed.width bits
  refine ⟨_,_,children.read pair.1,rfl,?_⟩
  exact Reader.vec_all each (fun i t => Reader.shapeOf t = cs i ∧ PlannedNative.PaddedSources m d t)
    (fun i b => ⟨Reader.tree_shape code (cs i) b, PlannedNative.reader_padded m d (cs i) b⟩) pair.1

theorem root_data (s : SenderTape K f (n := n)) :
    ∃ (q : NodeTape) (ch : Fin (N K f (n := n)) → TwoPhaseTape),
      MembershipTape.nativeTape K f normal A s =
        .parent 0 ⟨phaseSpec (hN K f (n := n)) A false,rootSeed K f normal A s⟩ q _ ch ∧
      ∀ i, Reader.shapeOf (ch i) = child K f normal A i ∧ PlannedNative.PaddedSources n (D n) (ch i) := by
  have raw : ∃ (g : Bits (phaseSpec (hN K f (n := n)) A false).seedWidth) (q : NodeTape) (ch : Fin (N K f (n := n)) → TwoPhaseTape),
      MembershipTape.nativeTape K f normal A s = .parent 0 ⟨phaseSpec (hN K f (n := n)) A false,g⟩ q _ ch ∧
      ∀ i, Reader.shapeOf (ch i) = child K f normal A i ∧ PlannedNative.PaddedSources n (D n) (ch i) := by
    rw [phaseSpec_eq]
    unfold MembershipTape.nativeTape MembershipTape.nativeCoins
    generalize heq : ProtocolGrid.prefixBits _ _ = b
    exact reader_parent _ _ _ ((TwoPhaseCommitment.splitTape _ _ b).1)
  obtain ⟨g,q,ch,eq,ok⟩ := raw
  exact ⟨q,ch,by rw [rootSeed_of_parent K f normal A s g q ch eq]; exact eq,ok⟩

end
end OwfCommit.SelectedData

import OwfCommit.Binding.GuardedJobIH

/-! Guarded triangular IH on the second branch after the public opening. -/
namespace OwfCommit.SecondJobGuard

open InteractiveHashing NativeHonestTree NativeTreeProtocol NativeTape.Reader NativeSenderOpening
open CausalIH GuardedJobIH PrivateStopping
open scoped Classical ENNReal
open private OwfCommit.GuardedJobIH.row_guard OwfCommit.GuardedJobIH.pivotOffset
  OwfCommit.GuardedJobIH.pivotOffset_le from OwfCommit.Binding.GuardedJobIH
open private OwfCommit.ExchangeGrammar.next_copy OwfCommit.ExchangeGrammar.localNext OwfCommit.ExchangeGrammar.next from OwfCommit.Trees.ExchangeGrammar
noncomputable section

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} (K : ProtocolGrid.KeyWire F) (f : FunctionFamily d)
  (n : ℕ) (normal : (ProtocolGrid.schedule K f).normal n = true)
private abbrev A := ProtocolGrid.schedule K f
variable (i : Fin ((A K f).copies.count n)) (prior later : Jobs) (id : ℕ) (N : NodeSpec)
private abbrev offset := i.val * (A K f).copies.span n
def branchIndex := offset K f n i + ((A K f).firstRounds n + 1)
def start := offset K f n i + (A K f).firstRounds n + 3 + clock prior
private abbrev R := ExchangeGrammar.rule K f
private abbrev sh := SourceCompletion.shape K f n normal i

variable (partition : secondOrder (sh K f n normal i) = prior ++ (id,N) :: later)
include partition

/-- A completed prefix selects the second branch by the receiver's digest-round reply.
The earlier opening gate has already been passed on surviving histories. -/
theorem senderOK (pivot : ℕ) (early : pivot < N.challenges) (answer : Bool) (t : Transcript) (msg : Message)
    (chosen : (t[branchIndex K f n i]?).map Prod.snd = some [true])
    (time : t.length = start K f n i prior + 2*pivot + OwfCommit.GuardedJobIH.pivotOffset answer) :
    (R K f).senderOK n t msg = pivotGuard answer msg := by
  let T := A K f
  let off := offset K f n i
  let pre := t.take off
  let loc := t.drop off
  let fmt := ExchangeGrammar.copyFormat (sh K f n normal i) (T.setup n)
  let delta := 2*pivot+OwfCommit.GuardedJobIH.pivotOffset answer
  have h := (ProtocolGrid.normal_iff K f n).mp normal
  have gram := (ExchangeGrammar.grammarAt K f n h (T.copies.pair n i).1 (T.copies.pair n i).2).1
  have fst : fmt.firstRounds = T.firstRounds n := gram.1
  have snd : clock (secondOrder (sh K f n normal i)) = T.secondRounds n := gram.2
  have total : T.secondRounds n = clock prior + N.rounds + clock later := by
    rw [← snd,partition]
    simp [clock, Nat.add_assoc]
  have pos : t.length = off + T.firstRounds n + 3 + clock prior + delta := by
    change t.length = off + T.firstRounds n + 3 + clock prior + 2*pivot + OwfCommit.GuardedJobIH.pivotOffset answer at time
    dsimp [delta]
    omega
  have startLE : off ≤ t.length := by omega
  have plen : pre.length = off := by rw [List.length_take,Nat.min_eq_left startLE]
  have llen : loc.length = T.firstRounds n + 3 + clock prior + delta := by rw [List.length_drop]; omega
  have inside : delta < N.rounds := by
    have b := OwfCommit.GuardedJobIH.pivotOffset_le answer
    change 2*pivot+OwfCommit.GuardedJobIH.pivotOffset answer < 2*N.challenges
    omega
  have fit : loc.length < T.copies.span n := by
    change loc.length < T.firstRounds n + 3 + T.secondRounds n+1
    omega
  have branch : fmt.choseSecond loc = true := by
    unfold ExchangeGrammar.CopyFormat.choseSecond
    change (((t.drop off)[fmt.firstRounds+1]?).map Prod.snd == some [true]) = true
    rw [fst,List.getElem?_drop]
    exact beq_iff_eq.mpr chosen
  have gate : ExchangeGrammar.openingGate (T.tree n (T.copies.pair n i).1 (T.copies.pair n i).2)
      (T.setup n) loc msg = true := by
    simp [ExchangeGrammar.openingGate,show loc.length ≠ T.firstRounds n+2 by omega]
  let first := fmt.openerPrefix ++ [⟨fun w => decide (fmt.outputWidth ≤ w.length),fun w => w == [true]⟩] ++
    ExchangeGrammar.phaseRules prior
  have length : first.length = T.firstRounds n + 3 + clock prior := by
    simp [first,ExchangeGrammar.CopyFormat.openerPrefix_length,ExchangeGrammar.phaseRules_length,fst,Nat.add_assoc]
    omega
  have listed : fmt.rules true = first ++ ExchangeGrammar.rowRules N.challenges N.outputWidth 0 ++
      (ExchangeGrammar.phaseRules later ++ [⟨fun w => w.length == fmt.outputWidth,List.isEmpty⟩]) := by
    have parts : fmt.second = prior ++ (id,N) :: later := partition
    simp [first,ExchangeGrammar.CopyFormat.rules,ExchangeGrammar.CopyFormat.remaining,parts,ExchangeGrammar.phaseRules,
      List.append_assoc]
  have split : pre ++ loc = t := List.take_append_drop ..
  change (OwfCommit.ExchangeGrammar.next K f n t).senderOK msg = _
  rw [← split,OwfCommit.ExchangeGrammar.next_copy K f n h i pre loc plen fit]
  change ((fmt.next loc).senderOK msg && ExchangeGrammar.openingGate (T.tree n _ _) (T.setup n) loc msg) = _
  rw [gate,Bool.and_true]
  unfold ExchangeGrammar.CopyFormat.next ExchangeGrammar.atExchange
  rw [branch,listed,List.append_assoc,show loc.length = first.length+delta by omega,
    List.getElem?_append_right (by omega),Nat.add_sub_cancel_left,
    List.getElem?_append_left (by rwa [ExchangeGrammar.rowRules_length])]
  have actual := OwfCommit.GuardedJobIH.row_guard N.challenges N.outputWidth 0 pivot early answer msg
  cases hit : (ExchangeGrammar.rowRules N.challenges N.outputWidth 0)[delta]? with
  | none => simp [delta,hit] at actual
  | some rule => simpa only [hit,Option.getD_some,Option.map_some,Option.some.injEq,delta] using actual

variable {C : Circuit} (D : Recording C)

/-- At any second job, replay on the exact same coins preserves the decoded
transcript, sender control, posterior quantum state, private record and abort. -/
theorem fixed_tape_replay (coins : Rows N.challenges N.outputWidth) (p : Row D)
    (chosen : (p.transcript[branchIndex K f n i]?).map Prod.snd = some [true])
    (atClock : p.transcript.length = start K f n i prior) :
    let j := start K f n i prior
    (ParentCountingLaw.drive D (R K f) n j (rowReplies 0 coins) (some p)).map
        (readJob D N.challenges N.outputWidth 0 j) =
      (wireReplay C ((R K f).valid n) N.challenges N.outputWidth 0 j coins (wireState D p)).map
        (Option.map fun x => (x.1,putMemory D p.memory x.2)) := by
  dsimp only
  apply drive_tagged D (R K f) n N.challenges N.outputWidth 0 _ coins (wireState D p) p.memory atClock
  intro a early answer t msg extension time permitted
  obtain ⟨tail,rfl⟩ := extension
  have old : branchIndex K f n i < p.transcript.length := by
    rw [atClock]
    unfold branchIndex start
    omega
  have branch : (((wireState D p).1 ++ tail)[branchIndex K f n i]?).map Prod.snd = some [true] := by
    change ((p.transcript ++ tail)[branchIndex K f n i]?).map Prod.snd = _
    rw [List.getElem?_append_left old]
    exact chosen
  rwa [← senderOK K f n normal i prior later id N partition a early answer _ msg branch time]

theorem job_wire (p : Row D)
    (chosen : (p.transcript[branchIndex K f n i]?).map Prod.snd = some [true])
    (atClock : p.transcript.length = start K f n i prior) :
    let j := start K f n i prior
    (ParentCountingLaw.freshRows D (R K f) n N.challenges N.outputWidth 0 j (some p)).map
        (readJob D N.challenges N.outputWidth 0 j) =
      ((NativeIHSource.uniformRows N.outputWidth N.challenges).bind fun coins =>
        wireReplay C ((R K f).valid n) N.challenges N.outputWidth 0 j coins (wireState D p)).map
        (Option.map fun x => (x.1,putMemory D p.memory x.2)) := by
  dsimp only
  rw [← ParentCountingLaw.freshRows_eq,PMF.map_bind,PMF.map_bind]
  apply congrArg (PMF.bind _)
  funext coins
  exact fixed_tape_replay K f n normal i prior later id N partition D coins p chosen atClock

end
end OwfCommit.SecondJobGuard

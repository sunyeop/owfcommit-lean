import OwfCommit.Binding.Reduction.UniformCollisionReadout

/-! Assemble the native public component, repetition, and slot choices in a
single typed program. The only challenger call is between its two stages. -/
namespace OwfCommit.UniformCollisionPublic

open NativeSenderOpening ProverInstruments PublicHashKey PrivateStopping HeavyParentInstrument
open UniformCollision UniformCollisionBackend
open scoped Classical
noncomputable section

section Generic

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} (I : Index F) (f : FunctionFamily d)
  (C : Circuit) (R : PublicStop.Rule) (n w : ℕ)
private abbrev A := ProtocolGrid.schedule I.wire f
private abbrev Comp := Fin ((A I f).componentsPred n+1)
private abbrev Repeat := Fin ((A I f).repetitionsPred n+1)
private abbrev copy := MarkedDecomposition.componentCopies (A I f) n
private abbrev active := PrivateStopping.componentActive (A I f) n

variable (D : Comp I f n → Recording C)
  (slots : (c : Comp I f n) → (D c).Memory → PreKeyRecorder.Lists F (A I f) n (2^w))
  (dummy : Bits (F.width n))

private abbrev choose (c : Comp I f n) : Predicate (D c) (A I f) n :=
  fun i t m x => PreKeyRecorder.choose I f n i t m (slots c x)

abbrev CopyLabel (c : Comp I f n) (j : Repeat I f n) := CopyMemory (D c) n I f (copy I f n c j) w
abbrev ComponentLabel (c : Comp I f n) := OrderedSelection.Memory (CopyLabel I f C n w D c)
abbrev Label := OrderedSelection.Memory (ComponentLabel I f C n w D)

private abbrev restoreLocal (c : Comp I f n) (j : Repeat I f n) := restoreCopy (D c) n I f (copy I f n c j) w

def restore (s : State C.memory) (m : Label I f C n w D) : OrderedPublic.Memory I f C n D (W := 2^w) :=
  restoreChoice (fun c => restoreChoice (restoreLocal I f C n w D c)) s m

def start : Program (Bits (F.width n) × Label I f C n w D) C.memory :=
  paddedFirst dummy (fun c => paddedFirst dummy (fun j =>
    copyFirst (D c) n R I f (copy I f n c j) w (choose I f C n w D slots c) (active I f n c) (slots c) dummy))

theorem start_law : ((start I f C R n w D slots dummy).run C.initial).map
    (fun out => (out.1.1,restore I f C n w D out.2 out.1.2)) = OrderedPublic.first I f C R n D slots dummy := by
  unfold start restore OrderedPublic.first
  apply paddedFirst_law
  intro c
  apply paddedFirst_law
  intro j
  exact copyFirst_law (D c) n R I f (copy I f n c j) w
    (choose I f C n w D slots c) (active I f n c) (slots c) dummy

variable (L : InstrumentReflection.Implementation C) (negate : Bool) (positive : 1 ≤ n)
  (blank : Fin C.memory)

def respond (key : Index.Keys F n) (target : Bits (F.width n)) :
    Label I f C n w D → Program (Option (Bits (F.width n))) C.memory :=
  paddedSecond fun c => paddedSecond fun j =>
    let i := copy I f n c j
    copySecond (D c) n R I f i w (choose I f C n w D slots c) (active I f n c) (slots c)
      (UniformCollisionReadout.terminalCode I f C R n i L negate positive blank) key target

theorem respond_law (key : Index.Keys F n) (target : Bits (F.width n)) (s : State C.memory)
    (m : Label I f C n w D) :
    ((respond I f C R n w D slots L negate positive blank key target m).run s).map Prod.fst =
      OrderedPublic.second I f C R n D slots L negate positive key target (restore I f C n w D s m) := by
  rcases m with _ | ⟨c,_ | ⟨j,y⟩⟩
  · simp only [respond,paddedSecond,Program.run_pure,PMF.pure_map]; rfl
  · simp only [respond,paddedSecond,Program.run_pure,PMF.pure_map]; rfl
  · let i := copy I f n c j
    exact copySecond_law (D c) n R I f i w (choose I f C n w D slots c) (active I f n c) (slots c) L negate positive
      (UniformCollisionReadout.terminalCode I f C R n i L negate positive blank)
      (UniformCollisionReadout.terminal_law I f C R n i L negate positive blank) key target y s

/-- This executable interface wires the saved physical state between the
two stages and allocates no extra commitment run after the key. -/
def compile : Length F n where
  dim := C.memory
  initial := C.initial
  Label := Label I f C n w D
  start := start I f C R n w D slots dummy
  respond := respond I f C R n w D slots L negate positive blank

theorem public_game : programGame (compile I f C R n w D slots dummy L negate positive blank) =
    OrderedPublic.experiment I f C R n D slots L negate positive dummy := by
  unfold programGame
  change ((start I f C R n w D slots dummy).run C.initial).bind _ =
    (OrderedPublic.first I f C R n D slots dummy).bind (fun out =>
      (Index.keys F n).bind fun key =>
        (OrderedPublic.second I f C R n D slots L negate positive key out.1 out.2).map
          (CompilerTarget.accepts (F.shiftedHash n key) out.1))
  rw [← start_law I f C R n w D slots dummy,PMF.bind_map]
  apply congrArg (((start I f C R n w D slots dummy).run C.initial).bind)
  funext out
  apply congrArg ((Index.keys F n).bind)
  funext key
  have law := congrArg (PMF.map (CompilerTarget.accepts (F.shiftedHash n key) out.1.1))
    (respond_law I f C R n w D slots L negate positive blank key out.1.1 out.2 out.1.2)
  rw [PMF.map_comp] at law
  exact law

/-- The same code identifier works at each supplied length, in the hash
family interpreted with the compiled all-length program generator. -/
theorem eventual_public_game {N : ℕ} (family : ∀ m, N ≤ m → Length F m) (h : N ≤ n)
    (built : family n h = compile I f C R n w D slots dummy L negate positive blank) :
    (typedHash F (fun _ : Unit => eventual F N family)).targetHashGame.experiment () n =
      OrderedPublic.experiment I f C R n D slots L negate positive dummy := by
  rw [experiment_run]
  rw [eventual_at F N n family h,built,public_game]

end Generic

section Heavy

open private OwfCommit.PublicModel.positive from OwfCommit.Binding.Reduction.PublicModel
open private OwfCommit.HeavyCollisionProgram.recording from OwfCommit.Recording.HeavySources.CollisionProgram
open private OwfCommit.TrialDilation.memory_positive from OwfCommit.Recording.Estimates.TrialDilation

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} {I : Index F} {f : FunctionFamily d}
  {n : ℕ} {normal : (A I f).normal n = true} {sign : Bool}
  (Q : PublicModel.Recorder I f n normal sign)

private theorem experiment_width {W V : ℕ} [NeZero W] [NeZero V] (width : W = V)
    (D : Comp I f n → Recording Q.circuit)
    (slots : (c : Comp I f n) → (D c).Memory → PreKeyRecorder.Lists F (A I f) n W)
    (blank : Bits (F.width n)) :
    OrderedPublic.experiment I f Q.circuit (ExchangeGrammar.rule I.wire f) n D
      (fun c m i l => slots c m i (Fin.cast width.symm l)) Q.reflects sign
      (OwfCommit.PublicModel.positive I f normal) blank =
    OrderedPublic.experiment I f Q.circuit (ExchangeGrammar.rule I.wire f) n D slots Q.reflects sign
      (OwfCommit.PublicModel.positive I f normal) blank := by
  subst V
  rfl

/-- The raw-log recording program at a scheduled power-of-two slot width. -/
def heavyCode (w : ℕ) (width : Q.W = 2^w) : Length F n :=
  compile I f Q.circuit (ExchangeGrammar.rule I.wire f) n w (OwfCommit.HeavyCollisionProgram.recording Q)
    (fun _ x i l => x.lists i (Fin.cast width.symm l)) (fun _ => false) Q.reflects sign
    (OwfCommit.PublicModel.positive I f normal) ⟨0,OwfCommit.TrialDilation.memory_positive Q.circuit⟩

theorem heavy_game (w : ℕ) (width : Q.W = 2^w) : programGame (heavyCode Q w width) = Q.collision := by
  unfold heavyCode
  rw [public_game]
  exact experiment_width Q width (OwfCommit.HeavyCollisionProgram.recording Q) (fun _ x => x.lists) (fun _ => false)

theorem eventual_heavy_game {N : ℕ} (family : ∀ m, N ≤ m → Length F m) (h : N ≤ n)
    (w : ℕ) (width : Q.W = 2^w) (built : family n h = heavyCode Q w width) :
    (typedHash F (fun _ : Unit => eventual F N family)).targetHashGame.experiment () n = Q.collision := by
  rw [experiment_run]
  rw [eventual_at F N n family h,built,heavy_game]

variable {N : ℕ} (normalFrom : ∀ m, N ≤ m → (A I f).normal m = true)
  (recorders : ∀ m (h : N ≤ m), PublicModel.Recorder I f m (normalFrom m h) sign)
  (exponent : ℕ → ℕ) (powerOfTwo : ∀ m h, (recorders m h).W = 2^(exponent m))

/-- Close a single native attacker over the given recorder generator. -/
def heavyFamily : Attack F :=
  eventual F N (fun m h => heavyCode (recorders m h) (exponent m) (powerOfTwo m h))

theorem heavyFamily_game (m : ℕ) (h : N ≤ m) :
    (typedHash F (fun _ : Unit => heavyFamily normalFrom recorders exponent powerOfTwo)).targetHashGame.experiment () m =
      (recorders m h).collision := by
  exact eventual_heavy_game (recorders m h)
    (fun j hj => heavyCode (recorders j hj) (exponent j) (powerOfTwo j hj)) h (exponent m) (powerOfTwo m h) rfl

/-- Run the compiled native program in an existing adversary language
whose independent stage interfaces register this single program. -/
theorem registered_heavy_game {attack : F.Attack}
    (registration : Registration F attack (heavyFamily normalFrom recorders exponent powerOfTwo))
    (m : ℕ) (h : N ≤ m) : (recorders m h).collision = F.targetHashGame.experiment attack m := by
  rw [registration.experiment]
  change _ = programGame (eventual F N _ m)
  rw [eventual_at _ _ _ _ h,heavy_game]

end Heavy

end
end OwfCommit.UniformCollisionPublic

import V19UniformCollision
import V19HeavyCollisionProgram

/-! Interpret the two-stage hash interface by finite adaptive instrument
programs. The challenge is an input of the response program alone. -/
namespace OwfCommit.V19UniformCollisionBackend

open NativeSenderOpening ProverInstruments V19HeavyParentInstrument V19PublicKey V19PrivateStopping
open V19UniformCollision
open scoped Classical ComplexOrder
noncomputable section

structure Length (F : NativeTargetHash.Family) (n : ℕ) where
  dim : ℕ
  initial : State dim
  Label : Type
  start : Program (Bits (F.width n) × Label) dim
  respond : Index.Keys F n → Bits (F.width n) → Label → Program (Option (Bits (F.width n))) dim

abbrev Attack (F : NativeTargetHash.Family) := (n : ℕ) → Length F n

/-- Keep the same base hash and interpret the attack fields with typed
programs. The interpreter transfers the live register separately from labels. -/
def typedHash (F : NativeTargetHash.Family) {Code : Type} (compile : Code → Attack F) : NativeTargetHash.Family where
  input := F.input
  output := F.output
  compresses := F.compresses
  Key := F.Key
  keygen := F.keygen
  hash := F.hash
  Attack := Code
  Memory a n := (compile a n).Label × State (compile a n).dim
  first a n := ((compile a n).start.run (compile a n).initial).map
    (fun p => (NativeTargetHash.pack.symm p.1.1,p.1.2,p.2))
  second a n k s x m := (((compile a n).respond (k,s) (NativeTargetHash.pack x) m.1).run m.2).map
    (fun p => p.1.map NativeTargetHash.pack.symm)

def index {F : NativeTargetHash.Family} (I : Index F) {Code : Type} (compile : Code → Attack F) :
    Index (typedHash F compile) where
  length := I.length
  index := I.index
  uniform := I.uniform

theorem first_run {F : NativeTargetHash.Family} {Code : Type} (compile : Code → Attack F) (id : Code) (n : ℕ) :
    let a := compile id
    (typedHash F compile).targetHashGame.first id n = ((a n).start.run (a n).initial).map
      (fun p => (p.1.1,p.1.2,p.2)) := by
  let a := compile id
  change ((((a n).start.run (a n).initial).map
    (fun p => (NativeTargetHash.pack.symm p.1.1,p.1.2,p.2))).map
    (fun p => (NativeTargetHash.pack p.1,p.2))) = _
  rw [PMF.map_comp]
  simp only [Function.comp_def,Equiv.apply_symm_apply]
  rfl

theorem second_run {F : NativeTargetHash.Family} {Code : Type} (compile : Code → Attack F) (id : Code)
    (n : ℕ) (k : Index.Keys F n) (x : Bits (F.width n)) (m : (typedHash F compile).Memory id n) :
    let a := compile id
    (typedHash F compile).targetHashGame.second id n k x m = (((a n).respond k x m.1).run m.2).map Prod.fst := by
  let a := compile id
  change (((((a n).respond (k.1,k.2) (NativeTargetHash.pack (NativeTargetHash.pack.symm x)) m.1).run m.2).map
    (fun p => p.1.map NativeTargetHash.pack.symm)).map (Option.map NativeTargetHash.pack)) = _
  rw [Equiv.apply_symm_apply,PMF.map_comp]
  congr 1
  funext p
  rcases p with ⟨_ | x,s⟩ <;> simp

def programGame {F : NativeTargetHash.Family} {n : ℕ} (a : Length F n) : PMF Bool :=
  (a.start.run a.initial).bind fun p =>
    (Index.keys F n).bind fun key =>
      ((a.respond key p.1.1 p.1.2).run p.2).map
        (fun o => CompilerTarget.accepts (F.shiftedHash n key) p.1.1 o.1)

theorem experiment_run {F : NativeTargetHash.Family} {Code : Type} (compile : Code → Attack F)
    (id : Code) (n : ℕ) : (typedHash F compile).targetHashGame.experiment id n = programGame (compile id n) := by
  unfold TargetHashGame.experiment programGame
  rw [first_run]
  dsimp only
  erw [PMF.bind_map]
  congr 1
  funext p
  have hk : (typedHash F compile).targetHashGame.keygen n = Index.keys F n := rfl
  erw [hk]
  apply congrArg ((Index.keys F n).bind)
  funext key
  erw [second_run compile id n,PMF.map_comp]
  congr 1
  funext out
  rcases out with ⟨_ | x,s⟩ <;> rfl

/-- Registration in an existing attack language, stated at its two wire
interfaces. The store decoder runs on the compiled physical packet. -/
structure Registration (F : NativeTargetHash.Family) (attack : F.Attack) (a : Attack F) where
  store : ∀ n, (a n).Label → State (a n).dim → F.Memory attack n
  first : ∀ n, F.first attack n = ((a n).start.run (a n).initial).map
    (fun p => (NativeTargetHash.pack.symm p.1.1,store n p.1.2 p.2))
  second : ∀ n (key : F.Key n) (shift : Bits (F.input n))
    (p : (Bits (F.width n) × (a n).Label) × State (a n).dim),
    key ∈ (F.keygen n).support → p ∈ ((a n).start.run (a n).initial).support →
    F.second attack n key shift (NativeTargetHash.pack.symm p.1.1) (store n p.1.2 p.2) =
      (((a n).respond (key,shift) p.1.1 p.1.2).run p.2).map (fun x => x.1.map NativeTargetHash.pack.symm)

private theorem bind_agree {X Y : Type} (μ : PMF X) (K L : X → PMF Y)
    (same : ∀ x ∈ μ.support, K x = L x) : μ.bind K = μ.bind L := by
  rw [← PMF.bindOnSupport_eq_bind μ K,← PMF.bindOnSupport_eq_bind μ L]
  congr 1
  exact funext fun x => funext fun h => same x h

theorem Registration.experiment {F : NativeTargetHash.Family} {attack : F.Attack} {a : Attack F}
    (H : Registration F attack a) (n : ℕ) : F.targetHashGame.experiment attack n = programGame (a n) := by
  unfold TargetHashGame.experiment programGame
  have packed : F.targetHashGame.first attack n = ((a n).start.run (a n).initial).map
      (fun p => (p.1.1,H.store n p.1.2 p.2)) := by
    change (F.first attack n).map _ = _
    rw [H.first,PMF.map_comp]
    simp only [Function.comp_def,Equiv.apply_symm_apply]
  rw [packed]
  erw [PMF.bind_map]
  apply bind_agree ((a n).start.run (a n).initial)
  intro out reached
  change (Index.keys F n).bind _ = (Index.keys F n).bind _
  apply bind_agree
  rintro ⟨key,shift⟩ hk
  have original : key ∈ (F.keygen n).support := by
    change (key,shift) ∈ ((F.keygen n).bind fun k =>
      (PMF.uniformOfFintype (Bits (F.input n))).map (k,·)).support at hk
    obtain ⟨k,hk,out⟩ := (PMF.mem_support_bind_iff _ _ _).mp hk
    obtain ⟨v,_,same⟩ := (PMF.mem_support_map_iff _ _ _).mp out
    have eq : k = key := congrArg Prod.fst same
    exact eq ▸ hk
  have replay := H.second n key shift out original reached
  change ((F.second attack n key shift (NativeTargetHash.pack.symm out.1.1) (H.store n out.1.2 out.2)).map
    (Option.map NativeTargetHash.pack)).map _ = _
  erw [replay,PMF.map_comp,PMF.map_comp]
  congr 1
  funext p
  rcases p with ⟨_ | x,s⟩
  · rfl
  · change CompilerTarget.accepts (F.shiftedHash n (key,shift)) out.1.1
       (some (NativeTargetHash.pack (NativeTargetHash.pack.symm x))) = _
    rw [Equiv.apply_symm_apply]

def inactive (F : NativeTargetHash.Family) (n : ℕ) : Length F n where
  dim := 1
  initial := ⟨1,Matrix.PosSemidef.one,by simp⟩
  Label := Unit
  start := Program.pure (fun _ => false,()) 1
  respond _ _ _ := Program.pure none 1

/-- One length-indexed attacker, with a deterministic failure program at
short lengths. Each active length supplies code in the same language. -/
def eventual (F : NativeTargetHash.Family) (N : ℕ) (compile : ∀ n, N ≤ n → Length F n) : Attack F :=
  fun n => if h : N ≤ n then compile n h else inactive F n

theorem eventual_at (F : NativeTargetHash.Family) (N n : ℕ) (compile : ∀ n, N ≤ n → Length F n) (h : N ≤ n) :
    eventual F N compile n = compile n h := by simp [eventual,h]

theorem inactive_game (F : NativeTargetHash.Family) (N n : ℕ) (compile : ∀ n, N ≤ n → Length F n) (h : n < N) :
    (typedHash F (fun _ : Unit => eventual F N compile)).targetHashGame.experiment () n = PMF.pure false := by
  have code : eventual F N compile n = inactive F n := by simp [eventual,Nat.not_le_of_lt h]
  rw [experiment_run]
  change programGame (eventual F N compile n) = _
  rw [code]
  simp only [programGame,inactive,Program.run_pure,PMF.pure_map,CompilerTarget.accepts,
    Option.any_none,PMF.bind_const]

section Copy

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} (I : Index F) (f : FunctionFamily d)
  {C : Circuit} (D : Recording C) (R : PublicStop.Rule) (n : ℕ)
private abbrev S := V19Grid.schedule I.wire f
variable (i : Fin ((S I f).copies.count n)) (w : ℕ)
  (choose : Predicate D (S I f) n) (active : Active (S I f) n)
  (slots : D.Memory → Fin ((S I f).copies.count n) → V19RecordedRun.Slots F n (2^w))

abbrev Terminal (C : Circuit) (n : ℕ) := V19KeyInjection.Tape (S I f) n → Bits (F.width n) → Option (Bits (F.width n)) →
  Transcript → C.Control → Program (Option (Bits (F.width n))) C.memory

def nativeCopy (dummy : Bits (F.width n)) (read : Terminal I f C n) : Length F n where
  dim := C.memory
  initial := C.initial
  Label := CopyMemory D n I f i w
  start := copyFirst D n R I f i w choose active slots dummy
  respond := copySecond D n R I f i w choose active slots read

/-- With the local terminal implementation, the packed game for the typed
backend agrees with the physical ordered collision experiment on this copy. -/
theorem copy_game (dummy : Bits (F.width n)) (read : Terminal I f C n)
    (L : V19InstrumentReflection.Implementation C) (negate : Bool) (positive : 1 ≤ n)
    (read_law : ∀ tape target x t c ρ, ((read tape target x t c).run ρ).map Prod.fst =
      V19RecordedCollision.candidate I f C R n i L negate positive target x tape (some ⟨tape,t,c,ρ⟩))
    {Code : Type} (compile : Code → Attack F) (id : Code)
    (program : compile id n = nativeCopy I f D R n i w choose active slots dummy read) :
    (typedHash F compile).targetHashGame.experiment id n =
      V19OrderedCollision.experiment I f D R n i choose active slots L negate dummy positive := by
  rw [experiment_run,program]
  unfold programGame V19OrderedCollision.experiment
  change ((copyFirst D n R I f i w choose active slots dummy).run C.initial).bind _ = _
  rw [← copyFirst_law D n R I f i w choose active slots dummy,PMF.bind_map]
  congr 1
  funext out
  congr 1
  funext key
  have law := congrArg (PMF.map (CompilerTarget.accepts (F.shiftedHash n key) out.1.1))
    (copySecond_law D n R I f i w choose active slots L negate positive read read_law key out.1.1 out.1.2 out.2)
  rw [PMF.map_comp] at law
  exact law

end Copy

section Padding

open V19PendingSelection

variable {F : NativeTargetHash.Family} {n dim J : ℕ} {M : Fin J → Type}

/-- The two public selectors use the same bounded binary sampler. On
padding, the first stage announces a dummy and the second stage aborts. -/
def paddedFirst (dummy : Bits (F.width n)) (start : (j : Fin J) → Program (Bits (F.width n) × M j) dim) :
    Program (Bits (F.width n) × V19OrderedSelection.Memory M) dim :=
  (slotCoins dim (Nat.clog 2 J)).continueWith fun p =>
    match decodePosition J p with
    | none => Program.pure (dummy,none) _
    | some j => (start j).continueWith fun out => Program.pure (out.1,some ⟨j,out.2⟩) _

def paddedSecond
    (answer : (j : Fin J) → M j → Program (Option (Bits (F.width n))) dim) :
    V19OrderedSelection.Memory M → Program (Option (Bits (F.width n))) dim
  | none => Program.pure none _
  | some ⟨j,m⟩ => answer j m

def restoreChoice {N : Fin J → Type} (restore : (j : Fin J) → State dim → M j → N j)
    (s : State dim) (m : V19OrderedSelection.Memory M) : V19OrderedSelection.Memory N :=
  m.map fun ⟨j,x⟩ => ⟨j,restore j s x⟩

theorem paddedFirst_law {N : Fin J → Type} (dummy : Bits (F.width n))
    (start : (j : Fin J) → Program (Bits (F.width n) × M j) dim)
    (restore : (j : Fin J) → State dim → M j → N j) (s : State dim)
    (first : (j : Fin J) → PMF (Bits (F.width n) × N j))
    (law : ∀ j, ((start j).run s).map (fun out => (out.1.1,restore j out.2 out.1.2)) = first j) :
    ((paddedFirst (F := F) dummy start).run s).map
        (fun out => (out.1.1,restoreChoice restore out.2 out.1.2)) =
      V19OrderedSelection.first n dummy first := by
  rw [paddedFirst,Program.run_continueWith,slotCoins_law,PMF.map_bind,PMF.bind_map,
    V19OrderedSelection.first,select_uniform,PMF.bind_map]
  congr 1
  funext p
  dsimp only [Function.comp_def]
  cases h : decodePosition J p with
  | none => simp only [Program.run_pure,PMF.pure_map]; rfl
  | some j =>
    simp only [Program.run_continueWith,PMF.map_bind,Program.run_pure,PMF.pure_map]
    rw [← law j,PMF.map_comp]
    rfl

theorem paddedSecond_law {N : Fin J → Type}
    (answer : (j : Fin J) → M j → Program (Option (Bits (F.width n))) dim)
    (restore : (j : Fin J) → State dim → M j → N j) (s : State dim)
    (read : (j : Fin J) → N j → PMF (Option (Bits (F.width n))))
    (law : ∀ j m, ((answer j m).run s).map Prod.fst = read j (restore j s m))
    (m : V19OrderedSelection.Memory M) :
    ((paddedSecond (F := F) answer m).run s).map Prod.fst =
      (restoreChoice restore s m).elim (PMF.pure none) (fun ⟨j,m⟩ => read j m) := by
  rcases m with _ | ⟨j,m⟩
  · simp only [paddedSecond,Program.run_pure,PMF.pure_map]; rfl
  · exact law j m

end Padding

end
end OwfCommit.V19UniformCollisionBackend

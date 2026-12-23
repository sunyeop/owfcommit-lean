import V19OpeningCommonLayoutPadding
import V19OpeningCommonLayoutAlgebra

/-! Both reached answers share the private register, including its
initialized basis. The two flag wires distinguish their responses. -/
namespace OwfCommit.V19OpeningCommonLayout

open ClassicalInteraction Matrix SimulatorCost V19FiniteGateSet
open V19OpeningNativeControl (enableWire scratchWire dataWire)
open V19CHVStartupWirePadding (pairBasis)
open V19CHVStartupRoutingWires (renameWord)
open V19OpeningCommonLayoutPadding (grow)
open V19SharedOpening (Word)

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000

open private OwfCommit.V19CHVStartupRoutingWires.renameBits OwfCommit.V19CHVStartupRoutingWires.renameBits_at
  OwfCommit.V19CHVStartupRoutingWires.renameBasis OwfCommit.V19CHVStartupRoutingWires.renameBasis_apply
  OwfCommit.V19CHVStartupRoutingWires.run_rename from V19CHVStartupRoutingWires
open private OwfCommit.V19OpeningNativeControl.data_ne_enable OwfCommit.V19OpeningNativeControl.data_ne_scratch
  OwfCommit.V19OpeningNativeControl.enable_ne_scratch from V19OpeningNativeControl
open private OwfCommit.V19OpeningNativeSourceCall.sector OwfCommit.V19OpeningNativeSourceCall.sizeEq
  from V19OpeningNativeSourceCall
open private OwfCommit.V19OpeningCommonLayoutPadding.inner_product from V19OpeningCommonLayoutPadding

abbrev width (p e : ℕ) := p+1+e+2

def flags : Bool × Bool ≃ Bits 2 where
  toFun tag i := if i = 0 then tag.1 else tag.2
  invFun x := (x 0,x 1)
  left_inv a := by simp
  right_inv x := by funext i; fin_cases i <;> simp

abbrev Address (p e : ℕ) := ((Fin (2^p) × Fin 2) × Fin (2^e)) × (Bool × Bool)

/-- Decode the private input, borrowed wire, environment, and two flags. -/
def address (p e : ℕ) : Address p e ≃ Fin (2^(width p e)) :=
  (Equiv.prodCongr ((Equiv.prodCongr (pairBasis p 1) (Equiv.refl _)).trans (pairBasis (p+1) e))
    (flags.trans (basis 2))).trans (pairBasis (p+1+e) 2)

theorem address_bits (p e : ℕ) (a : Fin (2^p)) (r : Fin 2) (s : Fin (2^e)) (u v : Bool) :
    address p e (((a,r),s),(u,v)) =
      basis (width p e) (Fin.append ((basis (p+1+e)).symm (pairBasis (p+1) e (pairBasis p 1 (a,r),s)))
        (flags (u,v))) := by
  change pairBasis (p+1+e) 2 (pairBasis (p+1) e (pairBasis p 1 (a,r),s),basis 2 (flags (u,v))) = _
  rw [V19CHVStartupWirePadding.pairBasis_apply,Equiv.symm_apply_apply]

private def exchangeFlags (q : ℕ) (b : Bool) : Equiv.Perm (Fin (q+2)) :=
  if b then Equiv.swap (enableWire q) (scratchWire q) else Equiv.refl _

private def branchFlags (b : Bool) : Bool × Bool := (!b,b)

def inputRail (p e : ℕ) (r : Fin 2) : Fin (2^p) ↪ Fin (2^(width p e)) where
  toFun a := address p e (((a,r),0),(false,false))
  inj' _ _ h := congrArg (fun x : Address p e => x.1.1.1) ((address p e).injective h)

def inputCoord (p e : ℕ) : Fin (2^p) ↪ Fin (2^(width p e)) := inputRail p e 0

def liveRail {p d e : ℕ} (fit : d ≤ e) (b : Bool) (r : Fin 2) : Fin (2^p*2^d) ↪ Fin (2^(width p e)) where
  toFun i := let row := finProdFinEquiv.symm i
    address p e (((row.1,r),V19OpeningCommonLayoutPadding.liveEnvironment fit row.2),branchFlags b)
  inj' i j h := by
    have tag := (address p e).injective h
    apply finProdFinEquiv.symm.injective
    exact Prod.ext (congrArg (fun x : Address p e => x.1.1.1) tag)
      ((V19OpeningCommonLayoutPadding.liveEnvironment fit).injective
        (congrArg (fun x : Address p e => x.1.2) tag))

def liveCoord {p d e : ℕ} (fit : d ≤ e) (b : Bool) : Fin (2^p*2^d) ↪ Fin (2^(width p e)) :=
  liveRail fit b 0

private theorem liveRail_at {p d e : ℕ} (fit : d ≤ e) (b : Bool) (r : Fin 2)
    (a : Fin (2^p)) (s : Fin (2^d)) :
    liveRail fit b r (finProdFinEquiv (a,s)) =
      address p e (((a,r),V19OpeningCommonLayoutPadding.environment fit (s,0)),branchFlags b) := by
  change address p e
    (((((finProdFinEquiv.symm (finProdFinEquiv (a,s))).1),r),
      V19OpeningCommonLayoutPadding.environment fit ((finProdFinEquiv.symm (finProdFinEquiv (a,s))).2,0)),branchFlags b) = _
  rw [Equiv.symm_apply_apply]

theorem input_ne_live {p d e : ℕ} (fit : d ≤ e) (b : Bool)
    (a : Fin (2^p)) (i : Fin (2^p*2^d)) : inputCoord p e a ≠ liveCoord (p := p) fit b i := by
  intro same
  have flag := congrArg (fun x : Address p e => x.2) ((address p e).injective same)
  cases b <;> simp [branchFlags] at flag

theorem live_disjoint {p d₀ d₁ e : ℕ} (fit₀ : d₀ ≤ e) (fit₁ : d₁ ≤ e)
    (i : Fin (2^p*2^d₀)) (j : Fin (2^p*2^d₁)) :
    liveCoord (p := p) fit₀ false i ≠ liveCoord (p := p) fit₁ true j := by
  intro same
  have flag := congrArg (fun x : Address p e => x.2) ((address p e).injective same)
  change (true,false) = (false,true) at flag
  simp at flag

private theorem swap_bits {q : ℕ} (x : Bits q) (u v : Bool) :
    OwfCommit.V19CHVStartupRoutingWires.renameBits (exchangeFlags q true) (Fin.append x (flags (u,v))) = Fin.append x (flags (v,u)) := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j : Fin 2 => ?_) i
  · change (Fin.append x (flags (u,v))) ((Equiv.swap (enableWire q) (scratchWire q)).symm (dataWire j)) = _
    rw [Equiv.symm_swap, Equiv.swap_apply_of_ne_of_ne (OwfCommit.V19OpeningNativeControl.data_ne_enable j)
      (OwfCommit.V19OpeningNativeControl.data_ne_scratch j),Fin.append_left,Fin.append_left]
  · fin_cases j
    · change (Fin.append x (flags (u,v))) ((Equiv.swap (enableWire q) (scratchWire q)).symm (enableWire q)) = _
      simp [flags]
    · change (Fin.append x (flags (u,v))) ((Equiv.swap (enableWire q) (scratchWire q)).symm (scratchWire q)) = _
      simp [flags]

private theorem renamed_address {p e : ℕ} (b : Bool) (a : Fin (2^p)) (r : Fin 2)
    (s : Fin (2^e)) (u v : Bool) :
    OwfCommit.V19CHVStartupRoutingWires.renameBasis (exchangeFlags (p+1+e) b) (address p e (((a,r),s),(u,v))) =
      address p e (((a,r),s),(if b then (v,u) else (u,v))) := by
  cases b
  · simp [exchangeFlags,OwfCommit.V19CHVStartupRoutingWires.renameBasis,OwfCommit.V19CHVStartupRoutingWires.renameBits]
  · change OwfCommit.V19CHVStartupRoutingWires.renameBasis (exchangeFlags (p+1+e) true) (address p e (((a,r),s),(u,v))) =
      address p e (((a,r),s),(v,u))
    rw [address_bits,address_bits,OwfCommit.V19CHVStartupRoutingWires.renameBasis_apply,swap_bits]

def word {p e : ℕ} (answers : Bool → Word (2^p) (2^p)) (fit : ∀ b, (answers b).env ≤ e)
    (b : Bool) : V19OpeningControlledGate.Word (width p e) :=
  renameWord (exchangeFlags (p+1+e) b) (V19OpeningNativeCanonical.word (Nat.zero_lt_succ p) (grow (answers b) (fit b)))

def raw {p e : ℕ} (answers : Bool → Word (2^p) (2^p)) (fit : ∀ b, (answers b).env ≤ e)
    (b : Bool) : List RawStep := (word answers fit b).map V19GateStream.rawStep

open private OwfCommit.V19GateStream.validate_word_raw from V19GateStream

@[simp] theorem decode_raw {p e : ℕ} (answers : Bool → Word (2^p) (2^p)) (fit : ∀ b, (answers b).env ≤ e)
    (b : Bool) : (raw answers fit b).mapM (decodeStep (width p e)) = some (word answers fit b) :=
  OwfCommit.V19GateStream.validate_word_raw _

theorem word_length {p e : ℕ} (answers : Bool → Word (2^p) (2^p)) (fit : ∀ b, (answers b).env ≤ e)
    (b : Bool) : (word answers fit b).length ≤ 128*(answers b).gates.length + 2*(e+1) + (e+2)^3 := by
  simpa [word] using V19OpeningNativeCanonical.word_length (Nat.zero_lt_succ p) (grow (answers b) (fit b))

noncomputable section
open scoped Classical

theorem native_live_at {p e : ℕ} (W : Word (2^(p+1)) (2^(p+1))) (env : W.env = e)
    (a : Fin (2^p)) (r : Fin 2) (s : Fin (2^W.env)) (u : Bool) :
    Fin.cast (congrArg (fun j => 2^(width p j)) env)
      (V19OpeningNativeSourceCall.live W u (finProdFinEquiv (pairBasis p 1 (a,r),s))) =
      address p e (((a,r),Fin.cast (congrArg (2^·) env) s),(u,false)) := by
  subst e
  change V19OpeningNativeControl.encoding u
    (Fin.cast (OwfCommit.V19OpeningNativeSourceCall.sizeEq W) (finProdFinEquiv (pairBasis p 1 (a,r),s))) = _
  rw [OwfCommit.V19OpeningCommonLayoutPadding.inner_product,address_bits,V19CHVStartupWirePadding.pairBasis_apply,
    V19OpeningNativeControl.encoding_at]
  simp only [V19CHVStartupWirePadding.pairBasis_apply,Equiv.symm_apply_apply]
  apply congrArg (basis (width p W.env))
  funext i
  refine Fin.addCases (fun j => ?_) (fun j : Fin 2 => ?_) i
  · simp
  · fin_cases j <;> simp [V19OpeningNativeControl.bits,flags]

/-- The compiled branch has the same full matrix as the native reflection
in its explicit branch flag coordinates. -/
theorem native_entry {p e : ℕ} (answers : Bool → Word (2^p) (2^p)) (fit : ∀ b, (answers b).env ≤ e)
    (b : Bool) (a a' : Fin (2^p)) (r r' : Fin 2) (s s' : Fin (2^e)) (u v u' v' : Bool) :
    run (word answers fit b) (address p e (((a,r),s),if b then (v,u) else (u,v)))
      (address p e (((a',r'),s'),if b then (v',u') else (u',v'))) =
      let W := grow (answers b) (fit b)
      V19ResponseReflection.matrix
        (ProverResponseLaw.insert (W.blank.trans (V19OpeningNativeSourceCall.live W false)))
        (ProverResponseLaw.insert (V19OpeningNativeSourceCall.live W true) * W.columns)
        (address p e (((a,r),s),(u,v))) (address p e (((a',r'),s'),(u',v'))) := by
  rw [← renamed_address b a r s u v,← renamed_address b a' r' s' u' v',word,
    OwfCommit.V19CHVStartupRoutingWires.run_rename]
  simp only [Matrix.submatrix_apply,Equiv.symm_apply_apply]
  rw [V19OpeningNativeCanonical.reflection_exact _ _ (V19OpeningCommonLayoutPadding.grow_blank _ _)]

open private OwfCommit.NativeResponseSectors.insert_gram OwfCommit.NativeResponseSectors.multiply_insert
  OwfCommit.NativeResponseSectors.insert_mul_entry OwfCommit.NativeResponseSectors.insert_mul_outside
  from NativeResponseSectors
open private OwfCommit.V19NPLocalResponse.insert_comp from V19NPLocalResponse

local notation "ins" => ProverResponseLaw.insert

private def tagged {p e : ℕ} (W : Word (2^(p+1)) (2^(p+1))) (env : W.env = e) (b u : Bool) :
    Fin (2^(p+1)*2^W.env) ↪ Fin (2^(width p e)) :=
  (V19OpeningNativeSourceCall.live W u).trans
    ((finCongr (congrArg (fun j => 2^(width p j)) env)).toEmbedding.trans
      (OwfCommit.V19CHVStartupRoutingWires.renameBasis (exchangeFlags (p+1+e) b)).toEmbedding)

private theorem tagged_at {p e : ℕ} (W : Word (2^(p+1)) (2^(p+1))) (env : W.env = e)
    (a : Fin (2^p)) (r : Fin 2) (s : Fin (2^W.env)) (b u : Bool) :
    tagged W env b u (finProdFinEquiv (pairBasis p 1 (a,r),s)) =
      address p e (((a,r),Fin.cast (congrArg (2^·) env) s),(if b then (false,u) else (u,false))) := by
  change OwfCommit.V19CHVStartupRoutingWires.renameBasis (exchangeFlags (p+1+e) b)
    (Fin.cast (congrArg (fun j => 2^(width p j)) env)
      (V19OpeningNativeSourceCall.live W u (finProdFinEquiv (pairBasis p 1 (a,r),s)))) = _
  rw [native_live_at W env,renamed_address]

def wideInput (p e : ℕ) : Fin (2^(p+1)) ↪ Fin (2^(width p e)) where
  toFun j := let (a,r) := (pairBasis p 1).symm j
    address p e (((a,r),0),(false,false))
  inj' a b h := by
    have same := congrArg (fun x : Address p e => x.1.1) ((address p e).injective h)
    exact (pairBasis p 1).symm.injective same

def privateRail (p : ℕ) (r : Fin 2) : Fin (2^p) ↪ Fin (2^(p+1)) where
  toFun j := pairBasis p 1 (j,r)
  inj' _ _ h := congrArg Prod.fst ((pairBasis p 1).injective h)

theorem input_slice (p e : ℕ) (r : Fin 2) :
    ins (wideInput p e) * ins (privateRail p r) = ins (inputRail p e r) := by
  rw [OwfCommit.V19NPLocalResponse.insert_comp]
  apply congrArg ins
  apply Function.Embedding.ext
  intro j
  change (wideInput p e) (pairBasis p 1 (j,r)) = _
  simp [wideInput, inputRail]

/-- The physical response columns, with both values of the private spectator. -/
def response {p e : ℕ} (W : Word (2^p) (2^p)) (fit : W.env ≤ e) (b : Bool) :
    Matrix (Fin (2^(width p e))) (Fin (2^(p+1))) ℂ :=
  ins (tagged (grow W fit) rfl b true) * (grow W fit).columns

private theorem reindex_insert {d a c : ℕ} (E : Fin d ↪ Fin a) (f : Fin a ≃ Fin c) :
    (ins E).submatrix f.symm id = ins (E.trans f.toEmbedding) := by
  ext i j : 1
  change (if f.symm i = E j then 1 else 0) = if i = f (E j) then 1 else 0
  simp only [Equiv.symm_apply_eq]

theorem reflection_exact {p e : ℕ} (answers : Bool → Word (2^p) (2^p)) (fit : ∀ b, (answers b).env ≤ e)
    (b : Bool) :
    run (word answers fit b) =
      V19ResponseReflection.matrix (ins (wideInput p e)) (response (answers b) (fit b) b) := by
  let G := grow (answers b) (fit b)
  let f := OwfCommit.V19CHVStartupRoutingWires.renameBasis (exchangeFlags (p+1+e) b)
  let J := ins (G.blank.trans (V19OpeningNativeSourceCall.live G false))
  let E := ins (V19OpeningNativeSourceCall.live G true)
  have hJ : J.submatrix f.symm id = ins (wideInput p e) := by
    change (ins (G.blank.trans (V19OpeningNativeSourceCall.live G false))).submatrix f.symm id = _
    rw [reindex_insert]
    apply congrArg ins
    apply Function.Embedding.ext
    intro a
    obtain ⟨⟨j,r⟩,rfl⟩ := (pairBasis p 1).surjective a
    change tagged G (e := e) rfl b false (G.blank (pairBasis p 1 (j,r))) =
      wideInput p e (pairBasis p 1 (j,r))
    rw [V19OpeningCommonLayoutPadding.grow_blank,tagged_at]
    cases b <;> simp [wideInput]
  have hE : (E * G.columns).submatrix f.symm id = response (answers b) (fit b) b := by
    rw [← Matrix.submatrix_mul_equiv E G.columns f.symm (Equiv.refl _) id]
    change (ins (V19OpeningNativeSourceCall.live G true)).submatrix f.symm id * G.columns = _
    rw [reindex_insert]
    rfl
  change run (renameWord (exchangeFlags (p+1+e) b) (V19OpeningNativeCanonical.word (Nat.zero_lt_succ p) G)) = _
  rw [OwfCommit.V19CHVStartupRoutingWires.run_rename,V19OpeningNativeCanonical.reflection_exact _ _ (V19OpeningCommonLayoutPadding.grow_blank _ _)]
  change (V19ResponseReflection.matrix J (E * G.columns)).submatrix f.symm f.symm = _
  unfold V19ResponseReflection.matrix
  rw [Matrix.submatrix_sub]
  change (1 : Operator (2^(width p e))).submatrix f.symm f.symm -
    ((J-E*G.columns)*(J-E*G.columns)ᴴ).submatrix f.symm f.symm = _
  rw [Matrix.submatrix_one_equiv,← Matrix.submatrix_mul_equiv _ _ f.symm (Equiv.refl _) f.symm,
    ← Matrix.conjTranspose_submatrix]
  have diff : (J-E*G.columns).submatrix f.symm id = ins (wideInput p e) - response (answers b) (fit b) b := by
    rw [Matrix.submatrix_sub]
    change J.submatrix f.symm id - (E*G.columns).submatrix f.symm id = _
    rw [hJ,hE]
  change _ - (J-E*G.columns).submatrix f.symm id * ((J-E*G.columns).submatrix f.symm id)ᴴ = _
  rw [diff]

private theorem input_response_apart {p e : ℕ} (W : Word (2^p) (2^p)) (fit : W.env ≤ e) (b : Bool) :
    (ins (wideInput p e))ᴴ * response W fit b = 0 := by
  rw [response,← Matrix.mul_assoc,V19ResponseReflection.disjoint,Matrix.zero_mul]
  intro i j h
  obtain ⟨⟨a,s⟩,rfl⟩ := finProdFinEquiv.surjective j
  obtain ⟨⟨x,r⟩,rfl⟩ := (pairBasis p 1).surjective a
  rw [tagged_at] at h
  change address p e (((((pairBasis p 1).symm i).1,((pairBasis p 1).symm i).2),0),(false,false)) = _ at h
  have flag := congrArg (fun z : Address p e => z.2) ((address p e).injective h)
  cases b <;> simp at flag

theorem response_slice {p e : ℕ} (W : Word (2^p) (2^p)) (fit : W.env ≤ e) (b : Bool)
    (canonical : ∀ j, W.blank j = finProdFinEquiv (j,0)) (r : Fin 2) :
    response W fit b * ins (privateRail p r) = ins (liveRail fit b r) * W.columns := by
  let G := grow W fit
  let L := tagged G (e := e) rfl b true
  have coord (a : Fin (2^p)) (t : Fin 2) (s : Fin (2^e)) :
      L (finProdFinEquiv (pairBasis p 1 (a,t),s)) = address p e (((a,t),s),branchFlags b) := by
    have h := tagged_at G (e := e) rfl a t s b true
    cases b <;> exact h
  ext i j : 1
  rw [V19OpeningCommonLayoutAlgebra.insert_right_apply]
  change (ins L * G.columns) i (pairBasis p 1 (j,r)) = _
  by_cases inside : i ∈ Set.range L
  · obtain ⟨idx,rfl⟩ := inside
    obtain ⟨⟨a',s⟩,rfl⟩ := finProdFinEquiv.surjective idx
    obtain ⟨⟨a,t⟩,rfl⟩ := (pairBasis p 1).surjective a'
    obtain ⟨⟨z,v⟩,rfl⟩ := (V19OpeningCommonLayoutPadding.environment fit).surjective s
    rw [OwfCommit.NativeResponseSectors.insert_mul_entry,V19OpeningCommonLayoutPadding.grow_columns W fit canonical,coord]
    by_cases good : t = r ∧ v = 0
    · obtain ⟨rfl,rfl⟩ := good
      rw [ite_eq_left ⟨rfl,rfl⟩,← liveRail_at,OwfCommit.NativeResponseSectors.insert_mul_entry]
    · rw [ite_eq_right good,OwfCommit.NativeResponseSectors.insert_mul_outside]
      rintro ⟨idx,same⟩
      obtain ⟨⟨a',z'⟩,rfl⟩ := finProdFinEquiv.surjective idx
      apply good
      change address p e (((_,r),V19OpeningCommonLayoutPadding.environment fit (_,0)),branchFlags b) = _ at same
      have fields := (address p e).injective same
      exact ⟨(congrArg (fun x : Address p e => x.1.1.2) fields).symm,
        (congrArg Prod.snd ((V19OpeningCommonLayoutPadding.environment fit).injective
          (congrArg (fun x : Address p e => x.1.2) fields))).symm⟩
  · rw [OwfCommit.NativeResponseSectors.insert_mul_outside _ _ _ _ inside,OwfCommit.NativeResponseSectors.insert_mul_outside]
    rintro ⟨idx,rfl⟩
    obtain ⟨⟨a,z⟩,rfl⟩ := finProdFinEquiv.surjective idx
    apply inside
    refine ⟨finProdFinEquiv (pairBasis p 1 (a,r),V19OpeningCommonLayoutPadding.environment fit (z,0)),?_⟩
    rw [coord,liveRail_at]

/-- Both original words begin on one initialized private sector. Their
respective output columns go to distinct physical response sectors. -/
theorem initialized {p e : ℕ} (answers : Bool → Word (2^p) (2^p)) (fit : ∀ b, (answers b).env ≤ e)
    (canonical : ∀ b j, (answers b).blank j = finProdFinEquiv (j,0)) (b : Bool) :
    run (word answers fit b) * ins (inputCoord p e) = ins (liveCoord (fit b) b) * (answers b).columns := by
  rw [inputCoord,← input_slice,← Matrix.mul_assoc,reflection_exact,
    V19ResponseReflection.initialized _ _ (OwfCommit.NativeResponseSectors.insert_gram _) (input_response_apart _ _ _),
    response_slice _ _ _ (canonical b)]
  rfl

/-- The physical spectator bit is explicit in the decoded address. -/
def spectator (p e : ℕ) (i : Fin (2^(width p e))) : Fin 2 :=
  ((address p e).symm i).1.1.2

@[simp] theorem spectator_input {p e : ℕ} (r : Fin 2) (i : Fin (2^p)) :
    spectator p e (inputRail p e r i) = r := by simp [spectator,inputRail]

@[simp] theorem spectator_live {p d e : ℕ} (fit : d ≤ e) (b : Bool) (r : Fin 2)
    (i : Fin (2^p*2^d)) : spectator p e (liveRail fit b r i) = r := by
  simp [spectator,liveRail]

private theorem privateRail_cover (p : ℕ) (i : Fin (2^(p+1))) :
    i ∈ Set.range (privateRail p 0) ∨ i ∈ Set.range (privateRail p 1) := by
  obtain ⟨⟨j,r⟩,rfl⟩ := (pairBasis p 1).surjective i
  fin_cases r
  · exact Or.inl ⟨j,rfl⟩
  · exact Or.inr ⟨j,rfl⟩

private theorem privateRail_apart (p : ℕ) (i j : Fin (2^p)) : privateRail p 0 i ≠ privateRail p 1 j := by
  intro same
  exact (by decide : (0 : Fin 2) ≠ 1) (congrArg Prod.snd ((pairBasis p 1).injective same))

open V19OpeningCommonLayoutAlgebra (adjoint_via_two_ranges reflect_intertwines_via_input)

/-- One inserted semantic workspace transports both reflections once its
input and original coherent answer columns have the stated physical addresses. -/
theorem intertwines {p e d : ℕ} (answers : Bool → Word (2^p) (2^p)) (fit : ∀ b, (answers b).env ≤ e)
    (canonical : ∀ b j, (answers b).blank j = finProdFinEquiv (j,0))
    (T : Fin d ↪ Fin (2^(width p e))) (clean : ∀ i, spectator p e (T i) = 0)
    (J B : Matrix (Fin d) (Fin (2^p)) ℂ) (b : Bool)
    (input : ins T * J = ins (inputCoord p e))
    (output : ins T * B = ins (liveCoord (fit b) b) * (answers b).columns) :
    run (word answers fit b) * ins T = ins T * V19ResponseReflection.matrix J B := by
  let K := ins (privateRail p 0)
  let X := ins (wideInput p e)
  let Y := response (answers b) (fit b) b
  have hT : (ins T)ᴴ * ins T = 1 := OwfCommit.NativeResponseSectors.insert_gram _
  have hJ : X * K = ins T * J := (input_slice p e 0).trans input.symm
  have hB : Y * K = ins T * B := (response_slice _ _ _ (canonical b) 0).trans output.symm
  have offJ : (X * ins (privateRail p 1))ᴴ * ins T = 0 := by
    rw [input_slice]
    apply V19ResponseReflection.disjoint
    intro i j same
    have field := congrArg (spectator p e) same
    rw [spectator_input,clean] at field
    exact (by decide : (1 : Fin 2) ≠ 0) field
  have offB : (Y * ins (privateRail p 1))ᴴ * ins T = 0 := by
    rw [response_slice _ _ _ (canonical b),Matrix.conjTranspose_mul,Matrix.mul_assoc,
      V19ResponseReflection.disjoint,Matrix.mul_zero]
    intro i j same
    have field := congrArg (spectator p e) same
    rw [spectator_live,clean] at field
    exact (by decide : (1 : Fin 2) ≠ 0) field
  rw [reflection_exact]
  exact reflect_intertwines_via_input (ins T) J B X Y K hJ hB
    (adjoint_via_two_ranges _ _ (privateRail_cover p) (privateRail_apart p) _ _ _ hT hJ offJ)
    (adjoint_via_two_ranges _ _ (privateRail_cover p) (privateRail_apart p) _ _ _ hT hB offB)

end
end OwfCommit.V19OpeningCommonLayout

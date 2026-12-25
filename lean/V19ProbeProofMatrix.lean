import V19ProbeProofEmit
import V19ProbeProofFields

/-! Exact action on a subspace spanned by framed packets and passive
labels. Each claimed embedding is injective and the matrix identity
includes all output amplitudes outside the encoded subspace. -/
namespace OwfCommit.V19ProbeProofMatrix
open V19StackProofCode V19StackProofCompose V19UniformWordMachine
open V19RoutineProofCalc V19RoutineProofGrowth V19RoutineProofJoin
open V19RoutineProofPair (pack)
open V19RoutineProofSlice (joinWords)
open V19EmitProofCoin V19ProbeProofFields V19ProbeProofPhase V19ProbeProofEmit
open V19EmitProofMoments (phase)
open V19CHVStartupWirePadding (pairBasis padWord run_pad_entry)
open V19FiniteGateSet (basis)
open V19ReversibleTransducerIO (inputWire inputCode inputCode_wire)
open V19GateStream (Block)
open private OwfCommit.V19ReversibleTransducerSchedule.inputWire
  OwfCommit.V19ReversibleTransducerSchedule.start_input from V19ReversibleTransducerSchedule
open SimulatorCost Matrix
open scoped Classical
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 550000
set_option backward.isDefEq.respectTransparency false

variable (M : Machine) (m s : ℕ)

theorem port_injective {u v : Word} (hu : u.length = m) (hv : v.length = m)
    (eq : port M m u = port M m v) : u = v := by
  have e := (basis _).injective eq
  apply List.ext_getElem
  · exact hu.trans hv.symm
  · intro j a b
    let i : Fin m := ⟨j,hu ▸ a⟩
    let coord := OwfCommit.V19ReversibleTransducerSchedule.inputWire (2*m)
      (V19ReversibleTransducerStep.width M.program (m+M.fuel m)) 1 (M.fuel m) (inputWire m i true)
    have test := congrFun e coord
    simp only [frame,V19CircuitProofXor.registers,coord,
      OwfCommit.V19ReversibleTransducerSchedule.start_input,inputCode_wire] at test
    simpa [V19ReversibleTransducerStep.readCell,i,List.getElem?_eq_getElem a,
      List.getElem?_eq_getElem b] using test

theorem pack_inj (n : ℕ) {u v : Word} (h : pack n u = pack n v) : u = v := by
  simpa [pack] using h

theorem join_inj {u v a b : Word} (len : u.length = v.length)
    (eq : joinWords u a = joinWords v b) : u = v ∧ a = b := by
  unfold joinWords at eq
  rw [len] at eq
  have both := pack_inj _ eq
  have first := congrArg (List.take u.length) both
  rw [List.take_left,len,List.take_left] at first
  subst v
  exact ⟨rfl,List.append_cancel_left both⟩

theorem grid_inj (c : Coin) (k : ℕ) {n : ℕ} {h g : Bits n} {z z' : Fin (2^k) × Bool}
    (eq : gridPacket c k h z = gridPacket c k g z') : h = g ∧ z = z' := by
  obtain ⟨head,tail⟩ := join_inj (by simp) (pack_inj _ (pack_inj _ (pack_inj _ eq)))
  obtain ⟨rank,sign⟩ := join_inj (by simp) tail
  exact ⟨List.ofFn_injective head,Prod.ext (serial_injective _ rank) (List.cons.inj sign).1⟩

theorem project_inj (c : Coin) {w : ℕ} (y : Bits (w+1)) {h g : Bits w} {t t' : c.Ticket} {b b' : Bool}
    (eq : projectPacket c y h t b = projectPacket c y g t' b') : h = g ∧ t = t' := by
  obtain ⟨_,tail⟩ := join_inj rfl (pack_inj _ (pack_inj _ eq))
  obtain ⟨head,rest⟩ := join_inj (by simp) tail
  obtain ⟨rank,_⟩ := join_inj (by simp) rest
  exact ⟨List.ofFn_injective head,c.injective (serial_injective _ rank)⟩

def padded : Block := ⟨q M m + s,padWord s (circuit M m),[],[]⟩

theorem uniform {X : Type} {r n t : X → ℕ} {u : X → Word}
    (input : Fits r u) (N : Computes r u (digits n)) (T : Computes r u (digits t)) :
    V19DecodeProofBlock.Fields r u (fun x => padded M (n x) (t x)) := by
  have F := full M input N
  refine ⟨plus input F.qubits T,?_,F.matchPhase,F.zeroPhase⟩
  change V19DecodeProofList.Commands r u (fun x =>
    (padWord (t x) (circuit M (n x))).map V19GateStream.rawStep)
  simp only [padWord,List.map_map,Function.comp_def,V19CHVStartupWirePadding.padStep_raw]
  exact F.forward

variable {ι : Type} (u : ι → Word) (label : ι → Fin (2^s))

def index (x : ι) := pairBasis (q M m) s (port M m (u x),label x)

def embed : Matrix (Fin (2^(q M m+s))) ι ℂ :=
  fun i x => if i = index M m s u label x then 1 else 0

theorem index_inj (len : ∀ x, (u x).length = m)
    (inj : ∀ x y, u x = u y → label x = label y → x = y) :
    Function.Injective (index M m s u label) := by
  intro x y e
  have pair := (pairBasis _ _).injective e
  exact inj x y (port_injective M m (len x) (len y) (congrArg Prod.fst pair)) (congrArg Prod.snd pair)

theorem isometry [DecidableEq ι] (len : ∀ x, (u x).length = m)
    (inj : ∀ x y, u x = u y → label x = label y → x = y) :
    (embed M m s u label)ᴴ * embed M m s u label = 1 := by
  ext x y : 1
  simp [Matrix.mul_apply,embed,Matrix.one_apply,(index_inj M m s u label len inj).eq_iff,eq_comm]

theorem action [Fintype ι] [DecidableEq ι] (len : ∀ x, (u x).length = m) (sign : ι → Bool)
    (reads : ∀ x, Outputs M m (u x) [sign x])
    (D : Matrix ι ι ℂ) (diag : ∀ x y, D x y = if x = y then (phase (sign x) : ℂ) else 0) :
    run (padWord s (circuit M m)) * embed M m s u label = embed M m s u label * D := by
  ext i x : 1
  obtain ⟨⟨a,b⟩,rfl⟩ := (pairBasis (q M m) s).surjective i
  rw [Matrix.mul_apply,Matrix.mul_apply,
    Finset.sum_eq_single_of_mem (index M m s u label x) (Finset.mem_univ _),
    Finset.sum_eq_single_of_mem x (Finset.mem_univ _)]
  · simp only [diag,embed,ite_true,mul_one,index,run_pad_entry,
      entry M m (len x).le (reads x),(pairBasis _ _).injective.eq_iff,Prod.mk.injEq]
    by_cases h : a = port M m (u x) <;> by_cases g : b = label x <;> simp [h,g]
  · intro j _ ne
    simp [diag,ne]
  · intro j _ ne
    simp [embed,ne]

end
end OwfCommit.V19ProbeProofMatrix

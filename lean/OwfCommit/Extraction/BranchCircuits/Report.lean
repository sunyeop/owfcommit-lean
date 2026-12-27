import OwfCommit.Extraction.BranchCircuits.Native

/-! Every surviving query reports a point of controlled length. The
bound counts the rows in both intervals and is independent of the
measurement results and of the size of a slot. -/
namespace OwfCommit.BranchCircuitReport

open ClassicalInteraction
open MeasuredProgramPlan (Plan Bounded)
open RecorderConstructionBranch (Body)
open RecorderConstructionNode (Row History)
open StackProgramCode (Word)
open WordAlgorithmCalc WordAlgorithmJoin
open WordAlgorithmGrowth (Poly const)
open WordAlgorithmMul (times)
open WordAlgorithmSub (minus)
open ResponseSamplerData (Access Serves)
open ResponseSamplerOption (encode)
open PublicHashKey (Index)
open IndexedWireHash (Code)
open FairTapeMachine (WidthCode)
open SenderMachine (Program width memory observer)
open HonestSuffixCode (Point point payload)
open BranchCircuitData (Rows Reached)
open RowSynthesisCoin (Coin)
open RowSynthesisNative (Inputs Accuracy)
open PivotCircuitView (Fields)
open RowSynthesisPlan (plan bill)
open HonestSuffixCoins (draw)
open scoped Classical
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1200000
set_option maxRecDepth 2500
set_option backward.isDefEq.respectTransparency false

attribute [local irreducible] ProtocolGrid.schedule

variable {d : ℕ → ℕ} {f : FunctionFamily d} {F : NativeTargetHash.Family} {I : Index F}
    (hf : IsPostQuantumOWF (FairTapeMachine.original UniformInverter.backend d) f)
    (C : Code I) (W : WidthCode d) (P : BitProtocol) (A : Program)

open BranchCircuitNative (body ticks query charge growth)
open ResponseSamplerLocal (constant bind)
open ResponseSamplerLoop (loop)
open RecorderConstructionBranch (run)
open RecorderConstructionNode (tick next extend)
open RecorderConstructionSelection (padded)
open HonestSuffixCode (cell)
open HonestSuffix (stage honest)
open HonestSuffixLoop (State)
open PendingSelection (decodePosition)
open private OwfCommit.CHVIdealStrategy.targetFor from OwfCommit.Extraction.CHV.IdealStrategy

section

variable (n k off : ℕ) (coin : Coin) (b span : ℕ)
local notation "B" => body hf C W P A n k off coin b

theorem rows (m w pos : ℕ) (size : pos+(w+m) = span) (s : Fin (m+1)) (y : Bits (w+m))
    (q : Point) (h : List (Bits k)) (z : History Point m w)
    (eq : (run B 1 m w pos s y q).output h = some z) :
    (point z.2).length ≤ (point q).length + m * charge A n span := by
  induction m generalizing pos q h with
  | zero =>
    rw [run] at eq
    change some ((),q) = some z at eq
    cases Option.some.inj eq
    simp
  | succ m ih =>
    rw [run] at eq
    simp only [ResponseSamplerLocal.bind] at eq
    cases e : (B pos (w+m) q (tick s) y).output (h.take 1) with
    | none =>
      rw [e] at eq
      contradiction
    | some a =>
      rcases a with ⟨x,b₀,u,v⟩
      have less := growth hf C W P A n k off coin b span pos (w+m) (by omega)
        q (tick s) y (h.take 1) (x,b₀,u,v) e
      rw [e] at eq
      change Option.map (extend x b₀)
        ((run B 1 m w (pos+1) (next s) (Fin.tail v) u).output (h.drop 1)) = some z at eq
      obtain ⟨t,E,rfl⟩ := Option.map_eq_some_iff.mp eq
      have T := ih (pos+1) (by omega) (next s) (Fin.tail v) u (h.drop 1) t E
      change (point t.2).length ≤ _
      change (point u).length ≤ _ at less
      rw [Nat.succ_mul]
      omega

theorem selected {l : ℕ} {α : Type} (draws : Plan (Bits (Nat.clog 2 l)) (memory A n) k)
    (U : Fin l → Plan (Option α) (memory A n) k)
    (h : List (Bits k)) (z : α) (eq : (padded draws U).output h = some z) :
    ∃ i, (U i).output (h.drop 1) = some z := by
  simp only [padded,ResponseSamplerLocal.bind,ResponseSamplerLocal.map] at eq
  cases e : decodePosition l (PermutationDecoder.binary _ (draws.output (h.take 1))) with
  | none => rw [e] at eq; contradiction
  | some i => rw [e] at eq; exact ⟨i,eq⟩

end

section

variable (guard : Transcript → Bool) (n k off m w pos : ℕ)
local notation "cmd" => HonestSuffixLoop.tick (stage A n k guard off) m w pos
local notation "fee" => HonestSuffixSpace.charge A n m w pos

include P

theorem part (q : Point) (i : ℕ) (hi : i ≤ m) (h : List (Bits k)) :
    (encode cell ((loop (some ([],q)) 3 cmd i).output h)).length ≤
      (encode cell (some ([],q))).length + i * fee := by
  induction i generalizing h with
  | zero => simp [loop,constant]
  | succ i ih =>
    rw [loop,Nat.succ_mul,← Nat.add_assoc]
    exact (HonestSuffixSpace.cost guard A n k off P m w pos i hi _ _).trans
      (Nat.add_le_add_right (ih (by omega) (h.take (i*3))) _)

theorem tail (q : Point) (h : List (Bits k)) (z : History Point m w)
    (eq : (honest A n k guard off m w pos q).output h = some z) :
    (point z.2).length ≤ (point q).length + m * fee := by
  let a := (loop (some ([],q)) 3 cmd m).output h
  change HonestSuffixLaw.finish m w a = some z at eq
  have L := part P A guard n k off m w pos q m le_rfl h
  change (encode cell a).length ≤ _ at L
  cases e : a with
  | none => rw [e] at eq; contradiction
  | some b =>
    rw [e] at eq L
    rcases b with ⟨s,u⟩
    simp only [HonestSuffixLaw.finish,Option.map_some] at eq
    cases Option.some.inj eq
    change (point u).length ≤ _
    simp only [encode,cell,List.length_cons,List.length_append,GraphWire.frame_length,List.length_nil] at L
    omega

end

def total (A : Program) (n m w start : ℕ) :=
  start + m * HonestSuffixSpace.charge A n m w 0

theorem poly {X : Type} {r n m w z : X → ℕ}
    (N : Poly r n) (M : Poly r m) (L : Poly r w) (Z : Poly r z) :
    Poly r (fun x => total A (n x) (m x) (w x) (z x)) :=
  Z.add (M.mul ((((const r 6).mul (((const r 0).add L).add M)).add (const r 22)).add
    (N.fuel (observer A))))

theorem combine {n m w i first middle last : ℕ} (hi : i ≤ m)
    (X : middle ≤ first + i * charge A n (w+m))
    (Y : last ≤ middle + (m-i)*HonestSuffixSpace.charge A n (m-i) w i) :
    last ≤ total A n m w first := by
  have D : HonestSuffixSpace.charge A n (m-i) w i = HonestSuffixSpace.charge A n m w 0 := by
    unfold HonestSuffixSpace.charge
    omega
  have E : charge A n (w+m) ≤ HonestSuffixSpace.charge A n m w 0 := by
    unfold charge HonestSuffixSpace.charge
    omega
  rw [D] at Y
  have U := X.trans (Nat.add_le_add_left (Nat.mul_le_mul_left i E) first)
  refine Y.trans ((Nat.add_le_add_right U _).trans ?_)
  rw [Nat.add_assoc,← Nat.add_mul,Nat.add_sub_of_le hi]
  exact le_rfl

open BranchCircuitAttach (suffix append)
open BranchCircuitQuery (ask)

theorem length (n k off : ℕ) (coin : Coin) (b m w : ℕ) (cut : Fin (m+1))
    (q : Point) (y : Bits (w+m)) (h : List (Bits k)) (z : History Point m w)
    (eq : (query hf C W P A n k off coin b m w cut q y).output h = some z) :
    (point z.2).length ≤ total A n m w (point q).length := by
  let c := cut.val
  let width₀ := w+(m-c)
  let U := fun s => run (body hf C W P A n k off coin b) 1 c width₀ 0 s
    (OwfCommit.CHVIdealStrategy.targetFor cut y) q
  let draws := draw (width A n) k (Nat.clog 2 (c+1))
  let guard := (ExchangeGrammar.rule I.wire f).valid n
  let last := honest A n k guard off (m-c) w c
  let h₀ := h.take (1+c*1)
  let h₁ := h.drop (1+c*1)
  change (suffix cut last ((padded draws U).output h₀)).output h₁ = some z at eq
  cases e : (padded draws U).output h₀ with
  | none => rw [e] at eq; contradiction
  | some a =>
    rcases a with ⟨s,u⟩
    rw [e] at eq
    change Option.map (append cut s) ((last u).output h₁) = some z at eq
    obtain ⟨v,V,rfl⟩ := Option.map_eq_some_iff.mp eq
    obtain ⟨idx,H⟩ := selected A n k draws U h₀ (s,u) e
    have hi : c ≤ m := Nat.le_of_lt_succ cut.isLt
    have cnt : 0 + (width₀+c) = w+m := by unfold width₀; omega
    have pre := rows hf C W P A n k off coin b (w+m) c width₀ 0 cnt idx
      (OwfCommit.CHVIdealStrategy.targetFor cut y) q (h₀.drop 1) (s,u) H
    exact combine A hi pre (tail P A guard n k off (m-c) w c u h₁ v V)

end
end OwfCommit.BranchCircuitReport

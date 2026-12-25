import V19BranchProofNative

/-! Every surviving query reports a point of controlled length. The
bound counts the rows in both intervals and is independent of the
measurement results and of the size of a slot. -/
namespace OwfCommit.V19BranchProofReport

open ClassicalInteraction
open V19FlowProofPlan (Plan Bounded)
open V19CampaignProofBranch (Body)
open V19CampaignProofNode (Row History)
open V19StackProofCode (Word)
open V19RoutineProofCalc V19RoutineProofJoin
open V19RoutineProofGrowth (Poly const)
open V19RoutineProofMul (times)
open V19RoutineProofSub (minus)
open V19ResponderProofData (Access Serves)
open V19ResponderProofOption (encode)
open V19PublicKey (Index)
open V19IndexedWireHash (Code)
open V19FairTapeMachine (WidthCode)
open V19UniformSender (Program width memory observer)
open V19TailProofCode (Point point payload)
open V19BranchProofData (Rows Reached)
open V19EmitProofCoin (Coin)
open V19EmitProofNative (Inputs Accuracy)
open V19PivotProofView (Fields)
open V19EmitProofPlan (plan bill)
open V19TailProofCoins (draw)
open scoped Classical
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1200000
set_option maxRecDepth 2500
set_option backward.isDefEq.respectTransparency false

attribute [local irreducible] V19Grid.schedule

variable {d : ℕ → ℕ} {f : FunctionFamily d} {F : NativeTargetHash.Family} {I : Index F}
    (hf : IsPostQuantumOWF (V19FairTapeMachine.original V19UniformInverter.backend d) f)
    (C : Code I) (W : WidthCode d) (P : BitProtocol) (A : Program)

open V19BranchProofNative (body ticks query charge growth)
open V19ResponderProofLocal (constant bind)
open V19ResponderProofLoop (loop)
open V19CampaignProofBranch (run)
open V19CampaignProofNode (tick next extend)
open V19CampaignProofSelection (padded)
open V19TailProofCode (cell)
open V19TailProof (stage honest)
open V19TailProofLoop (State)
open V19PendingSelection (decodePosition)
open private OwfCommit.V19CHVIdealStrategy.targetFor from V19CHVIdealStrategy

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
    simp only [V19ResponderProofLocal.bind] at eq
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
  simp only [padded,V19ResponderProofLocal.bind,V19ResponderProofLocal.map] at eq
  cases e : decodePosition l (PermutationDecoder.binary _ (draws.output (h.take 1))) with
  | none => rw [e] at eq; contradiction
  | some i => rw [e] at eq; exact ⟨i,eq⟩

end

section

variable (guard : Transcript → Bool) (n k off m w pos : ℕ)
local notation "cmd" => V19TailProofLoop.tick (stage A n k guard off) m w pos
local notation "fee" => V19TailProofSpace.charge A n m w pos

include P

theorem part (q : Point) (i : ℕ) (hi : i ≤ m) (h : List (Bits k)) :
    (encode cell ((loop (some ([],q)) 3 cmd i).output h)).length ≤
      (encode cell (some ([],q))).length + i * fee := by
  induction i generalizing h with
  | zero => simp [loop,constant]
  | succ i ih =>
    rw [loop,Nat.succ_mul,← Nat.add_assoc]
    exact (V19TailProofSpace.cost guard A n k off P m w pos i hi _ _).trans
      (Nat.add_le_add_right (ih (by omega) (h.take (i*3))) _)

theorem tail (q : Point) (h : List (Bits k)) (z : History Point m w)
    (eq : (honest A n k guard off m w pos q).output h = some z) :
    (point z.2).length ≤ (point q).length + m * fee := by
  let a := (loop (some ([],q)) 3 cmd m).output h
  change V19TailProofLaw.finish m w a = some z at eq
  have L := part P A guard n k off m w pos q m le_rfl h
  change (encode cell a).length ≤ _ at L
  cases e : a with
  | none => rw [e] at eq; contradiction
  | some b =>
    rw [e] at eq L
    rcases b with ⟨s,u⟩
    simp only [V19TailProofLaw.finish,Option.map_some] at eq
    cases Option.some.inj eq
    change (point u).length ≤ _
    simp only [encode,cell,List.length_cons,List.length_append,GraphWire.frame_length,List.length_nil] at L
    omega

end

def total (A : Program) (n m w start : ℕ) :=
  start + m * V19TailProofSpace.charge A n m w 0

theorem poly {X : Type} {r n m w z : X → ℕ}
    (N : Poly r n) (M : Poly r m) (L : Poly r w) (Z : Poly r z) :
    Poly r (fun x => total A (n x) (m x) (w x) (z x)) :=
  Z.add (M.mul ((((const r 6).mul (((const r 0).add L).add M)).add (const r 22)).add
    (N.fuel (observer A))))

theorem combine {n m w i first middle last : ℕ} (hi : i ≤ m)
    (X : middle ≤ first + i * charge A n (w+m))
    (Y : last ≤ middle + (m-i)*V19TailProofSpace.charge A n (m-i) w i) :
    last ≤ total A n m w first := by
  have D : V19TailProofSpace.charge A n (m-i) w i = V19TailProofSpace.charge A n m w 0 := by
    unfold V19TailProofSpace.charge
    omega
  have E : charge A n (w+m) ≤ V19TailProofSpace.charge A n m w 0 := by
    unfold charge V19TailProofSpace.charge
    omega
  rw [D] at Y
  have U := X.trans (Nat.add_le_add_left (Nat.mul_le_mul_left i E) first)
  refine Y.trans ((Nat.add_le_add_right U _).trans ?_)
  rw [Nat.add_assoc,← Nat.add_mul,Nat.add_sub_of_le hi]
  exact le_rfl

open V19BranchProofAttach (suffix append)
open V19BranchProofQuery (ask)

theorem length (n k off : ℕ) (coin : Coin) (b m w : ℕ) (cut : Fin (m+1))
    (q : Point) (y : Bits (w+m)) (h : List (Bits k)) (z : History Point m w)
    (eq : (query hf C W P A n k off coin b m w cut q y).output h = some z) :
    (point z.2).length ≤ total A n m w (point q).length := by
  let c := cut.val
  let width₀ := w+(m-c)
  let U := fun s => run (body hf C W P A n k off coin b) 1 c width₀ 0 s
    (OwfCommit.V19CHVIdealStrategy.targetFor cut y) q
  let draws := draw (width A n) k (Nat.clog 2 (c+1))
  let guard := (V19Abort.rule I.wire f).valid n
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
      (OwfCommit.V19CHVIdealStrategy.targetFor cut y) q (h₀.drop 1) (s,u) H
    exact combine A hi pre (tail P A guard n k off (m-c) w c u h₁ v V)

end
end OwfCommit.V19BranchProofReport

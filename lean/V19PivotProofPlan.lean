import V19PivotProofTransport
import V19CoherentProofStage

/-! Read measured environment bits in their original order. The second
operation is disabled exactly on a prompt abort. -/
namespace OwfCommit.V19PivotProofPlan

open ClassicalInteraction NativeSenderOpening ProverInstruments Matrix
open V19CHVWireOracle V19CHVPivotColumnsNative V19CHVPivotColumns
open V19CHVFullSpaceNode (Workspace binary)
open V19PivotProofAddress V19PivotProofCode
open V19FiniteGateSet (basis)
open V19ScheduleProofPlan (Plan pad pad_read)
open V19CoherentProofPad (slice pad_injective)
open V19CoherentProofStage (Bounded)
open scoped Classical
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 1200000
set_option maxRecDepth 2000

structure Reg (C : Circuit) (cap : ℕ) where
  word : ℕ → Transcript → C.Control → V19SharedOpening.Word C.memory C.memory
  clean : ∀ s t c i, (word s t c).blank i = finProdFinEquiv (i,0)
  size : ∀ s t c, (word s t c).env + (word s t c).gates.length ≤ cap
  address : ∀ s t c, Fin (C.send s t c).outcomes ≃ Fin (2^(word s t c).env)
  ranks : ∀ s t c a, (C.send s t c).instrument.rank a = 1
  entry : ∀ s t c a i, (C.send s t c).instrument.kraus a i =
    slice (word s t c) (address s t c a)

open private OwfCommit.V19CHVStartupRouting.operation_blank from V19CHVStartupRouting

def registered (P : BitProtocol) (u : V19UniformSender.Program) (n : ℕ) :
    Reg (V19UniformSender.interpreter.circuit P u n) (u.gates.fuel n) where
  word s t c := (V19UniformSender.operation u n (.send n s t c)).1
  clean s t c := OwfCommit.V19CHVStartupRouting.operation_blank u n s t c
  size s t c := V19UniformSender.operation_size u n (.send n s t c)
  address _ _ _ := Equiv.refl _
  ranks _ _ _ _ := rfl
  entry s t c a _ := by
    let W := (V19UniformSender.operation u n (.send n s t c)).1
    change V19MeasuredGateError.kraus _ _ (V19UniformSender.initialized W).targetColumns a = slice W a
    unfold V19GateOpening.Initialized.targetColumns
    rw [V19UniformSender.initialized_target]
    rfl

variable {C : Circuit} {cap : ℕ} (R : Reg C cap) (live : Transcript → Bool)
    (j : ℕ) (q : Coordinate C) (row : Message)

include R in
theorem Reg.single (s t c a) : (C.send s t c).instrument.rank a ≤ 1 :=
  (R.ranks s t c a).le

def Reg.encode (s t c) : Fin (C.send s t c).outcomes ↪ Bits cap where
  toFun a := pad cap ((basis (R.word s t c).env).symm (R.address s t c a))
  inj' := (pad_injective ((Nat.le_add_right _ _).trans (R.size s t c))).comp
    ((basis (R.word s t c).env).symm.injective.comp (R.address s t c).injective)

def Reg.decode (s t c) (v : Bits cap) : Fin (C.send s t c).outcomes :=
  (R.address s t c).symm (basis (R.word s t c).env (pad (R.word s t c).env v))

@[simp] theorem Reg.read (s t c a) : R.decode s t c (R.encode s t c a) = a := by
  simp only [Reg.decode,Reg.encode,Function.Embedding.coeFn_mk,
    pad_read ((Nat.le_add_right _ _).trans (R.size s t c)),
    Equiv.apply_symm_apply,Equiv.symm_apply_apply]

def nextWord : Option (Message × Coordinate C) → Option (V19SharedOpening.Word C.memory C.memory)
  | none => none
  | some (_,mid) => some (R.word (j+1) mid.1 mid.2)

def lastRead : (r : Option (Message × Coordinate C)) → Bits cap → (next C live j r).Path
  | none, _ => ()
  | some (_,mid), v => R.decode (j+1) mid.1 mid.2 v

theorem last_read (r : Option (Message × Coordinate C)) (b : (next C live j r).Path) :
    lastRead R live j r (lastBits C live j R.encode r b) = b := by
  rcases r with _ | ⟨_,mid⟩
  · exact Subsingleton.elim (α := Unit) _ _
  · exact R.read (j+1) mid.1 mid.2 b

def unpack (u v : Bits cap) : Reports C live j q row :=
  let a := R.decode j q.1 q.2 u
  ⟨a,lastRead R live j ((prompt C live j q row).report a) v⟩

def history (z : Reports C live j q row) : List (Bits cap) :=
  [R.encode j q.1 q.2 z.1, lastBits C live j R.encode ((prompt C live j q row).report z.1) z.2]

theorem read_path (z : Reports C live j q row) :
    unpack R live j q row (R.encode j q.1 q.2 z.1)
      (lastBits C live j R.encode ((prompt C live j q row).report z.1) z.2) = z := by
  dsimp only [unpack]
  rw [R.read,last_read]
  rfl

theorem history_injective : Function.Injective (history R live j q row) := by
  intro x y h
  obtain ⟨a,b⟩ := List.cons.inj h
  exact pathBits_injective C live j q row R.encode (congrArg₂ Fin.append a (List.cons.inj b).1)

def requests : List (Bits cap) → Option (V19SharedOpening.Word C.memory C.memory)
  | [] => some (R.word j q.1 q.2)
  | v::_ => nextWord R j ((prompt C live j q row).report (R.decode j q.1 q.2 v))

def plan (offset pos w : ℕ) (q : Coordinate C) (h : Bits w) : Plan C.memory cap where
  word := requests R live (offset+2*pos) q (InteractiveHashing.encodeRow pos h)
  accept
    | [u,v] =>
      let z := unpack R live (offset+2*pos) q (InteractiveHashing.encodeRow pos h) u v
      (((V19CHVCoherentRow.rowProgram C live offset pos w q h).report z).map Prod.fst).getD false
    | _ => false

variable (offset pos w : ℕ)

theorem accepted (h : Bits w) (x : Path C live offset pos w q h) :
    (plan R live offset pos w q h).accept
      (history R live (offset+2*pos) q (InteractiveHashing.encodeRow pos h) x.1) =
      binary (V19CHVCoherentRow.rowProgram C live offset pos w q) (record C live offset pos w q h x) := by
  simp only [plan,history,read_path]
  rfl

abbrev config (p cap w : ℕ) (header : Message) : V19CoherentProofShape.Setup := ⟨p,cap,2,w,header⟩

theorem bounded (p : ℕ) (header : Message) :
    Bounded (config p cap w header) (plan R live offset pos w q) := by
  have well (s t c) := And.intro (R.clean s t c) (And.intro
    ((Nat.le_add_right _ _).trans (R.size s t c)) ((Nat.le_add_left _ _).trans (R.size s t c)))
  constructor
  intro h hist _ W eq
  change requests R live (offset+2*pos) q (InteractiveHashing.encodeRow pos h) hist = some W at eq
  cases hist with
  | nil =>
    rw [requests] at eq
    cases eq
    exact well _ _ _
  | cons v _ =>
    rw [requests] at eq
    cases hm : (prompt C live (offset+2*pos) q (InteractiveHashing.encodeRow pos h)).report
        (R.decode (offset+2*pos) q.1 q.2 v) with
    | none => rw [hm,nextWord] at eq; contradiction
    | some a =>
      obtain ⟨_,mid⟩ := a
      rw [hm,nextWord] at eq
      cases eq
      exact well _ _ _

end
end OwfCommit.V19PivotProofPlan

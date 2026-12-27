import OwfCommit.Recording.PhaseProbes.Fields
import OwfCommit.Recording.PhaseProbes.Emit

/-! Each sign machine is fixed across all input sizes, calibrated coins
and accuracy parameters. Its gate generator reads just the packet size. -/
namespace OwfCommit.PhaseProbeUniform
open StackProgramCode StackProgramCompose UniformWordMachine
open WordAlgorithmCalc WordAlgorithmGrowth
open RowSynthesisCoin RowSynthesisMark RowSynthesisBudget
open PhaseProbePredicate PhaseProbeFields PhaseProbePhase PhaseProbeEmit
open RowSynthesisMoments (phase)
open SimulatorCost
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 250000
set_option backward.isDefEq.respectTransparency false

structure SignMachine where
  machine : Machine
  generator : Machine
  generated : Generates machine generator

def SignMachine.Reads (S : SignMachine) (u : Word) (b : Bool) : Prop :=
  Outputs S.machine u.length u [b]

theorem SignMachine.action (S : SignMachine) {u : Word} {b : Bool} (reads : S.Reads u b)
    {m : ℕ} (len : u.length = m) (i : Fin (2^q S.machine m)) :
    run (circuit S.machine m) i (port S.machine m u) =
      if i = port S.machine m u then (phase b : ℂ) else 0 := by
  subst m
  exact entry _ _ le_rfl reads i

theorem SignMachine.cost (S : SignMachine) :
    Poly id (q S.machine) ∧ Poly id (fun m => (circuit S.machine m).length) :=
  resources S.machine

def span {X : Type} (packet : X → Word) := fun x => (packet x).length

theorem machine {X : Type} (packet : X → Word) (sign : X → Bool)
    (calcSign : Computes (span packet) packet (fun x => [sign x])) :
    ∃ S : SignMachine, ∀ x, S.Reads (packet x) (sign x) := by
  have fit : Fits (span packet) packet := self _
  obtain ⟨M,h⟩ := GateArithmeticEmit.release fit calcSign
  obtain ⟨G,g⟩ := PhaseProbeEmit.uniform M
  exact ⟨⟨M,G,g⟩,h⟩

theorem ballot :
    ∃ S : SignMachine, ∀ n (h : Bits n), S.Reads (List.ofFn h) (vote h ()) := by
  let u := fun x : Σ n, Bits n => List.ofFn x.2
  have fit : Fits (span u) u := self _
  obtain ⟨S,H⟩ := machine u (fun x => vote x.2 ())
    (PhaseProbeCompute.rewind (h := fun x => x.2) (n := Sigma.fst) fit (identity _ _))
  exact ⟨S,fun n h => H ⟨n,h⟩⟩

structure Sample where
  c : Coin
  k : ℕ
  n : ℕ
  history : Bits n
  z : Fin (2^k) × Bool

theorem gridSign :
    ∃ S : SignMachine, ∀ (c : Coin) (k n : ℕ) (h : Bits n) (z : Fin (2^k) × Bool),
      S.Reads (gridPacket c k h z) (testSign c (2^k) h z) := by
  let u := fun x : Sample => gridPacket x.c x.k x.history x.z
  have fit : Fits (span u) u := self _
  obtain ⟨S,H⟩ := machine u (fun x => testSign x.c (2^x.k) x.history x.z)
    (gridControl (c := Sample.c) (k := Sample.k) (n := Sample.n)
      (h := Sample.history) (z := Sample.z) fit (identity _ _))
  exact ⟨S,fun c k n h z => H ⟨c,k,n,h,z⟩⟩

structure Row where
  w : ℕ
  y : Bits (w+1)
  h : Bits w
  reply : Bool

structure Selection where
  w : ℕ
  y : Bits (w+1)
  h : Bits w
  reply : Bool
  c : Coin
  t : c.Ticket

attribute [local irreducible] projectPacket reject SignMachine.Reads

theorem projection :
    ∃ S : SignMachine, ∀ (c : Coin) (w : ℕ) (y : Bits (w+1)) (h : Bits w) (t : c.Ticket) (b : Bool),
      S.Reads (projectPacket c y h t b) (reject c y h t b) := by
  let u := fun x : Selection => projectPacket x.c x.y x.h x.t x.reply
  have fit : Fits (span u) u := self _
  obtain ⟨S,H⟩ := machine u (fun x => reject x.c x.y x.h x.t x.reply)
    (projectControl (c := Selection.c) (w := Selection.w) (y := Selection.y)
      (h := Selection.h) (t := Selection.t) (b := Selection.reply) fit (identity _ _))
  exact ⟨S,fun c w y h t b => H ⟨w,y,h,b,c,t⟩⟩

theorem fourier :
    ∃ S : SignMachine, ∀ (w : ℕ) (y : Bits (w+1)) (h : Bits w) (b : Bool),
      S.Reads (twistPacket y h b) (twist y h b) := by
  let u := fun x : Row => twistPacket x.y x.h x.reply
  have fit : Fits (span u) u := self _
  obtain ⟨S,H⟩ := machine u (fun x => twist x.y x.h x.reply)
    (twistControl (w := Row.w) (y := Row.y) (h := Row.h) (b := Row.reply) fit (identity _ _))
  exact ⟨S,fun w y h b => H ⟨w,y,h,b⟩⟩

end
end OwfCommit.PhaseProbeUniform

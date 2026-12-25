import V19EndLiftProofSourceBase

/-! Lift the parent interval before a fresh source read. Each adaptive
send and its report remain paired on both sides of the identity. -/
namespace OwfCommit.V19EndLiftProofSource
open Matrix ClassicalInteraction NativeSenderOpening ProverInstruments
open V19HeavyWorkspaceSender V19GaugeProof.Bank V19PublicKey V19MotionProof
open V19FlowProofPlan V19PropagateProof V19HeavyParentInstrument V19FreshProofDual
open scoped Classical
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 330000
set_option maxRecDepth 3000
set_option backward.isDefEq.respectTransparency false

open V19ResponderProofEmbed (pull_constant)
open NativeHonestTree NativeTreeProtocol NativeTape.Reader InteractiveHashing

section Programs
variable {X Y : Type} {d w : ℕ} (L : Layout d w)

def Preserves (S : Program X d) (T : Program X L.dim) : Prop :=
  ∀ A, pull T (fun x => up L (A x)) = up L (pull S A)

theorem pure (x : X) : Preserves L (Program.pure x d) (Program.pure x L.dim) := by
  intro A
  rw [pull_constant,pull_constant]

theorem connect {S : Program X d} {T : Program X L.dim} {J : X → Program Y d}
    {K : X → Program Y L.dim} (h : Preserves L S T) (ok : ∀ x, Preserves L (J x) (K x)) :
    Preserves L (S.continueWith J) (T.continueWith K) := by
  intro A
  rw [pull_continueWith,pull_continueWith]
  simp_rw [fun x => ok x A]
  exact h _

theorem draw [Fintype X] (μ : PMF X) :
    Preserves L (Program.draw μ d) (Program.draw μ L.dim) :=
  fun A => sampled L μ A

theorem collapse [Fintype X] {S : Program X d} {T : Program X L.dim} (h : Preserves L S T) :
    Factors L (RecorderMarginals.readout S.instrument S.report)
       (RecorderMarginals.readout T.instrument T.report) := by
  intro A
  rw [ipull_readout,ipull_readout]
  exact h A

theorem reports [Fintype X] (J : Instrument X d) (f g : X → Y) (same : ∀ x, g x = f x) :
    Preserves L ⟨X,inferInstance,J,f⟩ ⟨X,inferInstance,instrument L J,g⟩ := by
  rw [funext same]
  exact fun A => act L J (fun x => A (f x))

end Programs

variable (C : Circuit) {w : ℕ} (L : Layout C.memory w) (O : Layout C.output w) (z : Fin w)
  (R : PublicStop.Rule) (n : ℕ)
local notation "B" => circuit C L O z

theorem send (j : ℕ) (word : Message) (s : Route C) :
    Preserves L (step (C := C) R n j word s) (step (C := B) R n j word s) := by
  rcases s with _ | ⟨t,c⟩
  · exact pure L none
  · have same (p : Option (Message × C.Control)) :
        V19HeavyParentInstrument.route (C := B) R n t word p =
          V19HeavyParentInstrument.route (C := C) R n t word p := by
      rcases p with _ | ⟨m,q⟩ <;> rfl
    rw [step,step]
    exact reports L (C.send j t c).instrument
      ((step (C := C) R n j word (some (t,c))).report)
      ((step (C := B) R n j word (some (t,c))).report) (fun x => same ((C.send j t c).report x))

theorem row (m k pos j : ℕ) (s : Route C) :
    Preserves L (rows (C := C) R n m k pos j s) (rows (C := B) R n m k pos j s) := by
  induction m generalizing pos j s with
  | zero => exact pure L s
  | succ m ih =>
    rw [rows,rows]
    apply connect L (draw L _)
    intro x
    apply connect L (send C L O z R n j _ s)
    intro r
    exact connect L (send C L O z R n (j+1) [] r) (ih _ _)

theorem tasks (work : Jobs) (j : ℕ) (s : Route C) :
    Preserves L (jobs (C := C) R n work j s) (jobs (C := B) R n work j s) := by
  induction work generalizing j s with
  | nil => exact pure L s
  | cons job rest ih =>
    rcases job with ⟨_,N⟩
    rw [jobs,jobs]
    exact connect L (row C L O z R n _ _ _ _ s) (ih _)

theorem mask (j : ℕ) (s : Route C) :
    Preserves L (maskSend (C := C) j s) (maskSend (C := B) j s) := by
  rcases s with _ | ⟨t,c⟩
  · exact pure L none
  · rw [maskSend,maskSend]
    exact reports L (C.send j t c).instrument
      ((maskSend (C := C) j (some (t,c))).report)
      ((maskSend (C := B) j (some (t,c))).report) (fun x => by
        simp only [maskSend,Program.send,circuit,action])

theorem parent (work : Jobs) (first last : ℕ) (s : Route C) :
    Preserves L (parentMask (C := C) R n work first last s) (parentMask (C := B) R n work first last s) :=
  connect L (tasks C L O z R n work first s) (mask C L O z last)

theorem withRead {X : Type} [Fintype X] (abort : X)
    {J : Transcript → Message → C.Control → Instrument X C.memory}
    {K : Transcript → Message → C.Control → Instrument X L.dim}
    {S : Program (MaskRoute C) C.memory} {T : Program (MaskRoute C) L.dim}
    (h : Preserves L S T) (ok : ∀ t m c, Factors L (J t m c) (K t m c)) :
    Preserves L (withTerminal (C := C) abort J S) (withTerminal (C := B) abort K T) := by
  apply connect L h
  rintro (_ | ⟨t,m,c⟩)
  · exact pure L abort
  · exact fun A => ok t m c A

end
end OwfCommit.V19EndLiftProofSource

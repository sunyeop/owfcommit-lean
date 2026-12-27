import OwfCommit.Recording.PhaseProbes.Enable

/-! A single enable bit suffices when the selector is fixed to a constant. -/
namespace OwfCommit.PhaseProbeEnable
open StackProgramCode PhaseProbeUniform RowSynthesisMoments Matrix
open scoped Classical
noncomputable section
set_option maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency false

variable {ι : Type} [DecidableEq ι]
    {S T : SignMachine} {m s : ℕ} {u : ι → Word} {label : ι → Fin (2^s)}
    {D : Matrix ι ι ℂ}

def single (D : Matrix ι ι ℂ) : Matrix (ι × Bool) (ι × Bool) ℂ :=
  Matrix.blockDiagonal (fun b => if b then D else 1)

theorem Diagonal.single_control (H : Diagonal S m s u label D) (C : Controls S T) :
    Diagonal T (m+9) s (fun x => packet false (x.2,false) (u x.1)) (fun x => label x.1)
      (single D) := by
  obtain ⟨sign,reads,diag⟩ := H.entries
  refine ⟨fun x => (packet_length ..).trans (congrArg (· + 9) (H.len x.1)),?_,
    fun x => x.2 && sign x.1,?_,?_⟩
  · intro x y p l
    obtain ⟨a,b⟩ := packet_inj false p
    exact Prod.ext (H.inj _ _ b l) (Prod.mk.inj a).1
  · intro x
    simpa only [enable,beq_self_eq_true,Bool.and_true] using
      C _ _ (reads x.1) false (x.2,false)
  · rintro ⟨i,a⟩ ⟨j,b⟩
    by_cases e : a = b
    · subst b
      by_cases t : i = j
      · subst j
        cases a <;> simp [single,Matrix.blockDiagonal_apply,diag,phase]
      · cases a <;> simp [single,Matrix.blockDiagonal_apply,diag,t]
    · simp [single,Matrix.blockDiagonal_apply,e]

end
end OwfCommit.PhaseProbeEnable

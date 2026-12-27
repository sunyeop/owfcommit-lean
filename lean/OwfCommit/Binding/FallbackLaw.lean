import OwfCommit.Binding.MembershipTape

/-! Uniform fallback rows for the selected sender tape. A public view
may be sampled adaptively from all the other parsed coins. The symbol
`none` in an optional view can in particular record rejection. -/
namespace OwfCommit.FallbackLaw
open ThresholdParameters NativeHonestTree MembershipTape
open scoped Classical ENNReal
noncomputable section

private theorem factor {X B V : Type} (P : PMF X) (U : PMF B) (obs : X → PMF V) :
    (P.bind (fun x => U.map (x,·))).bind (fun z => (obs z.1).map (·,z.2)) =
      (P.bind obs).bind (fun v => U.map (v,·)) := by
  simp only [PMF.bind_bind, PMF.bind_map]
  apply congrArg
  funext x
  exact PMF.bind_comm U (obs x) (fun b v => PMF.pure (v,b))

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} (K : ProtocolGrid.KeyWire F)
  (f : FunctionFamily d) {n : ℕ} (h : output n 0 < n) (A : TreeThresholds (f n) (depth n))
private abbrev S := (ProtocolGrid.schedule K f).setup n
private abbrev N := (ProtocolGrid.schedule K f).inputPred n+1
private abbrev Sender := Bits ((S K f (n := n)).senderCoins ((ProtocolGrid.schedule K f).treeSender n))

/-- Everything in a parsed sender tape except the indicated fallback string. -/
abbrev Other := Bits (N K f (n := n)) × Bits (S K f (n := n)).seedWidth × TwoPhaseTape × Bits (N K f (n := n))

def split (second : Bool) (s : Sender K f (n := n)) :
    Other K f (n := n) × Bits (N K f (n := n)) :=
  let x := nativeCoins K f h A s
  let σ := (S K f).sigma s
  let seed := (S K f).seed s
  if second then ((σ,seed,x.1,x.2.1),x.2.2) else ((σ,seed,x.1,x.2.2),x.2.1)

private def otherLaw :=
  let N := N K f (n := n)
  let shape := ThresholdParameters.tree (d n) (selected A N) h (Nat.zero_lt_succ _)
  (PMF.uniformOfFintype (Bits N)).bind fun σ =>
    (PMF.uniformOfFintype (Bits (S K f (n := n)).seedWidth)).bind fun seed =>
      (shape.sample (pad (m := n) (inputWidth n (d n)))).bind fun t =>
        (PMF.uniformOfFintype (Bits N)).map fun p => (σ,seed,t,p)

private theorem split_law (second : Bool) :
    (PMF.uniformOfFintype _).map (split K f h A second) =
      (otherLaw K f h A).bind fun z => (PMF.uniformOfFintype (Bits (N K f (n := n)))).map (z,·) := by
  let perm := fun (z : Bits (N K f (n := n)) × Bits (S K f (n := n)).seedWidth ×
      TwoPhaseTape × Bits (N K f (n := n)) × Bits (N K f (n := n))) =>
    if second then ((z.1,z.2.1,z.2.2.1,z.2.2.2.1),z.2.2.2.2)
    else ((z.1,z.2.1,z.2.2.1,z.2.2.2.2),z.2.2.2.1)
  change (PMF.uniformOfFintype _).map (perm ∘ (fun s => ((S K f).sigma s,(S K f).seed s,nativeCoins K f h A s))) = _
  rw [← PMF.map_comp, sender_law K f h A]
  simp only [PMF.map_bind, PMF.map_comp, Function.comp_def, otherLaw, PMF.bind_bind, PMF.bind_map]
  apply congrArg
  funext σ
  apply congrArg
  funext seed
  apply congrArg
  funext t
  cases second
  · exact PMF.bind_comm _ _ _
  · rfl

/-- The original mass of any observed row splits evenly across all fallback
strings. The observation can return an option or include the full transcript. -/
theorem row {V : Type} (second : Bool) (obs : Other K f (n := n) → PMF V)
    (v : V) (bits : Bits (N K f (n := n))) :
    ((PMF.uniformOfFintype (Sender K f (n := n))).bind (fun s =>
      let z := split K f h A second s
      (obs z.1).map (·,z.2))) (v,bits) =
      ((PMF.uniformOfFintype (Sender K f (n := n))).bind (fun s => obs (split K f h A second s).1)) v *
        (Fintype.card (Bits (N K f (n := n))) : ℝ≥0∞)⁻¹ := by
  let U := PMF.uniformOfFintype (Bits (N K f (n := n)))
  let joint := (PMF.uniformOfFintype _).map (split K f h A second)
  have law : joint = (otherLaw K f h A).bind (fun a => U.map (a,·)) := split_law K f h A second
  have without : joint.bind (fun a => obs a.1) = (otherLaw K f h A).bind obs := by
    rw [law]
    simp [PMF.bind_bind, PMF.bind_map, Function.comp_def]
  have withBits : joint.bind (fun z => (obs z.1).map (·,z.2)) =
      ((otherLaw K f h A).bind obs).bind (fun x => U.map (x,·)) := law ▸ factor _ _ _
  have single (x : V) : U.map (x,·) (v,bits) = if v = x then U bits else 0 := by
    rw [PMF.map_apply, tsum_fintype]
    by_cases eq : v = x <;> simp [eq, Prod.mk.injEq]
  change ((PMF.uniformOfFintype _).bind _) _ = ((PMF.uniformOfFintype _).bind _) _ * _
  rw [show ((PMF.uniformOfFintype _).bind (fun s =>
    (obs (split K f h A second s).1).map (·,(split K f h A second s).2))) =
      joint.bind (fun z => (obs z.1).map (·,z.2)) from (PMF.bind_map (PMF.uniformOfFintype _) (split K f h A second) (fun z => (obs z.1).map (·,z.2))).symm,
    show ((PMF.uniformOfFintype _).bind (fun s => obs (split K f h A second s).1)) =
      joint.bind (fun a => obs a.1) from (PMF.bind_map (PMF.uniformOfFintype _) (split K f h A second) (fun a => obs a.1)).symm, withBits, without]
  conv_lhs => rw [PMF.bind_apply]
  simp [single, mul_ite, U, PMF.uniformOfFintype_apply]

end
end OwfCommit.FallbackLaw

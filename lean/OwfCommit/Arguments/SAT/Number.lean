import OwfCommit.Arguments.SAT.Base

/-! Each variable occupies one complete row of consecutive vertex numbers.
The clause vertices follow the last row in clause order. -/
namespace OwfCommit.Sat
noncomputable section

variable {v c : ℕ}

private def band : Vertex v c → ℕ
  | .entry i | .left i | .right i | .buf i _ | .a i _ | .b i _ => i.val
  | .check _ => v+1

private def offset : Vertex v c → ℕ
  | .entry _ => 0
  | .left _ => 1
  | .right _ => 3*c+3
  | .buf _ j => 3*j.val+2
  | .a _ j => 3*j.val+3
  | .b _ j => 3*j.val+4
  | .check j => j.val

private theorem split_number (z : Vertex v c) :
    number z = band z * stride c + offset z := by
  cases z <;> rfl

private theorem offset_lt (z : Vertex v c) : offset z < stride c := by
  cases z <;> simp only [stride,offset] <;> omega

private theorem next_band (z : Vertex v c) : number z < (band z+1) * stride c := by
  rw [split_number,Nat.succ_mul]
  exact Nat.add_lt_add_left (offset_lt z) _

theorem number_lt (z : Vertex v c) : number z < count v c := by
  by_cases h : band z < v+1
  · exact (next_band z).trans_le
      ((Nat.mul_le_mul_right (stride c) h).trans (Nat.le_add_right _ _))
  cases z <;> simp only [band,number,count] at h ⊢ <;> omega

private theorem band_mono {x y : Vertex v c} (h : number x ≤ number y) : band x ≤ band y := by
  by_contra! gt
  have e := (next_band y).trans_le (Nat.mul_le_mul_right (stride c) gt)
  rw [split_number x] at h
  omega

set_option maxHeartbeats 600000 in
theorem number_injective (v c : ℕ) : Function.Injective (@number v c) := by
  intro x y e
  have row_eq := Nat.le_antisymm (band_mono e.le) (band_mono e.ge)
  rw [split_number x,split_number y,row_eq] at e
  have col_eq := Nat.add_left_cancel e
  cases x <;> cases y <;> simp [band,offset] at row_eq col_eq ⊢ <;> omega

/-- After the two initial vertices, the offsets cycle through buffer, a, b.
The final buffer is present even for a row with no clauses. -/
private theorem inside (i : Fin (v+1)) (r : ℕ) (h : r < stride c) :
    ∃ z : Vertex v c, number z = i.val * stride c + r := by
  unfold stride at h
  by_cases first : r = 0
  · exact ⟨.entry i, by subst r; rfl⟩
  by_cases second : r = 1
  · exact ⟨.left i, by rw [number,second]⟩
  by_cases last : r = 3*c+3
  · exact ⟨.right i, by rw [number,last]⟩
  let j := (r-2)/3
  have part : r = 3*j+2 ∨ r = 3*j+3 ∨ r = 3*j+4 := by
    unfold j
    omega
  rcases part with eq | eq | eq
  · exact ⟨.buf i ⟨j,by omega⟩, congrArg (i.val * stride c + ·) eq.symm⟩
  · exact ⟨.a i ⟨j,by omega⟩, congrArg (i.val * stride c + ·) eq.symm⟩
  · exact ⟨.b i ⟨j,by omega⟩, congrArg (i.val * stride c + ·) eq.symm⟩

private theorem covers {k : ℕ} (h : k < count v c) : ∃ z : Vertex v c, number z = k := by
  unfold count at h
  by_cases within : k < (v+1) * stride c
  · have positive : 0 < stride c := by unfold stride; omega
    let i : Fin (v+1) := ⟨k / stride c,(Nat.div_lt_iff_lt_mul positive).mpr within⟩
    obtain ⟨z,e⟩ := inside i (k % stride c) (Nat.mod_lt _ positive)
    refine ⟨z,e.trans ?_⟩
    change k / stride c * stride c + k % stride c = k
    rw [Nat.add_comm,Nat.mul_comm,Nat.mod_add_div]
  · refine ⟨.check ⟨k-(v+1)*stride c,by omega⟩,?_⟩
    simp only [number]
    omega

def index (v c : ℕ) : Vertex v c ≃ Fin (lastIndex v c + 1) :=
  Equiv.ofBijective (fun z => ⟨number z,by rw [length_eq]; exact number_lt z⟩) (by
    constructor
    · intro x y e
      exact number_injective v c (congrArg Fin.val e)
    · intro k
      obtain ⟨z,e⟩ := covers (v := v) (c := c) (k := k.val) (by rw [← length_eq]; exact k.isLt)
      exact ⟨z,Fin.ext e⟩)

@[simp] theorem index_val (z : Vertex v c) : (index v c z).val = number z := rfl

end
end OwfCommit.Sat

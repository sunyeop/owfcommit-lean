import OwfCommit.Extraction.CHV.QueryExecution

/-! A suffix is serialized in challenge order. Each row contributes its
fresh random bits and then the single response bit. -/
namespace OwfCommit.HonestSuffixTape

open ClassicalInteraction InteractiveHashing
open CHVQueryExecution (appendTail)
open scoped Classical
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false

def pack : {m w : ℕ} → PublicTranscript m w → Message
  | 0, _, _ => []
  | _m+1, _w, ((x,b),t) => List.ofFn x ++ b :: pack t

def width : ℕ → ℕ → ℕ
  | 0, _ => 0
  | m+1, w => w+m+1 + width m w

theorem size {m w : ℕ} (t : PublicTranscript m w) : (pack t).length = width m w := by
  induction m with
  | zero => rfl
  | succ m ih =>
    change (Bits (w+m) × Bool) × PublicTranscript m w at t
    rcases t with ⟨⟨x,b⟩,t⟩
    rw [pack,width,List.length_append,List.length_ofFn,List.length_cons,ih]
    omega

private theorem moved {m n : ℕ} (eq : m = n) (x : Bits m) :
    List.ofFn (show Bits n from by rw [← eq]; exact x) = List.ofFn x := by
  cases eq
  rfl

theorem pack_append (β w α : ℕ) (u : PublicTranscript α (w+β)) (v : PublicTranscript β w) :
    pack (appendTail β w α u v) = pack u ++ pack v := by
  induction α with
  | zero => rfl
  | succ α ih =>
    change (Bits (w+β+α) × Bool) × PublicTranscript α (w+β) at u
    rcases u with ⟨⟨x,b⟩,u⟩
    rw [appendTail,pack,pack,ih,List.append_assoc,List.cons_append]
    exact congrArg (fun y => y ++ b :: (pack u ++ pack v)) (moved (Nat.add_assoc w β α) x)

theorem pack_cast {m n w : ℕ} (eq : m = n) (t : PublicTranscript m w) :
    pack (show PublicTranscript n w from eq ▸ t) = pack t := by
  cases eq
  rfl

def unpack : (m w : ℕ) → Message → PublicTranscript m w
  | 0, _, _ => ()
  | m+1, w, s =>
    let x := (decodeBits (w+m) (s.take (w+m))).getD (fun _ => false)
    let r := s.drop (w+m)
    ((x,r.headD false),unpack m w r.tail)

theorem unpack_pack {m w : ℕ} (t : PublicTranscript m w) : unpack m w (pack t) = t := by
  induction m with
  | zero => exact Subsingleton.elim (α := Unit) _ _
  | succ m ih =>
    change (Bits (w+m) × Bool) × PublicTranscript m w at t
    rcases t with ⟨⟨x,b⟩,t⟩
    simp only [pack,unpack,List.take_left' List.length_ofFn,List.drop_left' List.length_ofFn,
      decodeBits_ofFn,Option.getD_some,List.headD_cons,List.tail_cons,ih]

private theorem fresh {n : ℕ} {s : Message} (eq : s.length = n) :
    List.ofFn ((decodeBits n s).getD (fun _ => false)) = s := by
  subst n
  simp [decodeBits]

theorem pack_unpack {m w : ℕ} (s : Message) (eq : s.length = width m w) :
    pack (unpack m w s) = s := by
  induction m generalizing s with
  | zero =>
    rw [width] at eq
    simpa only [List.eq_nil_of_length_eq_zero eq] using (show pack (unpack 0 w []) = [] from rfl)
  | succ m ih =>
    rw [width] at eq
    have size : (s.take (w+m)).length = w+m := by rw [List.length_take,min_eq_left (by omega)]
    have rest : (s.drop (w+m)).length = width m w + 1 := by rw [List.length_drop]; omega
    rw [unpack,pack]
    rw [fresh size]
    conv => rhs; rw [← List.take_append_drop (w+m) s]
    cases r : s.drop (w+m) with
    | nil => rw [r,List.length_nil] at rest; omega
    | cons b t =>
      rw [r,List.length_cons] at rest
      rw [List.headD_cons,List.tail_cons,ih t (by omega)]

end
end OwfCommit.HonestSuffixTape

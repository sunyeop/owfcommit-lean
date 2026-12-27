import OwfCommit.Opening.HonestOpening
import OwfCommit.Opening.ShareMeasurement

/-!
# The share labels enforced by public verification

The verifier decodes a wire transcript and witness before checking the claimed
bit. This gives the XOR hybrid a fixed list of basis labels at each security
parameter, even though the decoded openings may vary over the basis.
-/

namespace OwfCommit

open HonestOpening

/-- At a direct length the transmitted bit is the only share. -/
def HonestOpening.Opening.shareVector {n g s : ℕ} {normal : Bool} :
    Opening n g s normal → Bits (if normal then g + 1 else 1)
  | .direct sent => fun _ => sent
  | .shared shares _ => shares

private theorem parity_shareVector_of_verify {n g s : ℕ} {normal b : Bool}
    (data : Opening n g s normal) (H : Primitives) (valid : data.verify H b = true) :
    parity (List.ofFn data.shareVector) = b := by
  cases data with
  | direct sent =>
      simpa [Opening.verify, Opening.shareVector, List.ofFn_succ, parity] using valid
  | shared shares copies =>
      simp [Opening.verify] at valid
      simpa [Opening.shareVector] using valid.1

/-- One bit-label function per protocol share, in the public component order.
    An undecodable wire carries false at every label and fails verification. -/
def HonestOpeningRealization.shareLabels {P : BitProtocol} (h : HonestOpeningRealization P)
    (t : OpeningTest) (n : ℕ) : List (Fin t.dim → Bool) :=
  List.ofFn fun (j : Fin (if h.normal n then h.componentsPred n + 1 else 1)) i =>
    ((h.decode n (t.transcript i) (t.witness i)).map (fun data => data.shareVector j)).getD false

@[simp] theorem HonestOpeningRealization.shareLabels_length {P : BitProtocol}
    (h : HonestOpeningRealization P) (t : OpeningTest) (n : ℕ) :
    (h.shareLabels t n).length = (if h.normal n then h.componentsPred n + 1 else 1) :=
  List.length_ofFn

private theorem parityLabel_apply {ι : Type*} (bs : List (ι → Bool)) (i : ι) :
    XorHybrid.parityLabel bs i = parity (bs.map fun b => b i) := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
      change (b i).xor (XorHybrid.parityLabel bs i) = (b i).xor (parity (bs.map fun a => a i))
      rw [ih]

/-- The all-input verifier agreement supplies the parity identity even on adversarial wires. -/
theorem HonestOpeningRealization.parity_of_valid {P : BitProtocol} (h : HonestOpeningRealization P)
    (t : OpeningTest) (n : ℕ) (i : Fin t.dim)
    (valid : P.verify n (t.transcript i) (t.bit i) (t.witness i) = true) :
    t.bit i = XorHybrid.parityLabel (h.shareLabels t n) i := by
  rw [h.verifyWire] at valid
  rw [parityLabel_apply, shareLabels, List.map_ofFn]
  cases hd : h.decode n (t.transcript i) (t.witness i) with
  | none => simp [hd] at valid
  | some data =>
      have checked : data.verify (h.primitives n) (t.bit i) = true := by simpa [hd] using valid
      simpa [Function.comp_def, hd] using (parity_shareVector_of_verify data _ checked).symm

/-- The actual opening game decomposes into the gaps for its decoded shares. -/
theorem HonestOpeningRealization.signedGap_eq_decodedShareGapSum {P : BitProtocol}
    (h : HonestOpeningRealization P) (t : OpeningTest) (n : ℕ) :
    t.signedGap P n = t.shareGapSum P n (h.shareLabels t n) :=
  t.signedGap_eq_shareGapSum P n (h.shareLabels t n) (h.parity_of_valid t n)

end OwfCommit

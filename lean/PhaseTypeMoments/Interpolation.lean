module

public import PhaseTypeMoments.Certificates
public import Mathlib.Tactic.Linarith

/-!
# From the two endpoints to the normalized inequality

Completing a square replaces the determinant by a family of linear tests
on the three moments. At fixed `h` each test is affine in `b` once the
sixth weight takes its smallest allowed value `b * h ^ 2`.
-/

@[expose] public noncomputable section

namespace PhaseTypeMoments

private def test (s z a b c e l : ℝ) : ℝ :=
  φ₆ s z a b c e - 2 * l * (s + 5) * φ₅ s z a b c +
    l ^ 2 * (s + 5) * ((s + 4) * φ₄ s z a b)

private lemma det_pos_iff {s z a b c e : ℝ}
    (hs : 0 < s) (hz : 0 < z) (ha : 0 < a) (hb : 0 < b) :
    0 < det s z a b c e ↔ ∀ l : ℝ, 0 < test s z a b c e l := by
  have g : 0 < (s + 4) * φ₄ s z a b := by
    unfold φ₄ m₄ m₃ m₂ m₁
    positivity
  have square (l : ℝ) :
      (s + 4) * φ₄ s z a b * test s z a b c e l =
        det s z a b c e + (s + 5) * ((s + 4) * φ₄ s z a b * l - φ₅ s z a b c) ^ 2 := by
    unfold test det
    ring
  constructor
  · intro hd l
    apply pos_of_mul_pos_right _ g.le
    rw [square l]
    positivity
  · intro ht
    let l := φ₅ s z a b c / ((s + 4) * φ₄ s z a b)
    have h := mul_pos g (ht l)
    rw [square l, show (s + 4) * φ₄ s z a b * l = φ₅ s z a b c from
      mul_div_cancel₀ _ (ne_of_gt g), sub_self] at h
    simpa using h

private lemma test_pos {s z a b c e : ℝ}
    (hs : 0 < s) (hz : 0 < z) (ha : 0 < a) (hb : 0 < b)
    (hr : 0 < reduced s z a b c e) (l : ℝ) :
    0 < test s z a b c e l := by
  apply (det_pos_iff hs hz ha hb).mp _ l
  have h : 0 < det s z a b c e * z ^ 5 := by
    rw [det_factorization hz]
    positivity
  exact pos_of_mul_pos_left h (by positivity)

set_option maxHeartbeats 6000000 in
private lemma interpolate (s z a b h l : ℝ) :
    (h - 1) * test s z a b (b * h) (b * h ^ 2) l =
      (h - b) * test s z a 1 h (h ^ 2) l +
      (b - 1) * test s z a h (h ^ 2) (h ^ 3) l := by
  unfold test φ₄ φ₅ φ₆ m₆ m₅ m₄
  ring

private lemma test_mono {s z a b h e : ℝ}
    (hs : 0 < s) (hz : 0 < z) (ha : 0 < a) (he : b * h ^ 2 ≤ e) (l : ℝ) :
    test s z a b (b * h) (b * h ^ 2) l ≤ test s z a b (b * h) e l := by
  unfold test φ₆ m₆
  have hp :
      a * s * (s + 1) * (s + 2) * (s + 3) * (s + 4) * (b * h ^ 2) / z ≤
      a * s * (s + 1) * (s + 2) * (s + 3) * (s + 4) * e / z :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left he (by positivity)) hz.le
  linarith only [mul_le_mul_of_nonneg_left hp hs.le]

/-- The strict fifth inequality in units where the third to second ratio is one. -/
theorem normalized_step {s z a b h e : ℝ}
    (hs : 2 ≤ s) (hz : 1 ≤ z) (ha : 0 < a)
    (hb : 1 ≤ b) (hh : b ≤ h) (he : b * h ^ 2 ≤ e) :
    (s + 5) * (φ₅ s z a b (b * h)) ^ 2 < (s + 4) * φ₄ s z a b * φ₆ s z a b (b * h) e := by
  have hs' : 0 < s := by linarith
  have hz' : 0 < z := by linarith
  have hb' : 0 < b := by linarith
  have hh' : 0 < h := by linarith
  have left : 0 < reduced s z a 1 h (h ^ 2) := by
    convert endpoint_four (a := a) (w := s - 2) (x := z - 1) (d := h - 1) ha
      (by linarith) (by linarith) (by linarith) using 1
    ring_nf
  have right : 0 < reduced s z a h (h ^ 2) (h ^ 3) := by
    convert endpoint_three (a := a) (w := s - 2) (x := z - 1) (d := h - 1) ha
      (by linarith) (by linarith) (by linarith) using 1
    ring_nf
  apply sub_pos.mp
  apply (det_pos_iff (c := b * h) (e := e) hs' hz' ha hb').mpr
  intro l
  apply lt_of_lt_of_le _ (test_mono hs' hz' ha he l)
  have hlo := test_pos hs' hz' ha (by norm_num) left l
  have hhi := test_pos hs' hz' ha hh' right l
  rcases hb.eq_or_lt with h₁ | h₁
  · rw [← h₁, one_mul, one_mul]
    exact hlo
  · have hh₁ : 0 < h - 1 := by linarith
    have u := mul_nonneg (sub_nonneg.mpr hh) hlo.le
    have v := mul_pos (sub_pos.mpr h₁) hhi
    apply pos_of_mul_pos_right _ hh₁.le
    rw [interpolate]
    exact add_pos_of_nonneg_of_pos u v

end PhaseTypeMoments

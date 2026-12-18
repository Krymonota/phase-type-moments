module

public import PhaseTypeMoments.Interpolation

/-!
# The scalar fifth moment inequality

The main result is `PhaseTypeMoments.scalar_step`. Its hypotheses are the
six positive derivatives, log-convexity after division by rising factorials,
and the recurrence for the output moments. The paper derives this recurrence
from the transform and applies the result to phase-type laws.
-/

@[expose] public noncomputable section

namespace PhaseTypeMoments

/-- Rising factorial with a real starting value. -/
def rising (u : ℝ) : ℕ → ℝ
  | 0 => 1
  | j + 1 => rising u j * (u + j)

/-- Input derivatives in the normalization for dimension `s - 1`. -/
def X (s : ℝ) (p : ℕ → ℝ) (j : ℕ) : ℝ := p j / rising (s - 1) j

private lemma rising_pos {u : ℝ} (hu : 0 < u) (j : ℕ) : 0 < rising u j := by
  induction j with
  | zero => simp [rising]
  | succ j ih =>
    rw [rising]
    positivity

/-- The factor `t` rescales each adjacent ratio by the same amount. -/
private def ratio (s t : ℝ) (p : ℕ → ℝ) (j : ℕ) : ℝ :=
  X s p (j + 1) / X s p j * t

private lemma scale_succ {s t : ℝ} {p : ℕ → ℝ} {j : ℕ}
    (hs : 2 ≤ s) (hp : 0 < p j) :
    scale t p (j + 1) = scale t p j * (s - 1 + j) * ratio s t p j := by
  have hs' : 0 < s - 1 := by linarith
  have hr := rising_pos hs' j
  have hj : 0 < s - 1 + j := by positivity
  unfold scale ratio X
  rw [rising, pow_succ]
  field_simp

/-- Convert the normalized moment inequality to the explicit recurrence polynomials. -/
private lemma step_of_ratios {s t : ℝ} {p m : ℕ → ℝ}
    (hs : 2 ≤ s) (hp : ∀ j, 1 ≤ j → j ≤ 6 → 0 < p j)
    (hm : Recurrence s p m) (ht : 0 < t)
    (hr₁ : 0 < ratio s t p 1) (hr₂ : ratio s t p 2 = 1)
    (hmono : ∀ j, 1 ≤ j → j ≤ 4 → ratio s t p j ≤ ratio s t p (j + 1)) :
    (s + 5) * (scale t m 5) ^ 2 < (s + 4) * scale t m 4 * scale t m 6 := by
  let a := scale t p 1
  let z := 1 / ratio s t p 1
  let b := ratio s t p 3
  let h := ratio s t p 4
  let e := b * h * ratio s t p 5
  have ha : 0 < a := mul_pos (hp 1 (by decide) (by decide)) (pow_pos ht _)
  have hz : 1 ≤ z := by
    apply (le_div_iff₀ hr₁).mpr
    rw [one_mul, ← hr₂]
    exact hmono 1 (by decide) (by decide)
  have hb : 1 ≤ b := hr₂ ▸ hmono 2 (by decide) (by decide)
  have hh : b ≤ h := hmono 3 (by decide) (by decide)
  have he : b * h ^ 2 ≤ e := by
    rw [sq, ← mul_assoc]
    exact mul_le_mul_of_nonneg_left (hmono 4 (by decide) (by decide))
      (mul_nonneg (by linarith) (by linarith))
  have step (j : ℕ) (hj : 1 ≤ j) (hj' : j ≤ 6) :=
    scale_succ (t := t) hs (hp j hj hj')
  have p₂ : scale t p 2 = a * s / z := by
    rw [step 1 (by decide) (by decide)]
    unfold a z
    push_cast
    rw [div_div_eq_mul_div, div_one]
    ring
  have p₃ : scale t p 3 = a * s * (s + 1) / z := by
    rw [step 2 (by decide) (by decide), p₂, hr₂]
    push_cast
    ring
  have p₄ : scale t p 4 = a * s * (s + 1) * (s + 2) * b / z := by
    rw [step 3 (by decide) (by decide), p₃]
    unfold b
    push_cast
    ring
  have p₅ : scale t p 5 = a * s * (s + 1) * (s + 2) * (s + 3) * (b * h) / z := by
    rw [step 4 (by decide) (by decide), p₄]
    unfold h
    push_cast
    ring
  have p₆ : scale t p 6 =
      a * s * (s + 1) * (s + 2) * (s + 3) * (s + 4) * e / z := by
    rw [step 5 (by decide) (by decide), p₅]
    unfold e
    push_cast
    ring
  obtain ⟨m₄_eq, m₅_eq, m₆_eq⟩ := (hm.scale t).expand
  rw [m₄_eq, m₅_eq, m₆_eq, p₂, p₃, p₄, p₅, p₆]
  exact normalized_step hs hz ha hb hh he

/-- Strict fifth adjacent moment inequality for any positive input with log-convex
normalized derivatives of orders one through six. The dimension `s` may be real. -/
theorem scalar_step {s : ℝ} {p m : ℕ → ℝ}
    (hs : 2 ≤ s) (hp : ∀ j, 1 ≤ j → j ≤ 6 → 0 < p j)
    (hlog : ∀ j, 2 ≤ j → j ≤ 5 → (X s p j) ^ 2 ≤ X s p (j - 1) * X s p (j + 1))
    (hm : Recurrence s p m) :
    (s + 5) * (m 5) ^ 2 < (s + 4) * m 4 * m 6 := by
  have hx (j : ℕ) (h₁ : 1 ≤ j) (h₆ : j ≤ 6) : 0 < X s p j :=
    div_pos (hp j h₁ h₆) (rising_pos (by linarith) j)
  let t := X s p 2 / X s p 3
  have x₂ := hx 2 (by decide) (by decide)
  have x₃ := hx 3 (by decide) (by decide)
  have ht : 0 < t := div_pos x₂ x₃
  have hr₁ : 0 < ratio s t p 1 := mul_pos (div_pos x₂ (hx 1 (by decide) (by decide))) ht
  have hr₂ : ratio s t p 2 = 1 := by
    change X s p 3 / X s p 2 * (X s p 2 / X s p 3) = 1
    field_simp
  have hmono (j : ℕ) (h₁ : 1 ≤ j) (h₄ : j ≤ 4) :
      ratio s t p j ≤ ratio s t p (j + 1) := by
    apply mul_le_mul_of_nonneg_right _ ht.le
    apply (div_le_div_iff₀ (hx j h₁ (by omega)) (hx (j + 1) (by omega) (by omega))).mpr
    simpa [sq, mul_comm] using hlog (j + 1) (by omega) (by omega)
  have hscaled := step_of_ratios hs hp hm ht hr₁ hr₂ hmono
  apply lt_of_mul_lt_mul_right _ (pow_pos ht 10).le
  unfold scale at hscaled
  convert hscaled using 1 <;> ring

end PhaseTypeMoments

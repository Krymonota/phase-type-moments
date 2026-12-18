module

public import PhaseTypeMoments.Scalar

/-!
# Direct scalar inequalities through order five

The first four orders use differences of consecutive ratios of the normalized
input. The last order uses the two endpoint certificates of the scalar step.
No existence of a representing law or exponential tilts is required.
-/

@[expose] public noncomputable section

namespace PhaseTypeMoments

private def lower₃ (s a x q : ℝ) : ℝ :=
  a ^ 2 * x ^ 2 * s ^ 5 * (q - s * a) ^ 2

private def lower₄ (s a x q d : ℝ) : ℝ :=
  a ^ 2 * x ^ 2 * s ^ 7 * q ^ 2 * (q - s * a) ^ 2 +
    2 * a ^ 3 * x ^ 3 * s ^ 7 * (s + 2) ^ 2 * (x - d) ^ 2 +
    a ^ 4 * x * s ^ 9 * q * (q - 4 * x) ^ 2

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 8192 in
private lemma lower_orders {s a x q d e : ℝ}
    (hs : 2 ≤ s) (ha : 0 < a) (hx : 0 < x)
    (hq : 0 ≤ q) (hd : 0 ≤ d) (he : 0 ≤ e) :
    let b := a * s * x
    let c := b * (s + 1) * (x + q)
    let f := c * (s + 2) * (x + q + d)
    let g := f * (s + 3) * (x + q + d + e)
    (s + 1) * m₁ s a ^ 2 < s * m₂ s a b ∧
    (s + 2) * m₂ s a b ^ 2 < (s + 1) * m₁ s a * m₃ s a b c ∧
    (s + 3) * m₃ s a b c ^ 2 < (s + 2) * m₂ s a b * m₄ s a b c f ∧
    (s + 4) * m₄ s a b c f ^ 2 < (s + 3) * m₃ s a b c * m₅ s a b c f g := by
  obtain ⟨w, hw, rfl⟩ : ∃ w : ℝ, 0 ≤ w ∧ s = 2 + w := ⟨s - 2, by linarith, by ring⟩
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply sub_pos.mp
    unfold m₂ m₁
    ring_nf
    positivity
  · apply sub_pos.mp
    unfold m₃ m₂ m₁
    ring_nf
    positivity
  · apply sub_pos.mp
    refine lt_of_le_of_lt (show 0 ≤ lower₃ (2 + w) a x q by unfold lower₃; positivity)
      (sub_pos.mp ?_)
    unfold m₄ m₃ m₂ m₁ lower₃
    ring_nf
    positivity
  · apply sub_pos.mp
    refine lt_of_le_of_lt (show 0 ≤ lower₄ (2 + w) a x q d by unfold lower₄; positivity)
      (sub_pos.mp ?_)
    unfold m₅ m₄ m₃ m₂ m₁ lower₄
    ring_nf
    positivity

/-- Under exactly the hypotheses of the strict fifth scalar step, all five
integer steps are strict. The inputs may be purely algebraic. -/
theorem scalar_integer_steps {s : ℝ} {p m : ℕ → ℝ}
    (hs : 2 ≤ s) (hp : ∀ j, 1 ≤ j → j ≤ 6 → 0 < p j)
    (hlog : ∀ j, 2 ≤ j → j ≤ 5 → (X s p j) ^ 2 ≤ X s p (j - 1) * X s p (j + 1))
    (hm : Recurrence s p m) :
    (s + 1) * m 1 ^ 2 < s * m 0 * m 2 ∧
    (s + 2) * m 2 ^ 2 < (s + 1) * m 1 * m 3 ∧
    (s + 3) * m 3 ^ 2 < (s + 2) * m 2 * m 4 ∧
    (s + 4) * m 4 ^ 2 < (s + 3) * m 3 * m 5 ∧
    (s + 5) * m 5 ^ 2 < (s + 4) * m 4 * m 6 := by
  have hs' : 0 < s - 1 := by linarith
  have hr (j : ℕ) : 0 < rising (s - 1) j := by
    induction j with
    | zero => simp [rising]
    | succ j ih =>
      rw [rising]
      positivity
  have hx (j : ℕ) (h₁ : 1 ≤ j) (h₆ : j ≤ 6) : 0 < X s p j :=
    div_pos (hp j h₁ h₆) (hr j)
  let t (j : ℕ) := X s p (j + 1) / X s p j
  have mono (j : ℕ) (h₁ : 1 ≤ j) (h₃ : j ≤ 3) : t j ≤ t (j + 1) := by
    apply (div_le_div_iff₀ (hx j h₁ (by omega)) (hx (j + 1) (by omega) (by omega))).mpr
    simpa [sq, mul_comm] using hlog (j + 1) (by omega) (by omega)
  have step (j : ℕ) (h₁ : 1 ≤ j) (h₄ : j ≤ 4) :
      p (j + 1) = p j * (s - 1 + j) * t j := by
    have hj := hp j h₁ (by omega)
    have h := hr j
    have hj' : 0 < s - 1 + j := by positivity
    unfold t X
    rw [rising]
    field_simp
  have ht : 0 < t 1 := div_pos (hx 2 (by decide) (by decide)) (hx 1 (by decide) (by decide))
  have low := lower_orders hs (hp 1 (by decide) (by decide)) ht
    (sub_nonneg.mpr (mono 1 (by decide) (by decide)))
    (sub_nonneg.mpr (mono 2 (by decide) (by decide)))
    (sub_nonneg.mpr (mono 3 (by decide) (by decide)))
  have h₂ : p 2 = p 1 * s * t 1 := by
    simpa using step 1 (by decide) (by decide)
  have h₃ : p 3 = p 2 * (s + 1) * t 2 := by
    convert step 2 (by decide) (by decide) using 1
    push_cast
    ring
  have h₄ : p 4 = p 3 * (s + 2) * t 3 := by
    convert step 3 (by decide) (by decide) using 1
    push_cast
    ring
  have h₅ : p 5 = p 4 * (s + 3) * t 4 := by
    convert step 4 (by decide) (by decide) using 1
    push_cast
    ring
  dsimp only at low
  rw [show t 1 + (t 2 - t 1) = t 2 by ring, show t 2 + (t 3 - t 2) = t 3 by ring,
    show t 3 + (t 4 - t 3) = t 4 by ring, ← h₂, ← h₃, ← h₄, ← h₅] at low
  have h₀ := hm.1
  have e₁ : m 1 = m₁ s (p 1) := by
    rw [hm.2 0 (by decide)]
    norm_num [Finset.sum_range_succ, Nat.choose, h₀, m₁]
  have e₂ : m 2 = m₂ s (p 1) (p 2) := by
    rw [hm.2 1 (by decide)]
    norm_num [Finset.sum_range_succ, Nat.choose, h₀, e₁, m₂]
  have e₃ : m 3 = m₃ s (p 1) (p 2) (p 3) := by
    rw [hm.2 2 (by decide)]
    norm_num [Finset.sum_range_succ, Nat.choose, h₀, e₁, e₂, m₃, mul_comm]
  obtain ⟨e₄, e₅, _⟩ := hm.expand
  rw [← e₁, ← e₂, ← e₃, ← e₄, ← e₅] at low
  rw [h₀, mul_one]
  exact ⟨low.1, low.2.1, low.2.2.1, low.2.2.2, scalar_step hs hp hlog hm⟩

end PhaseTypeMoments

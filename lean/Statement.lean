module

public import PhaseTypeMoments

/-!
# The scalar step in the notation of the paper

The statement below uses a finite product for the rising factorial and
sums over the indices `1, …, j`. In Lean this set is the image of
`0, …, j - 1` under `Nat.succ`. The proof translates both conventions
before applying the scalar inequality.
-/

@[expose] public noncomputable section

namespace PhaseTypeMoments

private lemma rising_eq_product (u : ℝ) (n : ℕ) :
    rising u n = ∏ k ∈ Finset.range n, (u + k) := by
  induction n with
  | zero => simp [rising]
  | succ n ih => rw [rising, ih, Finset.prod_range_succ]

/-- The strict fifth moment inequality with the paper's one-based recurrence. -/
theorem scalar_step_one_based {s : ℝ} {p m : ℕ → ℝ}
    (hs : 2 ≤ s)
    (hp : ∀ i : ℕ, 1 ≤ i → i ≤ 6 → 0 < p i)
    (hlog :
      let x := fun k : ℕ => p k / ∏ t ∈ Finset.range k, (s - 1 + t)
      ∀ j : ℕ, 2 ≤ j → j ≤ 5 → x j ^ 2 ≤ x (j - 1) * x (j + 1))
    (h₀ : m 0 = 1)
    (hrec : ∀ j : ℕ, 1 ≤ j → j ≤ 6 →
      m j = ∑ i ∈ (Finset.range j).image Nat.succ,
        (s * (j - 1).choose (i - 1) + (j - 1).choose i) * p i * m (j - i)) :
    (s + 4) * m 4 * m 6 > (s + 5) * m 5 ^ 2 := by
  apply scalar_step hs hp
  · simp only [X, rising_eq_product]
    exact hlog
  · refine ⟨h₀, ?_⟩
    intro n hn
    rw [hrec (n + 1) (by omega) (by omega), Finset.sum_image Nat.succ_injective.injOn]
    simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel, Nat.add_sub_add_right]

end PhaseTypeMoments

#print axioms PhaseTypeMoments.scalar_step
#print axioms PhaseTypeMoments.scalar_step_one_based
#print axioms PhaseTypeMoments.scalar_integer_steps
#print axioms PhaseTypeMoments.RenewalModel.ratio
#print axioms PhaseTypeMoments.RenewalModel.ratio_with_atom

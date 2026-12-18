module

public import PhaseTypeMoments.Renewal

/-!
# Initial absorption

If the probability of positive time is p, all positive-order moments of the
conditional law acquire the factor p. The zeroth moment stays unchanged.
-/

@[expose] public noncomputable section

namespace PhaseTypeMoments

/-- Add an initial zero atom of mass 1 - p to a unit-mass moment row. -/
def withAtom (p : ℝ) (m : ℕ → ℝ) : ℕ → ℝ
  | 0 => m 0
  | j + 1 => p * m (j + 1)

end PhaseTypeMoments

namespace PhaseTypeMoments.RenewalModel

/-- The integer bounds survive initial absorption. The ratio at order one
gains the factor 1 / p and the other ratios do not change. -/
theorem ratio_with_atom {n : ℕ} {m : ℕ → ℝ} {p : ℝ}
    (h : RenewalModel n m) (hn : 1 ≤ n) (hp : 0 < p) (hp' : p ≤ 1)
    (j : ℕ) (hj : j < 5) :
    let r := m j * m (j + 2) / m (j + 1) ^ 2
    let r' := withAtom p m j * withAtom p m (j + 2) / withAtom p m (j + 1) ^ 2
    1 + 1 / ((n : ℝ) + j) ≤ r' ∧ r' = if j = 0 then r / p else r := by
  dsimp only
  have eq :
      withAtom p m j * withAtom p m (j + 2) / withAtom p m (j + 1) ^ 2 =
        if j = 0 then (m j * m (j + 2) / m (j + 1) ^ 2) / p
        else m j * m (j + 2) / m (j + 1) ^ 2 := by
    have hm := h.bounds.1 (j + 1) (by omega)
    cases j with
    | zero =>
      simp only [withAtom, ite_true]
      field_simp
    | succ i =>
      simp only [withAtom, Nat.succ_ne_zero, ite_false]
      field_simp
  refine ⟨?_, eq⟩
  rw [eq]
  have hr := h.ratio hn j hj
  split
  · exact (le_div_iff₀ hp).mpr ((mul_le_of_le_one_right (by positivity) hp').trans hr)
  · exact hr

end PhaseTypeMoments.RenewalModel

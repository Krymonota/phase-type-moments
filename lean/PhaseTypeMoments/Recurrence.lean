module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

/-!
# The moment recurrence

The paper obtains this recurrence by differentiating `(1 - A) F' = s A' F`.
Here it is the starting assumption. The input `p j` and the output `m j`
are raw derivatives at zero, with no division by factorials.
-/

@[expose] public noncomputable section

namespace PhaseTypeMoments

/-- The recurrence through order six, with the summation index shifted by one. -/
def Recurrence (s : ℝ) (p m : ℕ → ℝ) : Prop :=
  m 0 = 1 ∧ ∀ n : ℕ, n < 6 →
    m (n + 1) = ∑ i ∈ Finset.range (n + 1),
      (s * n.choose i + n.choose (i + 1)) * p (i + 1) * m (n - i)

/-- Time scaling acts with weight `j` on a derivative of order `j`. -/
def scale (t : ℝ) (p : ℕ → ℝ) (j : ℕ) : ℝ := p j * t ^ j

lemma Recurrence.scale {s : ℝ} {p m : ℕ → ℝ} (hm : Recurrence s p m) (t : ℝ) :
    Recurrence s (scale t p) (scale t m) := by
  refine ⟨by simp [PhaseTypeMoments.scale, hm.1], ?_⟩
  intro n hn
  unfold PhaseTypeMoments.scale
  rw [hm.2 n hn, Finset.sum_mul]
  refine Finset.sum_congr rfl ?_
  intro i hi
  have hi' : i ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  have ht : t ^ (n + 1) = t ^ (i + 1) * t ^ (n - i) := by
    rw [← pow_add, show i + 1 + (n - i) = n + 1 by omega]
  rw [ht]
  ring

/-! ## Explicit polynomials used in the certificates -/

def m₁ (s p₁ : ℝ) : ℝ := s * p₁

def m₂ (s p₁ p₂ : ℝ) : ℝ :=
  (s + 1) * p₁ * m₁ s p₁ + s * p₂

def m₃ (s p₁ p₂ p₃ : ℝ) : ℝ :=
  (s + 2) * p₁ * m₂ s p₁ p₂ + (2 * s + 1) * p₂ * m₁ s p₁ + s * p₃

def m₄ (s p₁ p₂ p₃ p₄ : ℝ) : ℝ :=
  (s + 3) * p₁ * m₃ s p₁ p₂ p₃ + (3 * s + 3) * p₂ * m₂ s p₁ p₂ +
    (3 * s + 1) * p₃ * m₁ s p₁ + s * p₄

def m₅ (s p₁ p₂ p₃ p₄ p₅ : ℝ) : ℝ :=
  (s + 4) * p₁ * m₄ s p₁ p₂ p₃ p₄ + (4 * s + 6) * p₂ * m₃ s p₁ p₂ p₃ +
    (6 * s + 4) * p₃ * m₂ s p₁ p₂ + (4 * s + 1) * p₄ * m₁ s p₁ + s * p₅

def m₆ (s p₁ p₂ p₃ p₄ p₅ p₆ : ℝ) : ℝ :=
  (s + 5) * p₁ * m₅ s p₁ p₂ p₃ p₄ p₅ + (5 * s + 10) * p₂ * m₄ s p₁ p₂ p₃ p₄ +
    (10 * s + 10) * p₃ * m₃ s p₁ p₂ p₃ + (10 * s + 5) * p₄ * m₂ s p₁ p₂ +
    (5 * s + 1) * p₅ * m₁ s p₁ + s * p₆

/-- The three polynomials in the determinant agree with the binomial recurrence. -/
lemma Recurrence.expand {s : ℝ} {p m : ℕ → ℝ} (hm : Recurrence s p m) :
    m 4 = m₄ s (p 1) (p 2) (p 3) (p 4) ∧
    m 5 = m₅ s (p 1) (p 2) (p 3) (p 4) (p 5) ∧
    m 6 = m₆ s (p 1) (p 2) (p 3) (p 4) (p 5) (p 6) := by
  have h₀ := hm.1
  have h₁ : m 1 = m₁ s (p 1) := by
    rw [hm.2 0 (by decide)]
    norm_num [Finset.sum_range_succ, Nat.choose, h₀, m₁]
  have h₂ : m 2 = m₂ s (p 1) (p 2) := by
    rw [hm.2 1 (by decide)]
    norm_num [Finset.sum_range_succ, Nat.choose, h₀, h₁, m₂]
  have h₃ : m 3 = m₃ s (p 1) (p 2) (p 3) := by
    rw [hm.2 2 (by decide)]
    norm_num [Finset.sum_range_succ, Nat.choose, h₀, h₁, h₂, m₃, mul_comm]
  have h₄ : m 4 = m₄ s (p 1) (p 2) (p 3) (p 4) := by
    rw [hm.2 3 (by decide)]
    norm_num [Finset.sum_range_succ, Nat.choose, h₀, h₁, h₂, h₃, m₄]
    ring
  have h₅ : m 5 = m₅ s (p 1) (p 2) (p 3) (p 4) (p 5) := by
    rw [hm.2 4 (by decide)]
    norm_num [Finset.sum_range_succ, Nat.choose, h₀, h₁, h₂, h₃, h₄, m₅]
    ring
  refine ⟨h₄, h₅, ?_⟩
  rw [hm.2 5 (by decide)]
  norm_num [Finset.sum_range_succ, Nat.choose, h₀, h₁, h₂, h₃, h₄, h₅, m₆]
  ring

end PhaseTypeMoments

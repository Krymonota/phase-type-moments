module

public import PhaseTypeMoments.Recurrence
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Positivity

/-!
# The polynomial certificates

Write `z = 1 + x`. After clearing the denominators we remove the common
factor `s³ (s + 1)² a²` from the determinant. Working with this smaller
polynomial keeps both endpoint expansions short enough for `ring_nf`.
-/

@[expose] public noncomputable section

namespace PhaseTypeMoments

/-! ## Moments in the normalized coordinates

The last three weights are `b`, `c = b * h` and `e`. Keeping `c` free
makes the factorization independent of the endpoint substitution.
-/

def φ₄ (s z a b : ℝ) : ℝ :=
  m₄ s a (a * s / z) (a * s * (s + 1) / z) (a * s * (s + 1) * (s + 2) * b / z)

def φ₅ (s z a b c : ℝ) : ℝ :=
  m₅ s a (a * s / z) (a * s * (s + 1) / z) (a * s * (s + 1) * (s + 2) * b / z)
    (a * s * (s + 1) * (s + 2) * (s + 3) * c / z)

def φ₆ (s z a b c e : ℝ) : ℝ :=
  m₆ s a (a * s / z) (a * s * (s + 1) / z) (a * s * (s + 1) * (s + 2) * b / z)
    (a * s * (s + 1) * (s + 2) * (s + 3) * c / z)
    (a * s * (s + 1) * (s + 2) * (s + 3) * (s + 4) * e / z)

/-- The determinant whose strict positivity gives the fifth inequality. -/
def det (s z a b c e : ℝ) : ℝ :=
  (s + 4) * φ₄ s z a b * φ₆ s z a b c e - (s + 5) * (φ₅ s z a b c) ^ 2

/-! ## Clearing denominators

In each moment `N` collects the term coming from the first derivative
alone. These terms cancel in the determinant. We write the remainder
as `s * R` after removing the common factor `s (s + 1) a`.
-/

def N₄ (s z a : ℝ) : ℝ := (s + 2) * (s + 3) * a ^ 3 * z ^ 2

def N₅ (s z a : ℝ) : ℝ := (s + 2) * (s + 3) * (s + 4) * a ^ 4 * z ^ 2

def N₆ (s z a : ℝ) : ℝ :=
  (s + 2) * (s + 3) * (s + 4) * (s + 5) * a ^ 5 * z ^ 3

def R₄ (s z a b : ℝ) : ℝ :=
  (s + 2) * b * z + (4 * (s + 1) * z + 3 * s) * a + 6 * (s + 2) * a ^ 2 * z

def R₅ (s z a b c : ℝ) : ℝ :=
  (s + 2) * (s + 3) * c * z +
    (5 * (s + 1) * (s + 2) * b * z + 10 * s * (s + 1)) * a +
    (10 * (s + 1) * (s + 2) * z + 15 * s * (s + 2)) * a ^ 2 +
    10 * (s + 2) * (s + 3) * a ^ 3 * z

def R₆ (s z a b c e : ℝ) : ℝ :=
  (s + 2) * (s + 3) * (s + 4) * e * z ^ 2 +
    (6 * (s + 1) * (s + 2) * (s + 3) * c * z ^ 2 +
      15 * s * (s + 1) * (s + 2) * b * z + 10 * s * (s + 1) ^ 2 * z) * a +
    (15 * (s + 1) * (s + 2) ^ 2 * b * z ^ 2 +
      60 * s * (s + 1) * (s + 2) * z + 15 * s ^ 2 * (s + 2)) * a ^ 2 +
    (20 * (s + 1) * (s + 2) * (s + 3) * z ^ 2 +
      45 * s * (s + 2) * (s + 3) * z) * a ^ 3 +
    15 * (s + 2) * (s + 3) * (s + 4) * a ^ 4 * z ^ 2

set_option maxHeartbeats 4000000 in
private lemma clear_four {s a b z : ℝ} (hz : 0 < z) :
    φ₄ s z a b * z ^ 2 = s * (s + 1) * a * (N₄ s z a + s * R₄ s z a b) := by
  unfold φ₄ m₄ m₃ m₂ m₁ N₄ R₄
  field_simp
  ring

set_option maxHeartbeats 4000000 in
private lemma clear_five {s a b c z : ℝ} (hz : 0 < z) :
    φ₅ s z a b c * z ^ 2 = s * (s + 1) * a * (N₅ s z a + s * R₅ s z a b c) := by
  unfold φ₅ m₅ m₄ m₃ m₂ m₁ N₅ R₅
  field_simp
  ring

set_option maxHeartbeats 4000000 in
private lemma clear_six {s a b c e z : ℝ} (hz : 0 < z) :
    φ₆ s z a b c e * z ^ 3 = s * (s + 1) * a * (N₆ s z a + s * R₆ s z a b c e) := by
  unfold φ₆ m₆ m₅ m₄ m₃ m₂ m₁ N₆ R₆
  field_simp
  ring

/-- The remaining polynomial after cancellation of the pure first-derivative terms. -/
def reduced (s z a b c e : ℝ) : ℝ :=
  (s + 4) * (N₄ s z a * R₆ s z a b c e + N₆ s z a * R₄ s z a b +
    s * R₄ s z a b * R₆ s z a b c e) -
  (s + 5) * z * (2 * N₅ s z a * R₅ s z a b c + s * (R₅ s z a b c) ^ 2)

set_option maxHeartbeats 2400000 in
theorem det_factorization {s a b c e z : ℝ} (hz : 0 < z) :
    det s z a b c e * z ^ 5 = s ^ 3 * (s + 1) ^ 2 * a ^ 2 * reduced s z a b c e := by
  have cancel :
      (s + 4) * N₄ s z a * N₆ s z a - (s + 5) * z * (N₅ s z a) ^ 2 = 0 := by
    unfold N₄ N₅ N₆
    ring
  calc
    _ = (s + 4) * (φ₄ s z a b * z ^ 2) * (φ₆ s z a b c e * z ^ 3) -
          (s + 5) * z * (φ₅ s z a b c * z ^ 2) ^ 2 := by
      unfold det
      ring
    _ = _ := by
      rw [clear_four hz, clear_five hz, clear_six hz]
      unfold reduced
      linear_combination (s * (s + 1) * a) ^ 2 * cancel

/-! ## Endpoint bounds

The factor multiplying `B₃` or `B₄` is the paper's `D` divided by
`s³ (s + 1)²`. Each certificate is a real inequality on the nonnegative
orthant. The coefficient counts are separate integer calculations.
-/

private def factor (s : ℝ) : ℝ := s * (s + 2) ^ 2 * (s + 3)

private def B (s x a : ℝ) : ℝ :=
  x ^ 3 * (1 - s * a) ^ 2 + s ^ 2 * a * x ^ 2 * (3 - 3 * (a * x) + (a * x) ^ 2) +
    4 * s ^ 2 * a ^ 2 * x ^ 2 * (1 - a * x) ^ 2

private def B₃ (s x a d : ℝ) : ℝ :=
  B s x a + 3 * x ^ 3 * (d + d ^ 2 + d ^ 3) * (1 - s * a) ^ 2 +
    s ^ 2 * a ^ 2 * d * (1 - d) ^ 2

private def B₄ (w s x a d : ℝ) : ℝ :=
  B s x a + a * (w ^ 2 * (6 * (1 - d) ^ 2 + d ^ 2) + 12 * (w + 1) * (1 - 2 * d) ^ 2 +
    6 * s ^ 2 * x * (1 - 3 * d + 3 * d ^ 2) + w ^ 2 * x ^ 2 * (1 - d) ^ 2)

private lemma B_nonneg {a s x : ℝ} (ha : 0 < a) (hx : 0 ≤ x) : 0 ≤ B s x a := by
  unfold B
  rw [show 3 - 3 * (a * x) + (a * x) ^ 2 = ((2 * a * x - 3) ^ 2 + 3) / 4 by ring]
  positivity

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 8192 in
private lemma certificate_three {a w x d : ℝ}
    (ha : 0 < a) (hw : 0 ≤ w) (hx : 0 ≤ x) (hd : 0 ≤ d) :
    0 < reduced (w + 2) (1 + x) a (1 + d) ((1 + d) ^ 2) ((1 + d) ^ 3) -
      factor (w + 2) * B₃ (w + 2) x a d := by
  unfold reduced N₄ N₅ N₆ R₄ R₅ R₆ factor B₃ B
  ring_nf
  positivity

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 8192 in
private lemma certificate_four {a w x d : ℝ}
    (ha : 0 < a) (hw : 0 ≤ w) (hx : 0 ≤ x) (hd : 0 ≤ d) :
    0 < reduced (w + 2) (1 + x) a 1 (1 + d) ((1 + d) ^ 2) -
      factor (w + 2) * B₄ w (w + 2) x a d := by
  unfold reduced N₄ N₅ N₆ R₄ R₅ R₆ factor B₄ B
  ring_nf
  positivity

/-- The endpoint `b = h`, with the change in ratios at order three. -/
theorem endpoint_three {a w x d : ℝ}
    (ha : 0 < a) (hw : 0 ≤ w) (hx : 0 ≤ x) (hd : 0 ≤ d) :
    0 < reduced (w + 2) (1 + x) a (1 + d) ((1 + d) ^ 2) ((1 + d) ^ 3) := by
  have h := B_nonneg (s := w + 2) ha hx
  refine lt_of_le_of_lt ?_ (sub_pos.mp (certificate_three ha hw hx hd))
  unfold factor B₃
  positivity

/-- The endpoint `b = 1`, with the change in ratios at order four. -/
theorem endpoint_four {a w x d : ℝ}
    (ha : 0 < a) (hw : 0 ≤ w) (hx : 0 ≤ x) (hd : 0 ≤ d) :
    0 < reduced (w + 2) (1 + x) a 1 (1 + d) ((1 + d) ^ 2) := by
  have h := B_nonneg (s := w + 2) ha hx
  refine lt_of_le_of_lt ?_ (sub_pos.mp (certificate_four ha hw hx hd))
  unfold factor B₄
  rw [show 1 - 3 * d + 3 * d ^ 2 = (1 + 3 * (1 - 2 * d) ^ 2) / 4 by ring]
  positivity

end PhaseTypeMoments

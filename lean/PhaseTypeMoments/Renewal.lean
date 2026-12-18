module

public import PhaseTypeMoments.IntegerOrders

/-!
# Integer moment bounds for a recursive renewal representation

A positive linear average may integrate over both the terminal path and
the simplex. Its domain records which functions can be integrated. The
mass need not be one, which also permits weighted excursion sums.
-/

@[expose] public noncomputable section

namespace PhaseTypeMoments

/-- Linear on a specified domain and positive on all pointwise positive
functions there. Integrals against nonzero finite positive measures qualify. -/
structure Average (I : Type) where
  valid : (I → ℝ) → Prop
  eval : (I → ℝ) → ℝ
  add {f g} : valid f → valid g →
    valid (fun i => f i + g i) ∧ eval (fun i => f i + g i) = eval f + eval g
  mul (c : ℝ) {f} : valid f →
    valid (fun i => c * f i) ∧ eval (fun i => c * f i) = c * eval f
  nonneg {f} : valid f → (∀ i, 0 ≤ f i) → 0 ≤ eval f
  pos {f} : valid f → (∀ i, 0 < f i) → 0 < eval f

/-- The first seven entries are obtained by averaging rows satisfying P. -/
def Mixture (P : (ℕ → ℝ) → Prop) (m : ℕ → ℝ) : Prop :=
  ∃ (I : Type) (E : Average I) (b : I → ℕ → ℝ), (∀ i, P (b i)) ∧
    ∀ j, j ≤ 6 → E.valid (fun i => b i j) ∧ m j = E.eval (fun i => b i j)

/-- Positive entries through order six and the five adjacent moment inequalities. -/
def MomentBounds (s : ℝ) (m : ℕ → ℝ) : Prop :=
  (∀ j, j ≤ 6 → 0 < m j) ∧ ∀ j : ℕ, j < 5 →
    (s + j + 1) * m (j + 1) ^ 2 ≤ (s + j) * m j * m (j + 2)

private lemma tests {a x y z : ℝ} (ha : 0 < a) (hx : 0 < x) :
    (a + 1) * y ^ 2 ≤ a * x * z ↔
      ∀ l : ℝ, 0 ≤ a * z + (-2 * l * (a + 1)) * y + (l ^ 2 * (a + 1)) * x := by
  have identity (l : ℝ) :
      x * (a * z + (-2 * l * (a + 1)) * y + (l ^ 2 * (a + 1)) * x) =
        a * x * z - (a + 1) * y ^ 2 + (a + 1) * (l * x - y) ^ 2 := by ring
  constructor
  · intro h l
    apply nonneg_of_mul_nonneg_right _ hx
    rw [identity]
    exact add_nonneg (sub_nonneg.mpr h) (by positivity)
  · intro h
    have hl := mul_nonneg hx.le (h (y / x))
    rw [identity, div_mul_cancel₀ _ hx.ne', sub_self, zero_pow (by decide : 2 ≠ 0),
      mul_zero, add_zero] at hl
    exact sub_nonneg.mp hl

/-- The five bounds pass to positive averages of arbitrary total mass. -/
theorem Mixture.bounds {s : ℝ} {m : ℕ → ℝ} {P : (ℕ → ℝ) → Prop}
    (h : Mixture P m) (hs : 0 < s) (hP : ∀ b, P b → MomentBounds s b) :
    MomentBounds s m := by
  obtain ⟨I, E, b, hb, hm⟩ := h
  have hp (j : ℕ) (hj : j ≤ 6) : 0 < m j := by
    rw [(hm j hj).2]
    exact E.pos (hm j hj).1 (fun i => (hP _ (hb i)).1 j hj)
  refine ⟨hp, ?_⟩
  intro j hj
  have ha : 0 < s + j := by positivity
  apply (tests ha (hp j (by omega))).mpr
  intro l
  obtain ⟨vx, ex⟩ := hm j (by omega)
  obtain ⟨vy, ey⟩ := hm (j + 1) (by omega)
  obtain ⟨vz, ez⟩ := hm (j + 2) (by omega)
  obtain ⟨uz, rz⟩ := E.mul (s + j) vz
  obtain ⟨uy, ry⟩ := E.mul (-2 * l * (s + j + 1)) vy
  obtain ⟨ux, rx⟩ := E.mul (l ^ 2 * (s + j + 1)) vx
  obtain ⟨u, r⟩ := E.add uz uy
  obtain ⟨v, t⟩ := E.add u ux
  rw [ex, ey, ez, ← rx, ← ry, ← rz, ← r, ← t]
  apply E.nonneg v
  intro i
  have hi := hP _ (hb i)
  exact (tests ha (hi.1 j (by omega))).mp (hi.2 j hj) l

/-- A branch has either no returns, or a positive excursion average plus
a nonnegative drift in derivative one. The drift may depend on the branch. -/
def RenewalBranch (s : ℝ) (child : (ℕ → ℝ) → Prop) (m : ℕ → ℝ) : Prop :=
  (∃ t : ℝ, 0 < t ∧ ∀ j, j ≤ 6 → m j = rising s j * t ^ j) ∨
  (2 ≤ s ∧ ∃ u p : ℕ → ℝ, Mixture child u ∧ u 1 ≤ p 1 ∧
    (∀ j, 2 ≤ j → j ≤ 6 → p j = u j) ∧ Recurrence s p m)

/-- The state budget decreases by one along every return. All averages
and branch data are part of the representation, with no ratio hypothesis. -/
def RenewalModel : ℕ → (ℕ → ℝ) → Prop
  | 0 => fun _ => False
  | n + 1 => Mixture (RenewalBranch ((n : ℝ) + 1) (RenewalModel n))

private lemma positive_rising {s : ℝ} (hs : 0 < s) (j : ℕ) : 0 < rising s j := by
  induction j with
  | zero => simp [rising]
  | succ j ih =>
    rw [rising]
    positivity

private lemma normalized_bounds {s : ℝ} {u : ℕ → ℝ}
    (hs : 2 ≤ s) (hu : MomentBounds (s - 1) u) {i : ℕ} (hi : i < 5) :
    X s u (i + 1) ^ 2 ≤ X s u i * X s u (i + 2) := by
  have hs' : 0 < s - 1 := by linarith
  have h := hu.2 i hi
  have hr := positive_rising hs' i
  have ha : 0 < s - 1 + i := by positivity
  have hb : 0 < s - 1 + i + 1 := by positivity
  unfold X
  rw [show rising (s - 1) (i + 2) = rising (s - 1) (i + 1) * (s - 1 + (↑(i + 1) : ℝ))
      by rw [rising], rising, Nat.cast_add, Nat.cast_one, ← add_assoc]
  field_simp
  linarith only [h]

private lemma with_drift {s : ℝ} {p u : ℕ → ℝ}
    (hs : 2 ≤ s) (hu : MomentBounds (s - 1) u)
    (h₁ : u 1 ≤ p 1) (he : ∀ j, 2 ≤ j → j ≤ 6 → p j = u j) :
    (∀ j, 1 ≤ j → j ≤ 6 → 0 < p j) ∧
    ∀ j, 2 ≤ j → j ≤ 5 → (X s p j) ^ 2 ≤ X s p (j - 1) * X s p (j + 1) := by
  have hp (j : ℕ) (hj : 1 ≤ j) (hj' : j ≤ 6) : u j ≤ p j := by
    by_cases h : j = 1
    · exact h.symm ▸ h₁
    · exact (he j (by omega) hj').symm.le
  refine ⟨fun j hj hj' => (hu.1 j hj').trans_le (hp j hj hj'), ?_⟩
  intro j hj hj'
  obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show j ≠ 0 by omega)
  have hr := positive_rising (s := s - 1) (by linarith)
  have h := normalized_bounds (i := i) hs hu (by omega)
  unfold X at h ⊢
  rw [Nat.succ_sub_one, he _ hj (by omega), he (i.succ + 1) (by omega) (by omega)]
  exact h.trans (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (hp i (by omega) (by omega)) (hr i).le)
    (div_pos (hu.1 _ (by omega)) (hr _)).le)

private lemma strict_bounds {s : ℝ} {m p : ℕ → ℝ} (hs : 2 ≤ s)
    (hp : ∀ j, 1 ≤ j → j ≤ 6 → 0 < p j)
    (hlog : ∀ j, 2 ≤ j → j ≤ 5 → (X s p j) ^ 2 ≤ X s p (j - 1) * X s p (j + 1))
    (hm : Recurrence s p m) : MomentBounds s m := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := scalar_integer_steps hs hp hlog hm
  have h (j : ℕ) (hj : j < 5) :
      (s + j + 1) * m (j + 1) ^ 2 < (s + j) * m j * m (j + 2) := by
    have hc : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by omega
    rcases hc with rfl | rfl | rfl | rfl | rfl
    · simpa using h₁
    · norm_num
      linarith only [h₂]
    · norm_num
      linarith only [h₃]
    · norm_num
      linarith only [h₄]
    · norm_num
      linarith only [h₅]
  refine ⟨?_, fun j hj => (h j hj).le⟩
  have hs' : 0 < s := by linarith
  intro j hj
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    match j with
    | 0 => rw [hm.1]; norm_num
    | 1 =>
      have he : m 1 = s * p 1 := by
        rw [hm.2 0 (by decide)]
        norm_num [Finset.sum_range_succ, Nat.choose, hm.1]
      rw [he]
      exact mul_pos hs' (hp 1 (by decide) (by decide))
    | i + 2 =>
      have hi := ih i (by omega) (by omega)
      exact pos_of_mul_pos_right (lt_of_le_of_lt (by positivity) (h i (by omega)))
        (by positivity)

private lemma erlang_bounds {s t : ℝ} {m : ℕ → ℝ} (hs : 0 < s) (ht : 0 < t)
    (h : ∀ j, j ≤ 6 → m j = rising s j * t ^ j) : MomentBounds s m := by
  constructor
  · intro j hj
    rw [h j hj]
    exact mul_pos (positive_rising hs j) (pow_pos ht j)
  · intro j hj
    rw [h j (by omega), h (j + 1) (by omega), h (j + 2) (by omega)]
    simp only [rising, pow_succ, Nat.cast_add, Nat.cast_one]
    exact le_of_eq (by ring)

/-- All five integer inequalities for the recursive renewal representation.
No log-convexity assumptions are imposed at any level of the recursion. -/
theorem RenewalModel.bounds {n : ℕ} {m : ℕ → ℝ} (h : RenewalModel n m) :
    MomentBounds n m := by
  induction n generalizing m with
  | zero =>
    rw [RenewalModel] at h
    exact h.elim
  | succ n ih =>
    rw [RenewalModel] at h
    rw [Nat.cast_succ]
    apply h.bounds (by positivity)
    intro b hb
    rcases hb with ⟨t, ht, he⟩ | ⟨hs, u, p, hu, h₁, he, hm⟩
    · exact erlang_bounds (by positivity) ht he
    · have hchild : MomentBounds ((n : ℝ) + 1 - 1) u := by
        rw [show (n : ℝ) + 1 - 1 = n by ring]
        exact hu.bounds (by linarith) (fun _ hx => ih hx)
      obtain ⟨hp, hlog⟩ := with_drift hs hchild h₁ he
      exact strict_bounds hs hp hlog hm

end PhaseTypeMoments

namespace PhaseTypeMoments.RenewalModel

/-- The order indexed by j is k = j + 1, so that no subtraction in ℕ is needed. -/
theorem ratio {n : ℕ} {m : ℕ → ℝ} (h : RenewalModel n m)
    (hn : 1 ≤ n) (j : ℕ) (hj : j < 5) :
    1 + 1 / ((n : ℝ) + j) ≤ m j * m (j + 2) / m (j + 1) ^ 2 := by
  have ht : 0 < (n : ℝ) + j := by positivity
  have hm := h.bounds.1 (j + 1) (by omega)
  rw [← div_self ht.ne', ← add_div, div_self ht.ne']
  apply (div_le_div_iff₀ ht (by positivity)).mpr
  linarith only [h.bounds.2 j hj]

end PhaseTypeMoments.RenewalModel

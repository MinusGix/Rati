/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.Dense

/-! # Candidate coverage and compatible groups

See docs/PARITY_COVERAGE.md. The weighted clique count uses unnormalized
vertex weights so restriction to a common neighborhood needs no divisions.
-/

noncomputable section
namespace Rati.Condensation.Coverage
open Real

/-- Regional void probabilities satisfy b < a when the first region is
smaller. Only pairs from the larger region and pairs involving a mixed
label fall below the cross score. The joint empty atom has its own factor. -/
theorem cut_scores {a b : ℝ} (hb : 0 < b) (lt : b < a) :
    let x := 1 / b
    let y := 1 / a
    let score := fun u v : ℝ => a * b * u * v / 2
    score x y = 1 / 2 ∧ score y y < 1 / 2 ∧ 1 / 2 < score x x ∧
    1 / 2 < score (x + y) x ∧ 1 / 2 < score (x + y) y ∧
    1 / 2 < score (x + y) (x + y) / 2 := by
  have ha := hb.trans lt
  dsimp
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> field_simp <;> nlinarith

/-- a,b are the two regional void probabilities. The extra candidates
above the cross score are the unused pairs from the smaller region. -/
theorem cut_budget {a b : ℝ} (ha : 0 < a) (le : b ≤ a) (cap : a ≤ 1) (hb : 0 ≤ b) :
    (1 - a) * (1 - b) + (a + b - a * b) + b / a * (1 - a) ^ 2 / 2 ≤ 3 / 2 := by
  have aux := mul_le_mul_of_nonneg_left (show (1 - a) ^ 2 ≤ 1 by nlinarith) hb
  field_simp
  linarith

/-- At budget B, higher scores occupy w slots on average and the selected
cross pairs have mass s at the boundary. -/
theorem cross_hits {B w s : ℝ} (hs : 0 < s) (full : 1 ≤ w + s) :
    min B 1 - w ≤ s * min 1 (max 0 ((B - w) / s)) := by
  rw [mul_min_of_nonneg _ _ hs.le, mul_max_of_nonneg _ _ hs.le, mul_div_cancel₀ _ hs.ne']
  apply le_min
  · linarith [min_le_right B 1]
  · exact le_trans (by linarith [min_le_left B 1] :
      min B 1 - w ≤ B - w) (le_max_right _ _)

/-- Middle pairs have probability b. Only the fraction α of the independent
middle pairs can supply score to these decisions. -/
theorem middle_penalty {b α h score : ℝ} (hb : 0 < b) (ha : 0 < α)
    (hh : 0 ≤ h)
    (bound : score ≤ b * log (2 * α * (b + h) ^ 2 / b)) :
    score ≤ b * log (2 * b) + b * log α + 2 * h := by
  have pos : 0 < (b + h) / b := by positivity
  rw [show 2 * α * (b + h) ^ 2 / b = 2 * b * α * ((b + h) / b) ^ 2 by field_simp,
      log_mul (by positivity) (by positivity), log_pow,
      log_mul (by positivity) ha.ne'] at bound
  have aux := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos pos) hb.le
  rw [mul_sub, mul_div_cancel₀ _ hb.ne'] at aux
  push_cast at bound
  linarith

/-- After charging the exceptional trials, a competitive rule forces the
conditional compatibility probability above a prescribed threshold. -/
theorem compatibility_floor {b s price err α target : ℝ}
    (hb : 0 < b) (bs : b ≤ s) (hs : s ≤ 1) (ha : 0 < α)
    (ht : 0 ≤ log (2 * target))
    (gain : price * s ≤ b * log (2 * b) + (1 - b) * log (1 - b) + b * log α + err)
    (gap : s * log (2 * target) + err < price * s) : target < α := by
  by_contra! le
  have l : (1 - b) * log (1 - b) ≤ 0 := by
    rcases lt_or_eq_of_le (bs.trans hs) with h | h
    · exact mul_nonpos_of_nonneg_of_nonpos (by linarith)
        (log_nonpos (by linarith) (by linarith))
    simp [h]
  have u := log_le_log (by positivity : 0 < 2 * b * α)
    (show 2 * b * α ≤ 2 * target by nlinarith)
  rw [log_mul (by positivity) ha.ne'] at u
  linarith only [l, gain, gap, mul_le_mul_of_nonneg_left u hb.le,
    mul_le_mul_of_nonneg_right bs ht]

/-- The list has volume 3/2. On a class of mass b, let u be the
conditional miss rate and z,y the two conditional means of b times the
product score. The listed decisions in this class use at most 81.5% of
the global product measure. The log constants are checked separately. -/
theorem short_list {u z y : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1)
    (hz : 0 < z) (hy : 0 < y)
    (listed : (1 - u) * z ≤ 815 / 1000)
    (budget : (1 - u) * z + (1 / 2 + 2 * u) * y ≤ 1)
    (l₁ : log (815 / 1000) ≤ -204 / 1000)
    (l₂ : 1 + log (370 / 815) ≤ 211 / 1000)
    (l₃ : 91 / 100 ≤ log (5 / 2)) :
    (1 - u) * log z + u * log y ≤ -1 / 5 := by
  have hc := sub_nonneg.mpr hu'
  by_cases big : 22 / 100 ≤ u
  · have h := mul_le_mul_of_nonneg_left
      (log_le_sub_one_of_pos (show 0 < 5 / 2 * y by positivity)) hu
    rw [log_mul (by norm_num) hy.ne'] at h
    linarith only [h, budget, mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos hz) hc,
      mul_le_mul_of_nonneg_left l₃ hu, big, mul_nonneg hc hy.le]
  let a : ℝ := 815 / 1000
  let t : ℝ := 1 + 4 * u
  have ht : 0 < t := by unfold t; positivity
  have ha : 0 < a := by unfold a; norm_num
  have h₁ := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (div_pos hz ha)) hc
  rw [log_div hz.ne' ha.ne'] at h₁
  have h₂ := mul_le_mul_of_nonneg_left
    (log_le_sub_one_of_pos (show 0 < y * t / (370 / 1000) by positivity)) hu
  rw [log_div (by positivity) (by norm_num), log_mul hy.ne' ht.ne'] at h₂
  rw [show (370 / 815 : ℝ) = 370 / 1000 / a by unfold a; norm_num,
    log_div (by norm_num) ha.ne'] at l₂
  have excess : u * (211 / 1000 - log t) ≤ 4 / 1000 := by
    have l := log_le_sub_one_of_pos (inv_pos.mpr ht)
    rw [log_inv] at l
    have p := mul_le_mul_of_nonneg_left l ht.le
    rw [mul_sub t, mul_inv_cancel₀ ht.ne'] at p
    rcases le_total u (1 / 12) with h | h
    · have q : 3 * u ≤ log t := by
        apply le_of_mul_le_mul_left _ ht
        unfold t at *
        nlinarith only [p, mul_nonneg hu (sub_nonneg.mpr h)]
      linarith only [mul_le_mul_of_nonneg_left q hu, sq_nonneg (6 * u - 211 / 1000)]
    · have q : 211 / 1000 ≤ log t := by
        apply le_of_mul_le_mul_left _ ht
        unfold t at *
        linarith
      linarith only [mul_le_mul_of_nonneg_left q hu]
  have rem := mul_nonneg (sub_nonneg.mpr listed)
    (show 0 ≤ 1000 / 815 - u * (1000 / 185) by linarith)
  have useBudget := mul_le_mul_of_nonneg_left budget hu
  change log a ≤ _ at l₁
  have lin := mul_le_mul_of_nonneg_left l₂ hu
  unfold a at h₁ l₁ lin
  unfold t at h₂ excess
  linarith only [h₁, h₂, rem, useBudget, l₁, lin, excess]

/-- On a sufficiently frequent class, the remaining trials cannot pay
back the short-list penalty. -/
theorem list_exclusion {b s err : ℝ} (hb : 95 / 100 ≤ b) (hs : b ≤ s) (cap : s ≤ 1)
    (cost : s / 2 ≤ b * log 2 - b * log b + (1 - b) * log (1 - b) - b / 5 + err)
    (small : err ≤ 64 / 10000) (hi : log 2 ≤ 6932 / 10000)
    (lo : 1 ≤ log 20) : False := by
  have pos : 0 < b := by linarith
  have p := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (inv_pos.mpr pos)) pos.le
  rw [log_inv, mul_sub b, mul_inv_cancel₀ pos.ne'] at p
  have q : (1 - b) * log (1 - b) ≤ -(1 - b) := by
    rcases lt_or_eq_of_le (hs.trans cap) with lt | eq
    · have aux := log_le_log (by linarith : 0 < 1 - b) (by linarith : 1 - b ≤ (20 : ℝ)⁻¹)
      rw [log_inv] at aux
      linarith only [mul_le_mul_of_nonneg_left (show log (1 - b) ≤ -1 by linarith)
        (show 0 ≤ 1 - b by linarith)]
    simp [eq]
  linarith only [cost, p, q, hb, hs, small, mul_le_mul_of_nonneg_left hi pos.le]

/-- From the mass budget and the gain bound after Jensen to the independent
hit rate. The class has probability b and the split rate is s. -/
theorem independent_floor {b s err u z y : ℝ} (hb : 95 / 100 ≤ b)
    (hs : b ≤ s) (cap : s ≤ 1) (hu : 0 ≤ u) (hu' : u ≤ 1) (hz : 0 < z) (hy : 0 < y)
    (budget : (1 - u) * z + (1.5 / b - 1 + 2 * u) * y ≤ 1)
    (gain : s / 2 ≤ (1 - b) * log (1 - b) +
      b * (log (2 / b) + (1 - u) * log z + u * log y) + err)
    (small : err ≤ 64 / 10000)
    (l₁ : log (815 / 1000) ≤ -204 / 1000)
    (l₂ : 1 + log (370 / 815) ≤ 211 / 1000)
    (l₃ : 91 / 100 ≤ log (5 / 2))
    (hi : log 2 ≤ 6932 / 10000) (lo : 1 ≤ log 20) :
    815 / 1000 < (1 - u) * z := by
  by_contra! listed
  have pos : 0 < b := by linarith
  have vol : 1.5 ≤ 1.5 / b := (le_div_iff₀ pos).mpr (by linarith)
  have penalty := short_list hu hu' hz hy listed
    (by linarith only [budget, mul_le_mul_of_nonneg_right vol hy.le]) l₁ l₂ l₃
  rw [log_div (by norm_num) pos.ne'] at gain
  apply list_exclusion hb hs cap _ small hi lo
  linarith only [gain, mul_le_mul_of_nonneg_left penalty pos.le]

section Clique
variable {V : Type} [Fintype V] (H : V → V → ℝ)

private def restrict (w : V → ℝ) (x : V) : V → ℝ := fun y => w y * H x y

/-- Total weight of ordered cliques, including all vertex and edge factors. -/
def cliques : ℕ → (V → ℝ) → ℝ
  | 0, _ => 1
  | n + 1, w => ∑ x, w x * cliques n (restrict H w x)

omit [Fintype V] in
private theorem commute (w : V → ℝ) (x z : V) :
    restrict H (restrict H w x) z = restrict H (restrict H w z) x :=
  funext fun _ => mul_right_comm _ _ _

private theorem nonneg (pos : ∀ x y, 0 ≤ H x y) (n : ℕ) (w : V → ℝ)
    (hw : ∀ x, 0 ≤ w x) : 0 ≤ cliques H n w := by
  induction n generalizing w with
  | zero => simp [cliques]
  | succ n ih =>
    rw [cliques]
    exact Finset.sum_nonneg fun x _ => mul_nonneg (hw x)
      (ih _ fun y => mul_nonneg (hw y) (pos x y))

-- All but one of the vertices must also be adjacent to z.
private def omitOne (n : ℕ) (w : V → ℝ) (z : V) : ℝ :=
  ∑ x, w x * cliques H n (restrict H (restrict H w z) x)

private theorem shift (sym : ∀ x y, H x y = H y x) (n : ℕ) (w : V → ℝ) (z : V) :
    omitOne H (n + 1) w z =
      ∑ x, restrict H w z x * omitOne H n (restrict H w x) z := by
  simp only [omitOne, cliques, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  rw [commute H (restrict H w z) y x, commute H w z x]
  simp only [restrict, sym y x]
  ring


private theorem omit_bound (sym : ∀ x y, H x y = H y x)
    (pos : ∀ x y, 0 ≤ H x y) (cap : ∀ x y, H x y ≤ 1)
    (n : ℕ) (w : V → ℝ) (hw : ∀ x, 0 ≤ w x) (z : V) :
    (n + 1 : ℝ) * omitOne H n w z ≤ cliques H (n + 1) w +
      n * cliques H (n + 1) (restrict H w z) := by
  induction n generalizing w with
  | zero => simp [cliques, omitOne]
  | succ n ih =>
    have mon (m : ℕ) (v : V → ℝ) (hv : ∀ x, 0 ≤ v x) :
        cliques H m (restrict H v z) ≤ cliques H m v := by
      induction m generalizing v with
      | zero => simp [cliques]
      | succ m step =>
        rw [cliques, cliques]
        apply Finset.sum_le_sum
        intro x _
        rw [commute H v z x]
        exact mul_le_mul (mul_le_of_le_one_right (hv x) (cap z x))
          (step _ fun y => mul_nonneg (hv y) (pos x y))
          (nonneg H pos _ _ fun y => mul_nonneg (mul_nonneg (hv y) (pos x y)) (pos z y)) (hv x)
    rw [Nat.cast_succ, add_mul, one_mul, shift H sym, Finset.mul_sum,
      cliques.eq_2 H w (n + 1), cliques.eq_2 H (restrict H w z) (n + 1),
      Finset.mul_sum]
    -- Expand the extra copy with the first vertex omitted.
    rw [← shift H sym, omitOne.eq_def H (n + 1) w z,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro x _
    rw [commute H w z x]
    have hv : ∀ y, 0 ≤ restrict H w x y := fun y => mul_nonneg (hw y) (pos x y)
    have a := mul_le_mul_of_nonneg_left (ih _ hv) (show 0 ≤ restrict H w z x from
      mul_nonneg (hw x) (pos z x))
    have b := mul_nonneg (sub_nonneg.mpr (show restrict H w z x ≤ w x from
      mul_le_of_le_one_right (hw x) (cap z x))) (sub_nonneg.mpr (mon (n + 1) _ hv))
    linarith only [a, b]

-- Tangent bound for the square of the common neighborhood mass.
private theorem second_moment (sym : ∀ x y, H x y = H y x) (pos : ∀ x y, 0 ≤ H x y)
    (n : ℕ) (w : V → ℝ) (hw : ∀ x, 0 ≤ w x) (a : ℝ) :
    2 * a * cliques H (n + 1) w - a ^ 2 * cliques H n w ≤
      ∑ z, w z * omitOne H n w z := by
  induction n generalizing w with
  | zero =>
    simp only [cliques, omitOne, mul_one, ← Finset.sum_mul]
    linarith only [sq_nonneg ((∑ x, w x) - a)]
  | succ n ih =>
    simp only [shift H sym, Finset.mul_sum]
    rw [Finset.sum_comm, cliques.eq_2 H w (n + 1), cliques.eq_2 H w n, Finset.mul_sum,
      Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_le_sum
    intro x _
    have l := mul_le_mul_of_nonneg_left
      (ih (restrict H w x) fun y => mul_nonneg (hw y) (pos x y)) (hw x)
    rw [mul_sub, Finset.mul_sum] at l
    convert l using 1
    · ring
    · apply Finset.sum_congr rfl
      intro y _
      simp only [restrict, sym y x]
      ring

/-- A lower bound on the ratio of consecutive clique weights propagates
one step further. For a probability measure start with the edge density. -/
theorem clique_step (sym : ∀ x y, H x y = H y x)
    (pos : ∀ x y, 0 ≤ H x y) (cap : ∀ x y, H x y ≤ 1)
    (w : V → ℝ) (hw : ∀ x, 0 ≤ w x)
    (mass : ∑ x, w x = 1) (n : ℕ) (hn : 0 < n) (a b : ℝ) (ha : 0 ≤ a)
    (ratio : n * b ≤ (n + 1 : ℝ) * a - 1)
    (prev : a * cliques H n w ≤ cliques H (n + 1) w) :
    b * cliques H (n + 1) w ≤ cliques H (n + 2) w := by
  have hi := Finset.sum_le_sum (s := Finset.univ) fun z _ =>
    mul_le_mul_of_nonneg_left (omit_bound H sym pos cap n w hw z) (hw z)
  simp only [mul_add, Finset.sum_add_distrib] at hi
  have swap (c : ℝ) (f : V → ℝ) :
      (∑ z, w z * (c * f z)) = c * ∑ z, w z * f z := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _
  rw [swap, swap (n : ℝ), ← cliques.eq_2, ← Finset.sum_mul, mass, one_mul] at hi
  have lo : a * cliques H (n + 1) w ≤ ∑ z, w z * omitOne H n w z := by
    linarith only [second_moment H sym pos n w hw a, mul_le_mul_of_nonneg_left prev ha]
  apply le_of_mul_le_mul_left _ (show 0 < (n : ℝ) by positivity)
  linarith only [hi, mul_le_mul_of_nonneg_left lo (show 0 ≤ (n + 1 : ℝ) by positivity),
    mul_le_mul_of_nonneg_right ratio (nonneg H pos (n + 1) w hw)]

/-- A quantitative six-way recombination test. -/
theorem six_cliques (sym : ∀ x y, H x y = H y x)
    (pos : ∀ x y, 0 ≤ H x y) (cap : ∀ x y, H x y ≤ 1)
    (w : V → ℝ) (hw : ∀ x, 0 ≤ w x)
    (mass : ∑ x, w x = 1) (dense : 815 / 1000 ≤ cliques H 2 w) :
    44 / 10000 ≤ cliques H 6 w := by
  have unit : cliques H 1 w = 1 := by simp [cliques, mass]
  have step := clique_step H sym pos cap w hw mass
  have h3 := step 1 (by decide) (815 / 1000) (630 / 1000) (by norm_num) (by norm_num)
    (by rw [unit, mul_one]; exact dense)
  have h4 := step 2 (by decide) (630 / 1000) (445 / 1000) (by norm_num) (by norm_num) h3
  have h5 := step 3 (by decide) (445 / 1000) (260 / 1000) (by norm_num) (by norm_num) h4
  have h6 := step 4 (by decide) (260 / 1000) (75 / 1000) (by norm_num) (by norm_num) h5
  linarith only [dense, h3, h4, h5, h6]

end Clique
end Rati.Condensation.Coverage

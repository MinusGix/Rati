/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Irrationality.InternalMarket
import Rati.Irrationality.WrongValues
import Rati.Learning.Minimax
import Rati.Bargaining.CurvedAndMarketTU
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# When would it pay an agent to become someone else?

An agent with weights `w` can replace them by `u`, and judges the change by its present score.

* Deciding alone, it prefers to stay as it is (`exact_keeps_itself`). If it tolerates losses,
  however small in total, and each version judges the next, it can end up anywhere
  (`drift_is_free`). If the original judges, it stays close (`original_keeps`).
* Facing Nash bargaining over one resource, shares are proportional to pull
  (`nash_shares_by_pull`), so a larger appetite is always paid (`appetite_pays`).
* A rule never pays for change exactly when it amounts to a fixed menu (`immune_iff_menu`).
* With fixed weights over several goods, a change of taste can still pay (`taste_pays`), and
  can never cost the others more than their guaranteed share (`share_survives`).

See `docs/SELF_CHANGE.md`.
-/

namespace Rati.Irrationality.SelfChange

open Rati.Learning Rati.Irrationality.Geometric Rati.Irrationality.WrongValues Finset

variable {I : Type*} [Fintype I]

/-! ### Deciding alone -/

section Alone

variable {w u : ProbDist I ℝ}

private theorem absCont_of_pos (hu : ∀ i, 0 < u i) : AbsCont w u := fun i _ => (hu i).ne'

/-- **An exact agent keeps itself.** Dividing a budget by weights `u` is at least as good by
the present weights `w` only if nothing has changed. -/
theorem exact_keeps_itself (hu : ∀ i, 0 < u i) : value w w ≤ value w u ↔ u = w := by
  have h := budget_loss (v := w) hu
  have h0 := klDiv_nonneg (absCont_of_pos (w := w) hu)
  constructor
  · intro h1
    exact ((klDiv_eq_zero_iff (absCont_of_pos hu)).mp (by linarith)).symm
  · rintro rfl; exact le_rfl

/-- **Some part would like it.** Every change of weights gives some value inside the agent a
larger share, and is a loss for the agent as a whole. What happens depends on who decides. -/
theorem some_part_gains (hu : ∀ i, 0 < u i) (hne : u ≠ w) :
    (∃ i, w i < u i) ∧ value w u < value w w := by
  refine ⟨?_, lt_of_not_ge fun h => hne ((exact_keeps_itself hu).mp h)⟩
  by_contra! h
  refine hne ?_
  ext i
  have hs : ∑ i, u i = ∑ i, w i := by rw [u.sum_eq_one, w.sum_eq_one]
  exact (sum_eq_sum_iff_of_le fun i _ => h i).mp hs i (mem_univ i)

/-- **Futures it does not foresee do not count.** Two successors that act alike in every future
with positive probability are worth the same to it, however different they are elsewhere. -/
theorem unforeseen_is_free {T X : Type*} [Fintype T] (p : ProbDist T ℝ) (V : X → ℝ)
    {x y : T → X} (h : ∀ t, 0 < p t → x t = y t) : ∑ t, p t * V (x t) = ∑ t, p t * V (y t) := by
  refine sum_congr rfl fun t _ => ?_
  rcases (p.nonneg t).eq_or_lt with h0 | h0
  · simp [← h0]
  · rw [h t h0]

/-- Exactness passes along a chain of successors, each judged by the one before. -/
theorem exact_chain {c : ℕ → ProbDist I ℝ} (hc : ∀ n i, 0 < c n i)
    (h : ∀ n, value (c n) (c n) ≤ value (c n) (c (n + 1))) (n : ℕ) : c n = c 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [(exact_keeps_itself (hc (n + 1))).mp (h n), ih]

/-- The loss from a small change is quadratic in the change. -/
theorem klDiv_le_sq {m : ℝ} (hm : 0 < m) (hu : ∀ i, m ≤ u i) :
    klDiv w u ≤ ∑ i, (w i - u i) ^ 2 / m := by
  have key : ∀ i, w i * Real.log (w i / u i) ≤ (w i - u i) ^ 2 / m + (w i - u i) := by
    intro i
    have hui : 0 < u i := hm.trans_le (hu i)
    have h1 : w i * Real.log (w i / u i) ≤ w i * (w i / u i - 1) := by
      rcases (w.nonneg i).eq_or_lt with h0 | h0
      · simp [← h0]
      · exact mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos h0 hui)) h0.le
    have h2 : w i * (w i / u i - 1) = (w i - u i) ^ 2 / u i + (w i - u i) := by
      field_simp; ring
    have h3 : (w i - u i) ^ 2 / u i ≤ (w i - u i) ^ 2 / m :=
      div_le_div_of_nonneg_left (sq_nonneg _) hm (hu i)
    linarith
  have := sum_le_sum fun i (_ : i ∈ univ) => key i
  rw [sum_add_distrib, sum_sub_distrib, w.sum_eq_one, u.sum_eq_one, sub_self, add_zero] at this
  exact this

/-- **Drift is free.** Let each version judge the next by its own values. From any weights to
any others there is a chain of versions along which the losses, *added up*, are as small as we
like. A tolerance per step, or even for the whole chain, does not hold the agent in place. -/
theorem drift_is_free [Nonempty I] (hw : ∀ i, 0 < w i) (hu : ∀ i, 0 < u i) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ (n : ℕ) (c : ℕ → ProbDist I ℝ), c 0 = w ∧ c n = u ∧ (∀ k i, 0 < c k i) ∧
      ∑ k ∈ range n, (value (c k) (c k) - value (c k) (c (k + 1))) ≤ ε := by
  obtain ⟨i₀, hi₀⟩ := Finite.exists_min fun i => min (w i) (u i)
  set m := min (w i₀) (u i₀)
  have hm : 0 < m := lt_min (hw i₀) (hu i₀)
  set C := ∑ i, (w i - u i) ^ 2 / m
  have hC : 0 ≤ C := sum_nonneg fun i _ => div_nonneg (sq_nonneg _) hm.le
  obtain ⟨n, hn⟩ := exists_nat_gt (C / ε)
  have hn0 : (0 : ℝ) < n := (div_nonneg hC hε.le).trans_lt hn
  let t : ℕ → ℝ := fun k => min ((k : ℝ) / n) 1
  have ht0 : ∀ k, 0 ≤ t k := fun k => le_min (by positivity) zero_le_one
  have ht1 : ∀ k, t k ≤ 1 := fun k => min_le_right _ _
  let c : ℕ → ProbDist I ℝ := fun k => ProbDist.mix (t k) (ht0 k) (ht1 k) w u
  have hcm : ∀ k i, m ≤ c k i := by
    intro k i
    have h1 := (hi₀ i).trans (min_le_left _ _)
    have h2 := (hi₀ i).trans (min_le_right _ _)
    simp only [c, ProbDist.mix_apply]
    nlinarith [mul_le_mul_of_nonneg_left h1 (sub_nonneg.mpr (ht1 k)),
      mul_le_mul_of_nonneg_left h2 (ht0 k)]
  have hcp : ∀ k i, 0 < c k i := fun k i => hm.trans_le (hcm k i)
  refine ⟨n, c, ?_, ?_, hcp, ?_⟩
  · ext i
    simp [c, t]
  · ext i
    simp [c, t, div_self hn0.ne']
  · have step : ∀ k ∈ range n, value (c k) (c k) - value (c k) (c (k + 1)) ≤ C / n ^ 2 := by
      intro k hk
      have hk1 : ((k : ℝ) + 1) ≤ n := by exact_mod_cast mem_range.mp hk
      rw [budget_loss (hcp (k + 1))]
      refine (klDiv_le_sq hm (hcm (k + 1))).trans (le_of_eq ?_)
      have e1 : t k = k / n := min_eq_left ((div_le_one hn0).mpr (by linarith))
      have e2 : t (k + 1) = (k + 1) / n := by
        simp only [t]; push_cast; exact min_eq_left ((div_le_one hn0).mpr hk1)
      simp only [C, sum_div]
      refine sum_congr rfl fun i _ => ?_
      simp only [c, ProbDist.mix_apply, e1, e2]
      field_simp; ring
    calc _ ≤ ∑ _k ∈ range n, C / (n : ℝ) ^ 2 := sum_le_sum step
      _ = C / n := by rw [sum_const, card_range, nsmul_eq_mul]; field_simp
      _ ≤ ε := by
        rw [div_le_iff₀ hn0]
        rw [div_lt_iff₀ hε] at hn
        linarith

/-- **Ask the original.** If the first version tolerates a loss of at most `δ`, every successor
it accepts, after any number of steps, has each weight within `√(δ / 2)` of where it was. -/
theorem original_keeps {δ : ℝ} (hu : ∀ i, 0 < u i) (h : value w w - δ ≤ value w u) (i : I) :
    |w i - u i| ≤ Real.sqrt (δ / 2) := by
  have h1 := abs_event_sub_le_tvDist w u {i}
  simp only [sum_singleton] at h1
  refine h1.trans ((tvDist_le_sqrt_klDiv w u (absCont_of_pos hu)).trans ?_)
  refine Real.sqrt_le_sqrt ?_
  rw [← budget_loss hu]
  linarith

end Alone

/-! ### Facing someone who bargains -/

section Bargain

open Rati.Bargaining

/-- **Nash pays for pull.** Divide `T` between utilities `u` and `v` by maximizing the product
of gains. At any interior best point, each side's amount is proportional to the pull of the
logarithm of its utility there. -/
theorem nash_shares_by_pull {u v : ℝ → ℝ} {T x : ℝ} (hu : DifferentiableAt ℝ u x)
    (hv : DifferentiableAt ℝ v (T - x)) (hu0 : 0 < u x) (hv0 : 0 < v (T - x))
    (hx : IsLocalMax (fun z => Real.log (u z) + Real.log (v (T - z))) x) :
    (T - x) * pull (fun z => Real.log (u z)) x =
      x * pull (fun z => Real.log (v z)) (T - x) := by
  have h1 := hu.hasDerivAt.log hu0.ne'
  have h2 := hv.hasDerivAt.log hv0.ne'
  have h3 : HasDerivAt (fun z => T - z) (-1) x := by
    simpa using (hasDerivAt_id x).const_sub T
  have h4 := hx.hasDerivAt_eq_zero (h1.add (h2.comp x h3))
  unfold pull
  rw [h1.deriv, h2.deriv]
  linear_combination (T - x) * x * h4

/-- What a side with appetite `p` gets from `T` against appetite `q`. -/
noncomputable def nashAmount (p q T : ℝ) : ℝ := p * T / (p + q)

/-- For utilities `x ^ p` and `y ^ q`, whose logarithms have pull `p` and `q`, this is the Nash
bargaining solution when no deal leaves both with nothing. -/
theorem nash_power {p q T : ℝ} (hp : 0 < p) (hq : 0 < q) (hT : 0 < T) :
    IsNashSolution ⟨curvedSplitSet T (fun x => x ^ p) (fun y => y ^ q), (0, 0)⟩
      (nashAmount p q T ^ p, (T - nashAmount p q T) ^ q) := by
  have hpq : 0 < p + q := add_pos hp hq
  have hx : 0 < nashAmount p q T := by unfold nashAmount; positivity
  have ey : T - nashAmount p q T = q * T / (p + q) := by unfold nashAmount; field_simp; ring
  have hy : 0 < T - nashAmount p q T := by rw [ey]; positivity
  refine ⟨⟨nashAmount p q T, hx.le, by linarith, rfl⟩, ⟨by positivity, by positivity⟩, ?_⟩
  rintro _ ⟨z, hz0, hzT, rfl⟩ -
  simp only [sub_zero]
  rcases hz0.eq_or_lt with h0 | h0
  · rw [← h0, Real.zero_rpow hp.ne', zero_mul]; positivity
  rcases (sub_nonneg.mpr hzT).eq_or_lt with h1 | h1
  · rw [← h1, Real.zero_rpow hq.ne', mul_zero]; positivity
  have h := spend_by_weight (J := Bool) (n := fun b => cond b p q) (p := fun _ => 1)
    (x := fun b => cond b z (T - z)) (B := T) (by rintro (_ | _) <;> assumption)
    (fun _ => one_pos) hT (by rintro (_ | _) <;> assumption) (by simp)
  simp only [Fintype.sum_bool, Bool.cond_true, Bool.cond_false, mul_one] at h
  rw [← Real.log_le_log_iff (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_rpow h0, Real.log_rpow h1, Real.log_rpow hx, Real.log_rpow hy, ey]
  exact h

/-- **A larger appetite is always paid.** So by its present values, whatever amount it wants,
the agent gains by becoming greedier, from any starting point. -/
theorem appetite_pays {p p' q T : ℝ} (hp : 0 < p) (hq : 0 < q) (hT : 0 < T) (h : p < p') :
    nashAmount p q T < nashAmount p' q T := by
  unfold nashAmount
  rw [div_lt_div_iff₀ (by linarith) (by linarith)]
  nlinarith [mul_pos hq hT, mul_pos (sub_pos.mpr h) (mul_pos hq hT)]

/-- **Without limit.** Some appetite leaves the other side less than any amount we name. -/
theorem appetite_takes_all {q T r : ℝ} (hq : 0 < q) (hT : 0 < T) (hr : 0 < r) :
    ∃ p > 0, T - nashAmount p q T < r := by
  refine ⟨q * T / r, by positivity, ?_⟩
  have e : T - nashAmount (q * T / r) q T = r * T / (T + r) := by
    unfold nashAmount; field_simp; ring
  rw [e, div_lt_iff₀ (by linarith)]
  nlinarith

/-- **A cap on what it can become is enough.** If no version it can turn into has appetite above
`E`, the other side always keeps its share against `E`. -/
theorem capped_appetite {p q E T : ℝ} (hp : 0 < p) (hq : 0 < q) (hT : 0 < T) (h : p ≤ E) :
    q / (E + q) * T ≤ T - nashAmount p q T := by
  have e : T - nashAmount p q T = q / (p + q) * T := by unfold nashAmount; field_simp; ring
  rw [e]
  gcongr

/-- **The change can be invisible from inside.** Any increasing transformation of the agent's
whole score, such as a higher power, leaves every choice it makes without risk as it was. -/
theorem same_choices_inside {X : Type*} {V : X → ℝ} {g : ℝ → ℝ} (hg : StrictMono g) (S : Set X)
    (x : X) : (∀ y ∈ S, g (V y) ≤ g (V x)) ↔ ∀ y ∈ S, V y ≤ V x := by
  simp only [hg.le_iff_le]

end Bargain

/-! ### Rules that never pay for change -/

section Immune

variable {A X : Type*}

/-- A rule gives an agent with values `a` the outcome `F a`. It is immune if no agent, by its
own values, would gain by turning into another. -/
def Immune (like : A → X → ℝ) (F : A → X) : Prop := ∀ a b, like a (F b) ≤ like a (F a)

/-- **Immune rules are menus.** A rule never pays for change exactly when there is a fixed list
of outcomes from which every agent receives what it likes best. -/
theorem immune_iff_menu {like : A → X → ℝ} {F : A → X} :
    Immune like F ↔ ∃ M : Set X, ∀ a, F a ∈ M ∧ ∀ x ∈ M, like a x ≤ like a (F a) := by
  constructor
  · intro h
    exact ⟨Set.range F, fun a => ⟨⟨a, rfl⟩, by rintro _ ⟨b, rfl⟩; exact h a b⟩⟩
  · rintro ⟨M, h⟩ a b
    exact (h a).2 _ (h b).1

/-- **With one resource the menu has one item.** If everyone wants more of it, an immune rule
gives an amount that does not depend on who the agent is. -/
theorem one_resource {like : A → ℝ → ℝ} (h : ∀ a, StrictMono (like a)) {F : A → ℝ} :
    Immune like F ↔ ∀ a b, F a = F b := by
  constructor
  · intro hF a b
    exact le_antisymm ((h b).le_iff_le.mp (hF b a)) ((h a).le_iff_le.mp (hF a b))
  · intro hF a b
    rw [hF a b]

end Immune

/-! ### Fixed weights over several goods -/

section Goods

variable {J : Type*} [Fintype J]

/-- **What is ours survives whatever they become.** Values share several goods with fixed
weights. Whatever the tastes of the others, value `i` keeps at least its weight as a fraction
of having everything. -/
theorem share_survives {w : ProbDist I ℝ} {β : I → J → ℝ} {T : J → ℝ} (hw : ∀ i, 0 < w i)
    (hβ : ∀ i j, 0 < β i j) (hβ1 : ∀ i, ∑ j, β i j = 1) (hT : ∀ j, 0 < T j) (i : I) :
    ∑ j, β i j * Real.log (T j) + Real.log (w i) ≤
      ∑ j, β i j * Real.log (allot w β T i j) := by
  have hD : ∀ j, 0 < ∑ k, w k * β k j := fun j =>
    sum_pos (fun k _ => mul_pos (hw k) (hβ k j)) ⟨i, mem_univ i⟩
  have hD1 : ∑ j, ∑ k, w k * β k j = 1 := by
    rw [sum_comm]
    simp_rw [← mul_sum, hβ1, mul_one]
    exact w.sum_eq_one
  have key : ∀ j, β i j * Real.log (T j) + β i j * Real.log (w i) + (β i j - ∑ k, w k * β k j) ≤
      β i j * Real.log (allot w β T i j) := by
    intro j
    have e : allot w β T i j = T j * (w i * (β i j / ∑ k, w k * β k j)) := by
      unfold allot price
      have := (hD j).ne'
      have := (hT j).ne'
      field_simp
    have hr := div_pos (hβ i j) (hD j)
    rw [e, Real.log_mul (hT j).ne' (mul_pos (hw i) hr).ne', Real.log_mul (hw i).ne' hr.ne']
    have h1 := Real.one_sub_inv_le_log_of_pos hr
    have h2 := mul_le_mul_of_nonneg_left h1 (hβ i j).le
    have h3 : β i j * (1 - (β i j / ∑ k, w k * β k j)⁻¹) = β i j - ∑ k, w k * β k j := by
      have := (hβ i j).ne'
      have := (hD j).ne'
      field_simp
    linarith
  have h := sum_le_sum fun j (_ : j ∈ univ) => key j
  simp only [sum_add_distrib, sum_sub_distrib, hβ1, hD1, ← sum_mul, one_mul, sub_self,
    add_zero] at h
  exact h

/-- Two values with equal weight. The first gives a fraction `r` of its attention to good
`true`, the second gives it `9/10`. -/
noncomputable def tastes (r : ℝ) : Bool → Bool → ℝ
  | true, true => r
  | true, false => 1 - r
  | false, true => 9 / 10
  | false, false => 1 / 10

/-- **A change of taste can still pay.** The first value cares equally about both goods. By
those tastes, it does better after coming to prefer the good that the other one wants. -/
theorem taste_pays :
    ∑ j, tastes (1 / 2) true j *
        Real.log (allot ProbDist.uniform (tastes (1 / 2)) (fun _ => 1) true j) <
      ∑ j, tastes (1 / 2) true j *
        Real.log (allot ProbDist.uniform (tastes (3 / 5)) (fun _ => 1) true j) := by
  have e1 : allot ProbDist.uniform (tastes (1 / 2)) (fun _ => 1) true true = 5 / 14 := by
    norm_num [allot, price, tastes]
  have e2 : allot ProbDist.uniform (tastes (1 / 2)) (fun _ => 1) true false = 5 / 6 := by
    norm_num [allot, price, tastes]
  have e3 : allot ProbDist.uniform (tastes (3 / 5)) (fun _ => 1) true true = 2 / 5 := by
    norm_num [allot, price, tastes]
  have e4 : allot ProbDist.uniform (tastes (3 / 5)) (fun _ => 1) true false = 4 / 5 := by
    norm_num [allot, price, tastes]
  simp only [Fintype.sum_bool, e1, e2, e3, e4]
  have h : Real.log (5 / 14) + Real.log (5 / 6) < Real.log (2 / 5) + Real.log (4 / 5) := by
    rw [← Real.log_mul (by norm_num) (by norm_num), ← Real.log_mul (by norm_num) (by norm_num)]
    exact Real.log_lt_log (by norm_num) (by norm_num)
  norm_num [tastes]
  linarith

end Goods

end Rati.Irrationality.SelfChange

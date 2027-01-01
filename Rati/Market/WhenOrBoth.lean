/-
Copyright (c) 2027 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Market.MissingIdea

/-!
# When, or Both at Once?

Somebody keeps going back and forth between two ideas, `p` and `e`. Perhaps a condition is missing,
and each idea is right at different times. Or each of them always misses something that the other
one sees, and the truth is `both`, their average in each round. How soon can one tell which?

A rule that says when (`timed`) looks at the past and decides which idea to believe in the next
round. The `revival` of `MissingIdea` is one.

* **`rule_vs_both`**: on every history, such a rule beats `both` by exactly half of the movement of
  the odds that it caught, minus the `dispute`.
* **`revival_vs_both`**: so after `n` rises from `a` to `b`, compare `n log (b / a)` with an eighth
  of the sum of the squares of all moves. Long straight swings speak for when, jagged ones for both.
* **`false_alarms_rare`**: if one of the two explanations is right, the other one hardly ever looks
  better by much.
* **`when_falls_behind`**, **`both_falls_behind`**: the wrong one falls behind in each round, by at
  least a sixth of the `gap`, which says how much the two ideas disagree. This holds for a whole
  list of rules at once, if each pays for its description.
* **`soon_clear`**, **`too_soon_for_rules`**: so if the gap is `q`, one can tell a given rule from
  `both` after about `1 / q` rounds, and not much sooner.

These rest on **`truth_pulls_ahead`**, which is about any true chances and any list of other ideas.

## What is not covered

The rules are listed beforehand. `UnseenCondition` is about a condition that nobody knows, and there
it can take much longer, or for ever. One of the two explanations has to be right. If neither is,
the one that explains the past better is only the better one of the two. The constants are not the
best ones.
-/

namespace Rati.Market

open scoped BigOperators

/-! ## §1. Rules that say when -/

section Rules

variable {O : Type*}

/-- **A Rule That Says When**: in each round it looks at the past and weighs the two ideas. The
weight `1` means that only `p` is right, `-1` only `e`, and `0` is `both`. -/
noncomputable def timed (w : (t : ℕ) → (Fin t → O) → ℝ) (p e : Chances O) : Chances O :=
  fun t h o => ((1 + w t h) * p t h o + (1 - w t h) * e t h o) / 2

/-- How much the outcome `o` speaks for `p` and against `e`, between `-1` and `1`. -/
noncomputable def sway (p e : Chances O) (t : ℕ) (h : Fin t → O) (o : O) : ℝ :=
  (p t h o - e t h o) / (p t h o + e t h o)

/-- What a quantity adds up to over the rounds so far. -/
def soFar (f : (t : ℕ) → (Fin t → O) → ℝ) : (t : ℕ) → (Fin t → O) → ℝ
  | 0, _ => 0
  | t + 1, h => soFar f t (Fin.init h) + f t (Fin.init h)

theorem soFar_snoc (f : (t : ℕ) → (Fin t → O) → ℝ) (t : ℕ) (h : Fin t → O) (o : O) :
    soFar f (t + 1) (Fin.snoc h o) = soFar f t h + f t h := by
  rw [soFar, Fin.init_snoc]

theorem soFar_mono {f g : (t : ℕ) → (Fin t → O) → ℝ} (hfg : ∀ t h, f t h ≤ g t h) (t : ℕ)
    (h : Fin t → O) : soFar f t h ≤ soFar g t h := by
  induction t with
  | zero => exact le_rfl
  | succ t ih => exact add_le_add (ih _) (hfg _ _)

theorem soFar_const (x : ℝ) (t : ℕ) (h : Fin t → O) : soFar (fun _ _ => x) t h = x * t := by
  induction t with
  | zero => simp [soFar]
  | succ t ih => rw [soFar, ih, Nat.cast_add_one]; ring

theorem soFar_mul (x : ℝ) (f : (t : ℕ) → (Fin t → O) → ℝ) (t : ℕ) (h : Fin t → O) :
    soFar (fun t h => x * f t h) t h = x * soFar f t h := by
  induction t with
  | zero => simp [soFar]
  | succ t ih => rw [soFar, soFar, ih, mul_add]

variable [Fintype O]

/-- **How Much the Ideas Disagree** about the next outcome, between `0` and `1`. It is the average
of the square of the `sway` if `both` is right. -/
noncomputable def gap (p e : Chances O) (t : ℕ) (h : Fin t → O) : ℝ :=
  ∑ o, both p e t h o * sway p e t h o ^ 2

variable {p e : Chances O} {w : (t : ℕ) → (Fin t → O) → ℝ}

theorem abs_sway_lt_one (hp : Proper p) (he : Proper e) (t : ℕ) (h : Fin t → O) (o : O) :
    |sway p e t h o| < 1 := by
  have h1 := hp.pos t h o
  have h2 := he.pos t h o
  rw [sway, abs_lt, lt_div_iff₀ (add_pos h1 h2), div_lt_one (add_pos h1 h2)]
  constructor <;> linarith

theorem timed_eq (hp : Proper p) (he : Proper e) (t : ℕ) (h : Fin t → O) (o : O) :
    timed w p e t h o = both p e t h o * (1 + w t h * sway p e t h o) := by
  have h1 := (add_pos (hp.pos t h o) (he.pos t h o)).ne'
  rw [timed, both, sway]
  field_simp
  ring

theorem sum_sway (hp : Proper p) (he : Proper e) (t : ℕ) (h : Fin t → O) :
    ∑ o, both p e t h o * sway p e t h o = 0 := by
  have h1 : ∀ o, both p e t h o * sway p e t h o = (p t h o - e t h o) / 2 := fun o => by
    have h1 := (add_pos (hp.pos t h o) (he.pos t h o)).ne'
    rw [both, sway]
    field_simp
  simp only [h1]
  rw [← Finset.sum_div, Finset.sum_sub_distrib, hp.sum_one, he.sum_one, sub_self, zero_div]

theorem gap_nonneg (hp : Proper p) (he : Proper e) (t : ℕ) (h : Fin t → O) : 0 ≤ gap p e t h :=
  Finset.sum_nonneg fun o _ => mul_nonneg ((both_proper hp he).pos t h o).le (sq_nonneg _)

theorem gap_le_one (hp : Proper p) (he : Proper e) (t : ℕ) (h : Fin t → O) : gap p e t h ≤ 1 := by
  rw [← (both_proper hp he).sum_one t h]
  refine Finset.sum_le_sum fun o _ => mul_le_of_le_one_right ((both_proper hp he).pos t h o).le ?_
  exact (sq_le_one_iff_abs_le_one _).mpr (abs_sway_lt_one hp he t h o).le

theorem timed_proper (hp : Proper p) (he : Proper e) (hw : ∀ t h, |w t h| ≤ 1) :
    Proper (timed w p e) where
  pos t h o := by
    have h1 := abs_le.mp (hw t h)
    have h2 := abs_lt.mp ((abs_mul (w t h) _).trans_lt ((mul_le_of_le_one_left (abs_nonneg _)
      (hw t h)).trans_lt (abs_sway_lt_one hp he t h o)))
    rw [timed_eq hp he]
    exact mul_pos ((both_proper hp he).pos t h o) (by linarith)
  sum_one t h := by
    simp only [timed]
    rw [← Finset.sum_div, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hp.sum_one,
      he.sum_one]
    ring

omit [Fintype O] in
theorem timed_zero : timed (fun _ _ => 0) p e = both p e := by
  funext t h o
  simp [timed, both]

/-- The rule decides for one of the two ideas in each round. -/
def Decides (w : (t : ℕ) → (Fin t → O) → ℝ) : Prop := ∀ t h, w t h = 1 ∨ w t h = -1

omit [Fintype O] in
theorem Decides.abs_le (hw : Decides w) (t : ℕ) (h : Fin t → O) : |w t h| ≤ 1 := by
  rcases hw t h with h1 | h1 <;> simp [h1]

omit [Fintype O] in
theorem Decides.sq (hw : Decides w) (t : ℕ) (h : Fin t → O) : w t h ^ 2 = 1 := by
  rcases hw t h with h1 | h1 <;> simp [h1]

/-! ### Comparing them on the past -/

/-- How far the odds have moved in the direction of the idea that the rule believed. -/
noncomputable def caught (w : (t : ℕ) → (Fin t → O) → ℝ) (p e : Chances O) :
    (t : ℕ) → (Fin t → O) → ℝ
  | 0, _ => 0
  | t + 1, h => caught w p e t (Fin.init h) + w t (Fin.init h) * split p e t h

/-- The sum of the squares of all moves of the odds. Small steps make it small, even if they lead
far. -/
noncomputable def jags (p e : Chances O) : (t : ℕ) → (Fin t → O) → ℝ
  | 0, _ => 0
  | t + 1, h => jags p e t (Fin.init h) + split p e t h ^ 2

/-- **What a Rule Has to Catch**: on every history, a rule that says when beats `both` by exactly
half of the movement of the odds that it has caught, minus the `dispute`. -/
theorem rule_vs_both (hp : Proper p) (he : Proper e) (hw : Decides w) (t : ℕ) (h : Fin t → O) :
    Real.log (probability (timed w p e) t h / probability (both p e) t h) =
      caught w p e t h / 2 - dispute p e t h := by
  have hr := timed_proper hp he hw.abs_le
  have hm := both_proper hp he
  induction t with
  | zero => simp [probability, caught, dispute]
  | succ t ih =>
    have h1 := hp.pos t (Fin.init h) (h (Fin.last t))
    have h2 := he.pos t (Fin.init h) (h (Fin.last t))
    have h3 := hr.pos t (Fin.init h) (h (Fin.last t))
    have h4 := hm.pos t (Fin.init h) (h (Fin.last t))
    rw [probability, probability, mul_div_mul_comm, Real.log_mul
      (div_pos (probability_pos hr _ _) (probability_pos hm _ _)).ne' (div_pos h3 h4).ne', ih,
      caught, dispute, Real.log_div h3.ne' h4.ne', both, log_average h1 h2, split]
    rcases hw t (Fin.init h) with h5 | h5 <;>
      simp only [timed, h5] <;> norm_num <;> rw [Real.log_div h1.ne' h2.ne'] <;> ring

omit [Fintype O] in
/-- The `dispute` is an eighth of the squares of all moves, up to a factor of `1 + d ^ 2 / 8`. -/
theorem dispute_mem {d : ℝ} (hd : ∀ t h o, |Real.log (p t h o / e t h o)| ≤ d) (t : ℕ)
    (h : Fin t → O) :
    jags p e t h / (8 + d ^ 2) ≤ dispute p e t h ∧ dispute p e t h ≤ jags p e t h / 8 := by
  induction t with
  | zero => simp [jags, dispute]
  | succ t ih =>
    obtain ⟨h1, h2⟩ := ih (Fin.init h)
    have h3 := le_log_cosh (split p e t h)
    have h4 := log_cosh_le (split p e t h)
    have h5 : split p e t h ^ 2 ≤ d ^ 2 :=
      sq_le_sq' (abs_le.mp (hd _ _ _)).1 (abs_le.mp (hd _ _ _)).2
    have h6 : split p e t h ^ 2 / (8 + d ^ 2) ≤ split p e t h ^ 2 / (8 + split p e t h ^ 2) :=
      div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith)
    rw [jags, dispute, add_div, add_div]
    exact ⟨by linarith, by linarith⟩

omit [Fintype O] in
theorem revival_eq_timed (c a b : ℝ) : revival p e c a b =
    timed (fun t h => if (rises a b (favour p e c) t h).2 then -1 else 1) p e := by
  funext t h o
  rw [revival, timed]
  split_ifs <;> ring

/-- One step of the upper bound for the revival. `R` is what it has gained, and `m` the new
favour. -/
private theorem watch_gain {a b d m R : ℝ} (ha : 0 < a) (hab : a < b) (hm : 0 < m) (s : ℕ × Bool)
    (h1 : s.2 = true → R ≤ s.1 * (Real.log (b / a) + 2 * d) + Real.log (m / a) + d ∧
      Real.log (m / b) ≤ d)
    (h0 : s.2 = false → R ≤ s.1 * (Real.log (b / a) + 2 * d) ∧ -d ≤ Real.log (m / a)) :
    ((watch a b s m).2 = true → R ≤ (watch a b s m).1 * (Real.log (b / a) + 2 * d) +
      Real.log (m / a) + d ∧ m ≤ b) ∧
    ((watch a b s m).2 = false → R ≤ (watch a b s m).1 * (Real.log (b / a) + 2 * d) ∧ a ≤ m) := by
  have hb := ha.trans hab
  obtain ⟨n, w⟩ := s
  cases w
  · obtain ⟨h2, h3⟩ := h0 rfl
    by_cases h4 : m ≤ a
    · simp only [watch, Bool.false_eq_true, ite_false, h4, ite_true, reduceCtorEq, false_imp_iff,
        and_true, true_imp_iff]
      exact ⟨by simp only at h2; linarith, h4.trans hab.le⟩
    · simp only [watch, Bool.false_eq_true, ite_false, h4, false_imp_iff, true_and, true_imp_iff]
      exact ⟨h2, (not_le.mp h4).le⟩
  · obtain ⟨h2, h3⟩ := h1 rfl
    by_cases h4 : b ≤ m
    · simp only [watch, ite_true, h4, Bool.false_eq_true, false_imp_iff, true_and, true_imp_iff,
        Nat.cast_add_one]
      have h5 : Real.log (m / a) = Real.log (m / b) + Real.log (b / a) := by
        rw [← Real.log_mul (div_pos hm hb).ne' (div_pos hb ha).ne', div_mul_div_cancel₀ hb.ne']
      exact ⟨by simp only at h2; linarith, hab.le.trans h4⟩
    · simp only [watch, ite_true, h4, ite_false, reduceCtorEq, false_imp_iff, and_true,
        true_imp_iff]
      exact ⟨h2, (not_le.mp h4).le⟩

private theorem revival_le (hp : Proper p) (he : Proper e) {a b c d : ℝ} (ha : 0 < a) (hab : a < b)
    (hc : a ≤ c) (hd : ∀ t h o, |Real.log (p t h o / e t h o)| ≤ d) (t : ℕ) (h : Fin t → O) :
    ((rises a b (favour p e c) t h).2 = true →
      Real.log (probability (revival p e c a b) t h / probability p t h) ≤
        (rises a b (favour p e c) t h).1 * (Real.log (b / a) + 2 * d) +
          Real.log (favour p e c t h / a) + d ∧ favour p e c t h ≤ b) ∧
    ((rises a b (favour p e c) t h).2 = false →
      Real.log (probability (revival p e c a b) t h / probability p t h) ≤
        (rises a b (favour p e c) t h).1 * (Real.log (b / a) + 2 * d) ∧ a ≤ favour p e c t h) := by
  have hb := ha.trans hab
  have hr := revival_proper (c := c) (a := a) (b := b) hp he
  have hf : ∀ t h, 0 < favour p e c t h := fun t h =>
    mul_pos (ha.trans_le hc) (div_pos (probability_pos he t h) (probability_pos hp t h))
  induction t with
  | zero =>
    rw [rises]
    refine watch_gain ha hab (hf 0 h) (0, false) (by simp) fun _ => ?_
    have h1 : 0 ≤ d := (abs_nonneg _).trans (hd 0 h (Classical.choice ?_))
    · have h2 := Real.log_nonneg ((one_le_div ha).mpr hc)
      simp only [probability, favour, div_one, mul_one, Real.log_one, Nat.cast_zero, zero_mul,
        le_refl, true_and]
      linarith
    · by_contra h2
      have := not_nonempty_iff.mp h2
      simpa using hp.sum_one 0 h
  | succ t ih =>
    obtain ⟨h, o, rfl⟩ : ∃ (g : Fin t → O) (o : O), h = Fin.snoc g o :=
      ⟨Fin.init h, h (Fin.last t), (Fin.snoc_init_self h).symm⟩
    have h1 := hp.pos t h o
    have h2 := he.pos t h o
    have h3 : Real.log (e t h o / p t h o) = -Real.log (p t h o / e t h o) := by
      rw [← Real.log_inv, inv_div]
    have h4 := abs_le.mp (hd t h o)
    have h5 : ∀ x, 0 < x → Real.log (favour p e c (t + 1) (Fin.snoc h o) / x) =
        Real.log (favour p e c t h / x) + Real.log (e t h o / p t h o) := fun x hx => by
      rw [favour_snoc, mul_div_right_comm, Real.log_mul (div_pos (hf t h) hx).ne'
        (div_pos h2 h1).ne']
    have h6 : Real.log (probability (revival p e c a b) (t + 1) (Fin.snoc h o) /
        probability p (t + 1) (Fin.snoc h o)) =
        Real.log (probability (revival p e c a b) t h / probability p t h) +
          Real.log (revival p e c a b t h o / p t h o) := by
      rw [probability_snoc, probability_snoc, mul_div_mul_comm, Real.log_mul
        (div_pos (probability_pos hr t h) (probability_pos hp t h)).ne'
        (div_pos (hr.pos t h o) h1).ne']
    rw [rises, Fin.init_snoc]
    refine watch_gain ha hab (hf _ _) _ (fun hw => ?_) fun hw => ?_
    · obtain ⟨h7, h8⟩ := (ih h).1 hw
      have h9 := Real.log_nonpos (div_pos (hf t h) hb).le ((div_le_one hb).mpr h8)
      rw [h6, h5 a ha, h5 b hb, revival, hw, ite_eq_left rfl]
      exact ⟨by linarith, by linarith⟩
    · obtain ⟨h7, h8⟩ := (ih h).2 hw
      have h9 := Real.log_nonneg ((one_le_div ha).mpr h8)
      rw [h6, h5 a ha, revival, hw, ite_eq_right (by simp), div_self h1.ne', Real.log_one, add_zero]
      exact ⟨h7, by linarith⟩

/-- **Long Straight Swings Speak for When, Jagged Ones for Both**: compare the `revival` with `both`
after `n` completed rises from `a` to `b`, when no outcome moves the odds by more than the factor
`exp d` and `e` starts at `a` or more. When the two ideas are level, the revival is ahead by
`n log (b / a)` minus an eighth of the sum of the squares of all moves, up to `2 d` for each rise
and a factor of `1 + d ^ 2 / 8`. Otherwise subtract half of the lead that `e` has over `p`. -/
theorem revival_vs_both (hp : Proper p) (he : Proper e) {a b c d : ℝ} (ha : 0 < a) (hab : a < b)
    (hc : a ≤ c) (hd : ∀ t h o, |Real.log (p t h o / e t h o)| ≤ d) {t n : ℕ} {h : Fin t → O}
    (hn : rises a b (favour p e c) t h = (n, false)) :
    n * Real.log (b / a) - jags p e t h / 8 ≤
      Real.log (probability (revival p e c a b) t h / probability (both p e) t h) +
        Real.log (probability e t h / probability p t h) / 2 ∧
    Real.log (probability (revival p e c a b) t h / probability (both p e) t h) +
        Real.log (probability e t h / probability p t h) / 2 ≤
      n * (Real.log (b / a) + 2 * d) - jags p e t h / (8 + d ^ 2) := by
  have hr := probability_pos (revival_proper (c := c) (a := a) (b := b) hp he) t h
  have hP := probability_pos hp t h
  have hE := probability_pos he t h
  have h1 := revival_wins (c := c) hp he ha hab t h
  have h2 := ((revival_le hp he ha hab hc hd t h).2 (by rw [hn])).1
  obtain ⟨h3, h4⟩ := dispute_mem hd t h
  have h5 := both_wins hp he t h
  rw [hn] at h1 h2
  simp only [flipWealth, Bool.false_eq_true, ite_false, mul_one] at h1
  have h6 := Real.log_le_log (mul_pos (pow_pos (div_pos (ha.trans hab) ha) n) hP) h1
  rw [Real.log_mul (pow_pos (div_pos (ha.trans hab) ha) n).ne' hP.ne', Real.log_pow] at h6
  rw [Real.log_div hr.ne' hP.ne'] at h2
  rw [Real.log_div hr.ne' (probability_pos (both_proper hp he) t h).ne', h5,
    Real.log_div hE.ne' hP.ne']
  exact ⟨by linarith, by linarith⟩

end Rules

/-! ## §2. How soon one can tell -/

section Soon

variable {O Θ : Type*} [Fintype O] [Fintype Θ]

/-- A list of evidence, with shares that add up to at most `1`, is evidence. -/
theorem Evidence.list {r : Chances O} {K : Θ → (t : ℕ) → (Fin t → O) → ℝ}
    (hK : ∀ θ, Evidence r (K θ)) {share : Θ → ℝ} (hs : ∀ θ, 0 ≤ share θ) (hs1 : ∑ θ, share θ ≤ 1) :
    Evidence r fun t h => ∑ θ, share θ * K θ t h where
  start h := (Finset.sum_le_sum fun θ _ => mul_le_of_le_one_right (hs θ) ((hK θ).start h)).trans hs1
  nonneg t h := Finset.sum_nonneg fun θ _ => mul_nonneg (hs θ) ((hK θ).nonneg t h)
  fair t h := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun θ _ => ?_
    simp only [mul_left_comm _ (share θ), ← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left ((hK θ).fair t h) (hs θ)

/-- How much better `e` explains the past than `r`, on a scale `f` that respects products, times a
bonus `V`. This is evidence against `r` if it does not grow on average in any round. -/
theorem scaled_evidence {r e : Chances O} (hr : Proper r) (he : Proper e) {f : ℝ → ℝ}
    (f1 : f 1 = 1) (f0 : ∀ x, 0 ≤ f x) (fmul : ∀ x y, 0 < x → 0 < y → f (x * y) = f x * f y)
    {V : (t : ℕ) → (Fin t → O) → ℝ} (h0 : ∀ h, V 0 h ≤ 1) (hV : ∀ t h, 0 ≤ V t h)
    (hstep : ∀ t h, ∑ o, r t h o * f (e t h o / r t h o) * V (t + 1) (Fin.snoc h o) ≤ V t h) :
    Evidence r fun t h => f (probability e t h / probability r t h) * V t h where
  start h := by simpa [probability, f1] using h0 h
  nonneg t h := mul_nonneg (f0 _) (hV t h)
  fair t h := by
    have h1 : ∀ o, r t h o * (f (probability e (t + 1) (Fin.snoc h o) /
        probability r (t + 1) (Fin.snoc h o)) * V (t + 1) (Fin.snoc h o)) =
        f (probability e t h / probability r t h) *
          (r t h o * f (e t h o / r t h o) * V (t + 1) (Fin.snoc h o)) := fun o => by
      rw [probability_snoc, probability_snoc, mul_div_mul_comm, fmul _ _
        (div_pos (probability_pos he t h) (probability_pos hr t h))
        (div_pos (he.pos t h o) (hr.pos t h o))]
      ring
    simp only [h1]
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (hstep t h) (f0 _)

/-- The case of the square root. Then the bonus may grow as fast as the chances of `r` and `e` are
unlike each other. -/
theorem root_evidence {r e : Chances O} (hr : Proper r) (he : Proper e)
    {V : (t : ℕ) → (Fin t → O) → ℝ} (h0 : ∀ h, V 0 h ≤ 1) (hV : ∀ t h, 0 ≤ V t h)
    (hstep : ∀ t h, ∑ o, √(r t h o * e t h o) * V (t + 1) (Fin.snoc h o) ≤ V t h) :
    Evidence r fun t h => √(probability e t h / probability r t h) * V t h := by
  refine scaled_evidence hr he Real.sqrt_one Real.sqrt_nonneg
    (fun x y hx _ => Real.sqrt_mul hx.le y) h0 hV fun t h => le_trans (le_of_eq ?_) (hstep t h)
  refine Finset.sum_congr rfl fun o _ => congrArg (· * _) ?_
  have h2 := hr.pos t h o
  rw [← Real.sqrt_sq h2.le, ← Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq h2.le]
  congr 1
  field_simp

theorem root_mul_exp {x : ℝ} (hx : 0 < x) (y : ℝ) :
    √x * Real.exp y = Real.exp (Real.log x / 2 + y) := by
  rw [Real.exp_add, Real.exp_half, Real.exp_log hx]

theorem affinity_pos {r e : Chances O} (hr : Proper r) (he : Proper e) (t : ℕ) (h : Fin t → O) :
    0 < affinity r e t h := by
  have h1 : Nonempty O := by
    by_contra h2
    have := not_nonempty_iff.mp h2
    simpa using hr.sum_one t h
  exact Finset.sum_pos (fun o _ => Real.sqrt_pos.mpr (mul_pos (hr.pos t h o) (he.pos t h o)))
    Finset.univ_nonempty

omit [Fintype Θ] in
theorem affinity_comm (r e : Chances O) (t : ℕ) (h : Fin t → O) :
    affinity r e t h = affinity e r t h :=
  Finset.sum_congr rfl fun o _ => by rw [mul_comm]

open Classical in
/-- **The Truth Pulls Ahead**: let `r` be the true chances, and let any other ideas be listed
beforehand, with shares. In each round an idea falls behind by twice the logarithm of one over its
`affinity` to the truth. It can make up for this by luck, but only by twice its description length
plus `2 log (1 / δ)`. With probability at least `1 - δ` no listed idea ever does better. -/
theorem truth_pulls_ahead {r : Chances O} (hr : Proper r) {e : Θ → Chances O}
    (he : ∀ θ, Proper (e θ)) {share : Θ → ℝ} (hs : ∀ θ, 0 < share θ) (hs1 : ∑ θ, share θ ≤ 1)
    {δ : ℝ} (hδ : 0 < δ) (T : ℕ) :
    ∑ h ∈ Finset.univ.filter (fun h : Fin T → O => ∃ (t : ℕ) (ht : t ≤ T) (θ : Θ),
      2 * (Real.log (1 / share θ) + Real.log (1 / δ)) -
        2 * soFar (fun t h => Real.log (1 / affinity r (e θ) t h)) t (upTo ht h) ≤
          Real.log (probability (e θ) t (upTo ht h) / probability r t (upTo ht h))),
      probability r T h ≤ δ := by
  set D : Θ → (t : ℕ) → (Fin t → O) → ℝ := fun θ =>
    soFar fun t h => Real.log (1 / affinity r (e θ) t h) with hD
  have hK : ∀ θ, Evidence r fun t h =>
      √(probability (e θ) t h / probability r t h) * Real.exp (D θ t h) := fun θ => by
    refine root_evidence hr (he θ) (fun h => by simp [hD, soFar]) (fun t h => (Real.exp_pos _).le)
      fun t h => ?_
    have h1 := affinity_pos hr (he θ) t h
    simp only [hD, soFar_snoc]
    rw [← Finset.sum_mul, Real.exp_add, Real.exp_log (one_div_pos.mpr h1), mul_left_comm]
    refine (mul_le_of_le_one_right (Real.exp_pos _).le (le_of_eq ?_))
    exact mul_one_div_cancel h1.ne'
  refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg (fun h hh => ?_)
    fun h _ _ => (probability_pos hr T h).le)
    (truth_survives hr (Evidence.list hK (fun θ => (hs θ).le) hs1) hδ T)
  obtain ⟨t, ht, θ, h1⟩ := (Finset.mem_filter.mp hh).2
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ h, t, ht, ?_⟩
  have h2 := div_pos (probability_pos (he θ) t (upTo ht h)) (probability_pos hr t (upTo ht h))
  refine le_trans ?_ (Finset.single_le_sum (f := fun θ => share θ * (√(probability (e θ) t
    (upTo ht h) / probability r t (upTo ht h)) * Real.exp (D θ t (upTo ht h))))
    (fun j _ => mul_nonneg (hs j).le ((hK j).nonneg t _)) (Finset.mem_univ θ))
  rw [root_mul_exp h2, ← div_le_iff₀' (hs θ), div_div, mul_comm δ, ← one_div_mul_one_div]
  rw [← Real.exp_log (mul_pos (one_div_pos.mpr (hs θ)) (one_div_pos.mpr hδ)), Real.exp_le_exp,
    Real.log_mul (one_div_pos.mpr (hs θ)).ne' (one_div_pos.mpr hδ).ne']
  linarith

variable {p e : Chances O} {w : (t : ℕ) → (Fin t → O) → ℝ}

theorem sqrt_one_add_le_sub {x : ℝ} (hx : |x| ≤ 1) : √(1 + x) ≤ 1 + x / 2 - x ^ 2 / 12 := by
  obtain ⟨h1, h2⟩ := abs_le.mp hx
  refine Real.sqrt_le_iff.mpr ⟨by nlinarith, ?_⟩
  nlinarith [mul_nonneg (sq_nonneg x) (sub_nonneg.mpr h2), sq_nonneg (x ^ 2)]

theorem sqrt_both_timed (hp : Proper p) (he : Proper e) (t : ℕ) (h : Fin t → O) (o : O) :
    √(both p e t h o * timed w p e t h o) =
      both p e t h o * √(1 + w t h * sway p e t h o) := by
  have h1 := (both_proper hp he).pos t h o
  rw [timed_eq hp he, ← mul_assoc, Real.sqrt_mul (mul_self_nonneg _), Real.sqrt_mul_self h1.le]

omit [Fintype Θ] in
/-- What a round tells about whether a rule or `both` is right: at least a twelfth of the `gap`, if
the rule decides for one of the ideas. -/
theorem affinity_timed_le (hp : Proper p) (he : Proper e) (hw : ∀ t h, |w t h| ≤ 1) (t : ℕ)
    (h : Fin t → O) :
    affinity (both p e) (timed w p e) t h ≤ 1 - w t h ^ 2 * gap p e t h / 12 := by
  have hm := both_proper hp he
  calc _ ≤ ∑ o, (both p e t h o + w t h / 2 * (both p e t h o * sway p e t h o) -
        w t h ^ 2 / 12 * (both p e t h o * sway p e t h o ^ 2)) := by
        refine Finset.sum_le_sum fun o _ => ?_
        rw [sqrt_both_timed hp he]
        have h1 : |w t h * sway p e t h o| ≤ 1 := by
          rw [abs_mul]
          exact (mul_le_of_le_one_left (abs_nonneg _) (hw t h)).trans
            (abs_sway_lt_one hp he t h o).le
        refine (mul_le_mul_of_nonneg_left (sqrt_one_add_le_sub h1) (hm.pos t h o).le).trans
          (le_of_eq ?_)
        ring
    _ = _ := by
        rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
          sum_sway hp he, hm.sum_one, gap]
        ring

omit [Fintype Θ] in
private theorem gaps_le (hp : Proper p) (he : Proper e) (hw : ∀ t h, |w t h| ≤ 1) (t : ℕ)
    (h : Fin t → O) : soFar (fun t h => w t h ^ 2 * gap p e t h) t h / 12 ≤
      soFar (fun t h => Real.log (1 / affinity (both p e) (timed w p e) t h)) t h := by
  rw [div_eq_inv_mul, ← soFar_mul]
  refine soFar_mono (fun t h => ?_) t h
  have h1 := affinity_pos (both_proper hp he) (timed_proper hp he hw) t h
  rw [one_div, Real.log_inv]
  linarith [Real.log_le_sub_one_of_pos h1, affinity_timed_le hp he hw t h]

open Classical in
/-- **Every Rule Falls Behind if Both Are Right**: let any rules that say when be listed beforehand,
with shares. In each round such a rule falls behind `both` by a sixth of the `gap` between the two
ideas, or less if it hedges. With probability at least `1 - δ` no luck ever makes up for more than
twice its description length plus `2 log (1 / δ)`. -/
theorem when_falls_behind (hp : Proper p) (he : Proper e) {w : Θ → (t : ℕ) → (Fin t → O) → ℝ}
    (hw : ∀ θ t h, |w θ t h| ≤ 1) {share : Θ → ℝ} (hs : ∀ θ, 0 < share θ)
    (hs1 : ∑ θ, share θ ≤ 1) {δ : ℝ} (hδ : 0 < δ) (T : ℕ) :
    ∑ h ∈ Finset.univ.filter (fun h : Fin T → O => ∃ (t : ℕ) (ht : t ≤ T) (θ : Θ),
      2 * (Real.log (1 / share θ) + Real.log (1 / δ)) -
        soFar (fun t h => w θ t h ^ 2 * gap p e t h) t (upTo ht h) / 6 ≤
          Real.log (probability (timed (w θ) p e) t (upTo ht h) /
            probability (both p e) t (upTo ht h))),
      probability (both p e) T h ≤ δ := by
  have hm := both_proper hp he
  refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg (fun h hh => ?_)
    fun h _ _ => (probability_pos hm T h).le)
    (truth_pulls_ahead hm (fun θ => timed_proper hp he (hw θ)) hs hs1 hδ T)
  obtain ⟨t, ht, θ, h1⟩ := (Finset.mem_filter.mp hh).2
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ h, t, ht, θ, ?_⟩
  linarith [gaps_le hp he (hw θ) t (upTo ht h)]

open Classical in
/-- **Both Falls Behind if a Rule Is Right**, and just as fast: by a sixth of the `gap` in each
round in which the rule decides for one of the ideas. -/
theorem both_falls_behind (hp : Proper p) (he : Proper e) (hw : ∀ t h, |w t h| ≤ 1)
    {δ : ℝ} (hδ : 0 < δ) (T : ℕ) :
    ∑ h ∈ Finset.univ.filter (fun h : Fin T → O => ∃ (t : ℕ) (ht : t ≤ T),
      2 * Real.log (1 / δ) - soFar (fun t h => w t h ^ 2 * gap p e t h) t (upTo ht h) / 6 ≤
        Real.log (probability (both p e) t (upTo ht h) /
          probability (timed w p e) t (upTo ht h))),
      probability (timed w p e) T h ≤ δ := by
  have hr := timed_proper hp he hw
  refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg (fun h hh => ?_)
    fun h _ _ => (probability_pos hr T h).le)
    (truth_pulls_ahead (Θ := Unit) hr (fun _ => both_proper hp he) (share := fun _ => 1)
      (fun _ => one_pos) (by simp) hδ T)
  obtain ⟨t, ht, h1⟩ := (Finset.mem_filter.mp hh).2
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ h, t, ht, (), ?_⟩
  have h2 := gaps_le hp he hw t (upTo ht h)
  simp only [affinity_comm (timed w p e), div_one, Real.log_one, zero_add]
  linarith

open Classical in
/-- **False Alarms Are Rare, Both Ways**: if `both` is right, the chance that one of the listed
rules ever explains the past better by the factor `1 / δ` and its description length is at most
`δ`. If one of the rules is right, the chance that `both` ever explains the past better by the
factor `1 / δ` is at most `δ`. -/
theorem false_alarms_rare (hp : Proper p) (he : Proper e) {w : Θ → (t : ℕ) → (Fin t → O) → ℝ}
    (hw : ∀ θ t h, |w θ t h| ≤ 1) {share : Θ → ℝ} (hs : ∀ θ, 0 < share θ)
    (hs1 : ∑ θ, share θ ≤ 1) {δ : ℝ} (hδ : 0 < δ) (T : ℕ) :
    (∑ h ∈ Finset.univ.filter (fun h : Fin T → O => ∃ (t : ℕ) (ht : t ≤ T) (θ : Θ),
      Real.log (1 / share θ) + Real.log (1 / δ) ≤ Real.log (probability (timed (w θ) p e) t
        (upTo ht h) / probability (both p e) t (upTo ht h))), probability (both p e) T h ≤ δ) ∧
    ∀ θ, ∑ h ∈ Finset.univ.filter (fun h : Fin T → O => ∃ (t : ℕ) (ht : t ≤ T),
      Real.log (1 / δ) ≤ Real.log (probability (both p e) t (upTo ht h) /
        probability (timed (w θ) p e) t (upTo ht h))), probability (timed (w θ) p e) T h ≤ δ := by
  refine ⟨luck_has_no_author (both_proper hp he) (fun θ => timed_proper hp he (hw θ)) hs hs1 hδ T,
    fun θ => ?_⟩
  have h1 := luck_has_no_author (Θ := Unit) (timed_proper hp he (hw θ))
    (fun _ => both_proper hp he) (share := fun _ => 1) (fun _ => one_pos) (by simp) hδ T
  simpa using h1

open Classical in
/-- **How Soon One Can Tell**: suppose that the ideas always disagree by a `gap` of at least `q`.
After `12 log (1 / δ) / q` rounds, whichever of `both` and a given rule is right explains the past
better than the other, with probability at least `1 - δ`. -/
theorem soon_clear (hp : Proper p) (he : Proper e) (hw : Decides w) {q δ : ℝ} (hδ : 0 < δ)
    (hq : ∀ t h, q ≤ gap p e t h) {T : ℕ} (hT : 12 * Real.log (1 / δ) ≤ q * T) :
    ∑ h ∈ Finset.univ.filter (fun h : Fin T → O =>
      probability (both p e) T h ≤ probability (timed w p e) T h),
        probability (both p e) T h ≤ δ ∧
    ∑ h ∈ Finset.univ.filter (fun h : Fin T → O =>
      probability (timed w p e) T h ≤ probability (both p e) T h),
        probability (timed w p e) T h ≤ δ := by
  have hm := both_proper hp he
  have hr := timed_proper hp he hw.abs_le
  have h1 : ∀ h : Fin T → O, q * T ≤ soFar (fun t h => w t h ^ 2 * gap p e t h) T h := fun h => by
    rw [← soFar_const q T h]
    exact soFar_mono (fun t h => by rw [hw.sq, one_mul]; exact hq t h) T h
  constructor
  · refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg (fun h hh => ?_)
      fun h _ _ => (probability_pos hm T h).le)
      (when_falls_behind (Θ := Unit) hp he (fun _ => hw.abs_le) (share := fun _ => 1)
        (fun _ => one_pos) (by simp) hδ T)
    have h2 := Real.log_nonneg ((one_le_div (probability_pos hm T h)).mpr
      (Finset.mem_filter.mp hh).2)
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ h, T, le_rfl, (), ?_⟩
    change _ - soFar _ T h / 6 ≤ Real.log (probability _ T h / probability _ T h)
    simp only [div_one, Real.log_one, zero_add]
    linarith [h1 h]
  · refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg (fun h hh => ?_)
      fun h _ _ => (probability_pos hr T h).le) (both_falls_behind hp he hw.abs_le hδ T)
    have h2 := Real.log_nonneg ((one_le_div (probability_pos hr T h)).mpr
      (Finset.mem_filter.mp hh).2)
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ h, T, le_rfl, ?_⟩
    change _ - soFar _ T h / 6 ≤ Real.log (probability _ T h / probability _ T h)
    linarith [h1 h]

/-- Whatever test one uses: if the outcomes are on average only slightly more likely under `r` than
under `m`, then the chances of the two kinds of errors add up to almost `1`. -/
theorem errors_ge {m r : Chances O} (hm : Proper m) (hr : Proper r) {T : ℕ} {x : ℝ}
    (hx : ∑ h : Fin T → O, probability m T h * (probability r T h / probability m T h) ^ 2 ≤ x)
    (A : Finset (Fin T → O)) [DecidableEq (Fin T → O)] :
    1 - √(x - 1) / 2 ≤ ∑ h ∈ A, probability m T h + ∑ h ∈ Aᶜ, probability r T h := by
  set sg : (Fin T → O) → ℝ := fun h => if h ∈ A then 1 else -1 with hsg
  have hsq : ∀ h, sg h ^ 2 = 1 := fun h => by simp only [hsg]; split_ifs <;> norm_num
  have hP := fun h => probability_pos hm T h
  have h1 : (∑ h, sg h * (probability r T h - probability m T h)) ^ 2 ≤ x - 1 := by
    have h2 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun h => √(probability m T h))
      fun h => √(probability m T h) * (sg h * (probability r T h / probability m T h - 1))
    have h3 : ∀ h, √(probability m T h) * (√(probability m T h) *
        (sg h * (probability r T h / probability m T h - 1))) =
        sg h * (probability r T h - probability m T h) := fun h => by
      have h4 := (hP h).ne'
      rw [← mul_assoc, Real.mul_self_sqrt (hP h).le]
      field_simp
    have h4 : ∀ h, (√(probability m T h) * (sg h * (probability r T h / probability m T h - 1))) ^ 2
        = probability m T h * (probability r T h / probability m T h) ^ 2 -
          2 * probability r T h + probability m T h := fun h => by
      have h5 := (hP h).ne'
      rw [mul_pow, Real.sq_sqrt (hP h).le, mul_pow, hsq]
      field_simp
      ring
    simp only [h3, h4, Real.sq_sqrt (hP _).le] at h2
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, sum_probability hm,
      sum_probability hr] at h2
    linarith
  have h2 := (abs_le.mp (Real.abs_le_sqrt h1)).2
  have h3 := Finset.sum_add_sum_compl A (probability m T)
  have h4 := Finset.sum_add_sum_compl A (probability r T)
  have h5 : ∑ h, sg h * (probability r T h - probability m T h) =
      ∑ h ∈ A, (probability r T h - probability m T h) -
        ∑ h ∈ Aᶜ, (probability r T h - probability m T h) := by
    rw [← Finset.sum_add_sum_compl A, sub_eq_add_neg, ← Finset.sum_neg_distrib]
    refine congrArg₂ _ (Finset.sum_congr rfl fun h hh => ?_) (Finset.sum_congr rfl fun h hh => ?_)
    · simp [hsg, hh]
    · simp [hsg, Finset.mem_compl.mp hh]
  rw [sum_probability hm] at h3
  rw [sum_probability hr] at h4
  rw [h5, Finset.sum_sub_distrib, Finset.sum_sub_distrib] at h2
  linarith

/-- The average of a square in the `sway`, if `both` is right. -/
theorem sum_both_sq (hp : Proper p) (he : Proper e) (t : ℕ) (h : Fin t → O) (x y z : ℝ) :
    ∑ o, both p e t h o * (x + y * sway p e t h o + z * sway p e t h o ^ 2) =
      x + z * gap p e t h := by
  have h1 : ∀ o, both p e t h o * (x + y * sway p e t h o + z * sway p e t h o ^ 2) =
      x * both p e t h o + y * (both p e t h o * sway p e t h o) +
        z * (both p e t h o * sway p e t h o ^ 2) := fun o => by ring
  simp only [h1]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    ← Finset.mul_sum, sum_sway hp he, (both_proper hp he).sum_one, gap]
  ring

theorem timed_div (hp : Proper p) (he : Proper e) {w : (t : ℕ) → (Fin t → O) → ℝ} (t : ℕ)
    (h : Fin t → O) (o : O) :
    timed w p e t h o / both p e t h o = 1 + w t h * sway p e t h o := by
  rw [timed_eq hp he, mul_div_cancel_left₀ _ ((both_proper hp he).pos t h o).ne']

/-- **Too Soon for Any Rule**: if the two ideas never disagree by a `gap` of more than `q`, then no
test can tell a rule from `both` within much less than `1 / q` rounds. Here `A` is the set of all
histories after which the test speaks for the rule, and the sum is the chance of an error if `both`
is right plus that if the rule is right. Tossing a coin gives `1`. -/
theorem too_soon_for_rules (hp : Proper p) (he : Proper e) {w : (t : ℕ) → (Fin t → O) → ℝ}
    (hw : ∀ t h, |w t h| ≤ 1) (hq : ∀ t h, gap p e t h ≤ q) (T : ℕ) (A : Finset (Fin T → O))
    [DecidableEq (Fin T → O)] :
    1 - √(Real.exp (q * T) - 1) / 2 ≤
      ∑ h ∈ A, probability (both p e) T h + ∑ h ∈ Aᶜ, probability (timed w p e) T h := by
  have hm := both_proper hp he
  have hr := timed_proper hp he hw
  refine errors_ge hm hr ?_ A
  have hK := scaled_evidence hm hr (f := fun x => x ^ 2) (by norm_num) (fun x => sq_nonneg x)
    (fun x y _ _ => mul_pow x y 2) (V := fun t _ => Real.exp (-(q * t))) (fun _ => by simp)
    (fun _ _ => (Real.exp_pos _).le) fun t h => by
      have h1 : ∀ o, both p e t h o * (1 + w t h * sway p e t h o) ^ 2 = both p e t h o *
          (1 + 2 * w t h * sway p e t h o + w t h ^ 2 * sway p e t h o ^ 2) := fun o => by ring
      simp only [timed_div hp he, h1]
      rw [← Finset.sum_mul, sum_both_sq hp he]
      have h2 : w t h ^ 2 * gap p e t h ≤ q := (mul_le_of_le_one_left (gap_nonneg hp he t h)
        ((sq_le_one_iff_abs_le_one _).mpr (hw t h))).trans (hq t h)
      have h3 := Real.add_one_le_exp q
      calc _ ≤ Real.exp q * Real.exp (-(q * (t + 1 : ℕ))) :=
            mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
        _ = _ := by
            rw [← Real.exp_add]
            push_cast
            ring_nf
  have h1 := hK.mean_le_one hm T
  simp only [← mul_assoc] at h1
  rw [← Finset.sum_mul, Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)] at h1
  exact h1

end Soon

end Rati.Market

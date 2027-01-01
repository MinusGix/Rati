/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Market.Shocks
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

/-!
# Finding the Missing Idea

`Shocks` has tests that say that the truth is not on one's list of ideas. Here we ask what is
missing.

* **`winner_is_idea`**, **`idea_is_winner`**: somebody who keeps winning bets at one's prices has
  an idea, complete chances for what happens next. Their capital is exactly how much better it
  explains the past. So an alarm does not only say that an idea is missing, it is one.
* **`revival_wins`**: if one is converted again and again, this idea is the `revival`: whenever an
  old idea has fallen out of favour, it is right until it is back in favour. At each moment it
  says what an old idea or the old prices say. What is new is only when to believe which.
* **`insight_of_conversions`**: whoever adds it after `n` conversions is almost sure of it, if `n`
  is large compared with its description length.
* **`both_wins`**: or the missing idea is the average of the old ones, both at once. On every
  history it gains from each of their disagreements. Whenever the two are level again, it has beaten
  them both. The faster one goes back and forth, the more speaks for it
  (`conversions_speak_for_both`).
* **`blind_spot`**, **`silent_and_wrong`**: conversions cannot show what none of the old ideas can
  see. One may be wrong about it for ever, and conversions stay rare.
* **`search_ends`**, **`discoveries_le`**: so let any list of watchers look for better ideas, and
  adopt each proposal that explains the past better by more than its description length. This ends,
  and hardly any discovery is due to luck. Each uses up a fixed part of what is missing.
* **`nothing_left`**, **`conversions_stop`**: in the end no watcher knows better, and no idea whose
  revival is watched keeps coming back.

## What is not covered

The idea that an alarm spells out is better than the prices, but it need not be the truth. The
watchers are given, and a truth that none of them comes close to stays hidden. `WhereToLook` asks
which features to look at. The search explains the past. It does not promise that an idea goes on
being right.
-/

namespace Rati.Market

open scoped BigOperators

/-! ## §1. Whoever wins has an idea -/

section Winner

variable {O : Type*} [Fintype O]

/-- The capital `K` of somebody who starts with `1`, is never ruined, and bets at the prices `p`. -/
structure Winner (p : Chances O) (K : (t : ℕ) → (Fin t → O) → ℝ) : Prop where
  start : ∀ h, K 0 h = 1
  pos : ∀ t h, 0 < K t h
  fair : FairPrice p K

/-- The chances at which these bets are the best ones: the prices, times the factor by which the
capital changes if the outcome happens. -/
noncomputable def ideaOf (p : Chances O) (K : (t : ℕ) → (Fin t → O) → ℝ) : Chances O :=
  fun t h o => p t h o * (K (t + 1) (Fin.snoc h o) / K t h)

variable {p e : Chances O} {K : (t : ℕ) → (Fin t → O) → ℝ}

/-- **Whoever Wins Has an Idea**: the bets define complete chances for what happens next, and the
capital is exactly how much better they explain the past than the prices do. -/
theorem winner_is_idea (hp : Proper p) (hK : Winner p K) : Proper (ideaOf p K) ∧
    ∀ t h, probability (ideaOf p K) t h = K t h * probability p t h := by
  refine ⟨⟨fun t h o => mul_pos (hp.pos t h o) (div_pos (hK.pos _ _) (hK.pos _ _)),
    fun t h => ?_⟩, fun t h => ?_⟩
  · simp only [ideaOf, mul_div_assoc']
    rw [← Finset.sum_div, hK.fair t h, div_self (hK.pos t h).ne']
  · induction t with
    | zero => simp [probability, hK.start]
    | succ t ih =>
      have h1 := (hK.pos t (Fin.init h)).ne'
      rw [← Fin.snoc_init_self h, probability_snoc, probability_snoc, ih, ideaOf]
      field_simp

/-- **Whoever Has an Idea Can Bet on It**, and the bets define the same idea again. So winning bets
and ideas are the same thing. -/
theorem idea_is_winner (hp : Proper p) (he : Proper e) :
    Winner p (fun t h => probability e t h / probability p t h) ∧
      ideaOf p (fun t h => probability e t h / probability p t h) = e := by
  have h1 : ∀ t h o, p t h o * (probability e (t + 1) (Fin.snoc h o) /
      probability p (t + 1) (Fin.snoc h o)) = probability e t h / probability p t h * e t h o :=
    fun t h o => by
      have h2 := (hp.pos t h o).ne'
      have h3 := (probability_pos hp t h).ne'
      rw [probability_snoc, probability_snoc]
      field_simp
  refine ⟨⟨fun h => by simp [probability], fun t h =>
    div_pos (probability_pos he t h) (probability_pos hp t h), fun t h => ?_⟩, ?_⟩
  · simp only [h1]
    rw [← Finset.mul_sum, he.sum_one, mul_one]
  · funext t h o
    have h2 := (div_pos (probability_pos he t h) (probability_pos hp t h)).ne'
    rw [ideaOf, mul_div_assoc', h1, mul_div_cancel_left₀ _ h2]

end Winner

/-! ## §2. What repeated conversions say -/

section Revival

variable {O : Type*} [Fintype O]

/-- How well the idea `e` stands compared with the prices `p`, if it had the share `c` at first. -/
noncomputable def favour (p e : Chances O) (c : ℝ) (t : ℕ) (h : Fin t → O) : ℝ :=
  c * (probability e t h / probability p t h)

/-- **The Idea behind Repeated Conversions**: once `e` has fallen out of favour, to `a` or less, it
is right until it is back in favour, at `b` or more. Otherwise the prices `p` are right. -/
noncomputable def revival (p e : Chances O) (c a b : ℝ) : Chances O := fun t h =>
  if (rises a b (favour p e c) t h).2 then e t h else p t h

variable {p e : Chances O} {c a b : ℝ}

theorem revival_proper (hp : Proper p) (he : Proper e) : Proper (revival p e c a b) where
  pos t h o := by
    rw [revival]
    split_ifs
    exacts [he.pos t h o, hp.pos t h o]
  sum_one t h := by
    rw [revival]
    split_ifs
    exacts [he.sum_one t h, hp.sum_one t h]

omit [Fintype O] in
theorem favour_snoc (p e : Chances O) (c : ℝ) (t : ℕ) (h : Fin t → O) (o : O) :
    favour p e c (t + 1) (Fin.snoc h o) = favour p e c t h * (e t h o / p t h o) := by
  rw [favour, favour, probability_snoc, probability_snoc, mul_div_mul_comm, mul_assoc]

/-- For an idea on a list, this is its share by Bayes' rule. -/
theorem posterior_eq_favour {Θ : Type*} [Fintype Θ] {r : Θ → Chances O} {share : Θ → ℝ}
    (hr : ∀ θ, Proper (r θ)) (hs : ∀ θ, 0 < share θ) (hs1 : ∑ θ, share θ = 1) (θ : Θ) (t : ℕ)
    (h : Fin t → O) :
    posterior r share t h θ = favour (quoted r share) (r θ) (share θ) t h := by
  rw [favour, probability_quoted hr hs hs1, mul_div_assoc']
  rfl

/-- **Every Conversion Pays**: each completed rise from `a` to `b` makes this idea better than the
prices by the factor `b / a`. While a rise is under way, it gains or loses together with `e`. -/
theorem revival_wins (hp : Proper p) (he : Proper e) (ha : 0 < a) (hab : a < b) (t : ℕ)
    (h : Fin t → O) :
    flipWealth a b (rises a b (favour p e c) t h) (favour p e c t h) * probability p t h ≤
      probability (revival p e c a b) t h := by
  induction t with
  | zero =>
    rw [probability, probability, mul_one]
    exact (flipWealth_watch_le ha hab (0, false)).trans (by simp [flipWealth])
  | succ t ih =>
    obtain ⟨h, o, rfl⟩ : ∃ (g : Fin t → O) (o : O), h = Fin.snoc g o :=
      ⟨Fin.init h, h (Fin.last t), (Fin.snoc_init_self h).symm⟩
    have hP := probability_pos hp (t + 1) (Fin.snoc h o)
    have h1 : rises a b (favour p e c) (t + 1) (Fin.snoc h o) =
        watch a b (rises a b (favour p e c) t h) (favour p e c (t + 1) (Fin.snoc h o)) := by
      rw [rises, Fin.init_snoc]
    rw [h1]
    refine (mul_le_mul_of_nonneg_right (flipWealth_watch_le ha hab _) hP.le).trans ?_
    rw [probability_snoc, probability_snoc, favour_snoc, revival]
    have h2 := ih h
    have h3 := (hp.pos t h o).ne'
    rcases hs : rises a b (favour p e c) t h with ⟨n, w⟩
    rw [hs] at h2
    cases w
    · simp only [flipWealth, Bool.false_eq_true, ite_false] at h2 ⊢
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right h2 (hp.pos t h o).le
    · simp only [flipWealth, ite_true] at h2 ⊢
      refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right h2 (he.pos t h o).le)
      field_simp

/-! ### Adding an idea to what one believes -/

/-- The prices `p` after the idea `q` has been added with the share `s`. -/
noncomputable def adopt (s : ℝ) (p q : Chances O) : Chances O :=
  quoted (fun i : Bool => if i then q else p) fun i => if i then s else 1 - s

variable {q : Chances O} {s : ℝ}

private theorem pair_proper (hp : Proper p) (hq : Proper q) :
    ∀ i : Bool, Proper (if i then q else p) := fun i => by cases i <;> simp [hp, hq]

private theorem pair_pos (h0 : 0 < s) (h1 : s < 1) : ∀ i : Bool, 0 < if i then s else 1 - s :=
  fun i => by cases i <;> simp [h0, h1]

theorem adopt_proper (hp : Proper p) (hq : Proper q) (h0 : 0 < s) (h1 : s < 1) :
    Proper (adopt s p q) :=
  quoted_proper (pair_proper hp hq) (pair_pos h0 h1) (by simp)

/-- The idea is judged by the whole past, also by what happened before it was found. -/
theorem probability_adopt (hp : Proper p) (hq : Proper q) (h0 : 0 < s) (h1 : s < 1) (t : ℕ)
    (h : Fin t → O) :
    probability (adopt s p q) t h = s * probability q t h + (1 - s) * probability p t h := by
  rw [adopt, probability_quoted (pair_proper hp hq) (pair_pos h0 h1) (by simp)]
  simp [priceOf]

/-- **Conversions End in an Insight**: whoever adds the idea with the share `s` after `n` completed
rises leaves at most the share `(a / b) ^ n / s` to everything they believed before. -/
theorem insight_of_conversions (hp : Proper p) (he : Proper e) (ha : 0 < a) (hab : a < b)
    (h0 : 0 < s) (h1 : s < 1) {t n : ℕ} {h : Fin t → O}
    (hn : rises a b (favour p e c) t h = (n, false)) :
    (1 - s) * probability p t h / probability (adopt s p (revival p e c a b)) t h ≤
      (a / b) ^ n / s := by
  have hq := revival_proper (c := c) (a := a) (b := b) hp he
  have h2 := revival_wins (c := c) hp he ha hab t h
  have hP := probability_pos hp t h
  have hb := ha.trans hab
  rw [hn] at h2
  simp only [flipWealth, Bool.false_eq_true, ite_false, mul_one] at h2
  rw [probability_adopt hp hq h0 h1, div_le_div_iff₀ (add_pos (mul_pos h0 (probability_pos hq t h))
    (mul_pos (sub_pos.mpr h1) hP)) h0]
  have h3 : probability p t h ≤ (a / b) ^ n * probability (revival p e c a b) t h := by
    have h4 := mul_le_mul_of_nonneg_left h2 (pow_pos (div_pos ha hb) n).le
    rwa [← mul_assoc, ← mul_pow, div_mul_div_cancel₀ hb.ne', div_self ha.ne', one_pow,
      one_mul] at h4
  have h5 := mul_le_mul_of_nonneg_left h3 h0.le
  have h6 : 0 ≤ (a / b) ^ n * ((1 - s) * probability p t h) :=
    mul_nonneg (pow_pos (div_pos ha hb) n).le (mul_nonneg (sub_pos.mpr h1).le hP.le)
  nlinarith [mul_pos h0 (mul_pos h0 hP)]

/-! ### Or both at once -/

/-- The logarithm of an average. -/
theorem log_average {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    Real.log ((x + y) / 2) =
      (Real.log x + Real.log y) / 2 + Real.log (Real.cosh (Real.log (x / y) / 2)) := by
  have h : Real.log (Real.exp ((Real.log x + Real.log y) / 2) * Real.cosh (Real.log (x / y) / 2)) =
      (Real.log x + Real.log y) / 2 + Real.log (Real.cosh (Real.log (x / y) / 2)) := by
    rw [Real.log_mul (Real.exp_pos _).ne' (Real.cosh_pos _).ne', Real.log_exp]
  rw [← h, Real.cosh_eq, mul_div_assoc', mul_add, ← Real.exp_add, ← Real.exp_add,
    Real.log_div hx.ne' hy.ne',
    show (Real.log x + Real.log y) / 2 + (Real.log x - Real.log y) / 2 = Real.log x by ring,
    show (Real.log x + Real.log y) / 2 + -((Real.log x - Real.log y) / 2) = Real.log y by ring,
    Real.exp_log hx, Real.exp_log hy]

theorem log_cosh_nonneg (x : ℝ) : 0 ≤ Real.log (Real.cosh x) :=
  Real.log_nonneg (Real.one_le_cosh x)

theorem log_cosh_le (x : ℝ) : Real.log (Real.cosh (x / 2)) ≤ x ^ 2 / 8 := by
  have h := Real.log_le_log (Real.cosh_pos _) (Real.cosh_le_exp_half_sq (x / 2))
  rw [Real.log_exp] at h
  linarith

theorem le_log_cosh (x : ℝ) : x ^ 2 / (8 + x ^ 2) ≤ Real.log (Real.cosh (x / 2)) := by
  -- `cosh y = 1 + 2 * sinh (y / 2) ^ 2 ≥ 1 + y ^ 2 / 2`
  have h1 : 1 + x ^ 2 / 8 ≤ Real.cosh (x / 2) := by
    have h2 : Real.cosh (x / 2) = 1 + 2 * Real.sinh (x / 4) ^ 2 := by
      rw [show x / 2 = 2 * (x / 4) by ring, Real.cosh_two_mul, Real.cosh_sq]
      ring
    have h3 : (x / 4) ^ 2 ≤ Real.sinh (x / 4) ^ 2 := by
      rw [sq_le_sq]
      rcases le_total 0 (x / 4) with h | h
      · rw [abs_of_nonneg h, abs_of_nonneg (Real.sinh_nonneg_iff.mpr h)]
        exact Real.self_le_sinh_iff.mpr h
      · rw [abs_of_nonpos h, abs_of_nonpos (Real.sinh_nonpos_iff.mpr h)]
        exact neg_le_neg (Real.sinh_le_self_iff.mpr h)
    rw [h2]
    nlinarith
  refine le_trans (le_of_eq ?_) ((sub_le_sub_left (inv_anti₀ (by positivity) h1) 1).trans
    (Real.one_sub_inv_le_log_of_pos (Real.cosh_pos (x / 2))))
  field_simp
  ring

/-- **Both at Once**: in each round, the average of what the two ideas say. -/
noncomputable def both (p e : Chances O) : Chances O := fun t h o => (p t h o + e t h o) / 2

/-- How much the two ideas disagreed about what happened in the last round. -/
noncomputable def split (p e : Chances O) (t : ℕ) (h : Fin (t + 1) → O) : ℝ :=
  Real.log (p t (Fin.init h) (h (Fin.last t)) / e t (Fin.init h) (h (Fin.last t)))

/-- What the two ideas have disagreed about so far, as far as it speaks for their average. -/
noncomputable def dispute (p e : Chances O) : (t : ℕ) → (Fin t → O) → ℝ
  | 0, _ => 0
  | t + 1, h => dispute p e t (Fin.init h) + Real.log (Real.cosh (split p e t h / 2))

/-- How far the odds of the two ideas have moved in total, up and down. -/
noncomputable def swings (p e : Chances O) : (t : ℕ) → (Fin t → O) → ℝ
  | 0, _ => 0
  | t + 1, h => swings p e t (Fin.init h) + |split p e t h|

theorem both_proper (hp : Proper p) (he : Proper e) : Proper (both p e) where
  pos t h o := half_pos (add_pos (hp.pos t h o) (he.pos t h o))
  sum_one t h := by
    simp only [both]
    rw [← Finset.sum_div, Finset.sum_add_distrib, hp.sum_one, he.sum_one]
    norm_num

/-- **The Average Gains from Every Disagreement**: on every history, whatever happens, the average
beats the mean of the two ideas by exactly their dispute. So whenever the two are level again, it
has beaten both of them by this much. -/
theorem both_wins (hp : Proper p) (he : Proper e) (t : ℕ) (h : Fin t → O) :
    Real.log (probability (both p e) t h) =
      (Real.log (probability p t h) + Real.log (probability e t h)) / 2 + dispute p e t h := by
  induction t with
  | zero => simp [probability, dispute]
  | succ t ih =>
    have h1 := hp.pos t (Fin.init h) (h (Fin.last t))
    have h2 := he.pos t (Fin.init h) (h (Fin.last t))
    have h3 := (both_proper hp he).pos t (Fin.init h) (h (Fin.last t))
    rw [probability, probability, probability, Real.log_mul (probability_pos hp _ _).ne' h1.ne',
      Real.log_mul (probability_pos he _ _).ne' h2.ne',
      Real.log_mul (probability_pos (both_proper hp he) _ _).ne' h3.ne', ih, dispute, split,
      both, log_average h1 h2]
    ring

omit [Fintype O] in
/-- **Swings Speak for the Average**: if the two ideas never disagree by more than `d` in one round,
then the average has gained at least in proportion to the square of all their swings. -/
theorem swings_sq_le {d : ℝ} (hd : ∀ t h o, |Real.log (p t h o / e t h o)| ≤ d) (t : ℕ)
    (h : Fin t → O) : swings p e t h ^ 2 ≤ t * ((8 + d ^ 2) * dispute p e t h) := by
  induction t with
  | zero => simp [swings]
  | succ t ih =>
    have h1 := ih (Fin.init h)
    have h2 : |split p e t h| ^ 2 ≤ (8 + d ^ 2) * Real.log (Real.cosh (split p e t h / 2)) := by
      have h3 : split p e t h ^ 2 ≤ d ^ 2 :=
        sq_le_sq' (abs_le.mp (hd _ _ _)).1 (abs_le.mp (hd _ _ _)).2
      have h4 := (div_le_iff₀ (by positivity)).mp (le_log_cosh (split p e t h))
      rw [sq_abs]
      nlinarith [log_cosh_nonneg (split p e t h / 2)]
    rw [swings, dispute, Nat.cast_add_one, mul_add]
    set M := swings p e t (Fin.init h)
    set X := (8 + d ^ 2) * dispute p e t (Fin.init h)
    set a := |split p e t h|
    rcases t.eq_zero_or_pos with rfl | ht
    · have h5 : M = 0 := rfl
      have h6 : X = 0 := by simp [X, dispute]
      rw [h5, h6]
      simpa using h2
    · have ht' : (0 : ℝ) < t := by exact_mod_cast ht
      have h7 : 2 * M * a ≤ X + t * a ^ 2 := by
        have h8 : t * (2 * M * a) ≤ t * (X + t * a ^ 2) := by nlinarith [sq_nonneg (M - t * a)]
        exact le_of_mul_le_mul_left h8 ht'
      nlinarith

/-- Each completed rise from `a` to `b` is a swing of at least `log (b / a)`. -/
theorem conversions_le_swings (hp : Proper p) (he : Proper e) (hc : 0 < c) (ha : 0 < a)
    (hab : a < b) (t : ℕ) (h : Fin t → O) :
    (rises a b (favour p e c) t h).1 * Real.log (b / a) +
      (if (rises a b (favour p e c) t h).2 then Real.log (favour p e c t h / a) else 0) ≤
      swings p e t h := by
  have hb := ha.trans hab
  have hf : ∀ t h, 0 < favour p e c t h := fun t h =>
    mul_pos hc (div_pos (probability_pos he t h) (probability_pos hp t h))
  have key : ∀ (s : ℕ × Bool) {m V : ℝ}, 0 < m →
      s.1 * Real.log (b / a) + (if s.2 then Real.log (m / a) else 0) ≤ V →
      (watch a b s m).1 * Real.log (b / a) +
        (if (watch a b s m).2 then Real.log (m / a) else 0) ≤ V := by
    rintro ⟨n, w⟩ m V hm h1
    cases w
    · rw [ite_eq_right (by simp), add_zero] at h1
      by_cases h2 : m ≤ a
      · have h3 := Real.log_nonpos (div_pos hm ha).le ((div_le_one ha).mpr h2)
        simp only [watch, Bool.false_eq_true, ite_false, h2, ite_true]
        linarith
      · simpa only [watch, Bool.false_eq_true, ite_false, h2, add_zero] using h1
    · simp only [ite_true] at h1
      by_cases h2 : b ≤ m
      · have h3 := Real.log_le_log (div_pos hb ha) (div_le_div_of_nonneg_right h2 ha.le)
        simp only [watch, h2, ite_true, Bool.false_eq_true, ite_false, Nat.cast_add_one]
        linarith
      · simpa only [watch, h2, ite_true, ite_false] using h1
  induction t with
  | zero =>
    rw [rises, swings]
    exact key (0, false) (hf 0 h) (by simp)
  | succ t ih =>
    rw [rises, swings]
    refine key _ (hf _ h) ?_
    have h1 := ih (Fin.init h)
    have h4 : Real.log (favour p e c (t + 1) h / a) ≤
        Real.log (favour p e c t (Fin.init h) / a) + |split p e t h| := by
      have h5 : favour p e c (t + 1) h / a = favour p e c t (Fin.init h) / a *
          (e t (Fin.init h) (h (Fin.last t)) / p t (Fin.init h) (h (Fin.last t))) := by
        have h6 := (probability_pos hp t (Fin.init h)).ne'
        have h7 := (hp.pos t (Fin.init h) (h (Fin.last t))).ne'
        simp only [favour, probability]
        field_simp
      have h8 := div_pos (he.pos t (Fin.init h) (h (Fin.last t)))
        (hp.pos t (Fin.init h) (h (Fin.last t)))
      have h9 : Real.log (e t (Fin.init h) (h (Fin.last t)) / p t (Fin.init h) (h (Fin.last t))) =
          -split p e t h := by rw [split, ← Real.log_inv, inv_div]
      rw [h5, Real.log_mul (div_pos (hf _ _) ha).ne' h8.ne', h9]
      exact add_le_add le_rfl (neg_le_abs _)
    split_ifs at h1 ⊢
    · linarith
    · linarith [abs_nonneg (split p e t h)]

/-- **Going Back and Forth Speaks for Both at Once**: after `n` completed rises in `t` rounds, the
average has gained at least `(n log (b / a)) ^ 2 / (t (8 + d ^ 2))` over the mean of the two ideas.
So the faster one goes back and forth, the more speaks for believing both. -/
theorem conversions_speak_for_both (hp : Proper p) (he : Proper e) (hc : 0 < c) (ha : 0 < a)
    (hab : a < b) {d : ℝ} (hd : ∀ t h o, |Real.log (p t h o / e t h o)| ≤ d) {t n : ℕ}
    {h : Fin t → O} (hn : rises a b (favour p e c) t h = (n, false)) :
    (n * Real.log (b / a)) ^ 2 ≤ t * ((8 + d ^ 2) * dispute p e t h) := by
  have h1 := conversions_le_swings (c := c) hp he hc ha hab t h
  rw [hn] at h1
  simp only [Bool.false_eq_true, ite_false, add_zero] at h1
  have h2 : 0 ≤ n * Real.log (b / a) :=
    mul_nonneg (Nat.cast_nonneg n) (Real.log_nonneg ((one_le_div ha).mpr hab.le))
  exact (pow_le_pow_left₀ h2 h1 2).trans (swings_sq_le hd t h)

end Revival

/-! ## §3. What conversions cannot show -/

section Blind

variable {O C Θ : Type*} [Fintype O] [Fintype Θ]

/-- The idea `e` sees only the feature `f` of each outcome: its chances do not depend on anything
else, neither in the past nor in what comes next. -/
def SeesOnly (f : O → C) (e : Chances O) : Prop :=
  ∀ t (h h' : Fin t → O) (o o' : O), (∀ i, f (h i) = f (h' i)) → f o = f o' → e t h o = e t h' o'

omit [Fintype O] in
theorem SeesOnly.probability_eq {f : O → C} {e : Chances O} (he : SeesOnly f e) (t : ℕ)
    (h h' : Fin t → O) (hh : ∀ i, f (h i) = f (h' i)) : probability e t h = probability e t h' := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [probability, probability, ih (Fin.init h) (Fin.init h') fun i => hh i.castSucc]
    exact congrArg _ (he t _ _ _ _ (fun i => hh i.castSucc) (hh (Fin.last t)))

omit [Fintype O] in
private theorem rises_congr {f : O → C} {M : (t : ℕ) → (Fin t → O) → ℝ}
    (hM : ∀ t (h h' : Fin t → O), (∀ i, f (h i) = f (h' i)) → M t h = M t h') (a b : ℝ) (t : ℕ)
    (h h' : Fin t → O) (hh : ∀ i, f (h i) = f (h' i)) : rises a b M t h = rises a b M t h' := by
  induction t with
  | zero => rw [rises, rises, hM 0 h h' hh]
  | succ t ih =>
    rw [rises, rises, hM _ h h' hh, ih (Fin.init h) (Fin.init h') fun i => hh i.castSucc]

variable [DecidableEq C] {f : O → C} {p e : Chances O}

/-- Two ideas give the same average to everything that depends only on the feature, if they give the
same chances to the next feature. -/
private theorem average_eq
    (hpe : ∀ t h c, ∑ o with f o = c, p t h o = ∑ o with f o = c, e t h o) (he : SeesOnly f e)
    (t : ℕ) (F : (Fin t → O) → ℝ) (hF : ∀ h h', (∀ i, f (h i) = f (h' i)) → F h = F h') :
    ∑ h, probability p t h * F h = ∑ h, probability e t h * F h := by
  induction t with
  | zero => simp [probability]
  | succ t ih =>
    have hsnoc : ∀ (h h' : Fin t → O) (o o' : O), (∀ i, f (h i) = f (h' i)) → f o = f o' →
        F (Fin.snoc h o) = F (Fin.snoc h' o') := fun h h' o o' hh ho => hF _ _ fun i => by
      refine Fin.lastCases ?_ (fun i => ?_) i
      · simpa using ho
      · simpa using hh i
    have h1 : ∀ h : Fin t → O, ∑ o, p t h o * F (Fin.snoc h o) =
        ∑ o, e t h o * F (Fin.snoc h o) := fun h => by
      have hmaps : ∀ o ∈ (Finset.univ : Finset O), f o ∈ Finset.univ.image f := fun o ho =>
        Finset.mem_image_of_mem f ho
      rw [← Finset.sum_fiberwise_of_maps_to hmaps, ← Finset.sum_fiberwise_of_maps_to hmaps
        fun o => e t h o * F (Fin.snoc h o)]
      refine Finset.sum_congr rfl fun c _ => ?_
      rcases (Finset.univ.filter fun o => f o = c).eq_empty_or_nonempty with h0 | ⟨z, hz⟩
      · rw [h0, Finset.sum_empty, Finset.sum_empty]
      · have h2 : ∀ q : Chances O, ∑ o with f o = c, q t h o * F (Fin.snoc h o) =
            (∑ o with f o = c, q t h o) * F (Fin.snoc h z) := fun q => by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun o ho => ?_
          rw [hsnoc h h o z (fun _ => rfl) ((Finset.mem_filter.mp ho).2.trans
            (Finset.mem_filter.mp hz).2.symm)]
        rw [h2, h2, hpe]
    rw [sum_probability_succ, sum_probability_succ]
    simp only [h1]
    exact ih (fun h => ∑ o, e t h o * F (Fin.snoc h o)) fun h h' hh => Finset.sum_congr rfl
      fun o _ => by rw [he t h h' o o hh rfl, hsnoc h h' o o hh rfl]

open Classical in
/-- **The Blind Spot**: suppose all listed ideas see only the feature `f`, and one of them, `θ`, is
right about it. Then conversions are as rare as if `θ` were entirely true, whatever goes on in all
that the ideas do not see. -/
theorem blind_spot {r : Θ → Chances O} (hr : ∀ θ, Proper (r θ))
    (hf : ∀ θ, SeesOnly f (r θ)) {share : Θ → ℝ} (hs : ∀ θ, 0 < share θ) (hs1 : ∑ θ, share θ = 1)
    (θ : Θ) (hp : ∀ t h c, ∑ o with f o = c, p t h o = ∑ o with f o = c, r θ t h o) (j : Θ)
    {a b : ℝ} (ha : 0 < a) (hab : a < b) (n T : ℕ) :
    ∑ h ∈ Finset.univ.filter (fun h : Fin T → O =>
      n ≤ (rises a b (fun t h => posterior r share t h j) T h).1), probability p T h ≤
        (a / b) ^ n / share θ := by
  refine le_trans (le_of_eq ?_) (conversions_refute hr hs hs1 (posterior_fair hr hs hs1 j)
    (fun t h => (posterior_pos hr hs t h j).le) ha hab θ n T)
  have h1 : ∀ t (h h' : Fin t → O), (∀ i, f (h i) = f (h' i)) →
      posterior r share t h j = posterior r share t h' j := fun t h h' hh => by
    simp only [posterior, (hf _).probability_eq t h h' hh]
  have h2 := average_eq hp (hf θ) T (fun h => if n ≤ (rises a b (fun t h =>
    posterior r share t h j) T h).1 then 1 else 0) fun h h' hh => by
      rw [rises_congr h1 a b T h h' hh]
  simpa only [mul_ite, mul_one, mul_zero, ← Finset.sum_filter] using h2

/-! ### Silent and wrong for ever -/

/-- Chances for a pair: the first entry is `true` with the chance `2 / 3` or `1 / 3`, and the second
with the chance `u`, whatever happened before. -/
private noncomputable def pairs (i : Bool) (u : ℝ) : Chances (Bool × Bool) := fun _ _ o =>
  (if o.1 = i then 2 / 3 else 1 / 3) * if o.2 then u else 1 - u

private theorem pairs_proper (i : Bool) {u : ℝ} (h0 : 0 < u) (h1 : u < 1) :
    Proper (pairs i u) where
  pos t h o := by
    unfold pairs
    have := sub_pos.mpr h1
    split_ifs <;> positivity
  sum_one t h := by
    cases i <;> simp [pairs, Fintype.sum_prod_type] <;> ring

open Classical in
/-- **Silent and Wrong for Ever**: there are two ideas and a truth such that conversions are rare,
and yet the avoidable surprise grows in proportion to time. Both ideas are about the first entry of
a pair and take the second for a fair coin, but it is almost always `true`. -/
theorem silent_and_wrong : ∃ (r : Bool → Chances (Bool × Bool)) (p : Chances (Bool × Bool)),
    (∀ i, Proper (r i)) ∧ Proper p ∧
    (∀ (j : Bool) (a b : ℝ), 0 < a → a < b → ∀ n T,
      ∑ h ∈ Finset.univ.filter (fun h : Fin T → Bool × Bool =>
        n ≤ (rises a b (fun t h => posterior r (fun _ => 1 / 2) t h j) T h).1),
        probability p T h ≤ 2 * (a / b) ^ n) ∧
    ∀ (x : ℝ) (T : ℕ), ∑ h ∈ Finset.univ.filter (fun h : Fin T → Bool × Bool =>
      revision (fun _ => 1 / 2) (fun i => probability (r i) T h) +
        missing (fun _ => 1 / 2) (fun i => probability (r i) T h) (probability p T h) ≤ x),
      probability p T h ≤ 2 * (4 / 5) ^ T * Real.exp (x / 2) := by
  have hr : ∀ i, Proper (pairs i (1 / 2)) := fun i =>
    pairs_proper i (by norm_num) (by norm_num)
  have hp : Proper (pairs true (49 / 50)) := pairs_proper true (by norm_num) (by norm_num)
  have hs : ∀ _ : Bool, (0 : ℝ) < 1 / 2 := fun _ => by norm_num
  have hs1 : ∑ _i : Bool, (1 / 2 : ℝ) = 1 := by simp
  refine ⟨fun i => pairs i (1 / 2), pairs true (49 / 50), hr, hp, fun j a b ha hab n T => ?_,
    fun x T => ?_⟩
  · refine (blind_spot (f := Prod.fst) hr (fun i t h h' o o' _ ho => ?_) hs hs1 true
      (fun t h c => ?_) j ha hab n T).trans (le_of_eq (by ring))
    · simp only [pairs, ho]
      split_ifs <;> norm_num
    · rw [Finset.sum_filter, Finset.sum_filter, Fintype.sum_prod_type, Fintype.sum_prod_type]
      cases c <;> simp [pairs] <;> norm_num
  · refine (unlisted_truth hp hr hs hs1 (ρ := 4 / 5) (by norm_num) (fun i t h => ?_) x T).trans ?_
    · have hsq : ∀ z w : ℝ, 0 ≤ w → z ≤ w ^ 2 → √z ≤ w := fun z w hw hz =>
        Real.sqrt_le_iff.mpr ⟨hw, hz⟩
      rw [affinity, Fintype.sum_prod_type]
      simp only [Fintype.sum_bool, pairs]
      cases i
      · have h1 := hsq (2 / 3 * (49 / 50) * (1 / 3 * (1 / 2))) (7 / 20) (by norm_num) (by norm_num)
        have h2 := hsq (2 / 3 * (1 - 49 / 50) * (1 / 3 * (1 - 1 / 2))) (1 / 20) (by norm_num)
          (by norm_num)
        have h3 := hsq (1 / 3 * (49 / 50) * (2 / 3 * (1 / 2))) (7 / 20) (by norm_num) (by norm_num)
        have h4 := hsq (1 / 3 * (1 - 49 / 50) * (2 / 3 * (1 - 1 / 2))) (1 / 20) (by norm_num)
          (by norm_num)
        simp only [Bool.true_eq_false, Bool.false_eq_true, ite_true, ite_false]
        linarith
      · have h1 := hsq (2 / 3 * (49 / 50) * (2 / 3 * (1 / 2))) (7 / 15) (by norm_num) (by norm_num)
        have h2 := hsq (2 / 3 * (1 - 49 / 50) * (2 / 3 * (1 - 1 / 2))) (1 / 15) (by norm_num)
          (by norm_num)
        have h3 := hsq (1 / 3 * (49 / 50) * (1 / 3 * (1 / 2))) (7 / 30) (by norm_num) (by norm_num)
        have h4 := hsq (1 / 3 * (1 - 49 / 50) * (1 / 3 * (1 - 1 / 2))) (1 / 30) (by norm_num)
          (by norm_num)
        simp only [Bool.false_eq_true, ite_true, ite_false]
        linarith
    · refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (by positivity))
        (Real.exp_pos _).le
      have h1 : √(1 / 2 : ℝ) ≤ 1 := Real.sqrt_le_iff.mpr ⟨zero_le_one, by norm_num⟩
      simp only [Fintype.sum_bool]
      linarith

end Blind

/-! ## §4. A search that ends -/

section Search

variable {O W : Type*} [Fintype O] [Fintype W]

/-- **Watchers** look at the prices and propose a better idea, for instance a `revival`. Each of
them has a share. -/
structure Watchers (O W : Type*) [Fintype O] [Fintype W] where
  share : W → ℝ
  idea : W → Chances O → Chances O
  pos : ∀ w, 0 < share w
  lt_one : ∀ w, share w < 1
  sum_le : ∑ w, share w ≤ 1
  proper : ∀ w p, Proper p → Proper (idea w p)

variable (A : Watchers O W) (g : ℝ) {T : ℕ} (h : Fin T → O)

/-- The proposal of `w` explains the past `h` better than the prices `p`, by more than twice the
description length of `w` and by a further `g`. -/
def Watchers.Pays (p : Chances O) (w : W) : Prop :=
  Real.exp g * probability p T h ≤ A.share w ^ 2 * probability (A.idea w p) T h

/-- The prices `p'` can be reached from `p` by adopting `n` proposals that pay, one by one. Each
proposal is made for the prices that were reached before. -/
def Watchers.Finds : ℕ → Chances O → Chances O → Prop
  | 0, p, p' => p' = p
  | n + 1, p, p' => ∃ w, A.Pays g h p w ∧ Finds n (adopt (A.share w) p (A.idea w p)) p'

variable {A g h}

private theorem pays_adopt {p : Chances O} (hp : Proper p) {w : W} (hw : A.Pays g h p w) :
    Real.exp g * probability p T h ≤
      A.share w * probability (adopt (A.share w) p (A.idea w p)) T h := by
  rw [probability_adopt hp (A.proper w p hp) (A.pos w) (A.lt_one w)]
  refine hw.trans ?_
  have h1 := mul_nonneg (A.pos w).le (mul_nonneg (sub_pos.mpr (A.lt_one w)).le
    (probability_pos hp T h).le)
  linarith

theorem Watchers.Finds.gain {n : ℕ} {p p' : Chances O} (hp : Proper p) (hn : A.Finds g h n p p') :
    Proper p' ∧ Real.exp (g * n) * probability p T h ≤ probability p' T h := by
  induction n generalizing p with
  | zero =>
    obtain rfl : p' = p := hn
    simp [hp]
  | succ n ih =>
    obtain ⟨w, hw, hn⟩ := hn
    have hq := adopt_proper hp (A.proper w p hp) (A.pos w) (A.lt_one w)
    obtain ⟨h1, h2⟩ := ih hq hn
    refine ⟨h1, le_trans ?_ h2⟩
    have h3 : Real.exp (g * (n + 1 : ℕ)) = Real.exp (g * n) * Real.exp g := by
      rw [← Real.exp_add]
      push_cast
      ring_nf
    rw [h3, mul_assoc]
    exact mul_le_mul_of_nonneg_left ((pays_adopt hp hw).trans (mul_le_of_le_one_left
      (probability_pos hq T h).le (A.lt_one w).le)) (Real.exp_pos _).le

/-- **The Search Ends**: after finitely many discoveries no watcher has anything left to propose
that pays. -/
theorem search_ends (hg : 0 < g) {p : Chances O} (hp : Proper p) :
    ∃ n p', A.Finds g h n p p' ∧ Proper p' ∧ ∀ w, ¬A.Pays g h p' w := by
  have hle : ∀ {q : Chances O}, Proper q → probability q T h ≤ 1 := fun {q} hq =>
    sum_probability hq T ▸ Finset.single_le_sum (fun k _ => (probability_pos hq T k).le)
      (Finset.mem_univ h)
  have key : ∀ N : ℕ, ∀ q : Chances O, Proper q → 1 < Real.exp (g * N) * probability q T h →
      ∃ n p', A.Finds g h n q p' ∧ Proper p' ∧ ∀ w, ¬A.Pays g h p' w := fun N => by
    induction N with
    | zero =>
      intro q hq h1
      simp only [Nat.cast_zero, mul_zero, Real.exp_zero, one_mul] at h1
      exact absurd (hle hq) (not_le.mpr h1)
    | succ N ih =>
      intro q hq h1
      by_cases h2 : ∃ w, A.Pays g h q w
      · obtain ⟨w, hw⟩ := h2
        have hq' := adopt_proper hq (A.proper w q hq) (A.pos w) (A.lt_one w)
        have h3 := (pays_adopt hq hw).trans (mul_le_of_le_one_left
          (probability_pos hq' T h).le (A.lt_one w).le)
        obtain ⟨n, p', h4, h5⟩ := ih _ hq' (h1.trans_le (by
          rw [Nat.cast_succ, mul_add, mul_one, Real.exp_add, mul_assoc]
          exact mul_le_mul_of_nonneg_left h3 (Real.exp_pos _).le))
        exact ⟨n + 1, p', ⟨w, hw, h4⟩, h5⟩
      · push Not at h2
        exact ⟨0, q, rfl, hq, h2⟩
  have hP := probability_pos hp T h
  obtain ⟨N, hN⟩ := exists_nat_gt (Real.log (1 / probability p T h) / g)
  refine key N p hp ?_
  rw [div_lt_iff₀ hg, mul_comm] at hN
  have h1 := Real.exp_lt_exp.mpr hN
  rwa [Real.exp_log (one_div_pos.mpr hP), div_lt_iff₀ hP] at h1

/-- What the end of the search means: no proposal explains the past better than the prices by more
than `g` and twice its description length. If the truth is one of them, hardly anything is
missing. -/
theorem nothing_left {p : Chances O} (hp : Proper p) {w : W} (hw : ¬A.Pays g h p w) :
    Real.log (probability (A.idea w p) T h / probability p T h) ≤
      g + 2 * Real.log (1 / A.share w) := by
  have hP := probability_pos hp T h
  have hQ := probability_pos (A.proper w p hp) T h
  have hs := A.pos w
  have h1 := Real.log_le_log (mul_pos (pow_pos hs 2) hQ) (not_le.mp hw).le
  rw [Real.log_mul (pow_pos hs 2).ne' hQ.ne', Real.log_mul (Real.exp_pos g).ne' hP.ne',
    Real.log_pow, Real.log_exp] at h1
  rw [Real.log_div hQ.ne' hP.ne', one_div, Real.log_inv]
  push_cast at h1
  linarith

/-- **Conversions Stop**: if a watcher proposes the revival of `e`, then at the end of the search
the number of times that `e` has come back into favour is bounded, however long the past is. -/
theorem conversions_stop {p e : Chances O} (hp : Proper p) (he : Proper e) {w : W} {c a b : ℝ}
    (ha : 0 < a) (hab : a < b) (hidea : A.idea w p = revival p e c a b) (hw : ¬A.Pays g h p w)
    {n : ℕ} (hn : rises a b (favour p e c) T h = (n, false)) :
    n * Real.log (b / a) ≤ g + 2 * Real.log (1 / A.share w) := by
  refine le_trans ?_ (nothing_left hp hw)
  have hP := probability_pos hp T h
  have h1 := revival_wins (c := c) hp he ha hab T h
  rw [hn] at h1
  simp only [flipWealth, Bool.false_eq_true, ite_false, mul_one] at h1
  rw [← Real.log_pow, hidea]
  exact Real.log_le_log (pow_pos (div_pos (ha.trans hab) ha) n) ((le_div_iff₀ hP).mpr h1)

open Classical in
/-- **Discoveries Are Real**: each discovery uses up at least `g` of what is missing. Whatever the
true chances `r` are, if the avoidable surprise of the prices `p` is at most `x`, then `n`
discoveries are made with a chance of at most `exp (x - g * n)`. So hardly any is due to luck, even
though one searches as long as one likes. -/
theorem discoveries_le (A : Watchers O W) (g : ℝ) {r p : Chances O} (hp : Proper p) (x : ℝ)
    (n T : ℕ) :
    ∑ h ∈ Finset.univ.filter (fun h : Fin T → O =>
      probability r T h ≤ Real.exp x * probability p T h ∧ ∃ p', A.Finds g h n p p'),
      probability r T h ≤ Real.exp (x - g * n) := by
  -- The average of what all sequences of `n` proposals would give to a run.
  let V : ℕ → Chances O → (Fin T → O) → ℝ := fun n => Nat.rec (fun p h => probability p T h)
    (fun _ V p h => ∑ w, A.share w * V (adopt (A.share w) p (A.idea w p)) h) n
  have hV : ∀ n p, Proper p → (∀ h, 0 ≤ V n p h) ∧ ∑ h, V n p h ≤ 1 := fun n => by
    induction n with
    | zero => exact fun p hp => ⟨fun h => (probability_pos hp T h).le, (sum_probability hp T).le⟩
    | succ n ih =>
      intro p hp
      have h1 : ∀ w, Proper (adopt (A.share w) p (A.idea w p)) := fun w =>
        adopt_proper hp (A.proper w p hp) (A.pos w) (A.lt_one w)
      refine ⟨fun h => Finset.sum_nonneg fun w _ => mul_nonneg (A.pos w).le ((ih _ (h1 w)).1 h),
        ?_⟩
      change ∑ h, ∑ w, A.share w * V n _ h ≤ 1
      rw [Finset.sum_comm]
      simp only [← Finset.mul_sum]
      exact (Finset.sum_le_sum fun w _ => mul_le_of_le_one_right (A.pos w).le
        (ih _ (h1 w)).2).trans A.sum_le
  have hfind : ∀ (h : Fin T → O) n p p', Proper p → A.Finds g h n p p' →
      Real.exp (g * n) * probability p T h ≤ V n p h := fun h n => by
    induction n with
    | zero => simp [V]
    | succ n ih =>
      rintro p p' hp ⟨w, hw, hn⟩
      have hq : ∀ w, Proper (adopt (A.share w) p (A.idea w p)) := fun w =>
        adopt_proper hp (A.proper w p hp) (A.pos w) (A.lt_one w)
      calc Real.exp (g * (n + 1 : ℕ)) * probability p T h
          = Real.exp (g * n) * (Real.exp g * probability p T h) := by
            rw [← mul_assoc, ← Real.exp_add]
            push_cast
            ring_nf
        _ ≤ Real.exp (g * n) * (A.share w * probability (adopt (A.share w) p (A.idea w p)) T h) :=
            mul_le_mul_of_nonneg_left (pays_adopt hp hw) (Real.exp_pos _).le
        _ = A.share w * (Real.exp (g * n) *
              probability (adopt (A.share w) p (A.idea w p)) T h) := by ring
        _ ≤ A.share w * V n (adopt (A.share w) p (A.idea w p)) h :=
            mul_le_mul_of_nonneg_left (ih _ p' (hq w) hn) (A.pos w).le
        _ ≤ _ := Finset.single_le_sum
            (f := fun w => A.share w * V n (adopt (A.share w) p (A.idea w p)) h)
            (fun w _ => mul_nonneg (A.pos w).le ((hV n _ (hq w)).1 h)) (Finset.mem_univ w)
  calc _ ≤ ∑ h ∈ Finset.univ.filter (fun h : Fin T → O =>
        probability r T h ≤ Real.exp x * probability p T h ∧ ∃ p', A.Finds g h n p p'),
        Real.exp (x - g * n) * V n p h := Finset.sum_le_sum fun h hh => by
          obtain ⟨-, h1, p', h2⟩ := Finset.mem_filter.mp hh
          refine h1.trans ?_
          rw [Real.exp_sub, div_mul_eq_mul_div, mul_div_assoc]
          refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
          rw [le_div_iff₀' (Real.exp_pos _)]
          exact hfind h n p p' hp h2
    _ ≤ ∑ h, Real.exp (x - g * n) * V n p h := Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.subset_univ _) fun h _ _ => mul_nonneg (Real.exp_pos _).le ((hV n p hp).1 h)
    _ ≤ _ := by
        rw [← Finset.mul_sum]
        exact mul_le_of_le_one_right (Real.exp_pos _).le (hV n p hp).2

end Search

end Rati.Market

/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Market.Outsiders
import Rati.Market.SlowWorlds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# The Rule of Succession as an Outsider

Somebody claims to know the bias of a coin. Which outsider should they beat? `Outsiders.lean` says
what it has to be like in general. Here is the oldest one that anybody can compute. After `n`
throws with `k` heads, Laplace's rule gives the next heads the chance `(k + 1) / (n + 2)`.

* **`average_is_laplace`**: this is exactly the blend of all biases, each as likely as the other. So
  it protects against luck without any loss: whoever does not know the bias, and does whatever they
  like, is ahead by the factor `l` with a chance of at most `1 / l`, on average over all biases
  (`laplace_protects`).
* **`knows_the_coin`**: whoever does know the bias is ahead in the end with a chance as close to one
  as one likes, whatever the bias is and however large a lead is asked for. So here an outsider for
  everyday use finds everybody that the best one finds.
* **`never_before`**: but it takes time. After `n` throws nobody who always says the same chance can
  be ahead by more than `n + 1`, *whatever happens*. For the outsider learns the bias, too.
* **`fair_coin_waits`**: how long it takes depends on what one knows. Who knows that a coin is fair
  cannot be ahead by 20 before throw 628. Who knows that it always falls on heads is after 19
  (`sure_thing`).

What one can find out from the record itself is worth little as a proof of knowledge: only as much
as it cost the outsider to find it out.

## What was known

That Laplace's rule is the average over all biases is due to Bayes and Laplace. The lead
`(n + 1) * choose n k * p ^ k * (1 - p) ^ (n - k)` is a well known Bayes factor, and in the
direction from the outsider to the expert it gives the confidence bounds of Robbins that hold at all
times. We use them in the other direction.
-/

namespace Rati.Market

open scoped BigOperators
open Convexity Set

/-! ## §1. Two rules for a coin -/

/-- The chance `p` for heads, if `p` is one. -/
noncomputable def heads (p : ℝ) : StdSimplex ℝ Bool := mix p (.single false) (.single true)

theorem heads_true {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) : (heads p).weights true = p := by
  simp [heads, mix_apply, cut_of_mem hp.1 hp.2]

theorem heads_false {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) : (heads p).weights false = 1 - p := by
  rw [weights_false, heads_true hp]

/-- The coin has the bias `p`, and somebody knows it. -/
noncomputable def tossing (p : ℝ) : World Bool := fun _ => heads p

/-- **Laplace's rule**: one success and one failure more than there were. -/
noncomputable def laplace : World Bool := fun h =>
  heads (((h.count true : ℝ) + 1) / ((h.length : ℝ) + 2))

theorem count_le (h : List Bool) : h.count true ≤ h.length := List.count_le_length

theorem laplace_mem (h : List Bool) :
    ((h.count true : ℝ) + 1) / ((h.length : ℝ) + 2) ∈ Icc (0 : ℝ) 1 := by
  have h1 : (h.count true : ℝ) ≤ h.length := by exact_mod_cast count_le h
  exact ⟨by positivity, (div_le_one (by positivity)).mpr (by linarith)⟩

theorem chance_tossing {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) (h : List Bool) :
    chance (tossing p) h = p ^ h.count true * (1 - p) ^ (h.length - h.count true) := by
  have h1 := List.count_true_add_count_false h
  have h2 : chance (tossing p) h = _ := chance_const_bool (heads p) h
  rw [h2, heads_true hp, heads_false hp, show h.length - h.count true = h.count false by omega]

/-- What Laplace's rule thinks of a row of throws: all numbers of heads are equally likely, and so
are all rows with the same number. -/
theorem chance_laplace : ∀ h : List Bool,
    chance laplace h * (((h.length : ℝ) + 1) * (h.length.choose (h.count true) : ℝ)) = 1
  | [] => by simp [chance]
  | true :: h => by
    have h1 := chance_laplace h
    have h2 : ((h.length : ℝ) + 1) * (h.length.choose (h.count true) : ℝ) =
        ((h.length + 1).choose (h.count true + 1) : ℝ) * ((h.count true : ℝ) + 1) := by
      exact_mod_cast Nat.add_one_mul_choose_eq h.length (h.count true)
    rw [chance, laplace, heads_true (laplace_mem h), List.length_cons, List.count_cons_self]
    push_cast
    rw [h2] at h1
    refine Eq.trans ?_ h1
    field_simp
    ring
  | false :: h => by
    have h1 := chance_laplace h
    have h3 := count_le h
    have h2 : ((h.length : ℝ) + 1) * (h.length.choose (h.count true) : ℝ) =
        ((h.length + 1).choose (h.count true) : ℝ) * ((h.length : ℝ) + 1 - h.count true) := by
      have h4 := Nat.choose_mul_succ_eq h.length (h.count true)
      have h5 : ((h.length + 1 - h.count true : ℕ) : ℝ) = (h.length : ℝ) + 1 - h.count true := by
        rw [Nat.cast_sub (by omega)]
        push_cast
        ring
      rw [← h5, mul_comm]
      exact_mod_cast h4
    rw [chance, laplace, heads_false (laplace_mem h), List.length_cons,
      List.count_cons_of_ne (by decide)]
    push_cast
    rw [h2] at h1
    refine Eq.trans ?_ h1
    field_simp
    ring

theorem chance_laplace_pos (h : List Bool) : 0 < chance laplace h := by
  refine (chance_nonneg laplace h).lt_of_ne' fun h0 => ?_
  have h1 := chance_laplace h
  rw [h0, zero_mul] at h1
  exact zero_ne_one h1

/-- How far somebody is ahead who always says `p`. -/
theorem lead_over_laplace {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) (h : List Bool) :
    chance (tossing p) h = ((h.length : ℝ) + 1) * ((h.length.choose (h.count true) : ℝ) *
      (p ^ h.count true * (1 - p) ^ (h.length - h.count true))) * chance laplace h := by
  rw [chance_tossing hp]
  linear_combination (-(p ^ h.count true * (1 - p) ^ (h.length - h.count true))) * chance_laplace h

/-! ## §2. Whoever does not know the bias -/

section Luck

/-- The average of `F` depends on the world only by the chances of what may happen. -/
theorem exists_along {O : Type*} [Fintype O] (say : Record O → StdSimplex ℝ (StdSimplex ℝ O))
    (F : Record O → ℝ) : ∀ n, ∃ G : Record O → List O → ℝ, ∀ (W : World O) (r : Record O),
      met W say F n r = overall n fun g => chance (remains W (r.map Prod.snd)) g * G r g
  | 0 => ⟨fun r _ => F r, fun W r => (one_mul _).symm⟩
  | n + 1 => by
    obtain ⟨G, hG⟩ := exists_along say F n
    refine ⟨fun r g => match g.getLast? with
      | none => 0
      | some o => expected (say r) fun p => G ((p, o) :: r) g.dropLast, fun W r => ?_⟩
    rw [overall_first, met]
    simp only [List.getLast?_append, List.getLast?_singleton, Option.some_or,
      List.dropLast_concat]
    have h1 : ∀ o, remains (remains W (r.map Prod.snd)) [o] = remains W (o :: r.map Prod.snd) :=
      fun o => funext fun g => by
        simp only [remains, List.append_assoc, List.singleton_append]
    have h2 : ∀ o g, chance (remains W (r.map Prod.snd)) (g ++ [o]) =
        (W (r.map Prod.snd)).weights o * chance (remains W (o :: r.map Prod.snd)) g := fun o g => by
      rw [chance_append, h1]
      congr 1
      exact one_mul _
    simp only [h2, hG, List.map_cons, expected_eq_sum (W _)]
    rw [expected_sum]
    refine Finset.sum_congr rfl fun o _ => ?_
    rw [expected_mul, ← overall_expected, ← overall_mul_left]
    refine overall_congr fun g _ => ?_
    rw [expected_mul, mul_assoc]

/-- The average of the chance of `k` heads and `m` tails over all biases. -/
theorem integral_heads_tails : ∀ m k : ℕ,
    (∫ p in (0 : ℝ)..1, p ^ k * (1 - p) ^ m) * (((k + m : ℕ) : ℝ) + 1) * ((k + m).choose k : ℝ) = 1
  | 0, k => by
    simp only [pow_zero, mul_one, integral_pow, Nat.add_zero, Nat.choose_self, Nat.cast_one]
    field_simp
    simp
  | m + 1, k => by
    have ih := integral_heads_tails m (k + 1)
    -- Integrate by parts.
    have h1 : ((k : ℝ) + 1) * (∫ p in (0 : ℝ)..1, p ^ k * (1 - p) ^ (m + 1)) =
        ((m : ℝ) + 1) * ∫ p in (0 : ℝ)..1, p ^ (k + 1) * (1 - p) ^ m := by
      have h2 : ∀ p ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun p : ℝ => p ^ (k + 1) * (1 - p) ^ (m + 1))
          (((k : ℝ) + 1) * (p ^ k * (1 - p) ^ (m + 1)) -
            ((m : ℝ) + 1) * (p ^ (k + 1) * (1 - p) ^ m)) p := fun p _ => by
        have h3 := ((hasDerivAt_id p).pow (k + 1)).mul
          (((hasDerivAt_id p).const_sub 1).pow (m + 1))
        refine h3.congr_deriv ?_
        simp only [id, Pi.pow_apply, Nat.add_sub_cancel]
        push_cast
        ring
      have h4 := intervalIntegral.integral_eq_sub_of_hasDerivAt h2
        (by apply Continuous.intervalIntegrable; fun_prop)
      rw [intervalIntegral.integral_sub (by apply Continuous.intervalIntegrable; fun_prop)
        (by apply Continuous.intervalIntegrable; fun_prop), intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul] at h4
      simp at h4
      linarith
    have h5 : ((k + (m + 1)).choose (k + 1) : ℝ) * ((k : ℝ) + 1) =
        ((k + (m + 1)).choose k : ℝ) * ((m : ℝ) + 1) := by
      have h6 := Nat.choose_succ_right_eq (k + (m + 1)) k
      rw [show k + (m + 1) - k = m + 1 by omega] at h6
      exact_mod_cast h6
    rw [show k + 1 + m = k + (m + 1) by ring] at ih
    have h7 : ((k : ℝ) + 1) ≠ 0 := by positivity
    have h8 : ((m : ℝ) + 1) ≠ 0 := by positivity
    have h9 : (∫ p in (0 : ℝ)..1, p ^ k * (1 - p) ^ (m + 1)) * ((k + (m + 1)).choose k : ℝ) =
        (∫ p in (0 : ℝ)..1, p ^ (k + 1) * (1 - p) ^ m) * ((k + (m + 1)).choose (k + 1) : ℝ) := by
      refine mul_left_cancel₀ (mul_ne_zero h7 h8) ?_
      linear_combination ((m : ℝ) + 1) * ((k + (m + 1)).choose k : ℝ) * h1 -
        ((m : ℝ) + 1) * (∫ p in (0 : ℝ)..1, p ^ (k + 1) * (1 - p) ^ m) * h5
    refine Eq.trans ?_ ih
    linear_combination (((k + (m + 1) : ℕ) : ℝ) + 1) * h9

/-- **Laplace's Rule Is the Blend of All Biases**: to draw the bias at the start, every one as
likely as the other, and then to throw the coin, is the same as if the chances were always those of
Laplace's rule, for everything that somebody may say. -/
theorem average_is_laplace (say : Record Bool → StdSimplex ℝ (StdSimplex ℝ Bool))
    (F : Record Bool → ℝ) (n : ℕ) :
    ∫ p in (0 : ℝ)..1, met (tossing p) say F n [] = met laplace say F n [] := by
  obtain ⟨G, hG⟩ := exists_along say F n
  have h0 : ∀ W : World Bool, met W say F n [] = ∑ v : List.Vector Bool n,
      chance W v.1 * G [] v.1 := fun W => by
    have h1 : remains W [] = W := funext fun g => by rw [remains, List.append_nil]
    rw [hG, List.map_nil, h1, sum_vector n fun g => chance W g * G [] g]
  have h1 : ∫ p in (0 : ℝ)..1, met (tossing p) say F n [] =
      ∫ p in (0 : ℝ)..1, ∑ v : List.Vector Bool n,
        p ^ v.1.count true * (1 - p) ^ (v.1.length - v.1.count true) * G [] v.1 :=
    intervalIntegral.integral_congr fun p hp => by
      rw [uIcc_of_le zero_le_one] at hp
      rw [h0]
      exact Finset.sum_congr rfl fun v _ => by rw [chance_tossing hp]
  rw [h1, h0, intervalIntegral.integral_finsetSum fun v _ => by
    apply Continuous.intervalIntegrable
    fun_prop]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [intervalIntegral.integral_mul_const]
  congr 1
  have h2 := integral_heads_tails (v.1.length - v.1.count true) (v.1.count true)
  rw [show v.1.count true + (v.1.length - v.1.count true) = v.1.length by
    have := count_le v.1
    omega, mul_assoc] at h2
  exact mul_right_cancel₀ (right_ne_zero_of_mul_eq_one h2) (h2.trans (chance_laplace v.1).symm)

/-- **No Luck Against Laplace**: whoever does not know the bias is ahead of Laplace's rule by the
factor `l` with a chance of at most `1 / l`, on average over all biases. This is so whatever they
say, however they use what has happened so far, and for the whole time. -/
theorem laplace_protects {l : ℝ} (hl : 0 < l)
    (say : Record Bool → StdSimplex ℝ (StdSimplex ℝ Bool)) (n : ℕ) :
    1 - 1 / l ≤ ∫ p in (0 : ℝ)..1, met (tossing p) say (unproven l laplace) n [] := by
  rw [average_is_laplace]
  exact le_met_unproven hl laplace say n

end Luck

/-! ## §3. Whoever knows the bias -/

section Knowing

theorem choose_mul_le_one {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) {n k : ℕ} (hk : k ≤ n) :
    (n.choose k : ℝ) * (p ^ k * (1 - p) ^ (n - k)) ≤ 1 := by
  have h1 := add_pow p (1 - p) n
  rw [show p + (1 - p) = 1 by ring, one_pow] at h1
  have h2 : 0 ≤ 1 - p := sub_nonneg.mpr hp.2
  have h3 := hp.1
  refine le_of_le_of_eq ?_ h1.symm
  exact (le_of_eq (by ring)).trans (Finset.single_le_sum
    (f := fun k => p ^ k * (1 - p) ^ (n - k) * (n.choose k : ℝ)) (fun _ _ => by positivity)
    (Finset.mem_range.mpr (by omega)))

/-- **Nobody Before That**: whoever always says the same chance for heads is not ahead of Laplace's
rule by the factor `l` as long as there were at most `l - 1` throws, whatever they showed. -/
theorem never_before {p l : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) {h : List Bool}
    (hl : (h.length : ℝ) + 1 < l) : ¬ Ahead l laplace (told (tossing p) h) := by
  refine not_ahead_of_le hl (N := h.length) (fun g hg => ?_) h le_rfl
  rw [lead_over_laplace hp]
  have h1 : (g.length : ℝ) ≤ h.length := by exact_mod_cast hg
  refine mul_le_mul_of_nonneg_right ?_ (chance_nonneg _ _)
  calc _ ≤ ((g.length : ℝ) + 1) * 1 :=
        mul_le_mul_of_nonneg_left (choose_mul_le_one hp (count_le g)) (by positivity)
    _ ≤ _ := by linarith

/-- But whoever is sure of heads, and is right, is ahead by `n + 1` after `n` throws. -/
theorem sure_thing (n : ℕ) :
    Ahead ((n : ℝ) + 1) laplace (told (tossing 1) (List.replicate n true)) := by
  have h1 := lead_over_laplace (p := 1) ⟨zero_le_one, le_rfl⟩ (List.replicate n true)
  have h2 := chance_laplace_pos (List.replicate n true)
  rw [List.length_replicate, List.count_replicate_self, Nat.choose_self, Nat.sub_self, one_pow,
    pow_zero, Nat.cast_one, mul_one, mul_one, mul_one] at h1
  exact ahead_of_lead (by rw [h1]; positivity) h1.ge

/-- How far one can be ahead at most with a fair coin, after `2 * m` throws. -/
@[irreducible] noncomputable def fairLead (m : ℕ) : ℝ := (2 * m + 1) * (m.centralBinom : ℝ) / 4 ^ m

theorem fairLead_mono : Monotone fairLead := monotone_nat_of_le_succ fun m => by
  have h1 : ((m : ℝ) + 1) * ((m + 1).centralBinom : ℝ) =
      2 * (2 * m + 1) * (m.centralBinom : ℝ) := by
    exact_mod_cast Nat.succ_mul_centralBinom_succ m
  have h2 : ((m + 1).centralBinom : ℝ) = 2 * (2 * m + 1) * (m.centralBinom : ℝ) / (m + 1) := by
    rw [eq_div_iff (by positivity), mul_comm, h1]
  have h3 : fairLead (m + 1) = fairLead m * ((2 * m + 3) / (2 * m + 2)) := by
    unfold fairLead
    rw [h2, pow_succ]
    push_cast
    field_simp
    ring
  have h4 : 0 ≤ fairLead m := by unfold fairLead; positivity
  rw [h3]
  exact le_mul_of_one_le_right h4 ((one_le_div (by positivity)).mpr (by linarith))

theorem fair_lead_le (n k : ℕ) :
    ((n : ℝ) + 1) * ((n.choose k : ℝ) * (1 / 2) ^ n) ≤ fairLead (n / 2) := by
  have h1 : (n.choose k : ℝ) ≤ (n.choose (n / 2) : ℝ) := by exact_mod_cast Nat.choose_le_middle k n
  refine le_trans (b := ((n : ℝ) + 1) * ((n.choose (n / 2) : ℝ) * (1 / 2) ^ n)) (by gcongr)
    (le_of_eq ?_)
  rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
  · rw [Nat.mul_div_cancel_left m two_pos, fairLead, Nat.centralBinom, pow_mul]
    push_cast
    rw [show ((1 : ℝ) / 2) ^ 2 = 4⁻¹ by norm_num, inv_pow]
    ring
  · rw [show (2 * m + 1) / 2 = m by omega, fairLead, Nat.centralBinom]
    have h2 : ((2 * m + 1).choose m : ℝ) * ((m : ℝ) + 1) =
        ((2 * m).choose m : ℝ) * (2 * m + 1) := by
      have h3 := Nat.choose_mul_succ_eq (2 * m) m
      rw [show 2 * m + 1 - m = m + 1 by omega] at h3
      exact_mod_cast h3.symm
    rw [pow_succ, pow_mul, show ((1 : ℝ) / 2) ^ 2 = 4⁻¹ by norm_num, inv_pow]
    push_cast
    linear_combination (4 ^ m)⁻¹ * h2

theorem chance_fair (h : List Bool) : chance (tossing (1 / 2)) h = ((h.length : ℝ) + 1) *
    ((h.length.choose (h.count true) : ℝ) * (1 / 2) ^ h.length) * chance laplace h := by
  rw [lead_over_laplace ⟨by norm_num, by norm_num⟩, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num,
    ← pow_add, Nat.add_sub_cancel' (count_le h)]

theorem fairLead_lt_iff {m l : ℕ} :
    fairLead m < l ↔ (2 * m + 1) * m.centralBinom < l * 4 ^ m := by
  rw [fairLead, div_lt_iff₀ (by positivity)]
  exact_mod_cast Iff.rfl

theorem ahead_at_fairLead (m : ℕ) : Ahead (fairLead m) laplace
    (told (tossing (1 / 2)) (List.replicate m true ++ List.replicate m false)) := by
  set h := List.replicate m true ++ List.replicate m false with hdef
  have h1 : h.length = 2 * m := by simp [hdef, two_mul]
  have h2 : h.count true = m := by simp [hdef, List.count_replicate]
  have h3 := chance_fair h
  have h4 : 0 < fairLead m := by
    have := Nat.centralBinom_pos m
    unfold fairLead
    positivity
  rw [h1, h2, pow_mul, show ((1 : ℝ) / 2) ^ 2 = 4⁻¹ by norm_num, inv_pow,
    ← Nat.centralBinom_eq_two_mul_choose] at h3
  have h5 : chance (tossing (1 / 2)) h = fairLead m * chance laplace h := by
    rw [h3, fairLead]
    push_cast
    ring
  exact ahead_of_lead (h5 ▸ mul_pos h4 (chance_laplace_pos h)) h5.ge

theorem centralBinom_eq (m : ℕ) :
    m.centralBinom = (2 * m).factorial / (m.factorial * m.factorial) := by
  rw [Nat.centralBinom_eq_two_mul_choose, Nat.choose_eq_factorial_div_factorial (by omega),
    show 2 * m - m = m by omega]

/-- Whoever always says that heads and tails are equally likely is not ahead of Laplace's rule by
more than `fairLead m` within `2 * m + 1` throws. -/
theorem fair_not_ahead {m : ℕ} {l : ℝ} (hl : fairLead m < l) {h : List Bool}
    (hh : h.length < 2 * (m + 1)) : ¬ Ahead l laplace (told (tossing (1 / 2)) h) := by
  refine not_ahead_of_le hl (N := h.length) (fun g hg => ?_) h le_rfl
  rw [chance_fair]
  exact mul_le_mul_of_nonneg_right ((fair_lead_le _ _).trans (fairLead_mono (by omega)))
    (chance_nonneg _ _)

theorem fairLead_lt_twenty : fairLead 313 < (20 : ℕ) := by
  rw [fairLead_lt_iff, centralBinom_eq]
  decide +kernel

/-- **How Long a Fair Coin Waits**: whoever always says that heads and tails are equally likely is
never ahead of Laplace's rule by 20 before throw 628, whatever they show. -/
theorem fair_coin_waits {h : List Bool} (hh : h.length < 628) :
    ¬ Ahead 20 laplace (told (tossing (1 / 2)) h) := by
  have h1 : ((20 : ℕ) : ℝ) = 20 := by norm_num
  have h2 := fairLead_lt_twenty
  rw [h1] at h2
  refine fair_not_ahead h2 ?_
  omega

/-- And after 628 throws they are, if heads came just as often as tails (`ahead_at_fairLead`). -/
theorem fair_coin_shows : (20 : ℕ) ≤ fairLead 314 := by
  rw [← not_lt, fairLead_lt_iff, centralBinom_eq]
  decide +kernel

/-- **All Numbers of Heads Are Equally Likely** for Laplace's rule. -/
theorem laplace_uniform (g : ℕ → ℝ) : ∀ n : ℕ,
    ((n : ℝ) + 1) * (overall n fun h => chance laplace h * g (h.count true)) =
      ∑ k ∈ Finset.range (n + 1), g k
  | 0 => by simp [overall, chance]
  | n + 1 => by
    have h1 : (overall (n + 1) fun h => chance laplace h * g (h.count true)) =
        overall n fun h => chance laplace h *
          ((((h.count true : ℕ) : ℝ) + 1) * g (h.count true + 1) +
            ((n : ℝ) + 1 - (h.count true : ℕ)) * g (h.count true)) * (1 / ((n : ℝ) + 2)) := by
      refine overall_congr (n := n) fun h hh => ?_
      rw [Fintype.sum_bool]
      beta_reduce
      rw [chance, chance, laplace, heads_true (laplace_mem h),
        heads_false (laplace_mem h), List.count_cons_self, List.count_cons_of_ne (by decide), hh]
      field_simp
      ring
    have h2 := laplace_uniform (fun k => ((k : ℝ) + 1) * g (k + 1) + ((n : ℝ) + 1 - k) * g k) n
    have h3 : ∑ k ∈ Finset.range (n + 1), (((k : ℝ) + 1) * g (k + 1) + ((n : ℝ) + 1 - k) * g k) =
        ((n : ℝ) + 1) * ∑ k ∈ Finset.range (n + 2), g k := by
      have h4 := Finset.sum_range_succ' (fun k : ℕ => (k : ℝ) * g k) (n + 1)
      have h5 := Finset.sum_range_succ (fun k : ℕ => ((n : ℝ) + 1 - k) * g k) (n + 1)
      push_cast at h4 h5
      rw [zero_mul, add_zero] at h4
      rw [sub_self, zero_mul, add_zero] at h5
      rw [Finset.sum_add_distrib, ← h4, ← h5, ← Finset.sum_add_distrib, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by ring
    rw [h3] at h2
    have h6 := mul_left_cancel₀ (show (n : ℝ) + 1 ≠ 0 by positivity) h2
    have h7 := overall_mul_left n (1 / ((n : ℝ) + 2)) fun h => chance laplace h *
      ((((h.count true : ℕ) : ℝ) + 1) * g (h.count true + 1) +
        ((n : ℝ) + 1 - (h.count true : ℕ)) * g (h.count true))
    rw [h1, ← h6]
    simp only [mul_comm _ (1 / ((n : ℝ) + 2))]
    rw [h7]
    push_cast
    field_simp
    ring

/-- How much the number of heads varies. -/
theorem overall_variance {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) : ∀ n : ℕ,
    (overall n fun h => chance (tossing p) h * ((h.count true : ℝ) - n * p)) = 0 ∧
      (overall n fun h => chance (tossing p) h * ((h.count true : ℝ) - n * p) ^ 2) =
        n * (p * (1 - p))
  | 0 => by simp [overall, chance]
  | n + 1 => by
    obtain ⟨h1, h2⟩ := overall_variance hp n
    have h3 := overall_chance (tossing p) n
    constructor
    · refine (overall_congr (n := n) fun h _ => ?_).trans h1
      rw [Fintype.sum_bool]
      beta_reduce
      rw [chance, chance, tossing, heads_true hp, heads_false hp, List.count_cons_self,
        List.count_cons_of_ne (by decide)]
      push_cast
      ring
    · have h4 : (overall (n + 1) fun h => chance (tossing p) h *
          ((h.count true : ℝ) - (n + 1 : ℕ) * p) ^ 2) = overall n fun h =>
          chance (tossing p) h * ((h.count true : ℝ) - n * p) ^ 2 +
            p * (1 - p) * chance (tossing p) h := by
        refine overall_congr (n := n) fun h _ => ?_
        rw [Fintype.sum_bool]
        beta_reduce
        rw [chance, chance, tossing, heads_true hp, heads_false hp,
          List.count_cons_self, List.count_cons_of_ne (by decide)]
        push_cast
        ring
      rw [h4, overall_add, h2, overall_mul_left, h3]
      push_cast
      ring

theorem card_near_le (a : ℝ) {r : ℝ} (hr : 0 ≤ r) (ha : 0 ≤ a) (n : ℕ) :
    ((({k ∈ Finset.range n | |((k : ℕ) : ℝ) - a| < r} : Finset ℕ).card : ℕ) : ℝ) ≤
      2 * r + 1 := by
  have h1 : ({k ∈ Finset.range n | |((k : ℕ) : ℝ) - a| < r} : Finset ℕ) ⊆
      Finset.Icc ⌈a - r⌉₊ ⌊a + r⌋₊ := fun k hk => by
    have h2 := abs_lt.mp (Finset.mem_filter.mp hk).2
    exact Finset.mem_Icc.mpr ⟨Nat.ceil_le.mpr (by linarith), Nat.le_floor (by linarith)⟩
  have h2 : ((({k ∈ Finset.range n | |((k : ℕ) : ℝ) - a| < r} : Finset ℕ).card : ℕ) : ℝ) ≤
      (⌊a + r⌋₊ + 1 - ⌈a - r⌉₊ : ℕ) := by
    rw [← Nat.card_Icc]
    exact_mod_cast Finset.card_le_card h1
  have h3 := Nat.le_ceil (a - r)
  have h4 := Nat.floor_le (add_nonneg ha hr)
  refine h2.trans ?_
  rcases le_total ⌈a - r⌉₊ (⌊a + r⌋₊ + 1) with h5 | h5
  · rw [Nat.cast_sub h5]
    push_cast
    linarith
  · rw [Nat.sub_eq_zero_of_le h5]
    push_cast
    linarith

/-- Whoever knows the bias is rarely missed after many throws. For the number of heads is nearly
always close to what they expect, and for the outsider that would be a strange accident. -/
theorem honest_laplace_le {p l r : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) (hl : 0 < l) (hr : 0 < r) (n : ℕ) :
    honest (tossing p) (unproven l laplace) n [] ≤
      n * (p * (1 - p)) / r ^ 2 + l * ((2 * r + 1) / (n + 1)) := by
  classical
  let g : ℕ → ℝ := fun k => if |(k : ℝ) - n * p| < r then 1 else 0
  have h1 := laplace_uniform g n
  have h2 : ∑ k ∈ Finset.range (n + 1), g k ≤ 2 * r + 1 := by
    rw [Finset.sum_boole]
    exact card_near_le _ hr.le (mul_nonneg (Nat.cast_nonneg n) hp.1) _
  have h3 : (overall n fun h => chance laplace h * g (h.count true)) ≤ (2 * r + 1) / (n + 1) := by
    rw [le_div_iff₀ (by positivity), mul_comm, h1]
    exact h2
  have h4 : (1 / r ^ 2) * (overall n fun h => chance (tossing p) h *
      ((h.count true : ℝ) - n * p) ^ 2) = n * (p * (1 - p)) / r ^ 2 := by
    rw [(overall_variance hp n).2]
    ring
  rw [honest_eq, ← h4, ← overall_mul_left]
  refine le_trans ?_ (add_le_add_right (mul_le_mul_of_nonneg_left h3 hl.le) _)
  rw [← overall_mul_left, ← overall_add]
  refine overall_mono fun h _ => ?_
  have h5 := chance_nonneg (tossing p) h
  have h6 := chance_nonneg laplace h
  have h7 : 0 ≤ 1 / r ^ 2 * (chance (tossing p) h * ((h.count true : ℝ) - n * p) ^ 2) := by
    positivity
  have h8 : 0 ≤ g (h.count true) := by
    simp only [g]
    split_ifs <;> norm_num
  unfold unproven
  by_cases h9 : Ahead l laplace (told (tossing p) h)
  · rw [ite_eq_left h9, mul_zero]
    exact add_nonneg h7 (by positivity)
  · rw [ite_eq_right h9, mul_one]
    by_cases h10 : |(h.count true : ℝ) - n * p| < r
    · have h11 : g (h.count true) = 1 := ite_eq_left h10
      rw [h11, mul_one]
      linarith [le_of_not_ahead hl h9]
    · have h11 : r ^ 2 ≤ ((h.count true : ℝ) - n * p) ^ 2 := by
        rw [← sq_abs ((h.count true : ℝ) - n * p)]
        exact pow_le_pow_left₀ hr.le (not_lt.mp h10) 2
      have h12 : chance (tossing p) h ≤
          1 / r ^ 2 * (chance (tossing p) h * ((h.count true : ℝ) - n * p) ^ 2) := by
        rw [one_div_mul_eq_div, le_div_iff₀ (by positivity)]
        exact mul_le_mul_of_nonneg_left h11 h5
      linarith [mul_nonneg hl.le (mul_nonneg h6 h8)]

open Filter Topology in
/-- **Whoever Knows the Coin Is Found**: for every bias and every lead that one may ask for, whoever
knows the bias is ahead of Laplace's rule in the end, with a chance as close to one as one likes. -/
theorem knows_the_coin {p l : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) (hl : 0 < l) :
    Tendsto (fun n => honest (tossing p) (unproven l laplace) n []) atTop (𝓝 0) := by
  classical
  have hmem : ∀ n, 0 ≤ honest (tossing p) (unproven l laplace) n [] := fun n => by
    rw [honest_eq, ← overall_eq_zero (n := n) (f := fun _ : List Bool => (0 : ℝ)) fun _ _ => rfl]
    refine overall_mono fun h _ => mul_nonneg (chance_nonneg _ _) ?_
    unfold unproven
    split_ifs <;> norm_num
  refine Metric.tendsto_atTop.mpr fun ε hε => ?_
  set δ := ε / (4 * l) with hδ
  have hδ0 : 0 < δ := by positivity
  have h1 : Tendsto (fun n : ℕ => (1 / δ ^ 2 + l) * (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
    have h2 := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ).const_mul (1 / δ ^ 2 + l)
    rwa [mul_zero] at h2
  obtain ⟨N, hN⟩ := eventually_atTop.mp (h1.eventually_lt_const (show 0 < ε / 2 by positivity))
  refine ⟨N, fun n hn => ?_⟩
  rw [Real.dist_0_eq_abs, abs_of_nonneg (hmem n)]
  have h0 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  refine (honest_laplace_le hp hl (show 0 < δ * (n + 1) by positivity) n).trans_lt ?_
  have h2 : (n : ℝ) * (p * (1 - p)) / (δ * (n + 1)) ^ 2 ≤ 1 / δ ^ 2 * (1 / ((n : ℝ) + 1)) := by
    have h3 : p * (1 - p) ≤ 1 := by nlinarith [hp.1, hp.2]
    have h4 : 0 ≤ p * (1 - p) := mul_nonneg hp.1 (sub_nonneg.mpr hp.2)
    rw [div_le_iff₀ (by positivity)]
    have h5 : 1 / δ ^ 2 * (1 / ((n : ℝ) + 1)) * (δ * (n + 1)) ^ 2 = (n : ℝ) + 1 := by field_simp
    rw [h5]
    nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have h3 : l * ((2 * (δ * (n + 1)) + 1) / (n + 1)) = ε / 2 + l * (1 / ((n : ℝ) + 1)) := by
    rw [hδ]
    field_simp
    ring
  rw [h3]
  linarith [hN n hn]

end Knowing

end Rati.Market

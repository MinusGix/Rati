/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Bool.Count
import Rati.Market.ChangingWorlds

/-!
# Worlds That Change Slowly

If the chances respond to what happened in any way, no record shows who knows the world. If they
never change, everything shows in the end. What if they may respond, but only slowly? Here a world
is **slow** if from one round to the next the chance of an event changes by at most `ε`. It
**drifts** if besides the chances do not respond to what happens.

Somebody who does not know the world learns, and a belief that learns looks like a world that
responds (`exists_learner`). So ignorance is hidden as long as the world is allowed to move as fast
as beliefs do. But beliefs must sometimes jump: what one holds for nearly impossible happens, and
then one is nearly certain of it. A speed limit forbids just that.

* **`slow_shows`**: for *every* speed limit `ε < 1` everything shows in the end. There is no speed
  at which worlds begin to hide, except that of having no limit at all (`no_limit_shows_nothing`).
* **`canShow_slow_le`**: but it takes longer and longer. After `n + 1` rounds a record shows at most
  `1 - ε ^ n`. So nothing much can be seen before about `1 / (1 - ε)` rounds.
* **`unknown_limit_shows_nothing`**: so one has to know the limit, and not only that there is one.
* **`slow_rate_three`**: if there are three outcomes or more, then a fixed multiple of this time is
  enough. So what counts is the number of rounds times the room `1 - ε` that the limit leaves.
* **`canShow_slow_bool_le`**, **`slow_rate_two`**: with only two outcomes it takes about
  `1 / (1 - ε) ^ 2` rounds, which is much longer.
* **`drift_shows`**, **`drift_rate`**: worlds that drift show everything in the end at every speed,
  and if they may change by a half or more in each round, then a fixed number of rounds is enough.
* **`change_helps`**: this is even sooner than for a law that never changes. Who does not know a law
  that stays can learn it, and soon differs little from somebody who knew it all along
  (`canShow_unchanging_le`). Who does not know a law that keeps changing is never done.

Why is it harder with yes and no? To change one's mind by nearly everything takes news. If there are
only two outcomes, then only an outcome that was thought unlikely can raise one's belief in it by
more than the world itself moves (`learner_up`, `learner_down`). With a third one, an ordinary
outcome can be a sign of something else that was thought nearly impossible.

## What is not covered

The constants are far from best, and for small `ε` the bounds say little: there beliefs are much
faster than the world, and the question is how finely one can know a law while it moves. From the
theory of learning drifting laws (Bartlett, Helmbold and Long, Barve and Long) one expects errors of
about the third root of `ε`. And a limit on the speed is only one way for a world to be steady.
-/

namespace Rati.Market

open scoped BigOperators
open Convexity Set

/-! ## §1. Moving from one law to another -/

section Mix

variable {O : Type*} [Fintype O]

/-- `s`, cut to lie between `0` and `1`. -/
noncomputable def cut (s : ℝ) : ℝ := max 0 (min s 1)

theorem cut_nonneg (s : ℝ) : 0 ≤ cut s := le_max_left _ _

theorem cut_le_one (s : ℝ) : cut s ≤ 1 := max_le zero_le_one (min_le_right _ _)

theorem cut_of_mem {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) : cut s = s := by
  rw [cut, min_eq_left h1, max_eq_right h0]

theorem cut_of_one_le {s : ℝ} (h1 : 1 ≤ s) : cut s = 1 := by
  rw [cut, min_eq_right h1, max_eq_right zero_le_one]

theorem abs_cut_sub_le (s t : ℝ) : |cut s - cut t| ≤ |s - t| := by
  have h : ∀ s t, s ≤ t → |cut s - cut t| ≤ |s - t| := fun s t hst => by
    have h1 : cut s ≤ cut t := max_le_max le_rfl (min_le_min_right _ hst)
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h1), abs_sub_comm s t,
      abs_of_nonneg (sub_nonneg.mpr hst)]
    unfold cut
    rcases le_total s 1 with a | a <;> rcases le_total t 1 with b | b <;>
      rcases le_total 0 s with c | c <;> rcases le_total 0 t with d | d <;>
      simp only [min_eq_left, min_eq_right, max_eq_left, max_eq_right, zero_le_one, a, b, c, d] <;>
      linarith
  rcases le_total s t with hst | hst
  · exact h s t hst
  · rw [abs_sub_comm, abs_sub_comm s t]
    exact h t s hst

/-- The law that lies between `P` and `Q`, the share `s` of the way from `P`. -/
noncomputable def mix (s : ℝ) (P Q : StdSimplex ℝ O) : StdSimplex ℝ O where
  weights := Finsupp.equivFunOnFinite.symm fun o =>
    (1 - cut s) * P.weights o + cut s * Q.weights o
  nonneg o := add_nonneg (mul_nonneg (sub_nonneg.mpr (cut_le_one s)) (P.weights_nonneg o))
    (mul_nonneg (cut_nonneg s) (Q.weights_nonneg o))
  total := by
    rw [Finsupp.sum_fintype _ _ fun _ => rfl]
    change ∑ o, ((1 - cut s) * P.weights o + cut s * Q.weights o) = 1
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, P.total_of_fintype,
      Q.total_of_fintype]
    ring

theorem mix_apply (s : ℝ) (P Q : StdSimplex ℝ O) (o : O) :
    (mix s P Q).weights o = (1 - cut s) * P.weights o + cut s * Q.weights o := rfl

theorem mix_zero (P Q : StdSimplex ℝ O) : mix 0 P Q = P :=
  StdSimplex.ext (Finsupp.ext fun o => by
    rw [mix_apply, cut_of_mem le_rfl zero_le_one]; ring)

theorem mix_of_one_le {s : ℝ} (hs : 1 ≤ s) (P Q : StdSimplex ℝ O) : mix s P Q = Q :=
  StdSimplex.ext (Finsupp.ext fun o => by rw [mix_apply, cut_of_one_le hs]; ring)

/-- To go a share of the way from one law to another does not take one further than this share. -/
theorem apart_mix_le (s t : ℝ) (P Q : StdSimplex ℝ O) :
    apart (mix s P Q) (mix t P Q) ≤ |s - t| := by
  refine le_trans ?_ (abs_cut_sub_le s t)
  have h1 : ∀ c : ℝ, 0 ≤ c → ∀ P Q : StdSimplex ℝ O,
      ∑ o, max (c * (P.weights o - Q.weights o)) 0 ≤ c := fun c hc P Q => by
    calc _ = c * apart P Q := by
          rw [apart, Finset.mul_sum]
          exact Finset.sum_congr rfl fun o _ => by rw [mul_max_of_nonneg _ _ hc, mul_zero]
      _ ≤ c * 1 := mul_le_mul_of_nonneg_left (apart_le_one _ _) hc
      _ = c := mul_one c
  rcases le_total (cut s) (cut t) with h | h
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h)]
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun o _ => ?_))
      (h1 _ (sub_nonneg.mpr h) P Q)
    rw [mix_apply, mix_apply]
    congr 1
    ring
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun o _ => ?_))
      (h1 _ (sub_nonneg.mpr h) Q P)
    rw [mix_apply, mix_apply]
    congr 1
    ring

theorem sub_le_apart (P Q : StdSimplex ℝ O) (o : O) : P.weights o - Q.weights o ≤ apart P Q :=
  (le_max_left _ 0).trans (Finset.single_le_sum
    (f := fun o => max (P.weights o - Q.weights o) 0) (fun _ _ => le_max_right _ _)
    (Finset.mem_univ o))

end Mix

/-! ## §2. Slow worlds -/

section Slow

variable {O : Type*} [Fintype O]

/-- From one round to the next the chances change by at most `ε`, whatever happens. -/
def Slow (O : Type*) [Fintype O] (ε : ℝ) : Set (World O) :=
  {W | ∀ h o, apart (W (o :: h)) (W h) ≤ ε}

/-- The same, and the chances do not respond to what happens. -/
def Drifting (O : Type*) [Fintype O] (ε : ℝ) : Set (World O) := Slow O ε ∩ NotResponding univ

/-- The drifting worlds that start close to the law `c`. -/
def Near (ε : ℝ) (c : StdSimplex ℝ O) : Set (World O) :=
  {V | V ∈ Drifting O ε ∧ apart (V []) c ≤ ε}

variable {ε : ℝ}

theorem const_mem_slow (hε : 0 ≤ ε) (P : StdSimplex ℝ O) : (fun _ => P) ∈ Slow O ε :=
  fun _ _ => (apart_self P).trans_le hε

theorem const_mem_drifting (hε : 0 ≤ ε) (P : StdSimplex ℝ O) : (fun _ => P) ∈ Drifting O ε :=
  ⟨const_mem_slow hε P, const_mem_notResponding (mem_univ P)⟩

theorem drifting_nonempty [Nonempty O] (hε : 0 ≤ ε) : (Drifting O ε).Nonempty :=
  ⟨_, const_mem_drifting hε (.single (Classical.arbitrary O))⟩

theorem slow_nonempty [Nonempty O] (hε : 0 ≤ ε) : (Slow O ε).Nonempty :=
  (drifting_nonempty hε).mono inter_subset_left

theorem remains_mem_slow {W : World O} (hW : W ∈ Slow O ε) (h : List O) :
    remains W h ∈ Slow O ε := fun g o => hW (g ++ h) o

/-- **Without a Limit Nothing Shows.** -/
theorem no_limit_shows_nothing [Nonempty O] (hε : 1 ≤ ε) (n : ℕ) : canShow (Slow O ε) n = 0 := by
  have h1 : Slow O ε = Responding univ :=
    Set.ext fun W => ⟨fun _ _ => mem_univ _, fun _ _ _ => (apart_le_one _ _).trans hε⟩
  rw [h1]
  exact responding_shows_nothing univ_nonempty (fun _ => mem_univ _) n

/-- **How Little Can Show**: if one outcome changes the chances by at most `ε`, then `n + 1` rounds
show at most `1 - ε ^ n`. Somebody who does not know the world can say what they believe, but move
only the share `ε` of the way from what they said in the beginning. This also holds if still more
worlds are possible. -/
theorem canShow_slow_le [Nonempty O] (h0 : 0 ≤ ε) (h1 : ε ≤ 1) {𝒵 : Set (World O)}
    (hs : Slow O ε ⊆ 𝒵) (n : ℕ) : canShow 𝒵 (n + 1) ≤ 1 - ε ^ n := by
  have := ((slow_nonempty (O := O) h0).mono hs).to_subtype
  refine margin_le fun m => ?_
  rw [← run_learner]
  set B := learner (fun W : 𝒵 => W.1) m
  have hcut : cut ε = ε := cut_of_mem h0 h1
  let Q : World O := fun h => mix ε (B []) (B h)
  have hQ : Q ∈ Slow O ε := fun h o => by
    have h2 : apart (Q (o :: h)) (Q h) = ε * apart (B (o :: h)) (B h) := by
      rw [apart, apart, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      simp only [Q, mix_apply, hcut]
      rw [mul_max_of_nonneg _ _ h0, mul_zero]
      congr 1
      ring
    rw [h2]
    exact (mul_le_mul_of_nonneg_left (apart_le_one _ _) h0).trans_eq (mul_one ε)
  have hlow : ∀ h, ε ^ (h.length - 1) * chance B h ≤ chance Q h := fun h => by
    induction h with
    | nil => simp [chance]
    | cons o h ih =>
      rcases h with _ | ⟨x, h⟩
      · have h3 : Q [] = B [] := StdSimplex.ext (Finsupp.ext fun x => by
          simp only [Q, mix_apply]; ring)
        simp only [List.length_cons, List.length_nil, chance, h3]
        norm_num
      · change _ * (chance B (x :: h) * (B (x :: h)).weights o) ≤
          chance Q (x :: h) * (Q (x :: h)).weights o
        have h3 : ε * (B (x :: h)).weights o ≤ (Q (x :: h)).weights o := by
          simp only [Q, mix_apply, hcut]
          exact le_add_of_nonneg_left (mul_nonneg (by linarith) ((B []).weights_nonneg o))
        calc _ = ε ^ ((x :: h).length - 1) * chance B (x :: h) * (ε * (B (x :: h)).weights o) := by
              simp only [List.length_cons, Nat.add_sub_cancel]
              ring
          _ ≤ _ := mul_le_mul ih h3 (mul_nonneg h0 ((B _).weights_nonneg o)) (chance_nonneg _ _)
  refine ⟨⟨Q, hs hQ⟩, ?_⟩
  have h2 : ε ^ n ≤ common (run B (n + 1)) (run Q (n + 1)) := by
    rw [common_run, ← mul_one (ε ^ n), ← overall_chance B (n + 1), ← overall_mul_left]
    refine overall_mono fun h hh => le_min ?_ ?_
    · exact mul_le_of_le_one_left (chance_nonneg _ _) (pow_le_one₀ h0 h1)
    · simpa only [hh, Nat.add_sub_cancel] using hlow h
  linarith [apart_add_common (run B (n + 1)) (run Q (n + 1))]

/-- **The Limit Has to Be Known**: if one knows only that there is some limit `ε < 1`, then no
record shows anything, however long it is. -/
theorem unknown_limit_shows_nothing [Nonempty O] (n : ℕ) :
    canShow (⋃ ε ∈ Ico (0 : ℝ) 1, Slow O ε) n = 0 := by
  have hs : ∀ ε ∈ Ico (0 : ℝ) 1, Slow O ε ⊆ ⋃ ε ∈ Ico (0 : ℝ) 1, Slow O ε :=
    fun ε hε => subset_biUnion_of_mem (u := fun ε => Slow O ε) hε
  have hne := (slow_nonempty (O := O) le_rfl).mono (hs 0 ⟨le_rfl, one_pos⟩)
  refine le_antisymm (le_trans (canShow_mono hne n.le_succ) ?_) (canShow_nonneg hne n)
  by_contra! hc
  have hc1 := canShow_le_one hne (n + 1)
  set c := canShow (⋃ ε ∈ Ico (0 : ℝ) 1, Slow O ε) (n + 1)
  have hδ : 0 < c / ((n : ℝ) + 1) := by positivity
  have hδ1 : c / ((n : ℝ) + 1) ≤ 1 := by
    rw [div_le_one (by positivity)]
    linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]
  have h1 := canShow_slow_le (O := O) (ε := 1 - c / ((n : ℝ) + 1)) (by linarith) (by linarith)
    (hs _ ⟨by linarith, by linarith⟩) n
  have h2 := one_add_mul_le_pow (a := -(c / ((n : ℝ) + 1))) (by linarith) n
  have h3 : (n : ℝ) * (c / (n + 1)) + c / (n + 1) = c := by field_simp
  rw [← sub_eq_add_neg] at h2
  change c ≤ _ at h1
  linarith

/-- A drifting world can be led to any law `c`, and then go on as any drifting world that starts
close to `c`. One cannot see on the way which one it will be. -/
theorem drifting_lead {J : ℕ} (hJ : 0 < J) (hJε : 1 / (J : ℝ) ≤ ε) (c : StdSimplex ℝ O)
    {W : World O} (hW : W ∈ Drifting O ε) (n : ℕ) :
    ∃ R : World O, (∀ h, h.length < n → R h = W h) ∧
      ∀ V ∈ Near ε c, glue (n + J) R V ∈ Drifting O ε := by
  have hJ' : (0 : ℝ) < J := Nat.cast_pos.mpr hJ
  let R : World O := fun h => if h.length < n then W h else
    mix (((h.length - n + 1 : ℕ) : ℝ) / J) (W (h.drop (h.length - n + 1))) c
  have hR : R ∈ NotResponding (univ : Set (StdSimplex ℝ O)) :=
    ⟨fun _ => mem_univ _, fun h h' hh => by
      simp only [R, hh, hW.2.2 h h' hh, hW.2.2 (h.drop (h'.length - n + 1))
        (h'.drop (h'.length - n + 1)) (by rw [List.length_drop, List.length_drop, hh])]⟩
  refine ⟨R, fun h hh => ite_eq_left hh, fun V hV =>
    ⟨fun h o => ?_, glue_mem_notResponding hR hV.1.2 _⟩⟩
  have hstep : ∀ i : ℕ, |((i + 1 : ℕ) : ℝ) / J - (i : ℝ) / J| ≤ ε := fun i => by
    have h1 : ((i + 1 : ℕ) : ℝ) / J - (i : ℝ) / J = 1 / J := by push_cast; ring
    rw [h1, abs_of_pos (by positivity)]
    exact hJε
  by_cases h1 : (o :: h).length < n + J
  · rw [glue_of_lt _ _ h1, glue_of_lt _ _ (by simp only [List.length_cons] at h1; omega)]
    simp only [List.length_cons] at h1
    by_cases h2 : (o :: h).length < n
    · have h3 : h.length < n := by simp only [List.length_cons] at h2; omega
      simp only [R, ite_eq_left h2, ite_eq_left h3]
      exact hW.1 h o
    · simp only [List.length_cons] at h2
      by_cases h3 : h.length < n
      · -- The first step towards `c`.
        have h4 : h.length + 1 - n + 1 = 0 + 1 := by omega
        have h5 := apart_mix_le (((0 + 1 : ℕ) : ℝ) / J) ((0 : ℕ) / J) (W h) c
        simp only [R, List.length_cons, ite_eq_right h2, ite_eq_left h3, h4, List.drop_succ_cons,
          List.drop_zero]
        rw [Nat.cast_zero, zero_div, mix_zero] at h5
        exact h5.trans (by simpa using hstep 0)
      · have h4 : h.length + 1 - n + 1 = (h.length - n + 1) + 1 := by omega
        simp only [R, List.length_cons, ite_eq_right h2, ite_eq_right h3, h4, List.drop_succ_cons]
        exact (apart_mix_le _ _ _ _).trans (hstep _)
  · simp only [List.length_cons] at h1
    have h1' : ¬ (o :: h).length < n + J := by simpa only [List.length_cons] using h1
    by_cases h2 : h.length < n + J
    · -- Arrived at `c`.
      have h3 : h.length + 1 - (n + J) = 0 := by omega
      have h4 : ¬ h.length < n := by omega
      have h5 : h.length - n + 1 = J := by omega
      rw [glue_of_lt _ _ h2, glue, ite_eq_right h1']
      simp only [R, List.length_cons, h3, List.take_zero, ite_eq_right h4, h5]
      rw [mix_of_one_le (div_self hJ'.ne').ge]
      exact hV.2
    · have h3 : h.length + 1 - (n + J) = (h.length - (n + J)) + 1 := by omega
      rw [glue, glue, ite_eq_right h1', ite_eq_right h2]
      simp only [List.length_cons, h3, List.take_succ_cons]
      exact hV.1.1 _ o

end Slow

/-! ## §3. Every speed limit shows in the end -/

section Limit

variable {O : Type*} [Fintype O] {ε : ℝ}

/-- No past has a chance that differs by more than how far the worlds are apart. -/
theorem abs_chance_sub_le (W V : World O) (n k : ℕ) {h : List O} (hh : h.length = n) :
    |chance W h - chance V h| ≤ apart (run W (n + k)) (run V (n + k)) :=
  abs_sub_le_iff.mpr ⟨(sub_le_apart (run W n) (run V n) ⟨h, hh⟩).trans (apart_mono _ _ _ _),
    (sub_le_apart (run V n) (run W n) ⟨h, hh⟩).trans
      ((apart_comm _ _).trans_le (apart_mono _ _ _ _))⟩

omit [Fintype O] in
theorem chance_le_one [Finite O] (W : World O) (h : List O) : chance W h ≤ 1 :=
  have := Fintype.ofFinite O
  (run W h.length).weights_apply_le_one ⟨h, rfl⟩

omit [Fintype O] in
theorem chance_cons_of_zero {W : World O} {h : List O} (o : O) (h0 : chance W h = 0) :
    chance W (o :: h) = 0 := by rw [chance, h0, zero_mul]

omit [Fintype O] in
open Classical in
theorem single_apply' (a o : O) :
    (StdSimplex.single (R := ℝ) a).weights o = if a = o then 1 else 0 :=
  Finsupp.single_apply

/-- If something had the chance `q` before the outcome and at most `q + ε` afterwards, then the
chances `x`, `y`, `z` of the past, of the past and the outcome, and of both and the outcome again
cannot be close to `X`, `Y`, `Y`, where the second outcome is certain. -/
theorem jump_gap {X Y x y z q q' t : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1) (hX0 : 0 ≤ X) (hX1 : X ≤ 1)
    (hY0 : 0 ≤ Y) (hYX : Y ≤ X) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hy0 : 0 ≤ y) (hy1 : y ≤ 1)
    (hz0 : 0 ≤ z) (hz1 : z ≤ 1) (hy : y = x * q) (hz : z = y * q') (hq : q' ≤ q + ε)
    (e1 : |X - x| ≤ t) (e2 : |Y - y| ≤ t) (e3 : |Y - z| ≤ t) :
    Y * (X * (1 - ε) - Y) / 6 ≤ t := by
  rw [abs_le] at e1 e2 e3
  have ht : 0 ≤ t := by linarith
  have hzx : z * x ≤ y ^ 2 + ε * (x * y) := by
    rw [hz]
    calc y * q' * x ≤ y * (q + ε) * x :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hq hy0) hx0
      _ = y * (x * q) + ε * (x * y) := by ring
      _ = _ := by rw [← hy]; ring
  have i1 : Y * X - 2 * t ≤ z * x := by
    have j1 : z * (X - x) ≤ 1 * t := by nlinarith
    have j2 : X * (Y - z) ≤ 1 * t := by nlinarith
    nlinarith
  have i2 : y ^ 2 ≤ Y ^ 2 + 2 * t := by nlinarith
  have i3 : x * y ≤ X * Y + 2 * t := by nlinarith
  have i4 : ε * (x * y) ≤ ε * (X * Y) + 2 * t := by nlinarith
  linarith [show Y * (X * (1 - ε) - Y) = Y * X - ε * (X * Y) - Y ^ 2 by ring]

/-- Some blend of drifting worlds is not slow, and not even close to a slow world. -/
theorem exists_far_blend [Nontrivial O] (h0 : 0 < ε) (h1 : ε < 1) :
    ∃ (J L : ℕ) (c : StdSimplex ℝ O) (m : StdSimplex ℝ (Near ε c)) (d : ℝ),
      0 < J ∧ 1 / (J : ℝ) ≤ ε ∧ 0 < d ∧ ∀ Q ∈ Slow O ε,
        d ≤ apart (run (learner (fun V => V.1) m) L) (run Q L) := by
  classical
  obtain ⟨a, b, hab⟩ := exists_pair_ne O
  obtain ⟨j, hj⟩ := exists_nat_one_div_lt h0
  set J := j + 1 with hJdef
  have hJ : 0 < J := Nat.succ_pos j
  have hJ' : (0 : ℝ) < J := Nat.cast_pos.mpr hJ
  have hJε : 1 / (J : ℝ) ≤ ε := by rw [hJdef]; push_cast; exact hj.le
  -- Two worlds start in the middle. One goes to `a` and one to `b`, in `J` rounds.
  let c : StdSimplex ℝ O := mix (1 / 2) (.single a) (.single b)
  let goes : O → World O := fun x h => mix ((h.length : ℝ) / J) c (.single x)
  have hgoes : ∀ x, goes x ∈ Near ε c := fun x => by
    refine ⟨⟨fun h o => (apart_mix_le _ _ _ _).trans ?_, fun _ => mem_univ _, fun h h' hh => by
      simp only [goes, hh]⟩, ?_⟩
    · have h2 : (((o :: h).length : ℕ) : ℝ) / J - (h.length : ℝ) / J = 1 / J := by
        rw [List.length_cons]; push_cast; ring
      rw [h2, abs_of_pos (by positivity)]
      exact hJε
    · simp only [goes, List.length_nil, Nat.cast_zero, zero_div, mix_zero, apart_self]
      exact h0.le
  have hca : c.weights a = 1 / 2 := by
    simp only [c, mix_apply, single_apply', cut_of_mem (show (0 : ℝ) ≤ 1 / 2 by norm_num)
      (by norm_num), hab.symm, ite_true, ite_false]
    norm_num
  set hh := List.replicate J a with hhh
  have hlen : hh.length = J := List.length_replicate
  -- The past `a, a, ..., a` is possible in both, and likelier in the one that goes to `a`.
  have hpast : ∀ i ≤ J, 0 < chance (goes b) (List.replicate i a) ∧
      chance (goes b) (List.replicate i a) ≤ chance (goes a) (List.replicate i a) := fun i hi => by
    induction i with
    | zero => exact ⟨one_pos, le_rfl⟩
    | succ i ih =>
      obtain ⟨p1, p2⟩ := ih (by omega)
      have h2 : ((i : ℕ) : ℝ) / J < 1 := (div_lt_one hJ').mpr (Nat.cast_lt.mpr hi)
      have h3 : 0 ≤ ((i : ℕ) : ℝ) / J := by positivity
      have hb : (goes b (List.replicate i a)).weights a = (1 - (i : ℝ) / J) * (1 / 2) := by
        simp only [goes, mix_apply, List.length_replicate, cut_of_mem h3 h2.le, hca, single_apply',
          hab.symm, ite_false]
        ring
      have ha : (goes a (List.replicate i a)).weights a =
          (1 - (i : ℝ) / J) * (1 / 2) + (i : ℝ) / J := by
        simp only [goes, mix_apply, List.length_replicate, cut_of_mem h3 h2.le, hca, single_apply',
          ite_true]
        ring
      rw [List.replicate_succ, chance, chance, ha, hb]
      have h4 : 0 < (1 - (i : ℝ) / J) * (1 / 2) := by linarith
      exact ⟨mul_pos p1 h4, mul_le_mul p2 (by linarith) h4.le (chance_nonneg _ _)⟩
  obtain ⟨hC, hCA⟩ := hpast J le_rfl
  rw [← hhh] at hC hCA
  set C := chance (goes b) hh
  set A := chance (goes a) hh
  -- After `J` rounds the two worlds are certain of `a` and of `b`.
  have hlate : ∀ x y : O, ∀ h : List O, J ≤ h.length →
      (goes x h).weights y = if x = y then 1 else 0 := fun x y h hl => by
    have h2 : (1 : ℝ) ≤ (h.length : ℝ) / J := (one_le_div hJ').mpr (Nat.cast_le.mpr hl)
    simp only [goes, mix_of_one_le h2, single_apply']
  set η := (1 - ε) / 2 with hη
  have hη0 : 0 < η := by linarith
  have hη1 : η < 1 := by linarith
  let 𝒱 : Set (World O) := Near ε c
  obtain ⟨m, hm⟩ := exists_mix (X := 𝒱) (.single ⟨_, hgoes a⟩) (.single ⟨_, hgoes b⟩)
    (a := 1 - η) (b := η) (by linarith) hη0.le (by ring)
  set B := learner (fun V : 𝒱 => V.1) m
  have hB : ∀ h, chance B h = (1 - η) * chance (goes a) h + η * chance (goes b) h := fun h => by
    rw [chance_learner, believed, hm, expected_single, expected_single]
  set X := (1 - η) * A + η * C
  set Y := η * C
  have hX : chance B hh = X := hB hh
  have hY1 : chance B (b :: hh) = Y := by
    rw [hB, chance, chance, hlate _ _ _ hlen.ge, hlate _ _ _ hlen.ge, ite_eq_left rfl,
      ite_eq_right hab]
    ring
  have hY2 : chance B (b :: b :: hh) = Y := by
    have hl : J ≤ (b :: hh).length := by rw [List.length_cons]; omega
    rw [hB, chance, chance, chance, chance, hlate _ _ _ hlen.ge, hlate _ _ _ hlen.ge,
      hlate _ _ _ hl, hlate _ _ _ hl, ite_eq_left rfl, ite_eq_right hab]
    ring
  have hXC : C ≤ X := by nlinarith
  have hX1 : X ≤ 1 := hX ▸ chance_le_one _ _
  have hY0 : 0 < Y := mul_pos hη0 hC
  have hYX : Y ≤ X := by nlinarith
  have hgap : 0 < X * (1 - ε) - Y := by nlinarith
  -- After an unlikely outcome the blend is certain of it. No slow world can follow so fast.
  refine ⟨J, J + 2, c, m, Y * (X * (1 - ε) - Y) / 6, hJ, hJε, by positivity, fun Q hQ => ?_⟩
  have e1 := abs_chance_sub_le B Q J 2 hlen
  have e2 := abs_chance_sub_le B Q (J + 1) 1 (h := b :: hh) (by rw [List.length_cons, hlen])
  have e3 := abs_chance_sub_le B Q (J + 2) 0 (h := b :: b :: hh)
    (by rw [List.length_cons, List.length_cons, hlen])
  rw [hX] at e1
  rw [hY1] at e2
  rw [hY2] at e3
  exact jump_gap h0.le h1.le (hC.le.trans hXC) hX1 hY0.le hYX (chance_nonneg Q hh)
    (chance_le_one Q hh) (chance_nonneg Q (b :: hh)) (chance_le_one Q (b :: hh))
    (chance_nonneg Q (b :: b :: hh)) (chance_le_one Q (b :: b :: hh)) rfl rfl
    (by linarith [(sub_le_apart (Q (b :: hh)) (Q hh) b).trans (hQ hh b)]) e1 e2 e3

/-! The case `ε = 0`, in which the law never changes, was shown in `WhatRecordsShow.lean`. -/

/-- The margin does not depend on how outcomes and worlds are written down. -/
theorem margin_le_of_equiv {Ω Ω' Θ Θ' : Type*} [Fintype Ω] [Fintype Ω'] [Nonempty Θ]
    {law : Θ → StdSimplex ℝ Ω} {law' : Θ' → StdSimplex ℝ Ω'} (e : Ω' ≃ Ω) (g : Θ → Θ')
    (hg : Function.Surjective g) (h : ∀ θ ω, (law' (g θ)).weights ω = (law θ).weights (e ω)) :
    margin law ≤ margin law' := by
  have : Nonempty Θ' := ⟨g (Classical.arbitrary Θ)⟩
  refine ciSup_le fun m => le_margin (m.map g) fun θ' => ?_
  obtain ⟨θ, rfl⟩ := hg θ'
  refine (ciInf_le (bddBelow_apart _ _) θ).trans_eq ?_
  rw [apart, apart, ← e.sum_comp]
  refine Finset.sum_congr rfl fun ω _ => ?_
  rw [blend_apply, blend_apply, expected_map, h]
  simp only [h]

omit [Fintype O] in
theorem chance_const (P : StdSimplex ℝ O) :
    ∀ h : List O, chance (fun _ => P) h = (h.map fun o => P.weights o).prod
  | [] => rfl
  | o :: h => by rw [chance, chance_const P h, List.map_cons, List.prod_cons, mul_comm]

open Filter Topology in
/-- If the chances never change, everything shows in the end. -/
theorem unchanging_shows [Nontrivial O] : Tendsto (canShow (Slow O 0)) atTop (𝓝 1) := by
  have h𝒲 : (Slow O 0).Nonempty := slow_nonempty le_rfl
  have : Infinite (StdSimplex ℝ O) := by
    obtain ⟨a, b, hab⟩ := exists_pair_ne O
    refine Infinite.of_injective (fun n : ℕ => mix (1 / ((n : ℝ) + 1)) (.single a) (.single b))
      fun n k hnk => ?_
    have h2 := congrArg (fun P : StdSimplex ℝ O => P.weights b) hnk
    have h3 : ∀ n : ℕ, cut ((n : ℝ) + 1)⁻¹ = ((n : ℝ) + 1)⁻¹ := fun n =>
      cut_of_mem (by positivity) (inv_le_one_of_one_le₀ (by
        linarith [Nat.cast_nonneg (α := ℝ) n]))
    simp only [mix_apply, single_apply', hab, ite_false, ite_true, h3, mul_zero, zero_add,
      mul_one, one_div, inv_inj, add_left_inj, Nat.cast_inj] at h2
    exact h2
  refine tendsto_order.mpr ⟨fun x hx => ?_, fun x hx => Eventually.of_forall fun n =>
    (canShow_le_one h𝒲 n).trans_lt hx⟩
  have hη : 0 < (1 - x) / 3 := by linarith
  filter_upwards [knowledge_shows_in_the_end (law := (id : StdSimplex ℝ O → StdSimplex ℝ O))
    Function.injective_id hη] with n hn
  obtain ⟨f, hf, hcatch⟩ := hn
  obtain ⟨μ, hμ⟩ := (margin_is_exact (fun P : StdSimplex ℝ O => repeated (id P) n) hη).1 f hf
  obtain ⟨P, hP⟩ := hcatch μ
  have h2 : margin (fun P : StdSimplex ℝ O => repeated (id P) n) ≤ canShow (Slow O 0) n := by
    refine margin_le_of_equiv (Equiv.vectorEquivFin O n)
      (fun P => ⟨fun _ => P, const_mem_slow le_rfl P⟩) (fun ⟨W, hW⟩ => ⟨W [], ?_⟩) fun P v => ?_
    · refine Subtype.ext (funext fun h => ?_)
      induction h with
      | nil => rfl
      | cons o h ih =>
        exact ih.trans (apart_eq_zero (le_antisymm (hW h o) (apart_nonneg _ _))).symm
    · rw [run_apply, chance_const, repeated_apply]
      have h3 : (v.1.map fun o => P.weights o) =
          List.ofFn fun i => P.weights (Equiv.vectorEquivFin O n v i) := by
        have h4 : v.1 = List.ofFn (Equiv.vectorEquivFin O n v) := by
          have h5 := List.Vector.toList_ofFn (List.Vector.get v)
          rw [List.Vector.ofFn_get] at h5
          exact h5
        conv_lhs => rw [h4, List.map_ofFn]
        rfl
      rw [h3, List.prod_ofFn]
      rfl
  have h3 := hμ P
  linarith

/-- At speed `0` the chances never change. -/
theorem eq_of_mem_slow_zero {W : World O} (hW : W ∈ Slow O 0) : ∀ h, W h = W []
  | [] => rfl
  | o :: h => (apart_eq_zero (le_antisymm (hW h o) (apart_nonneg _ _))).trans
      (eq_of_mem_slow_zero hW h)

open Filter Topology in
/-- **Drifting Is Unlike Responding**: let `ε < 1`. In the end some blend of drifting worlds is as
far as one likes even from all worlds that are slow but may respond. -/
theorem exists_far_drift [Nontrivial O] (h0 : 0 ≤ ε) (h1 : ε < 1) {d : ℝ} (hd : d < 1) :
    ∀ᶠ n in atTop, ∃ M : StdSimplex ℝ (Drifting O ε), ∀ Q ∈ Slow O ε,
      d ≤ apart (run (learner (fun W : Drifting O ε => W.1) M) n) (run Q n) := by
  rcases h0.eq_or_lt with rfl | h0
  · -- A law that never changes does not respond.
    have h2 : Slow O 0 ⊆ Drifting O 0 := fun W hW => ⟨hW, fun _ => mem_univ _, fun h h' _ =>
      (eq_of_mem_slow_zero hW h).trans (eq_of_mem_slow_zero hW h').symm⟩
    have := (slow_nonempty (O := O) (le_refl (0 : ℝ))).to_subtype
    filter_upwards [(unchanging_shows (O := O)).eventually_const_lt hd] with n hn
    obtain ⟨m, hm⟩ := exists_far hn
    refine ⟨m.map fun W => ⟨W.1, h2 W.2⟩, fun Q hQ => ?_⟩
    convert hm ⟨Q, hQ⟩ using 2
    rw [run_learner]
    exact StdSimplex.ext (Finsupp.ext fun v => by rw [blend_apply, blend_apply, expected_map])
  · obtain ⟨J, L, c, m, e, hJ, hJε, he0, hfar⟩ := exists_far_blend (O := O) h0 h1
    have he1 : e ≤ 1 := (hfar _ (const_mem_slow h0.le c)).trans (apart_le_one _ _)
    have hρ : √(1 - e ^ 2) < 1 := by
      rw [Real.sqrt_lt' one_pos]
      nlinarith
    obtain ⟨k, hk⟩ := ((tendsto_pow_atTop_nhds_zero_of_lt_one (Real.sqrt_nonneg _)
      hρ).eventually_lt_const (show 0 < 1 - d by linarith)).exists
    obtain ⟨M, hM⟩ := blocks_show (drifting_nonempty h0.le)
      (fun W hW h => remains_mem_slow hW h) (fun W hW n => drifting_lead hJ hJε c hW n) m
      (Real.sqrt_nonneg (1 - e ^ 2)) (fun Q hQ => (alike_le _ _).trans (Real.sqrt_le_sqrt (by
        have := hfar Q hQ
        nlinarith))) k
    filter_upwards [eventually_ge_atTop (k * (J + L))] with n hn
    refine ⟨M, fun Q hQ => ?_⟩
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hn
    linarith [hM Q hQ, one_sub_alike_le (run (learner (fun W : Drifting O ε => W.1) M)
      (k * (J + L))) (run Q (k * (J + L))), apart_mono (learner (fun W : Drifting O ε => W.1) M) Q
        (k * (J + L)) j]

open Filter Topology in
/-- **Every Speed Limit Shows in the End**: let the chances change by at most `ε` from one round to
the next, where `ε` may be as close to `1` as one likes. They may respond to what happens or not.
Then in the end a record shows everything about who knows the world. -/
theorem slow_shows [Nontrivial O] (h0 : 0 ≤ ε) (h1 : ε < 1) {𝒵 : Set (World O)}
    (hd : Drifting O ε ⊆ 𝒵) (hs : 𝒵 ⊆ Slow O ε) : Tendsto (canShow 𝒵) atTop (𝓝 1) := by
  have h𝒵 : 𝒵.Nonempty := (drifting_nonempty h0).mono hd
  refine tendsto_order.mpr ⟨fun x hx => ?_, fun x hx => Eventually.of_forall fun n =>
    (canShow_le_one h𝒵 n).trans_lt hx⟩
  filter_upwards [exists_far_drift (O := O) h0 h1 (show (x + 1) / 2 < 1 by linarith)] with n hn
  obtain ⟨M, hM⟩ := hn
  have h2 := le_canShow hd h𝒵 le_rfl M fun Q hQ => hM Q (hs hQ)
  linarith

open Filter Topology in
/-- **No Speed Hides**: if the chances do not respond to what happens, then everything shows in the
end at *every* speed `ε`, also without any limit. -/
theorem drift_shows [Nontrivial O] (h0 : 0 ≤ ε) :
    Tendsto (canShow (Drifting O ε)) atTop (𝓝 1) := by
  rcases lt_or_ge ε 1 with h1 | h1
  · exact slow_shows h0 h1 subset_rfl inter_subset_left
  · have h2 : Drifting O ε = NotResponding univ :=
      inter_eq_right.mpr fun _ _ _ _ => (apart_le_one _ _).trans h1
    obtain ⟨a, b, hab⟩ := exists_pair_ne O
    rw [h2]
    refine not_responding_shows ⟨.single a, mem_univ _, .single b, mem_univ _, fun h => ?_⟩
    have h3 := congrArg (fun P : StdSimplex ℝ O => P.weights b) h
    simp [hab] at h3

end Limit

/-! ## §4. How long it takes -/

section Rate

variable {O : Type*} [Fintype O] {ε : ℝ}

theorem sqrt_mul_le {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) {l : ℝ} (hl : 0 < l) :
    √x * √y ≤ (l * x + y / l) / 2 := by
  have h1 : √x * √y = √(l * x) * √(y / l) := by
    rw [← Real.sqrt_mul hx, ← Real.sqrt_mul (by positivity)]
    congr 1
    field_simp
  rw [h1]
  nlinarith [sq_nonneg (√(l * x) - √(y / l)), Real.sq_sqrt (show 0 ≤ l * x by positivity),
    Real.sq_sqrt (show 0 ≤ y / l by positivity)]

/-- **Three Outcomes**: let there be three outcomes or more. Then `4 k` rounds show at least
`1 - (1 - (1 - ε) / 35) ^ k`. The blend with which one tests is this. Mostly nothing happens. But in
half of the cases there is a sign, which is nearly always harmless in itself, and after which
something is certain that nobody would have expected. -/
theorem slow_rate_three {a b z : O} (hab : a ≠ b) (haz : a ≠ z) (hbz : b ≠ z) (h0 : 9 / 10 ≤ ε)
    (h1 : ε ≤ 1) {𝒵 : Set (World O)} (hd : Drifting O ε ⊆ 𝒵) (hs : 𝒵 ⊆ Slow O ε) {k n : ℕ}
    (hn : k * 4 ≤ n) : 1 - (1 - (1 - ε) / 35) ^ k ≤ canShow 𝒵 n := by
  classical
  have : Nonempty O := ⟨a⟩
  have hε0 : 0 ≤ ε := by linarith
  have hJε : 1 / ((2 : ℕ) : ℝ) ≤ ε := by norm_num; linarith
  obtain ⟨γ, hγ⟩ : ∃ γ, γ = 1 - ε := ⟨_, rfl⟩
  have hγ0 : 0 ≤ γ := by linarith
  have hγ1 : γ ≤ 1 / 10 := by linarith
  have hρ : 0 ≤ 1 - (1 - ε) / 35 := by linarith
  let A : StdSimplex ℝ O := mix γ (.single a) (.single b)
  let c : StdSimplex ℝ O := mix (1 / 2) A (.single z)
  -- After the sign `a` comes `b`, for certain.
  let U : World O := fun h => if h = [] then A else .single b
  let Z : World O := fun _ => .single z
  let 𝒱 : Set (World O) := Near ε c
  have hU : U ∈ 𝒱 := by
    refine ⟨⟨fun h o => ?_, fun _ => mem_univ _, fun h h' hh => ?_⟩, ?_⟩
    · by_cases hh : h = []
      · simp only [U, hh, ite_true, List.cons_ne_nil, ite_false]
        have h2 := apart_mix_le 1 γ (.single a) (.single b : StdSimplex ℝ O)
        rw [mix_of_one_le le_rfl, abs_of_nonneg (by linarith)] at h2
        linarith
      · simp only [U, hh, List.cons_ne_nil, ite_false, apart_self]
        exact hε0
    · simp only [U, ← List.length_eq_zero_iff, hh]
    · have h2 := apart_mix_le 0 (1 / 2) A (.single z)
      rw [mix_zero] at h2
      refine h2.trans ?_
      norm_num
      linarith
  have hZ : Z ∈ 𝒱 := by
    refine ⟨const_mem_drifting hε0 _, ?_⟩
    have h2 := apart_mix_le 1 (1 / 2) A (.single z)
    rw [mix_of_one_le le_rfl] at h2
    refine h2.trans ?_
    norm_num
    linarith
  obtain ⟨m, hm⟩ := exists_mix (X := 𝒱) (.single ⟨_, hU⟩) (.single ⟨_, hZ⟩)
    (a := 1 / 2) (b := 1 / 2) (by norm_num) (by norm_num) (by norm_num)
  have hB : ∀ x y, chance (learner (fun V : 𝒱 => V.1) m) [y, x] =
      1 / 2 * (A.weights x * if b = y then 1 else 0) +
        1 / 2 * ((if z = x then 1 else 0) * if z = y then 1 else 0) := fun x y => by
    rw [chance_learner, believed, hm, expected_single, expected_single]
    simp only [chance, U, Z, ite_true, List.cons_ne_nil, ite_false, single_apply', one_mul]
  have hA : ∀ x, A.weights x = (1 - γ) * (if a = x then 1 else 0) + γ * if b = x then 1 else 0 :=
    fun x => by simp only [A, mix_apply, single_apply', cut_of_mem hγ0 (by linarith)]
  have hQ2 : ∀ (Q : World O) x y, chance Q [y, x] = (Q []).weights x * (Q [x]).weights y :=
    fun Q x y => by simp only [chance, one_mul]
  have hkey : ∀ Q ∈ Slow O ε, alike (run (learner (fun V : 𝒱 => V.1) m) 2) (run Q 2) ≤
      1 - (1 - ε) / 35 := fun Q hQ => by
    rw [alike_run, overall_eq_sum 2 _ {[b, a], [b, b], [z, z]}]
    · have n1 : ([b, a] : List O) ∉ ({[b, b], [z, z]} : Finset (List O)) := by
        simp [hab, hbz]
      have n2 : ([b, b] : List O) ∉ ({[z, z]} : Finset (List O)) := by simp [hbz]
      rw [Finset.sum_insert n1, Finset.sum_insert n2, Finset.sum_singleton]
      simp only [hB, hQ2, hA, hab, hab.symm, haz, haz.symm, hbz, hbz.symm, ite_true, ite_false,
        mul_one, mul_zero, add_zero, zero_add]
      have p1 := (Q []).weights_nonneg a
      have p2 := (Q []).weights_nonneg b
      have p3 := (Q []).weights_nonneg z
      have p4 : (Q []).weights a + (Q []).weights b + (Q []).weights z ≤ 1 := by
        rw [← (Q []).total_of_fintype]
        have h2 := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ {a, b, z})
          fun o _ _ => (Q []).weights_nonneg o
        rw [Finset.sum_insert (by simp [hab, haz]), Finset.sum_insert (by simp [hbz]),
          Finset.sum_singleton] at h2
        linarith
      have q1 := (Q [a]).weights_nonneg b
      have q2 := (Q [a]).weights_apply_le_one b
      have q3 := (sub_le_apart (Q [a]) (Q []) b).trans (hQ [] a)
      have q4 := (Q [b]).weights_nonneg b
      have q5 := (Q [b]).weights_apply_le_one b
      have q6 := (Q [z]).weights_nonneg z
      have q7 := (Q [z]).weights_apply_le_one z
      generalize (Q []).weights a = x at *
      generalize (Q []).weights b = e at *
      generalize (Q []).weights z = w at *
      generalize (Q [a]).weights b = y at *
      generalize (Q [b]).weights b = y' at *
      generalize (Q [z]).weights z = w' at *
      have r0 : 0 ≤ 1 / 2 * (1 - γ) := by linarith
      have r1 : √(1 / 2 * (1 - γ)) * √(x * y) ≤ (1 / 2 * (1 - γ) * y + x) / 2 := by
        rw [Real.sqrt_mul p1, mul_comm √x, ← mul_assoc, ← Real.sqrt_mul r0]
        have := sqrt_mul_le (mul_nonneg r0 q1) p1 one_pos
        linarith
      have r2 : √(1 / 2 * γ) * √(e * y') ≤ (7 / 5 * (1 / 2 * γ) + e / (7 / 5)) / 2 :=
        (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (mul_le_of_le_one_right p2 q5))
          (Real.sqrt_nonneg _)).trans (sqrt_mul_le (by positivity) p2 (by norm_num))
      have r3 : √(1 / 2) * √(w * w') ≤ (1 * (1 / 2) + w / 1) / 2 :=
        (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (mul_le_of_le_one_right p3 q7))
          (Real.sqrt_nonneg _)).trans (sqrt_mul_le (by positivity) p3 one_pos)
      have r4 : y ≤ 4 / 7 * (e + 1 - γ) + 3 / 7 := by linarith
      have r5 : (1 - γ) * y ≤ (1 - γ) * (4 / 7 * (e + 1 - γ) + 3 / 7) :=
        mul_le_mul_of_nonneg_left r4 (by linarith)
      have r6 : 0 ≤ γ * e := mul_nonneg hγ0 p2
      have r7 : γ * γ ≤ γ * (1 / 10) := mul_le_mul_of_nonneg_left hγ1 hγ0
      rw [← hγ]
      nlinarith
    · intro h hh
      simp only [Finset.mem_insert, Finset.mem_singleton] at hh
      rcases hh with rfl | rfl | rfl <;> rfl
    · intro h hh hnot
      obtain ⟨y, x, rfl⟩ : ∃ y x, h = [y, x] := by
        match h, hh with
        | [y, x], _ => exact ⟨y, x, rfl⟩
      have h2 : chance (learner (fun V : 𝒱 => V.1) m) [y, x] = 0 := by
        rw [hB, hA]
        simp only [Finset.mem_insert, Finset.mem_singleton, List.cons.injEq, and_true] at hnot
        split_ifs <;> (subst_vars; simp_all)
      rw [h2, Real.sqrt_zero, zero_mul]
  exact blocks_canShow (drifting_nonempty hε0) (fun W hW h => remains_mem_slow hW h)
    (fun W hW n => drifting_lead two_pos hJε c hW n) m hρ hkey hd hs (by simpa using hn)

/-- **Two Outcomes**: as soon as there are two outcomes, `4 k` rounds show at least
`1 - (1 - (1 - ε) ^ 2 / 16) ^ k`. Here the blend is that mostly only `a` happens, and in a few cases
only `b`. -/
theorem slow_rate_two {a b : O} (hab : a ≠ b) (h0 : 1 / 2 ≤ ε) (h1 : ε ≤ 1) {𝒵 : Set (World O)}
    (hd : Drifting O ε ⊆ 𝒵) (hs : 𝒵 ⊆ Slow O ε) {k n : ℕ} (hn : k * 4 ≤ n) :
    1 - (1 - (1 - ε) ^ 2 / 16) ^ k ≤ canShow 𝒵 n := by
  classical
  have : Nonempty O := ⟨a⟩
  have hε0 : 0 ≤ ε := by linarith
  have hJε : 1 / ((2 : ℕ) : ℝ) ≤ ε := by norm_num; linarith
  let c : StdSimplex ℝ O := mix (1 / 2) (.single a) (.single b)
  let 𝒱 : Set (World O) := Near ε c
  have hU : (fun _ => .single a : World O) ∈ 𝒱 := by
    refine ⟨const_mem_drifting hε0 _, ?_⟩
    have h2 := apart_mix_le 0 (1 / 2) (.single a) (.single b : StdSimplex ℝ O)
    rw [mix_zero] at h2
    refine h2.trans ?_
    norm_num
    linarith
  have hZ : (fun _ => .single b : World O) ∈ 𝒱 := by
    refine ⟨const_mem_drifting hε0 _, ?_⟩
    have h2 := apart_mix_le 1 (1 / 2) (.single a) (.single b : StdSimplex ℝ O)
    rw [mix_of_one_le le_rfl] at h2
    refine h2.trans ?_
    norm_num
    linarith
  have hρ : 0 ≤ 1 - (1 - ε) ^ 2 / 16 := by nlinarith
  obtain ⟨η, hη⟩ : ∃ η, η = (1 - ε) / 4 := ⟨_, rfl⟩
  have hη0 : 0 ≤ η := by linarith
  have hη1 : η ≤ 1 / 8 := by linarith
  obtain ⟨m, hm⟩ := exists_mix (X := 𝒱) (.single ⟨_, hU⟩) (.single ⟨_, hZ⟩)
    (a := 1 - η) (b := η) (by linarith) hη0 (by ring)
  have hB : ∀ x y, chance (learner (fun V : 𝒱 => V.1) m) [y, x] =
      (1 - η) * ((if a = x then 1 else 0) * if a = y then 1 else 0) +
        η * ((if b = x then 1 else 0) * if b = y then 1 else 0) := fun x y => by
    rw [chance_learner, believed, hm, expected_single, expected_single]
    simp only [chance, single_apply', one_mul]
  have hQ2 : ∀ (Q : World O) x y, chance Q [y, x] = (Q []).weights x * (Q [x]).weights y :=
    fun Q x y => by simp only [chance, one_mul]
  have hkey : ∀ Q ∈ Slow O ε, alike (run (learner (fun V : 𝒱 => V.1) m) 2) (run Q 2) ≤
      1 - (1 - ε) ^ 2 / 16 := fun Q hQ => by
    rw [alike_run, overall_eq_sum 2 _ {[a, a], [b, b]}]
    · rw [Finset.sum_insert (by simp [hab]), Finset.sum_singleton]
      simp only [hB, hQ2, hab, hab.symm, ite_true, ite_false, mul_one, mul_zero, add_zero, zero_add]
      have p1 := (Q []).weights_nonneg a
      have p2 := (Q []).weights_nonneg b
      have p4 : (Q []).weights a + (Q []).weights b ≤ 1 := by
        rw [← (Q []).total_of_fintype]
        have h2 := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ {a, b})
          fun o _ _ => (Q []).weights_nonneg o
        rwa [Finset.sum_insert (by simp [hab]), Finset.sum_singleton] at h2
      have q1 := (Q [a]).weights_nonneg a
      have q2 := (Q [a]).weights_apply_le_one a
      have q3 := (sub_le_apart (Q [b]) (Q []) b).trans (hQ [] b)
      have q4 := (Q [b]).weights_nonneg b
      generalize (Q []).weights a = p at *
      generalize (Q []).weights b = q at *
      generalize (Q [a]).weights a = p' at *
      generalize (Q [b]).weights b = y at *
      have r1 : √η * √(q * y) ≤ (η * y + q) / 2 := by
        rw [Real.sqrt_mul p2, mul_comm √q, ← mul_assoc, ← Real.sqrt_mul hη0]
        have := sqrt_mul_le (mul_nonneg hη0 q4) p2 one_pos
        linarith
      have r2 : √(1 - η) * √(p * p') ≤ (1 / (1 + η) * (1 - η) + p / (1 / (1 + η))) / 2 :=
        (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (mul_le_of_le_one_right p1 q2))
          (Real.sqrt_nonneg _)).trans (sqrt_mul_le (by linarith) p1 (by positivity))
      have r3 : 1 / (1 + η) * (1 - η) ≤ 1 - 2 * η + 2 * η ^ 2 := by
        rw [one_div, inv_mul_le_iff₀ (by linarith)]
        nlinarith [pow_nonneg hη0 3]
      have r4 : p / (1 / (1 + η)) = p * (1 + η) := by rw [div_div_eq_mul_div, div_one]
      have r5 : p * (1 + η) ≤ (1 - q) * (1 + η) :=
        mul_le_mul_of_nonneg_right (by linarith) (by linarith)
      have r6 : η * y ≤ η * (q + ε) := mul_le_mul_of_nonneg_left (by linarith) hη0
      rw [r4] at r2
      have r7 : ε = 1 - 4 * η := by linarith
      rw [r7] at r6 ⊢
      nlinarith
    · intro h hh
      simp only [Finset.mem_insert, Finset.mem_singleton] at hh
      rcases hh with rfl | rfl <;> rfl
    · intro h hh hnot
      obtain ⟨y, x, rfl⟩ : ∃ y x, h = [y, x] := by
        match h, hh with
        | [y, x], _ => exact ⟨y, x, rfl⟩
      have h2 : chance (learner (fun V : 𝒱 => V.1) m) [y, x] = 0 := by
        rw [hB]
        simp only [Finset.mem_insert, Finset.mem_singleton, List.cons.injEq, and_true] at hnot
        split_ifs <;> (subst_vars; simp_all)
      rw [h2, Real.sqrt_zero, zero_mul]
  exact blocks_canShow (drifting_nonempty hε0) (fun W hW h => remains_mem_slow hW h)
    (fun W hW n => drifting_lead two_pos hJε c hW n) m hρ hkey hd hs (by simpa using hn)

end Rate

/-! ## §5. Yes and no hide better -/

section Bool

variable {ε : ℝ}

theorem apart_bool (P Q : StdSimplex ℝ Bool) :
    apart P Q = |P.weights true - Q.weights true| := by
  have h1 := P.total_of_fintype
  have h2 := Q.total_of_fintype
  rw [Fintype.sum_bool] at h1 h2
  rw [apart, Fintype.sum_bool, show P.weights false - Q.weights false =
    -(P.weights true - Q.weights true) by linarith]
  rcases le_total 0 (P.weights true - Q.weights true) with h | h
  · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h), abs_of_nonneg h, add_zero]
  · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h), abs_of_nonpos h, zero_add]

theorem weights_false (P : StdSimplex ℝ Bool) : P.weights false = 1 - P.weights true := by
  have h1 := P.total_of_fintype
  rw [Fintype.sum_bool] at h1
  linarith

section Learner

variable {Θ : Type*} {w : Θ → World Bool} {m : StdSimplex ℝ Θ}

theorem sq_expected_le (π : StdSimplex ℝ Θ) (v : Θ → ℝ) :
    expected π v ^ 2 ≤ expected π fun θ => v θ * v θ := by
  have h1 := le_expected π (v := fun θ => (v θ - expected π v) * (v θ - expected π v))
    fun θ => mul_self_nonneg _
  have h2 : (fun θ => (v θ - expected π v) * (v θ - expected π v)) =
      fun θ => v θ * v θ - (2 * expected π v * v θ - expected π v * expected π v) :=
    funext fun θ => by ring
  rw [h2, expected_sub, expected_sub, expected_mul, expected_const] at h1
  nlinarith

/-- **No Good News From a No**: after the outcome `false`, somebody who learns in a slow world does
not think `true` more likely by more than the world itself can have moved. -/
theorem learner_up (hw : ∀ θ, w θ ∈ Slow Bool ε) (h : List Bool) :
    chance (learner w m) (true :: false :: h) ≤
      chance (learner w m) (false :: h) * ((learner w m h).weights true + ε) := by
  set π := updated w m h
  have hq : (learner w m h).weights true = expected π fun θ => (w θ h).weights true := rfl
  rw [chance_learner, chance, weights_false, chance_learner w m h, hq]
  have h1 : believed w m (true :: false :: h) ≤ expected m fun θ => chance (w θ) h *
      ((1 - (w θ h).weights true) * ((w θ h).weights true + ε)) := by
    refine expected_mono m fun θ => ?_
    rw [chance, chance, weights_false, mul_assoc]
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_
      (sub_nonneg.mpr ((w θ h).weights_apply_le_one true))) (chance_nonneg _ _)
    linarith [(sub_le_apart (w θ (false :: h)) (w θ h) true).trans (hw θ h false)]
  refine h1.trans ?_
  rw [← expected_updated, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (believed_nonneg w m h)
  have h2 : (fun θ => (1 - (w θ h).weights true) * ((w θ h).weights true + ε)) = fun θ =>
      ((1 - ε) * (w θ h).weights true + ε) - (w θ h).weights true * (w θ h).weights true :=
    funext fun θ => by ring
  rw [h2, expected_sub, expected_add, expected_mul, expected_const]
  nlinarith [sq_expected_le π fun θ => (w θ h).weights true]

/-- **No Bad News From a Yes.** -/
theorem learner_down (hw : ∀ θ, w θ ∈ Slow Bool ε) (h : List Bool) :
    chance (learner w m) (true :: h) * ((learner w m h).weights true - ε) ≤
      chance (learner w m) (true :: true :: h) := by
  set π := updated w m h
  have hq : (learner w m h).weights true = expected π fun θ => (w θ h).weights true := rfl
  rw [chance_learner w m (true :: true :: h), chance, chance_learner w m h, hq]
  have h1 : (expected m fun θ => chance (w θ) h *
      ((w θ h).weights true * ((w θ h).weights true - ε))) ≤ believed w m (true :: true :: h) := by
    refine expected_mono m fun θ => ?_
    rw [chance, chance, mul_assoc]
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_
      ((w θ h).weights_nonneg true)) (chance_nonneg _ _)
    have h3 := sub_le_apart (w θ h) (w θ (true :: h)) true
    rw [apart_comm] at h3
    linarith [h3.trans (hw θ h true)]
  refine le_trans ?_ h1
  rw [← expected_updated, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (believed_nonneg w m h)
  have h2 : (fun θ => (w θ h).weights true * ((w θ h).weights true - ε)) = fun θ =>
      (w θ h).weights true * (w θ h).weights true - ε * (w θ h).weights true :=
    funext fun θ => by ring
  rw [h2, expected_sub, expected_mul]
  nlinarith [sq_expected_le π fun θ => (w θ h).weights true]

end Learner

/-- What one believes, as fast as the speed limit allows. -/
noncomputable def slowed (ε : ℝ) (B : World Bool) : List Bool → ℝ
  | [] => (B []).weights true
  | o :: h => max (slowed ε B h - ε) (min (slowed ε B h + ε) ((B (o :: h)).weights true))

theorem slowed_mem (h0 : 0 ≤ ε) (B : World Bool) : ∀ h, 0 ≤ slowed ε B h ∧ slowed ε B h ≤ 1
  | [] => ⟨(B []).weights_nonneg _, (B []).weights_apply_le_one _⟩
  | o :: h => by
    obtain ⟨h1, h2⟩ := slowed_mem h0 B h
    exact ⟨le_max_of_le_right (le_min (by linarith) ((B _).weights_nonneg _)),
      max_le (by linarith) ((min_le_right _ _).trans ((B _).weights_apply_le_one _))⟩

/-- To say what one believes as fast as the limit allows, costs at most `(1 - ε) ^ 2 / 4` a round.
One falls behind only after an outcome that had a chance of less than `1 - ε`, and then by less than
`1 - ε`, and one has caught up in the next round. -/
theorem slowed_cost {x q y : ℝ} (h0 : 1 / 2 ≤ ε) (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (hy0 : 0 ≤ y) (hy1 : y ≤ 1)
    (inv : x = q ∨ (x < q ∧ ε ≤ x) ∨ (q < x ∧ x ≤ 1 - ε)) :
    (q - ε ≤ y → |y - max (x - ε) (min (x + ε) y)| ≤ max (1 - ε - q) 0) ∧
      (y ≤ q + ε → |y - max (x - ε) (min (x + ε) y)| ≤ max (q - ε) 0) ∧
      (max (x - ε) (min (x + ε) y) = y ∨
        (max (x - ε) (min (x + ε) y) < y ∧ ε ≤ max (x - ε) (min (x + ε) y)) ∨
        (y < max (x - ε) (min (x + ε) y) ∧ max (x - ε) (min (x + ε) y) ≤ 1 - ε)) := by
  rcases lt_or_ge (x + ε) y with hup | hup
  · rw [min_eq_left hup.le, max_eq_right (by linarith), abs_of_pos (by linarith)]
    refine ⟨fun _ => le_max_of_le_left ?_, fun hy => ?_, Or.inr (Or.inl ⟨hup, by linarith⟩)⟩
    · rcases inv with h | ⟨_, h⟩ | ⟨h, _⟩ <;> linarith
    · rcases inv with h | ⟨_, h⟩ | ⟨h, _⟩ <;> linarith
  · rw [min_eq_right hup]
    rcases lt_or_ge y (x - ε) with hdown | hdown
    · rw [max_eq_left hdown.le, abs_of_neg (by linarith)]
      refine ⟨fun hy => ?_, fun _ => le_max_of_le_left ?_, Or.inr (Or.inr ⟨hdown, by linarith⟩)⟩
      · rcases inv with h | ⟨h, _⟩ | ⟨_, h⟩ <;> linarith
      · rcases inv with h | ⟨h, _⟩ | ⟨_, h⟩ <;> linarith
    · rw [max_eq_right hdown, sub_self, abs_zero]
      exact ⟨fun _ => le_max_right _ _, fun _ => le_max_right _ _, Or.inl rfl⟩

/-- Two worlds come apart in one more round at most by how far their laws are apart. -/
theorem apart_run_succ_le {O : Type*} [Fintype O] (B Q : World O) (n : ℕ) :
    apart (run B (n + 1)) (run Q (n + 1)) ≤ apart (run B n) (run Q n) +
      overall n fun h => chance B h * apart (B h) (Q h) := by
  rw [apart_run, apart_run, ← overall_add, overall]
  refine overall_mono fun h _ => ?_
  calc ∑ o, max (chance B (o :: h) - chance Q (o :: h)) 0
      ≤ ∑ o, (max (chance B h - chance Q h) 0 * (Q h).weights o +
          chance B h * max ((B h).weights o - (Q h).weights o) 0) :=
        Finset.sum_le_sum fun o _ => by
          have h1 := (Q h).weights_nonneg o
          have h2 := chance_nonneg B h
          have h3 := mul_le_mul_of_nonneg_right (le_max_left (chance B h - chance Q h) 0) h1
          have h4 := mul_le_mul_of_nonneg_left
            (le_max_left ((B h).weights o - (Q h).weights o) 0) h2
          refine max_le ?_ (add_nonneg (mul_nonneg (le_max_right _ _) h1)
            (mul_nonneg h2 (le_max_right _ _)))
          rw [chance, chance]
          linarith
    _ = _ := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
          StdSimplex.total_of_fintype, mul_one, apart]

/-- **Yes and No Hide Better**: if there are only two outcomes, then `n + 1` rounds show at most
`n * (1 - ε) ^ 2 / 4`. With three outcomes they can show a fixed part of `n * (1 - ε)`. -/
theorem canShow_slow_bool_le (h0 : 1 / 2 ≤ ε) (n : ℕ) :
    canShow (Slow Bool ε) (n + 1) ≤ n * ((1 - ε) ^ 2 / 4) := by
  have hε0 : 0 ≤ ε := by linarith
  have := (slow_nonempty (O := Bool) hε0).to_subtype
  refine margin_le fun m => ?_
  rw [← run_learner]
  have hup := learner_up (m := m) (w := fun W : Slow Bool ε => W.1) fun W => W.2
  have hdown := learner_down (m := m) (w := fun W : Slow Bool ε => W.1) fun W => W.2
  set B := learner (fun W : Slow Bool ε => W.1) m
  let Q : World Bool := fun h => mix (slowed ε B h) (.single false) (.single true)
  have hQt : ∀ h, (Q h).weights true = slowed ε B h := fun h => by
    obtain ⟨h2, h3⟩ := slowed_mem hε0 B h
    simp [Q, mix_apply, cut_of_mem h2 h3]
  have hQ : Q ∈ Slow Bool ε := fun h o => by
    have h2 := le_max_left (slowed ε B h - ε) (min (slowed ε B h + ε) ((B (o :: h)).weights true))
    have h3 : max (slowed ε B h - ε) (min (slowed ε B h + ε) ((B (o :: h)).weights true)) ≤
        slowed ε B h + ε := max_le (by linarith) (min_le_left _ _)
    rw [apart_bool, hQt, hQt, slowed, abs_le]
    exact ⟨by linarith, by linarith⟩
  -- What one says is what one believes, or one is on the way there and nearly certain.
  have hinv : ∀ h, 0 < chance B h → slowed ε B h = (B h).weights true ∨
      (slowed ε B h < (B h).weights true ∧ ε ≤ slowed ε B h) ∨
      ((B h).weights true < slowed ε B h ∧ slowed ε B h ≤ 1 - ε) := fun h => by
    induction h with
    | nil => exact fun _ => Or.inl rfl
    | cons o h ih =>
      intro hpos
      have h2 : 0 < chance B h := (chance_nonneg B h).lt_of_ne' fun h3 => by
        rw [chance_cons_of_zero o h3] at hpos
        exact lt_irrefl _ hpos
      obtain ⟨h3, h4⟩ := slowed_mem hε0 B h
      exact (slowed_cost h0 h3 h4 ((B _).weights_nonneg _) ((B _).weights_apply_le_one _)
        (ih h2)).2.2
  let g : ℕ → ℝ := fun n => overall n fun h => chance B h * apart (B h) (Q h)
  have hg0 : g 0 = 0 := by
    simp only [g, overall, apart_bool, hQt, slowed, sub_self, abs_zero, mul_zero]
  have hg : ∀ n, g (n + 1) ≤ (1 - ε) ^ 2 / 4 := fun n => by
    refine (overall_mono (n := n) (g := fun h => chance B h * ((1 - ε) ^ 2 / 4))
      fun h _ => ?_).trans_eq (by rw [overall_mul_right, overall_chance, one_mul])
    rw [Fintype.sum_bool]
    simp only [apart_bool, hQt]
    rcases (chance_nonneg B h).eq_or_lt with h2 | h2
    · simp only [chance, ← h2, zero_mul, add_zero, le_refl]
    obtain ⟨h3, h4⟩ := slowed_mem hε0 B h
    have q0 := (B h).weights_nonneg true
    have q1 := (B h).weights_apply_le_one true
    have hcost := fun o => slowed_cost h0 h3 h4 ((B (o :: h)).weights_nonneg true)
      ((B (o :: h)).weights_apply_le_one true) (hinv h h2)
    have ht : chance B (true :: h) * |(B (true :: h)).weights true - slowed ε B (true :: h)| ≤
        chance B (true :: h) * max (1 - ε - (B h).weights true) 0 := by
      rcases (chance_nonneg B (true :: h)).eq_or_lt with h5 | h5
      · rw [← h5, zero_mul, zero_mul]
      · refine mul_le_mul_of_nonneg_left ((hcost true).1 ?_) h5.le
        exact le_of_mul_le_mul_left (hdown h) h5
    have hf : chance B (false :: h) * |(B (false :: h)).weights true - slowed ε B (false :: h)| ≤
        chance B (false :: h) * max ((B h).weights true - ε) 0 := by
      rcases (chance_nonneg B (false :: h)).eq_or_lt with h5 | h5
      · rw [← h5, zero_mul, zero_mul]
      · refine mul_le_mul_of_nonneg_left ((hcost false).2.1 ?_) h5.le
        exact le_of_mul_le_mul_left (hup h) h5
    refine (add_le_add ht hf).trans ?_
    rw [chance, chance, weights_false, mul_assoc, mul_assoc, ← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ h2.le
    generalize (B h).weights true = q at *
    rcases le_total (1 - ε - q) 0 with h5 | h5 <;> rcases le_total (q - ε) 0 with h6 | h6
    · rw [max_eq_right h5, max_eq_right h6]; nlinarith
    · rw [max_eq_right h5, max_eq_left h6]; nlinarith [sq_nonneg (1 - q - (q - ε))]
    · rw [max_eq_left h5, max_eq_right h6]; nlinarith [sq_nonneg (q - (1 - ε - q))]
    · have h7 : q = ε := by linarith
      have h8 : ε = 1 / 2 := by linarith
      rw [max_eq_left h5, max_eq_left h6, h7, h8]; norm_num
  refine ⟨⟨Q, hQ⟩, ?_⟩
  change apart (run B (n + 1)) (run Q (n + 1)) ≤ _
  induction n with
  | zero =>
    refine (apart_run_succ_le B Q 0).trans ?_
    change apart (run B 0) (run Q 0) + g 0 ≤ _
    rw [hg0, apart_run]
    simp [overall, chance]
  | succ n ih =>
    refine (apart_run_succ_le B Q (n + 1)).trans ?_
    change apart (run B (n + 1)) (run Q (n + 1)) + g (n + 1) ≤ _
    push_cast
    linarith [hg n]

end Bool

/-! ## §6. Change helps to tell -/

section Helps

variable {O : Type*} [Fintype O] {ε : ℝ}

omit [Fintype O] in
/-- The reason in numbers: no world can expect that both outcomes of a pair come twice. -/
theorem sqrt_pair_le [Finite O] {a b : O} (hab : a ≠ b) (p q : StdSimplex ℝ O) :
    √(p.weights a) * √(q.weights a) + √(p.weights b) * √(q.weights b) ≤ 1 := by
  classical
  have := Fintype.ofFinite O
  have hsum : ∀ q : StdSimplex ℝ O, q.weights a + q.weights b ≤ 1 := fun q => by
    rw [← q.total_of_fintype]
    have h2 := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ {a, b})
      fun o _ _ => q.weights_nonneg o
    rwa [Finset.sum_insert (by simp [hab]), Finset.sum_singleton] at h2
  linarith [hsum p, hsum q, sqrt_mul_le (p.weights_nonneg a) (q.weights_nonneg a) one_pos,
    sqrt_mul_le (p.weights_nonneg b) (q.weights_nonneg b) one_pos]

/-- **Drifting Shows Soon**: if the chances do not respond, and may change by a half or more from
one round to the next, then `4 k` rounds show at least `1 - √(1 / 2) ^ k`, whatever the limit is.
The blend with which one tests is this: now and then two rounds come out the same, one way or the
other, and nobody can say before which way. -/
theorem drift_rate {a b : O} (hab : a ≠ b) (h0 : 1 / 2 ≤ ε) {k n : ℕ} (hn : k * 4 ≤ n) :
    1 - √(1 / 2) ^ k ≤ canShow (Drifting O ε) n := by
  classical
  have : Nonempty O := ⟨a⟩
  have hε0 : 0 ≤ ε := by linarith
  let c : StdSimplex ℝ O := mix (1 / 2) (.single a) (.single b)
  have hA : (fun _ => .single a : World O) ∈ Near ε c := by
    refine ⟨const_mem_drifting hε0 _, ?_⟩
    have h2 := apart_mix_le 0 (1 / 2) (.single a) (.single b : StdSimplex ℝ O)
    rw [mix_zero] at h2
    refine h2.trans ?_
    norm_num
    linarith
  have hB : (fun _ => .single b : World O) ∈ Near ε c := by
    refine ⟨const_mem_drifting hε0 _, ?_⟩
    have h2 := apart_mix_le 1 (1 / 2) (.single a) (.single b : StdSimplex ℝ O)
    rw [mix_of_one_le le_rfl] at h2
    refine h2.trans ?_
    norm_num
    linarith
  obtain ⟨m, hm⟩ := exists_mix (X := Near ε c) (.single ⟨_, hA⟩) (.single ⟨_, hB⟩)
    (a := 1 / 2) (b := 1 / 2) (by norm_num) (by norm_num) (by norm_num)
  have hchance : ∀ x y, chance (learner (fun V : Near ε c => V.1) m) [y, x] =
      1 / 2 * ((if a = x then 1 else 0) * if a = y then 1 else 0) +
        1 / 2 * ((if b = x then 1 else 0) * if b = y then 1 else 0) := fun x y => by
    rw [chance_learner, believed, hm, expected_single, expected_single]
    simp only [chance, single_apply', one_mul]
  refine blocks_canShow (𝒲 := NotResponding univ) (r := 2) (L := 2) (drifting_nonempty hε0)
    (fun W hW h => remains_mem_notResponding hW h)
    (fun W hW n => drifting_lead two_pos (by norm_num; linarith) c hW n) m (Real.sqrt_nonneg _)
    (fun Q hQ => ?_) subset_rfl inter_subset_right (by simpa using hn)
  rw [alike_run, overall_eq_sum 2 _ {[a, a], [b, b]}]
  · rw [Finset.sum_insert (by simp [hab]), Finset.sum_singleton, hchance, hchance]
    simp only [chance, one_mul, hab, hab.symm, ite_true, ite_false, mul_one, mul_zero, add_zero,
      zero_add]
    rw [hQ.2 [b] [a] rfl, Real.sqrt_mul ((Q []).weights_nonneg a),
      Real.sqrt_mul ((Q []).weights_nonneg b), ← mul_add]
    exact mul_le_of_le_one_right (Real.sqrt_nonneg _) (sqrt_pair_le hab _ _)
  · intro h hh
    simp only [Finset.mem_insert, Finset.mem_singleton] at hh
    rcases hh with rfl | rfl <;> rfl
  · intro h hh hne
    obtain ⟨y, x, rfl⟩ := List.length_eq_two.mp hh
    simp only [Finset.mem_insert, Finset.mem_singleton, List.cons.injEq, and_true, not_or,
      not_and] at hne
    rw [hchance]
    have h1 : ((if a = x then 1 else 0) * if a = y then 1 else 0 : ℝ) = 0 := by
      by_cases h2 : a = x <;> by_cases h3 : a = y <;> simp_all
    have h2 : ((if b = x then 1 else 0) * if b = y then 1 else 0 : ℝ) = 0 := by
      by_cases h2 : b = x <;> by_cases h3 : b = y <;> simp_all
    rw [h1, h2]
    simp

theorem chance_const_bool (P : StdSimplex ℝ Bool) : ∀ h : List Bool,
    chance (fun _ => P) h = P.weights true ^ h.count true * P.weights false ^ h.count false
  | [] => by simp [chance]
  | true :: h => by rw [chance, chance_const_bool P h]; simp [pow_succ]; ring
  | false :: h => by rw [chance, chance_const_bool P h]; simp [pow_succ]; ring

/-- **What Never Changes Is Slow to Show**: if there is one coin for ever, then `n` throws show at
most `1 - 1 / (n + 1)` about who knows its bias. For how often heads came tells which bias fits
best, and there are only `n + 1` answers. So it is enough to guess which one it will be. -/
theorem canShow_unchanging_le (n : ℕ) : canShow (Slow Bool 0) n ≤ 1 - 1 / ((n : ℝ) + 1) := by
  have := (slow_nonempty (O := Bool) (le_refl (0 : ℝ))).to_subtype
  refine margin_le fun m => ?_
  rw [← run_learner]
  set B := learner (fun W : Slow Bool 0 => W.1) m
  -- The bias that fits best if heads came `k` times.
  have hbest : ∀ k : ℕ, ∃ P : StdSimplex ℝ Bool, ∀ P' : StdSimplex ℝ Bool,
      P'.weights true ^ k * P'.weights false ^ (n - k) ≤
        P.weights true ^ k * P.weights false ^ (n - k) := fun k => by
    obtain ⟨s, hs, hmax⟩ := isCompact_Icc.exists_isMaxOn (s := Icc (0 : ℝ) 1)
      (f := fun s => s ^ k * (1 - s) ^ (n - k)) ⟨0, by simp⟩ (by fun_prop)
    refine ⟨mix s (.single false) (.single true), fun P' => ?_⟩
    have h1 : P'.weights false = 1 - P'.weights true := by
      have := P'.total_of_fintype
      rw [Fintype.sum_bool] at this
      linarith
    have h2 := hmax (show P'.weights true ∈ Icc (0 : ℝ) 1 from
      ⟨P'.weights_nonneg _, P'.weights_apply_le_one _⟩)
    simp only [mix_apply, cut_of_mem hs.1 hs.2, single_apply', h1]
    simpa using h2
  choose P hP using hbest
  have hB : ∀ h : List Bool, h.length = n → chance B h ≤ chance (fun _ => P (h.count true)) h :=
    fun h hh => by
      have h1 : h.count false = n - h.count true := by
        have := List.count_true_add_count_false h
        omega
      rw [chance_learner, believed, ← expected_const m (chance (fun _ => P (h.count true)) h)]
      refine expected_mono m fun W => ?_
      rw [show W.1 = fun _ => W.1 [] from funext (eq_of_mem_slow_zero W.2), chance_const_bool,
        chance_const_bool, h1]
      exact hP _ _
  let g : ℕ → List Bool → ℝ := fun k h => min (chance B h) (chance (fun _ => P k) h)
  have hsum : ∀ N, ∑ k ∈ Finset.range N, overall n (g k) =
      overall n fun h => ∑ k ∈ Finset.range N, g k h := fun N => by
    induction N with
    | zero => simpa using (overall_mul_left n (0 : ℝ) fun _ => 0).symm
    | succ N ih => simp only [Finset.sum_range_succ, ih, overall_add]
  have h1 : 1 ≤ ∑ k ∈ Finset.range (n + 1), overall n (g k) := by
    rw [hsum, ← overall_chance B n]
    refine overall_mono fun h hh => ?_
    refine le_trans (le_min le_rfl (hB h hh)) (Finset.single_le_sum (f := fun k => g k h)
      (fun k _ => le_min (chance_nonneg _ _) (chance_nonneg _ _)) (Finset.mem_range.mpr ?_))
    have := List.count_le_length (a := true) (l := h)
    omega
  obtain ⟨k, -, hk⟩ := Finset.exists_le_of_sum_le (s := Finset.range (n + 1))
    (f := fun _ => 1 / ((n : ℝ) + 1)) ⟨0, by simp⟩ (le_trans (le_of_eq (by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      push_cast
      field_simp)) h1)
  refine ⟨⟨_, const_mem_slow le_rfl (P k)⟩, ?_⟩
  have h2 := apart_add_common (run B n) (run (fun _ => P k) n)
  rw [common_run] at h2
  linarith

open Filter Topology in
/-- **Change Helps to Tell**: a coin whose bias may change a lot in each throw, but not in response
to the throws, shows who knows it sooner than a coin whose bias never changes. Who does not know a
bias that stays can learn it. Who does not know one that changes never will. -/
theorem change_helps (h0 : 1 / 2 ≤ ε) :
    ∀ᶠ n in atTop, canShow (Slow Bool 0) n < canShow (Drifting Bool ε) n := by
  have hr : √(1 / 2) < 1 := by rw [Real.sqrt_lt' one_pos]; norm_num
  have h1 : Tendsto (fun k : ℕ => 4 * ((k : ℝ) * √(1 / 2) ^ k) + 4 * √(1 / 2) ^ k) atTop
      (𝓝 (4 * 0 + 4 * 0)) :=
    ((tendsto_self_mul_const_pow_of_lt_one (Real.sqrt_nonneg _) hr).const_mul 4).add
      ((tendsto_pow_atTop_nhds_zero_of_lt_one (Real.sqrt_nonneg _) hr).const_mul 4)
  have h2 : Tendsto (fun n : ℕ => n / 4) atTop atTop :=
    Nat.tendsto_div_const_atTop (by norm_num)
  filter_upwards [(h1.comp h2).eventually_lt_const (show (4 * 0 + 4 * 0 : ℝ) < 1 by norm_num)]
    with n hn
  refine (canShow_unchanging_le n).trans_lt (lt_of_lt_of_le ?_
    (drift_rate Bool.false_ne_true h0 (Nat.div_mul_le_self n 4)))
  have h3 : (n : ℝ) + 1 ≤ 4 * (n / 4 : ℕ) + 4 := by
    have : n + 1 ≤ 4 * (n / 4) + 4 := by omega
    exact_mod_cast this
  have h4 : (0 : ℝ) ≤ √(1 / 2) ^ (n / 4) := by positivity
  simp only [Function.comp_apply] at hn
  have h5 : √(1 / 2) ^ (n / 4) < 1 / ((n : ℝ) + 1) := by
    rw [lt_div_iff₀ (by positivity)]
    nlinarith
  linarith

end Helps

end Rati.Market

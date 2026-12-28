/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.SlowScore
import Rati.Learning.ClockWeights

/-! # Persistent visits to a shrinking band

A recurrent score that moves slowly at scale t^q visits each side
of a fixed threshold at distance between one and five units on
that scale. Each visit can last for any fixed amount of information.
-/

noncomputable section
namespace Rati.Learning.Tube
open Real Filter Set
open scoped Topology

variable {T S Z : ℕ → ℝ} {q a x y s t u v C : ℝ} {i n k : ℕ}
variable {p r : ℕ → Prop}

/-- Intervals of arbitrary fixed information length recur, with p true throughout. -/
def Dwell (T : ℕ → ℝ) (p : ℕ → Prop) :=
  ∀ C : ℕ, ∃ᶠ i in atTop, ∀ n ≥ i, T n ≤ T i + C → p n

theorem Dwell.mono (hp : Dwell T p) (h : ∀ᶠ n in atTop, p n → r n) : Dwell T r := by
  obtain ⟨k, hk⟩ := eventually_atTop.mp h
  intro C
  exact ((hp C).and_eventually (eventually_ge_atTop k)).mono fun i hi n hn hu =>
    hk _ (hi.2.trans hn) (hi.1 n hn hu)

theorem crossing (hl : ∃ᶠ i in atTop, ¬p i) (hr : ∃ᶠ i in atTop, p i) :
    ∃ᶠ i in atTop, ¬p i ∧ p (i + 1) := by
  by_contra! he
  obtain ⟨k, hk⟩ := eventually_atTop.mp he
  obtain ⟨i, hi, hi'⟩ := (hl.and_eventually (eventually_ge_atTop k)).exists
  obtain ⟨n, hn, hn'⟩ := (hr.and_eventually (eventually_ge_atTop i)).exists
  suffices ¬p n from this hn
  clear hn
  induction n, hn' using Nat.le_induction with
  | base => exact hi
  | succ j hj ih => exact hk j (hi'.trans hj) ih

theorem Slow.left (h : Slow T Z q) (hc : Clock T) (hq : 0 < q)
    (hz : ∀ x, MapClusterPt x atTop Z) (a : ℝ) :
    Dwell T (fun i => T i ^ q * (a - Z i) ∈ Icc (1 : ℝ) 5) := by
  let p := fun i => 2 < T i ^ q * (a - Z i)
  have hl : ∃ᶠ i in atTop, ¬p i := by
    refine ((hz (a + 1)).frequently (lt_mem_nhds (lt_add_one a))).mono fun i hi => ?_
    exact not_lt.mpr ((mul_nonpos_of_nonneg_of_nonpos
      (rpow_nonneg (hc.pos i).le q) (sub_nonpos.mpr hi.le)).trans zero_le_two)
  have hr : ∃ᶠ i in atTop, p i := by
    have he := (tendsto_rpow_atTop hq).comp hc.grow
    have hh : ∃ᶠ i in atTop, Z i < a - 1 :=
      (hz (a - 2)).frequently (gt_mem_nhds (by linarith : a - 2 < a - 1))
    refine (hh.and_eventually (he.eventually (eventually_gt_atTop 2))).mono fun i hi => ?_
    exact hi.2.trans_le (le_mul_of_one_le_right (rpow_nonneg (hc.pos i).le _)
      (by linarith only [hi.1]))
  intro C
  obtain ⟨k, hk⟩ := eventually_atTop.mp ((h C).and (h (C + 1)))
  refine frequently_atTop.mpr fun j => ?_
  obtain ⟨i, ⟨hu, hd⟩, hi⟩ := ((crossing hl hr).and_eventually
    (eventually_ge_atTop (max k j))).exists
  replace hu : T i ^ q * (a - Z i) ≤ 2 := not_lt.mp hu
  change 2 < T (i + 1) ^ q * (a - Z (i + 1)) at hd
  obtain ⟨hk', hj⟩ := max_le_iff.mp hi
  refine ⟨i + 1, Nat.le_succ_of_le hj, fun n hn ht => ?_⟩
  have hn' := Nat.le_of_succ_le hn
  have hm := (hk i hk').2 n hn' (by
    rw [Nat.cast_succ]
    linarith only [ht, hc.step i])
  have hm' := (hk _ (Nat.le_succ_of_le hk')).1 n hn ht
  have hni := rpow_pos_of_pos (hc.pos n) q
  have h₁ : 2 < T n ^ q * (a - Z (i + 1)) := by
    have h₀ := pos_of_mul_pos_right (zero_lt_two.trans hd)
      (rpow_nonneg (hc.pos _).le _)
    exact hd.trans_le (mul_le_mul_of_nonneg_right
      (rpow_le_rpow (hc.pos _).le (hc.mono hn) hq.le) h₀.le)
  have h₂ : T n ^ q * (a - Z i) ≤ 4 := by
    rcases le_total (a - Z i) 0 with hh | hh
    · exact (mul_nonpos_of_nonneg_of_nonpos hni.le hh).trans (by norm_num)
    linarith only [hu, mul_le_mul_of_nonneg_right hm.1 hh]
  constructor
  · linarith only [h₁, hm'.2, mul_le_mul_of_nonneg_left
      (le_abs_self (Z n - Z (i + 1))) hni.le]
  linarith only [h₂, hm.2, mul_le_mul_of_nonneg_left (neg_le_abs (Z n - Z i)) hni.le]

theorem Slow.right (h : Slow T Z q) (hc : Clock T) (hq : 0 < q)
    (hz : ∀ x, MapClusterPt x atTop Z) (a : ℝ) :
    Dwell T (fun i => T i ^ q * (Z i - a) ∈ Icc (1 : ℝ) 5) := by
  have hz' (x : ℝ) : MapClusterPt x atTop (fun i => -Z i) := by
    obtain ⟨φ, hm, he⟩ := (hz (-x)).tendsto_subseq
    refine MapClusterPt.of_comp hm.tendsto_atTop (Tendsto.mapClusterPt ?_)
    simpa only [neg_neg, Function.comp_def] using he.neg
  simpa only [neg_sub_neg] using h.neg.left hc hq hz' (-a)

open Occupation

/-- Multiplying the sample size by a fixed factor gains only bounded
information, eventually. The bound can depend on the factor. -/
def BoundedGain (T : ℕ → ℝ) :=
  ∀ K : ℕ, ∃ C : ℕ, ∀ᶠ i in atTop, T (K * i) ≤ T i + C

theorem Dwell.high (hp : Dwell T p) (hc : Clock T) (hg : BoundedGain T) :
    UpperLimit (fraction Occupation.count p) 1 := by
  have hw (i) : 0 ≤ Occupation.count i := zero_le_one
  refine ⟨fun _ ha => Eventually.of_forall fun n =>
    (fraction_mem hw p n).2.trans_lt ha, fun b hb => ?_⟩
  have he := sub_pos.mpr hb
  obtain ⟨K, hK⟩ := exists_nat_gt (1 / (1 - b))
  have hK' : 0 < K := by exact_mod_cast (one_div_pos.mpr he).trans hK
  obtain ⟨C, hC⟩ := hg K
  refine frequently_atTop.mpr fun m => ?_
  obtain ⟨i, hi, hi', hm⟩ := ((hp C).and_eventually
    (hC.and (eventually_ge_atTop (max m 1)))).exists
  have hik := Nat.le_mul_of_pos_left i hK'
  have hmi := (le_max_left _ _).trans hm
  have hi₀ : 0 < (i : ℝ) := by exact_mod_cast (show 0 < i by omega)
  have hm₀ : 0 < mass Occupation.count (K * i) := by
    rw [mass_count, Nat.cast_mul]; positivity
  refine ⟨K * i, hmi.trans hik, ?_⟩
  have hf := fraction_off hw hik (p := fun n => ¬p n)
    (fun n hn h => h (hi n hn.1 ((hc.mono hn.2.le).trans hi')))
  rw [fraction_compl hm₀] at hf
  have hl : mass Occupation.count i / mass Occupation.count (K * i) < 1 - b := by
    rw [div_lt_iff₀ hm₀, mass_count, mass_count, Nat.cast_mul, ← mul_assoc]
    exact lt_mul_of_one_lt_left hi₀ ((div_lt_iff₀' he).mp hK)
  linarith only [hf, hl]

theorem Dwell.all (hp : Dwell T p) (hn : Dwell T (fun i => ¬p i))
    (hc : Clock T) (hg : BoundedGain T) : AllFrequencies Occupation.count p := by
  have hw : Weights Occupation.count :=
    ⟨fun _ => zero_le_one, by rw [funext mass_count]; exact tendsto_natCast_atTop_atTop⟩
  refine ⟨hw, fun _ => le_rfl, ⟨fun _ ha => Eventually.of_forall fun n =>
    ha.trans_le (fraction_mem hw.nonneg _ _).1, fun b hb => ?_⟩, hp.high hc hg⟩
  refine (((hn.high hc hg).frequent _ (sub_lt_self 1 hb)).and_eventually hw.positive).mono
    fun n hh => ?_
  have he := hh.1
  rw [fraction_compl hh.2] at he
  linarith only [he]

end Rati.Learning.Tube

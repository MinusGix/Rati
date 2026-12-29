/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.AdaptiveBlock

/-!
# Pair discrimination completely decides conversion to binary streams

On a joint mixture family with a uniformly nondegenerate binary
target and a nonnegative finite limiting input per output, compare
one-record triangular discriminations on all pairs. This criterion
is necessary and sufficient for vanishing joint error.
-/

noncomputable section
namespace Rati.Learning.SampleConversion
open Set Real Filter Topology CountSimulation Channel.MixtureBudget ProbDist

variable {A B Θ : Type*} [Fintype A] [Fintype B] {K : Channel Θ A ℝ} {L : Channel Θ B ℝ}
    {U : Channel Θ Bool ℝ} {r v ε : ℝ} {M N : ℕ → ℕ}

/-- Use a block of inputs as one observation in a simulator. -/
theorem regroup {j m n : ℕ} (h : ((K.iid j).iid m).Simulates (L.iid n) ε) :
    (K.iid (m * j)).Simulates (L.iid n) ε := by
  obtain ⟨G,hG⟩ := h
  let H : Channel (Fin (m * j) → A) (Fin n → B) ℝ := ⟨fun w => G (blocks j m w)⟩
  refine ⟨H,fun x => ?_⟩
  have he : H.comp (K.iid (m * j)) x = G.comp ((K.iid j).iid m) x := by
    ext y
    exact block_law (K x) (fun u => G u y)
  rw [he]
  exact hG x

/-- A target with the same law at every state can always be
generated from scratch, at any sample sizes. -/
theorem constant_target [Nonempty Θ] (h : ∀ x y, L x = L y) :
    Vanishing K L M N := by
  let z := Classical.arbitrary Θ
  intro ε he
  filter_upwards with i
  let G : Channel (Fin (M i) → A) (Fin (N i) → B) ℝ := ⟨fun _ => (L z).iid (N i)⟩
  refine ⟨G,fun x => ?_⟩
  have hg : G.comp (K.iid (M i)) x = L.iid (N i) x := by
    ext w
    rw [Channel.comp_apply]
    change (∑ a, K.iid (M i) x a * (L z).iid (N i) w) = (L x).iid (N i) w
    rw [← Finset.sum_mul, sum_eq_one, one_mul, h z x]
  rw [hg, tvDist_self]
  exact he.le

theorem Comparison.sufficient [Nonempty Θ] (h : Comparison K U r)
    (ha : JointlyAffine K U) (hr : 0 ≤ r) (hv : 0 < v)
    (hu : ∀ x, v ≤ coinVar (U x true))
    (hn : Tendsto N atTop atTop) (hs : AtLeast M N r) :
    Vanishing K U M N := by
  rcases hr.eq_or_lt with hzero|hr
  · obtain ⟨z,hz⟩ := covers_anchor ha
    apply constant_target
    intro x y
    have he := h.coin_bound ha hv hu hz x y
    have he' : U x true = U y true := by
      rw [← hzero, zero_mul, zero_mul] at he
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((sq_nonneg _).antisymm he).symm)
    ext b
    cases b with
    | false => rw [complement, complement, he']
    | true => exact he'
  intro ε he
  have hz : 0 < 3 / √v + 2 := by positivity
  obtain ⟨t,ht,hε⟩ := exists_between (div_pos he hz)
  have hu' := (lt_div_iff₀' hz).mp hε
  let u := √(1 + t ^ 3)
  have hu₁ : 1 < u := by
    apply lt_sqrt_of_sq_lt
    rw [one_pow]
    exact lt_add_of_pos_right _ (by positivity)
  have hu₂ : u * u = 1 + t ^ 3 := by rw [← sq, sq_sqrt (by positivity)]
  have hp := zero_lt_one.trans hu₁
  obtain ⟨j,hj,f,hf,hb⟩ := h.block ha hr hv hu (lt_mul_of_one_lt_right hr hu₁)
  have hj' : 0 < (j:ℝ) := by positivity
  obtain ⟨a,b,ha',hb',hl,hp'⟩ := proportions (div_pos hr hj') (sub_pos.mpr hu₁)
  rw [add_sub_cancel] at hp'
  have h₁ : (↑((a + 2)*j : ℕ) : ℝ) < r * b := by
    rw [Nat.cast_mul]
    rwa [div_mul_eq_mul_div, lt_div_iff₀ hj'] at hl
  have h₂ : r * u / j * b ≤ (1 + t ^ 3) * a := by
    have hh := mul_le_mul_of_nonneg_left hp' hp.le
    rw [← mul_assoc u u, hu₂] at hh
    simpa only [show r * u / j * b = u * (r / j * b) by ring] using hh
  have hg (x : Θ) : -(b * t ^ 3) ≤ gap (K.iid j x) f a b := by
    apply gap_bound _ _ ha' (by positivity) h₂
    · rw [hf]
      exact ⟨hv.le.trans (hu x),coinVar_le _⟩
    rw [hf]
    exact hb x
  apply hs.blocks hn hb' h₁
  filter_upwards [large_blocks (K.iid j) U f ha' hb' ht hu' hg hf hv hu] with n h'
  rw [← Nat.mul_assoc]
  exact regroup h'

/-- Every lower bound on comparison rates is a lower bound on the
asymptotic input per output, even for oscillating sample ratios. -/
theorem Vanishing.atLeast (h : Vanishing K L M N)
    (ha : JointlyAffine K L) (hn : Tendsto N atTop atTop)
    (hl : ∀ c, 0 ≤ c → Comparison K L c → r ≤ c) : AtLeast M N r := by
  intro c hc hc'
  have hh : ¬ Comparison K L c := fun he => hc'.not_ge (hl c hc he)
  unfold Comparison at hh
  push Not at hh
  obtain ⟨x,y,hxy⟩ := hh
  obtain ⟨e,ht,hs⟩ := vanishing_iff.mp h
  exact ha.necessary hs hn ht hc hxy

theorem Vanishing.comparison (h : Vanishing K L M N)
    (ha : JointlyAffine K L) (hr : 0 ≤ r) (hn : Tendsto N atTop atTop)
    (hm : ∀ c > r, ∃ᶠ i in atTop, (M i : ℝ) / N i ≤ c) :
    Comparison K L r := by
  intro x y
  by_contra! bad
  have hc : Continuous (fun c : ℝ => c * (K x).triangular (K y)) := by fun_prop
  have he := (hc.continuousWithinAt (s := Ioi r)).tendsto.eventually
    (gt_mem_nhds bad)
  obtain ⟨c,h₁,h₂⟩ := (eventually_mem_nhdsWithin.and he).exists
  have hcr : r < c := h₁
  obtain ⟨e,ht,hs⟩ := vanishing_iff.mp h
  obtain ⟨i,hmi,hi,hni⟩ := ((hm c hcr).and_eventually
    ((ha.necessary hs hn ht (x := x) (y := y) (hr.trans hcr.le) h₂).and
      (hn.eventually (eventually_gt_atTop 0)))).exists
  exact hi.not_ge ((div_le_iff₀ (by positivity : 0 < (N i:ℝ))).mp hmi)

theorem Vanishing.necessary (h : Vanishing K L M N)
    (ha : JointlyAffine K L) (hr : 0 ≤ r)
    (hn : Tendsto N atTop atTop) (hm : Tendsto (fun i => (M i : ℝ) / N i) atTop (𝓝 r)) :
    Comparison K L r :=
  h.comparison ha hr hn fun _ hc => (hm.eventually_le_const hc).frequently

/-- No topology on states or common support on source rows is required. -/
theorem coin_iff [Nonempty Θ] (ha : JointlyAffine K U)
    (hr : 0 ≤ r) (hv : 0 < v) (hu : ∀ x, v ≤ coinVar (U x true))
    (hn : Tendsto N atTop atTop) (hm : Tendsto (fun i => (M i : ℝ) / N i) atTop (𝓝 r)) :
    Vanishing K U M N ↔ Comparison K U r :=
  ⟨fun h => h.necessary ha hr hn hm,
    fun h => h.sufficient ha hr hv hu hn (AtLeast.of_converges hn hm)⟩

end Rati.Learning.SampleConversion

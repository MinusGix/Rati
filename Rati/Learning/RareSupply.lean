/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.RareCounts
import Rati.Learning.SampleExtension
import Rati.Learning.BoundaryScore
import Rati.Learning.MixturePolynomial

/-!
# Generating the sample near either endpoint

Convert each reading to an occurrence with probability given by
a bounded score divided by the rate. Thin to an integral number
of trials per output, then repack their successes.
-/

noncomputable section
namespace Rati.Learning.SampleConversion
open Set Real Filter Topology CountSimulation Channel.MixtureBudget ProbDist

namespace Rare

variable {Θ A : Type*} [Fintype A] {M N : ℕ → ℕ} {K : Channel Θ A ℝ}
    {U : Channel Θ Bool ℝ} {r t ε : ℝ} {b : ℕ} {a : Bool}

def coin (p : ℝ) (hp : p ∈ Icc (0 : ℝ) 1) : ProbDist Bool ℝ :=
  mix p hp.1 hp.2 (dirac false) (dirac true)

theorem coin_true {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) : coin p hp true = p := by
  simp [coin]

theorem unit_source (h : Table K U true r) (hr : 0 < r) :
    ∃ V : Channel Θ Bool ℝ, K.BlackwellDominates V ∧
      ∀ x, V x true = U x true / r := by
  obtain ⟨f,hf,he⟩ := h
  let G : Channel A Bool ℝ := ⟨fun i => coin (f i / r)
    ⟨div_nonneg (hf i).1 hr.le,(div_le_one hr).mpr (hf i).2⟩⟩
  refine ⟨G.comp K,⟨G,rfl⟩,fun x => ?_⟩
  have hg (i) : G i true = f i / r := by simp [G,coin]
  rw [Channel.comp_apply,← he,expect,Finset.sum_div]
  simp_rw [hg,mul_div_assoc]

theorem source (h : Table K U true r) (hr : 0 < r) (hb : r ≤ b)
    (hn : Tendsto N atTop atTop) (hs : AtLeast M N r) :
    ∃ J : Channel Θ Bool ℝ, (∀ x, U x true = b * J x true) ∧
      Vanishing K J M (fun i => N i * b) := by
  have hp := hr.trans_le hb
  obtain ⟨V,hu,hv⟩ := unit_source h hr
  let Q := coin (r/b) ⟨(div_pos hr hp).le,(div_le_one hp).mpr hb⟩
  have hq : Q true = r/b := coin_true _
  refine ⟨thin Q false id V,fun x => ?_,?_⟩
  · change U x true = b * (Q.prod (V x)).map (expose false id) true
    simp [map_apply,Fintype.sum_prod_type,expose,hq,hv]
    field_simp
  have hb' := Nat.cast_pos.mp hp
  have ht : Tendsto (fun i => N i * b) atTop atTop :=
    tendsto_atTop_mono (fun i => Nat.le_mul_of_pos_right (N i) hb') hn
  refine thinning K V Q false id (r := 1) ?_ (by rw [hq]; positivity) ht ?_
  · intro J hj hh ε he
    filter_upwards [identity_rate K hj hh ε he] with i hi
    simpa only [add_zero] using hi.trans (Channel.simulates_zero.mpr (hu.iid (J i)))
  intro c hc hc'
  rw [one_mul,hq,lt_div_iff₀ hp] at hc'
  filter_upwards [hs _ (mul_nonneg hc hp.le) hc'] with i hi
  rwa [Nat.cast_mul, mul_comm (N i : ℝ), ← mul_assoc]

def orient (U : Channel Θ Bool ℝ) (a : Bool) : Channel Θ Bool ℝ :=
  ⟨fun x => coin (U x a) ⟨(U x).nonneg _, (U x).le_one _⟩⟩

theorem orient_true (U : Channel Θ Bool ℝ) (a : Bool) (x : Θ) :
    orient U a x true = U x a := by simp [orient,coin]

theorem restore (U : Channel Θ Bool ℝ) (a : Bool) :
    (orient U a).BlackwellDominates U := by
  refine ⟨Channel.ofDet (fun b => if b then a else !a), ?_⟩
  ext x b
  rw [Channel.comp_apply, Fintype.sum_bool, complement (orient U a x), orient_true]
  cases a <;> cases b <;> simp [complement (U x)]

/-- Uniform error on the entire strip where one outcome is rare. -/
theorem supply (h : Table K U a r) (hr : 0 < r)
    (ht : ∀ x, U x a ≤ t) (hl : t ≤ 1 / 2)
    (hn : Tendsto N atTop atTop) (hs : AtLeast M N r) (he : 0 < ε) :
    ∀ᶠ i in atTop, (K.iid (M i)).Simulates (U.iid (N i)) (ε + 8*t) := by
  have hu : Table K (orient U a) true r := by
    simpa only [Table,orient_true] using h
  let n i := N i / 4 + 1
  let J i := (n i + n i) + (n i + n i)
  have hj (i) : N i ≤ J i := by unfold J n; omega
  have ht' := tendsto_atTop_mono hj hn
  have hs' : AtLeast M J r := by
    simpa only [Nat.sub_zero] using hs.allowance hn 0 4
      (J := J) (by intro i; unfold J n; omega)
  obtain ⟨b,hb⟩ := exists_nat_gt r
  obtain ⟨V,hv,hw⟩ := source hu hr hb.le ht' hs'
  filter_upwards [hw ε he] with i hi
  have h₁ := repack hv (Nat.cast_pos.mp (hr.trans hb)) (by simpa only [orient_true] using ht)
    hl (by unfold n; omega : 0 < n i)
  have h₂ := (hi.trans h₁).trans (Channel.simulates_zero.mpr ((restore U a).iid (J i)))
  rw [add_zero] at h₂
  exact resize h₂ le_rfl (hj i)

end Rare

end Rati.Learning.SampleConversion

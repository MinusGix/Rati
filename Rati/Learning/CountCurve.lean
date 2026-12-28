/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.CountApproximation
import Mathlib.Topology.Order.Monotone

/-! # Pointwise limits of empirical threshold curves

Every nondecreasing function into the unit interval is attained along
a single subsequence. No continuity convention at jumps or limits
at infinity are imposed on that function.
-/

noncomputable section
namespace Rati.Learning.Tube
open Filter Set Real
open scoped Topology

variable {Y S T D U V W Z : ℕ → ℝ} {p q : ℕ → Prop} {a b c x y ε : ℝ}
variable {R : ℕ → ℝ} {C K L t u d s : ℝ} {f : ℝ → ℝ}
open Occupation
variable {δ : ℝ} {n i j m : ℕ}
variable {F : ℝ → ℝ} {s : Finset ℝ}
variable {φ : ℕ → ℕ} {D : ℕ → ℝ → ℝ}

def belowCount (Y : ℕ → ℝ) (n : ℕ) (b : ℝ) :=
  fraction Occupation.count (fun i => Y i < b) n

theorem belowCount_mono (Y : ℕ → ℝ) (n : ℕ) : Monotone (belowCount Y n) :=
  fun _ _ hab => fraction_mono count_weights.nonneg (fun _ hi => hi.trans_le hab) _

def ShareCurve (F : ℝ → ℝ) := Monotone F ∧ ∀ b, F b ∈ Icc (0 : ℝ) 1

def CurveLimit (D : ℕ → ℝ → ℝ) (φ : ℕ → ℕ) (F : ℝ → ℝ) :=
  ∀ b, Tendsto (fun k => D (φ k) b) atTop (𝓝 (F b))

theorem PrefixSupport.approx (h : PrefixSupport Y) (hF : ShareCurve F) (hs : s.Nonempty)
    (he : 0 < ε) : ∃ᶠ n in atTop, ∀ b ∈ s, |belowCount Y n b - F b| < ε := by
  have hd : 0 < ε / 3 := by positivity
  obtain ⟨f, hf, η, hη, hr⟩ := profile_ramps hs hF.1 hd
  have ht := (tendsto_natCast_atTop_atTop.const_mul_atTop hd).eventually (eventually_gt_atTop 1)
  refine ((h f hf.continuousOn _ hd _ hη).and_eventually ht).mono fun n hn b hb => ?_
  rw [← show 3 * (ε / 3) = ε by ring]
  apply count_approximation (hF.2 b) hd hn.2
  · intro j hj h₁ h₂
    linarith only [(abs_lt.mp (hn.1 j hj h₁)).2, (hr b hb _).1 h₂]
  intro j hj h₁ hh
  have hl : ε / 3 ≤ relativeIndex j n := by linarith only [(hF.2 b).1, h₁]
  linarith only [(abs_lt.mp (hn.1 j hj hl)).1, (hr b hb _).2 h₁, hh]

theorem diagonal {P : ℕ → ℕ → Prop} (h : ∀ k, ∃ᶠ n in atTop, P k n) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ k, P k (φ k) := by
  choose f hf using fun k n => ((h k).and_eventually (eventually_gt_atTop n)).exists
  let φ := fun k => Nat.rec (motive := fun _ => ℕ) (f 0 0) (fun i n => f (i + 1) n) k
  refine ⟨φ, strictMono_nat_of_lt_succ (fun k => (hf (k + 1) (φ k)).2), ?_⟩
  rintro (_ | k)
  · exact (hf 0 0).1
  exact (hf (k + 1) (φ k)).1

theorem curve_diagonal (h : ∀ s : Finset ℝ, s.Nonempty → ∀ ε > (0 : ℝ),
    ∃ᶠ n in atTop, ∀ b ∈ s, |D n b - F b| < ε) (z : ℕ → ℝ) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ b ∈ range z, Tendsto (fun k => D (φ k) b) atTop (𝓝 (F b)) := by
  classical
  have hs (k : ℕ) : ((Finset.range (k + 1)).image z).Nonempty :=
    ⟨z k, Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr k.lt_succ_self, rfl⟩⟩
  obtain ⟨φ, hp, he⟩ := diagonal fun k => h _ (hs k) _ (by positivity : (0 : ℝ) < 1 / (k + 1 : ℝ))
  refine ⟨φ, hp, ?_⟩
  rintro _ ⟨m, rfl⟩
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [eventually_ge_atTop m, tendsto_one_div_add_atTop_nhds_zero_nat.eventually
    (gt_mem_nhds hε)] with k hk ht
  rw [Real.dist_eq]
  exact (he k _ (Finset.mem_image.mpr
    ⟨m, Finset.mem_range.mpr (Nat.lt_succ_of_le hk), rfl⟩)).trans ht

theorem curve_of_rationals (hm : ∀ n, Monotone (D n))
    (hr : ∀ q : ℚ, Tendsto (fun k => D (φ k) q) atTop (𝓝 (F q))) (hb : ContinuousAt F b) :
    Tendsto (fun k => D (φ k) b) atTop (𝓝 (F b)) := by
  refine tendsto_order.mpr ⟨fun x hx => ?_, fun y hy => ?_⟩
  · obtain ⟨δ, hd, hh⟩ := Metric.continuousAt_iff.mp hb _ (sub_pos.mpr hx)
    obtain ⟨q, hq, hq'⟩ := exists_rat_btwn (sub_lt_self b hd)
    have hu := hh (x := (q : ℝ)) (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith)
    rw [Real.dist_eq, abs_lt] at hu
    exact ((hr q).eventually (lt_mem_nhds (show x < F q by linarith only [hu.1]))).mono
      fun k hk => hk.trans_le (hm _ hq'.le)
  obtain ⟨δ, hd, hh⟩ := Metric.continuousAt_iff.mp hb _ (sub_pos.mpr hy)
  obtain ⟨q, hq, hq'⟩ := exists_rat_btwn (lt_add_of_pos_right b hd)
  have hu := hh (x := (q : ℝ)) (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith)
  rw [Real.dist_eq, abs_lt] at hu
  exact ((hr q).eventually (gt_mem_nhds (show F q < y by linarith only [hu.2]))).mono
    fun k hk => (hm _ hq.le).trans_lt hk

theorem PrefixSupport.curve (h : PrefixSupport Y) (hF : ShareCurve F) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ CurveLimit (belowCount Y) φ F := by
  have hc := hF.1.countable_not_continuousAt.union (countable_range fun q : ℚ => (q : ℝ))
  obtain ⟨z, hz⟩ := hc.exists_eq_range ⟨↑(0 : ℚ), Or.inr ⟨0, rfl⟩⟩
  obtain ⟨φ, hp, he⟩ := curve_diagonal (D := belowCount Y) (F := F)
    (fun _ hs _ hε => h.approx hF hs hε) z
  rw [← hz] at he
  refine ⟨φ, hp, fun b => ?_⟩
  by_cases hb : ContinuousAt F b
  · exact curve_of_rationals (belowCount_mono Y) (fun q => he _ (Or.inr ⟨q, rfl⟩)) hb
  exact he _ (Or.inl hb)

theorem CurveLimit.share (h : CurveLimit (belowCount Y) φ F) : ShareCurve F := by
  refine ⟨fun x y hxy => le_of_tendsto_of_tendsto' (h x) (h y)
    (fun k => belowCount_mono Y (φ k) hxy), fun b => ?_⟩
  exact isClosed_Icc.mem_of_tendsto (h b) (Eventually.of_forall fun k =>
    fraction_mem count_weights.nonneg _ (φ k))

theorem PrefixSupport.curve_iff (h : PrefixSupport Y) :
    (∃ φ : ℕ → ℕ, StrictMono φ ∧ CurveLimit (belowCount Y) φ F) ↔ ShareCurve F :=
  ⟨fun ⟨_, _, he⟩ => he.share, h.curve⟩

end Rati.Learning.Tube

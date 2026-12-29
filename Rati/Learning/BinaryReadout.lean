/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.BinaryEstimate
import Rati.Learning.BinaryProtocols

/-!
# Recovering a scalar from a small binary bias

One question works when at each precision its probability of yes
determines the answer to that precision, even after perturbations
large compared with the reciprocal square root of total strength.
The same argument works on a share of the available links.
-/

noncomputable section
namespace Rati.Learning.BinaryLink
open Filter Set
open scoped Topology

open Experiments Real

variable {Θ : Type*} {Y U : ℕ → Type*} [∀ i, Fintype (Y i)] [∀ i, Fintype (U i)]
    {N : ℕ → ℕ} {K : ∀ i, Fin (N i) → Channel Bool (Y i) ℝ}
    {p : Sequence Θ U} {f : Θ → ℝ}

/-- Asking the same binary question at every position of a stage
can tolerate a probability error r with arbitrarily large r²S. -/
def Readable (K : ∀ i, Fin (N i) → Channel Bool (Y i) ℝ)
    (p : Sequence Θ U) (f : Θ → ℝ) : Prop :=
  ∀ ε > 0, ∀ B > (0 : ℝ), ∀ᶠ i in atTop, ∃ (b : U i → Bool) (r : ℝ) (d : ℝ → ℝ),
    r ∈ Ioc (0 : ℝ) 1 ∧ B ≤ r ^ 2 * total (K i) ∧
      ∀ x z, |z - (p i x).map b true| < r → |d z - f x| < ε

theorem total_nonneg {V : Type*} [Fintype V] {m : ℕ} (L : Fin m → Channel Bool V ℝ) :
    0 ≤ total L := Finset.sum_nonneg fun _ _ => (strength_mem _).1

theorem total_bound {V : Type*} [Fintype V] {m : ℕ} (L : Fin m → Channel Bool V ℝ) :
    total L ≤ m := by
  simpa [total] using Finset.sum_le_sum (s := Finset.univ) (fun j _ => (strength_mem (L j)).2)

theorem Readable.grows (h : Readable K p f) : Tendsto (fun i => total (K i)) atTop atTop := by
  refine tendsto_atTop.mpr fun B => ?_
  filter_upwards [h 1 one_pos (max B 1) (by positivity)] with i a
  obtain ⟨_, _, _, hr, e, _⟩ := a
  exact ((le_max_left _ _).trans e).trans
    (mul_le_of_le_one_left (total_nonneg _) (pow_le_one₀ hr.1.le hr.2))

theorem tail_threshold (C : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ B > (0 : ℝ), C * (2 * exp (-B / 2)) < ε := by
  have h : Tendsto (fun B : ℝ => C * (2 * exp (-B / 2))) atTop (𝓝 0) := by
    have t := tendsto_neg_atTop_atBot.atBot_div_const (by norm_num : (0 : ℝ) < 2)
    simpa using ((Real.tendsto_exp_atBot.comp t).const_mul 2).const_mul C
  exact ((eventually_gt_atTop 0).and (h.eventually_lt_const hε)).exists

theorem Readable.common (h : Readable K p f) : CommonTest K p f := by
  let J (i : ℕ) := (U i → Bool) × ((Fin (N i) → Y i) → ℝ)
  let _ : ∀ i, Nonempty (J i) := fun _ => ⟨fun _ => false, fun _ => 0⟩
  let A (i : ℕ) (a : J i) (x : Θ) :=
    ProbDist.pi (fun j => ((p i x).map a.1).bind (K i j).kernel)
  suffices ∃ a : ∀ i, J i, Uniform (fun i => A i (a i)) f (fun i => (a i).2) by
    obtain ⟨a, ha⟩ := this
    exact ⟨fun i => (a i).1, fun i => (a i).2, ha⟩
  apply uniform_select_law A (fun _ a => a.2)
  intro ε hε
  obtain ⟨B, hB, hb⟩ := tail_threshold 1 hε
  rw [one_mul] at hb
  filter_upwards [h ε hε B hB, h.grows.eventually (eventually_gt_atTop 0)] with i hi hS
  obtain ⟨b, r, d, hr, e, u⟩ := hi
  let q := fun _ : Fin (N i) => ()
  have l : load (K i) q () = total (K i) := by simp [load, total, q]
  refine ⟨⟨b, fun w => d (estimate (K i) q w ())⟩, fun x => ?_⟩
  have b' := tail (K i) q (fun _ => (p i x).map b) () hr (l.symm ▸ hS)
  rw [l, neg_mul] at b'
  apply le_trans (ProbDist.chance_mono _ ?_) (b'.trans (le_trans ?_ hb.le))
  · intro w hw
    rw [Real.dist_eq] at hw
    exact le_of_not_gt fun a => hw.not_gt (u x _ a)
  gcongr

/-- A deterministic sign can be calibrated to any fixed bias tolerance
while retaining arbitrarily large squared scale times total strength. -/
def Calibrated (K : ∀ i, Fin (N i) → Channel Bool (Y i) ℝ)
    (p : Sequence Θ U) (f : Θ → ℝ) : Prop :=
  ∀ ε > 0, ∀ B > (0 : ℝ), ∀ᶠ i in atTop,
    ∃ (b : U i → Bool) (a : ℝ), a ∈ Ioc (0 : ℝ) 1 ∧ B ≤ total (K i) * a ^ 2 ∧
      ∀ x, |(2 * (p i x).map b true - 1) / a - f x| ≤ ε

/-- A calibrated sign with vanishing fixed-precision bias suffices
if the squared scale times the total strength can be made large. -/
theorem readable_of_bias (h : Calibrated K p f) :
    Readable K p f := by
  intro ε hε B hB
  let v := min 1 (ε / 4)
  have hv : 0 < v := by unfold v; positivity
  filter_upwards [h _ (half_pos hε) _ (div_pos hB (sq_pos_of_pos hv))] with i hi
  obtain ⟨b, a, ha, e, u⟩ := hi
  refine ⟨b, v * a, fun z => (2 * z - 1) / a,
    ⟨mul_pos hv ha.1, (mul_le_of_le_one_right hv.le ha.2).trans (min_le_left _ _)⟩, ?_,
    fun x z hz => ?_⟩
  · rw [mul_pow, mul_comm (v^2), mul_assoc, mul_comm (v^2), ← mul_assoc]
    exact (div_le_iff₀ (sq_pos_of_pos hv)).mp (by rwa [mul_comm] at e)
  apply (abs_sub_le _ ((2 * (p i x).map b true - 1) / a) _).trans_lt
  rw [← sub_div, sub_sub_sub_cancel_right, ← mul_sub, abs_div, abs_mul, abs_of_pos ha.1,
    abs_of_pos zero_lt_two]
  have t : 2 * |z - (p i x).map b true| / a < 2 * v :=
    (div_lt_iff₀ ha.1).mpr (by linarith only [hz])
  linarith only [t, u x, show v ≤ ε / 4 from min_le_right _ _]

end Rati.Learning.BinaryLink

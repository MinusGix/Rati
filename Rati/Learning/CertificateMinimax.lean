/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.CertificateEstimate

/-!
# The exact cost of checking whether evidence is conclusive

When the true-input law is known, just two labels give a
matching lower bound at every sample size. The same answer
holds on every nontrivial finite alphabet.
-/

noncomputable section
namespace Rati.Learning.SampleConversion.BinarySource.Calibration
open Set Real Filter Topology ProbDist

variable {Y : Type*} [Fintype Y] {d t : ℝ} {m : ℕ}

open Classical in
/-- Keep the true row fixed at y. Either x is the only possible
reading on false or y occurs there as well. -/
def pair (x y : Y) (ht : t ∈ Icc (0 : ℝ) 1) : Channel Bool Y ℝ where
  kernel b := if b then dirac y else mix t ht.1 ht.2 (dirac x) (dirac y)

theorem pair_floor {x y : Y} (h : x ≠ y) (ht : t ∈ Icc (0 : ℝ) 1)
    (hd : d ≤ 1 - t) (hr : t = 0 ∨ d ≤ t) : Floor (pair x y ht false) d := by
  classical
  intro i
  by_cases he : i = x
  · simpa [pair,he,h] using (fun _ : 0 < 1 - t => hd)
  by_cases hf : i = y
  · simp only [pair,Bool.false_eq_true,ite_false,mix_apply,dirac_apply,ite_eq_right he,
      ite_eq_left hf,mul_zero,mul_one,zero_add]
    exact fun hp => hr.resolve_left hp.ne'
  simp [pair,he,hf]

open Classical in
theorem pair_cert {x y : Y} (h : x ≠ y) (ht : t ∈ Icc (0 : ℝ) 1) :
    certified (pair x y ht) true = if t = 0 then 1 else 0 := by
  classical
  rw [certified,Finset.sum_eq_single y]
  · simp [pair,h.symm]
  · intro i _ hi
    simp [pair,hi]
  simp

theorem point_bound {x y : Y} (h : x ≠ y) (ht : t ∈ Icc (0 : ℝ) 1)
    (f : (Fin m → Y) → ℝ) (a : ℝ) :
    (1 - t)^m * (f (fun _ => x) - a)^2 ≤
      ((pair x y ht false).iid m).expect (fun z => (f z-a)^2) := by
  classical
  have he : (pair x y ht false).iid m (fun _ => x) = (1 - t)^m := by
    simp [iid_apply,pair,h]
  rw [← he,expect]
  exact Finset.single_le_sum (f:=fun z => (pair x y ht false).iid m z * (f z-a)^2)
    (fun i _ => mul_nonneg (((pair x y ht false).iid m).nonneg i) (sq_nonneg _))
    (Finset.mem_univ (fun _ => x))

def loss (K : Channel Bool Y ℝ) (f : ProbDist Y ℝ → (Fin m → Y) → ℝ) :=
  ((K false).iid m).expect (fun w => (f (K true) w-certified K true)^2)

theorem lower [Nontrivial Y] (hd : d ∈ Ioc (0 : ℝ) (1 / 2))
    (f : ProbDist Y ℝ → (Fin m → Y) → ℝ) :
    ∃ K, Floor (K false) d ∧ risk d m ≤ loss K f := by
  classical
  obtain ⟨x,y,h⟩ := exists_pair_ne Y
  have h₁ : d ≤ 1 := by linarith only [hd.2]
  let z := f (dirac y) (fun _ => x)
  rcases le_total z (weight d m) with hz|hz
  · have h₀ : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl,zero_le_one⟩
    refine ⟨pair x y h₀,pair_floor h h₀ (by linarith) (Or.inl rfl),?_⟩
    rw [loss,pair_cert h h₀,ite_eq_left (rfl : (0 : ℝ) = 0)]
    refine le_trans ?_ (point_bound h h₀ _ _)
    change risk d m ≤ (1-0 : ℝ)^m * (z-1)^2
    rw [sub_zero,one_pow,one_mul,risk,← neg_sq (z-1),neg_sub]
    exact pow_le_pow_left₀ (sub_nonneg.mpr (weight_mem _ _).2) (sub_le_sub_left hz _) _
  have hh : d ∈ Icc (0 : ℝ) 1 := ⟨hd.1.le,h₁⟩
  refine ⟨pair x y hh,pair_floor h hh (by linarith only [hd.2]) (Or.inr le_rfl),?_⟩
  rw [loss,pair_cert h hh,ite_eq_right hd.1.ne']
  refine le_trans ?_ (point_bound h hh _ _)
  change risk d m ≤ (1-d)^m * (z-0)^2
  rw [sub_zero,← balanced h₁,mul_comm]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (weight_mem _ _).1 hz _)
    (pow_nonneg (sub_nonneg.mpr h₁) m)

theorem sharp (Y : Type*) [Fintype Y] [Nontrivial Y] (m : ℕ)
    (hd : d ∈ Ioc (0 : ℝ) (1 / 2)) :
    IsLeast {r : ℝ | ∃ f : ProbDist Y ℝ → (Fin m → Y) → ℝ,
      ∀ K, Floor (K false) d → loss K f ≤ r} (risk d m) := by
  refine ⟨⟨estimate d,fun K h => upper K (by linarith only [hd.2]) h m⟩,?_⟩
  rintro r ⟨f,hf⟩
  obtain ⟨K,h,hk⟩ := lower hd f
  exact hk.trans (hf K h)

end Rati.Learning.SampleConversion.BinarySource.Calibration

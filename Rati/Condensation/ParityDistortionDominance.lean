/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityDistortionShape
import Rati.Condensation.ParityDistortionWords
import Rati.Condensation.ParityRiskSolution

/-!
# One long record beats all one-pair optima in both criteria
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Words.Distortion
open Real Set TwoReader Masks Rati.Learning

open Filter Priority

variable (n : Noise)

/-- The better reader's error on the one-pair optimum, choosing
the more informative solution in case of a tie. -/
def onePairFloor : ℝ :=
  if n.p ≤ star.p then n.p/2 else Risk.pinned n true

theorem optimal_floor {U V E : Type} [Fintype U] [Fintype V] [Fintype E]
    {μ : Law U} {ν : Law V} {ρ : Law E} {proj : E → Masks.World U V}
    {Y : Finset Bool → Type} {a : (B : Finset Bool) → E → Y B}
    (push : ρ.Push (Masks.law n μ ν) proj) (dec : Decodes (fun i => Masks.obs i ∘ proj) a)
    (opt : worst ρ (fun i => Masks.obs i ∘ proj) a = optimum n)
    (i : Bool) (g : Y Finset.univ → Bool) :
    onePairFloor n ≤ ρ.error (Masks.parity i ∘ proj) (a Finset.univ) g := by
  rcases Risk.optimal push dec opt with ⟨low,_,h⟩|⟨high,h⟩
  · rw [onePairFloor,ite_eq_left low]
    exact (h i).2 g
  have l (j : Bool) : onePairFloor n ≤ Risk.pinned n j := by
    have hs : onePairFloor n ≤ Risk.pinned n true := by
      unfold onePairFloor
      split
      · linarith only [n.pos,Weak.corr_pos n,Risk.worse_than_copy high]
      exact le_rfl
    cases j
    · exact hs.trans (Risk.better_second high).le
    exact hs
  rcases h with ⟨_,f⟩|⟨_,f⟩
  · exact (l i).trans ((f i).2 g)
  exact (l (!i)).trans ((f i).2 g)

/-- Matching the gate's prediction error still gives a strict
saving over the gate's excess. -/
theorem at_gate :
    cost n.p (n.p/2) = binEntropy n.p - binEntropy (n.p/2) ∧
    cost n.p (n.p/2) < binEntropy n.p/2 := by
  have h := strictConcave_binEntropy.2
    (show n.p ∈ Icc (0 : ℝ) 1 from ⟨n.pos.le,by linarith only [n.small]⟩)
    (show (0 : ℝ) ∈ Icc (0 : ℝ) 1 by simp) n.pos.ne'
    (by norm_num : (0 : ℝ) < 1/2) (by norm_num : (0 : ℝ) < 1/2) (by norm_num)
  simp only [smul_eq_mul,binEntropy_zero,mul_zero,add_zero,one_div,inv_mul_eq_div] at h
  rw [cost_product n (by linarith only [n.pos]) (by nlinarith only [sq_nonneg n.p])]
  exact ⟨rfl,by linarith only [h]⟩

/-- Strictly improve both the prediction errors and the excess,
even compared with the best one-pair optimum for each reader.
One fixed target and one positive margin work at all large lengths. -/
theorem dominates :
    ∃ t ∈ Icc 0 n.p, t < onePairFloor n ∧
      ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ k : ℕ in atTop, Code n k t (k * (optimum n - δ)) := by
  have lt : cost n.p (onePairFloor n) < optimum n := by
    unfold onePairFloor
    split
    next low =>
      rw [optimum_eq_pinScore,pinScore_before n low]
      exact (at_gate n).2
    next high =>
      have g : n.p < Risk.pinned n true := by
        linarith only [Risk.worse_than_copy (le_of_not_ge high),Weak.corr_pos n]
      rw [cost,ite_eq_left g.le]
      exact below_one_pair n
  have pos : 0 < onePairFloor n := by
    unfold onePairFloor
    split
    · exact half_pos n.pos
    next high =>
      linarith only [Risk.worse_than_copy (le_of_not_ge high),Weak.corr_pos n,n.pos]
  obtain ⟨t,h,l,g⟩ := improve_target n pos lt
  exact ⟨t,h,l,eventually_below h g⟩

/-- More generally, any strictly positive mean error budget attained
at finite length can be improved together with the actual cost per
pair. The new target is met separately by both readers. -/
theorem improve_finite {k : ℕ} {E X : Type} [Fintype E] {μ : Law E}
    {z : E → Fin k → Bool × Bool} {x : Bool → E → X}
    {Y : Finset Bool → Type} {s : (I : Finset Bool) → E → Y I}
    {t : ℝ} (ht : 0 < t) (hk : 0 < k) (push : μ.Push ((square n).iid k) z)
    (finer : ∀ i, Function.FactorsThrough (words k read i ∘ z) (x i))
    (same : info μ x ≤ info ((square n).iid k) (words k read)) (dec : Decodes x s)
    (d : Y Finset.univ → Fin k → Bool × Bool)
    (budget : testLoss read μ z (s Finset.univ) d loss ≤ k * t) :
    ∃ u ∈ Icc 0 n.p, u < t ∧ ∃ δ : ℝ, 0 < δ ∧
      ∀ᶠ m : ℕ in atTop, Code n m u (m * (worst μ x s / k - δ)) := by
  have bound := strict_prediction ht hk push finer same dec d budget
  rw [mul_comm,← lt_div_iff₀ (Nat.cast_pos.mpr hk)] at bound
  obtain ⟨u,h,l,g⟩ := improve_target n ht bound
  exact ⟨u,h,l,eventually_below h g⟩

/-- Choose the longer length, the improved error and the saving
before the competing short code or its private masks are specified. -/
theorem improve_family {k : ℕ} {t : ℝ} (ht : 0 < t) (hk : 0 < k) :
    ∃ u ∈ Icc 0 n.p, u < t ∧ ∃ v : ℝ, Floor n k t (k*v) ∧
      ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ m : ℕ in atTop, Code n m u (m * (v - δ)) := by
  obtain ⟨ε,pos,b⟩ := uniform_gap n ht hk
  have len : 0 < (k : ℝ) := Nat.cast_pos.mpr hk
  have save := lt_add_of_pos_right (cost n.p t) (div_pos pos len)
  obtain ⟨u,m,h,l⟩ := improve_target n ht save
  refine ⟨u,m,h,_,?_,eventually_below m l⟩
  rw [mul_add,mul_div_cancel₀ _ len.ne']
  exact b

end Rati.Condensation.NoisyParity.Words.Distortion

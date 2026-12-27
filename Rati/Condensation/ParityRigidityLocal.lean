/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityRigidityQuadratic

/-!
# The support defect controls distance to a nearby spike

Relative entropy to either spike is exactly the support defect
plus the price times both marginal divergences. Use the strict
quadratic margin to absorb those two terms.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Words.Rigidity
open Real Set TwoReader Masks Rati.Learning Law Law.Local Words.Order

open Relative

variable (p : Noise) {q : State → ℝ} {i : Bool}

theorem log_spike (b : Bool) (x : State) :
    -log ((raised p b).p x) =
      price p * (-log (side p b (read false x)) - log (side p b (read true x))) + penalty p x := by
  have k := congrArg log (kernel_spike p b x)
  have c : 0 < (if x.1 = x.2 then 1 else off p) := by
    split
    · exact one_pos
    exact (off_mem p).1
  have v := side_pos p b x.1
  have w := side_pos p b x.2
  have t : 0 < spike p b x := (raised p b).pos x
  rw [Words.kernel,log_mul (mul_pos c (rpow_pos_of_pos v _)).ne' (rpow_pos_of_pos w _).ne',
    log_mul c.ne' (rpow_pos_of_pos v _).ne',log_rpow v,log_rpow w,
    log_mul (scale_pos p).ne' t.ne'] at k
  change -log (spike p b x) = price p * (-log (side p b x.1) - log (side p b x.2)) +
    (log (scale p) - log (if x.1 = x.2 then 1 else off p))
  linarith only [k]

theorem decompose (a : q ∈ Seed.weights State) (b : Bool) :
    divergence q (raised p b).p.prob = defect p q + price p *
      (divergence (Weighted.mass q (read false)) (side p b) +
       divergence (Weighted.mass q (read true)) (side p b)) := by
  obtain ⟨F,i,ν,x,rfl⟩ := Seed.support a
  have j (k : Bool) : Weighted.mass (ν.mass x) (read k) = ν.mass (read k ∘ x) :=
    funext (Weighted.mass_eq (ρ := ν) (e := x) (fun _ => rfl) (read k))
  rw [j,j,divergence_mass ν x _ (raised p b).p.sum_eq_one,
    divergence_mass _ _ _ (side_sum p b),divergence_mass _ _ _ (side_sum p b),defect_mass]
  simp only [log_spike,ProbDist.expect_add,ProbDist.expect_const_mul,sub_eq_add_neg,
    Function.comp_def]
  ring

theorem side_bound (b : Bool) (v : ∀ x, close (radius p) (q x) ((raised p b).p x)) (i : Bool) :
    2 * (1 - radius p) * divergence (Weighted.mass q (read i)) (side p b) ≤
      chi (Weighted.mass q (read i)) (side p b) := by
  have k (a : Bool) := close.mass v (read i) a
  simp only [side_mass] at k
  exact (divergence_bounds k (side_pos p b) (radius_mem p)).2

theorem near (a : q ∈ Seed.weights State) (b : Bool)
    (v : ∀ x, close (radius p) (q x) ((raised p b).p x)) :
    radius p * divergence q (raised p b).p.prob ≤ defect p q := by
  have z : ∑ x, q x = 1 := by
    obtain ⟨F,i,ν,x,rfl⟩ := Seed.support a
    exact ν.mass_sum _
  have k := (add_le_add (side_bound p b v false) (side_bound p b v true)).trans
    (marginals p b z)
  have g := (divergence_bounds v (raised p b).pos (radius_mem p)).1
  have l : 0 ≤ chi q (raised p b).p.prob :=
    Finset.sum_nonneg fun x _ => div_nonneg (sq_nonneg _) ((raised p b).p.nonneg _)
  have y := nonneg_of_mul_nonneg_right (l.trans g)
    (mul_pos zero_lt_two (add_pos zero_lt_one (radius_mem p).1))
  have h := sub_pos.mpr (radius_mem p).2
  have u := mul_le_mul_of_nonneg_left (k.trans
    (mul_le_mul_of_nonneg_left g (ratio_pos p).le)) (price_pos p).le
  apply le_of_mul_le_mul_left _ h
  have t := mul_le_mul_of_nonneg_right (margin_at_radius p) y
  linarith only [u,t,congrArg (fun x => (1-radius p)*x) (decompose p a b)]

end Rati.Condensation.NoisyParity.Words.Rigidity

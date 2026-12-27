/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ShellLayer
import Rati.Condensation.ProductTail
import Rati.Condensation.ViewScale

/-!
# A window for the number of active letters

Keep both tails together below 2/n². The width costs logarithmic
information after squaring and dividing by the word length.
-/

noncomputable section
namespace Rati.Condensation.Law.Shell
open Real Set Rati.Learning

open Marginal Filter Topology

variable {n m k : ℕ} {γ q d : ℝ}

def logSize (n : ℕ) := 1 + log n

def width (n : ℕ) := √(2 * modulus (1 / n))

theorem logSize_mul (l : 0 < n) : n * modulus (1 / n) = logSize n := by
  have u : (0:ℝ) < n := Nat.cast_pos.mpr l
  rw [modulus,mul_sub,← mul_assoc,mul_one_div_cancel u.ne',one_mul,one_div,log_inv,logSize]
  ring

theorem logSize_one (l : 0 < n) : 1 ≤ logSize n :=
  le_add_of_nonneg_right (log_nonneg (by exact_mod_cast l))

theorem width_sq (l : 0 < n) : n * width n ^ 2 = 2 * logSize n := by
  have u : (0:ℝ) < n := Nat.cast_pos.mpr l
  have y : 0 ≤ modulus (1 / n) := nonneg_of_mul_nonneg_right
    ((logSize_mul l).symm ▸ zero_le_one.trans (logSize_one l)) u
  rw [width,sq_sqrt (by positivity),mul_left_comm,logSize_mul l]

theorem width_limit : Tendsto (fun n : ℕ => 8 / (n:ℝ) + 3 * width n) atTop (𝓝 0) := by
  have t := tendsto_const_nhds.div_atTop (a := (1:ℝ)) tendsto_natCast_atTop_atTop
  have g := (continuous_modulus.tendsto _).comp t
  have b := tendsto_const_nhds.div_atTop (a := (8:ℝ)) tendsto_natCast_atTop_atTop
  simpa only [width,modulus_zero,mul_zero,sqrt_zero,add_zero,Function.comp_def] using
    b.add (((g.const_mul 2).sqrt).const_mul 3)

def window (γ : ℝ) (n m : ℕ) := |(m:ℝ) - n * γ| ≤ 3 * n * width n

def outsideWindow (γ : ℝ) (n m : ℕ) : ℝ := by
  classical
  exact if window γ n m then 0 else 1

theorem tail_cost (l : 0 < n) : exp (-(n * width n ^ 2)) ≤ 1 / (n:ℝ)^2 := by
  have u : (0:ℝ) < n := Nat.cast_pos.mpr l
  rw [width_sq l,exp_neg,← one_div]
  apply one_div_le_one_div_of_le (by positivity)
  rw [← exp_log (show 0 < (n:ℝ)^2 by positivity),exp_le_exp,log_pow]
  unfold logSize
  push_cast
  linarith

def active (x : Fin n → Bool) := Finset.univ.filter (fun i => x i)

theorem active_sum (x : Fin n → Bool) :
    ((active x).card : ℝ) = ∑ i, if x i then (1:ℝ) else 0 := by
  simpa only [active,count,Finset.mem_univ,true_and] using count_sum Finset.univ x

theorem active_bound (x : Fin n → Bool) : (active x).card ≤ n :=
  (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)

variable (ρ : Law Bool)

theorem active_mean (n : ℕ) :
    (ρ.iid n).p.expect (fun x => ((active x).card : ℝ)) = n * ρ.p true := by
  let f := fun _ : Fin n => fun y : Bool => if y then (1:ℝ) else 0
  have v := linear_mean (fun _ => ρ) f
  simpa [f,tensor_const,linearScore,ProbDist.expect,active_sum] using v

theorem two_tails (l : 0 < n) {f : Bool → ℝ}
    (u : ρ.p.expect f = 0) (e : ∀ y, |f y| ≤ 1) :
    (ρ.iid n).p.expect (fun x =>
      if |∑ i, f (x i)| ≤ 3 * n * width n then (0:ℝ) else 1) ≤ 2 / (n:ℝ)^2 := by
  let bad (g : Bool → ℝ) (x : Fin n → Bool) : ℝ := if 3 * n * width n ≤ ∑ i, g (x i) then 1 else 0
  have b (g : Bool → ℝ) (v : ρ.p.expect g = 0) (t : ∀ y, |g y| ≤ 1) :
      (ρ.iid n).p.expect (bad g) ≤ 1 / (n:ℝ)^2 := by
    refine le_trans (tail (fun _ => ρ) (fun _ => g) (fun _ => v) (fun _ => t)
      (show 0 ≤ width n from sqrt_nonneg _) _ (fun x => ?_) ?_) (tail_cost l)
    · unfold bad; split <;> simp
    intro x j
    unfold bad at j
    split at j <;> rename_i h
    · unfold deviation; linarith only [h]
    exact False.elim (lt_irrefl _ j)
  have j : ρ.p.expect (fun i => -f i) = 0 := by
    simp only [ProbDist.expect,mul_neg,Finset.sum_neg_distrib] at u ⊢
    rw [u,neg_zero]
  have k := add_le_add (b f u e) (b (fun i => -f i) j (fun y => (abs_neg _).trans_le (e y)))
  rw [← ProbDist.expect_add,← add_div,one_add_one_eq_two] at k
  refine le_trans ((ρ.iid n).p.expect_mono fun x => ?_) k
  unfold bad
  rw [Finset.sum_neg_distrib]
  split_ifs <;> norm_num1
  exfalso
  rename_i a b c
  exact a (abs_le.mpr ⟨by linarith only [c],by linarith only [b]⟩)

theorem exceptional (l : 0 < n) :
    (ρ.iid n).p.expect (fun x => outsideWindow (ρ.p true) n (active x).card) ≤ 2 / (n:ℝ)^2 := by
  let f := fun x : Bool => (if x then (1:ℝ) else 0) - ρ.p true
  have v : ρ.p.expect f = 0 := by
    unfold f
    rw [ProbDist.expect_sub,ProbDist.expect_const,sub_eq_zero]
    simp [ProbDist.expect]
  have k (b : Bool) : |f b| ≤ 1 := by
    unfold f
    split <;> rw [abs_le] <;> constructor <;>
      linarith only [ρ.p.le_one true,ρ.p.nonneg true]
  refine le_trans (le_of_eq ((ρ.iid n).p.expect_congr fun x => ?_)) (two_tails ρ l v k)
  simp only [f,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul,← active_sum,outsideWindow,window]
  rfl

end Rati.Condensation.Law.Shell

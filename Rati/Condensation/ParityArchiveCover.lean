/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Condensation.ParityArchiveTable
import Rati.Condensation.ParityArchiveCost

/-!
# A common public word chosen before the noise is specified

Each input layer is uniform conditional on its number of
disagreements. A greedy choice within each layer gives a single
deterministic table and a price bound simultaneously at all noises.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Words.Universal
open Real Set TwoReader Masks Rati.Learning Law
open CountSimulation Masks.Frozen

variable {n : ℕ} (w : Input n)

def acceptable (w : Input n) (s : Word n) := s ∈ candidates w

def trial (n : ℕ) : ProbDist (Word n) ℝ := ProbDist.uniform

def key (w : Input n) := tally (pattern w)

theorem trial_mass :
    let k := (different w).card
    Cover.chance (trial n) acceptable w =
      (Shell.factor k (k/2) * Shell.factor (n-k) (min k (n-k)/2))⁻¹ := by
  classical
  have hc := count_le w
  let k := (different w).card
  have hh : (2:ℝ)^n = 2^k * 2^(n-k) := by
    rw [← pow_add,Nat.add_sub_of_le hc]
  have hu : Fintype.card (Word n) = 2^n := by
    simp [Word]
  simp only [Cover.chance,trial,ProbDist.uniform_apply]
  rw [← Finset.sum_filter,show Finset.univ.filter (acceptable w) = candidates w by
    ext; simp [acceptable],
    Finset.sum_const,nsmul_eq_mul,number,hu,Nat.cast_pow,Nat.cast_ofNat,hh]
  simp only [k,Shell.factor,Nat.cast_mul,div_eq_mul_inv,mul_inv_rev,inv_inv]
  ring

theorem possible : 0 < Cover.chance (trial n) acceptable w := by
  rw [trial_mass]
  exact inv_pos.mpr (mul_pos (Shell.factor_pos (by omega)) (Shell.factor_pos (by omega)))

theorem trial_price (hn : 0 < n) (x : Noise) :
    -log (Cover.chance (trial n) acceptable w) ≤
      allowance n (count (pattern w)) x.p + surcharge n := by
  rw [trial_mass,log_inv,neg_neg,log_mul (Shell.factor_pos (by omega)).ne'
    (Shell.factor_pos (by omega)).ne',count_eq]
  exact two_levels ⟨x.pos,x.small⟩ hn (count_le w)

theorem flat (x : Noise) :
    Function.FactorsThrough ((square x).iid n).p key := by
  have he (v : Input n) : ((square x).iid n).p v =
      (disagreements x).iid n (pattern v) / 2^n := by
    have h₂ : (2:ℝ)^n = ∏ _ : Fin n, (2:ℝ) := by simp
    rw [Law.iid_apply,ProbDist.iid_apply,h₂,← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    change cell x (v i).1 (v i).2 = _
    cases h : (v i).1 <;> cases h' : (v i).2 <;> simp [cell,pattern,h,h',yes,no]
  intro a b hab
  have hc : ones (pattern a) = ones (pattern b) := congrArg Fin.val hab
  rw [he a,he b,word_law,word_law,hc]

def publicWord (s : Input n → Word n) (w : Input n) := (s w,key w)

theorem table (n : ℕ) :
    ∃ s : Input n → Word n, (∀ w, s w ∈ candidates w) ∧
      ∀ x : Noise, let μ := (square x).iid n
        μ.H (publicWord s) ≤ μ.p.expect
          (fun w => -log (Cover.chance (trial n) acceptable w)) +
            Cover.overhead (2^n) + log (n+1:ℝ) := by
  obtain ⟨s,hs,price⟩ := Cover.by_layer key (trial n) acceptable possible
  refine ⟨s,hs,fun x => ?_⟩
  let μ := (square x).iid n
  have hc : μ.H key ≤ log (n+1:ℝ) := (μ.H_card key).trans_eq (by simp)
  have he := price μ (flat x)
  rw [given,show Fintype.card (Word n) = 2^n by simp [Word]] at he
  exact (sub_le_iff_le_add.mp he).trans (add_le_add le_rfl hc)

end Rati.Condensation.NoisyParity.Words.Universal

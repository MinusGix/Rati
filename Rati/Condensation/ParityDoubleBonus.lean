/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityDoubleGate

/-!
# A fifth symbol improves both forecasts using one private coin
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Words.Double
open Real Set TwoReader Masks Rati.Learning

open Priority Weak

variable (n : Noise)

/-- One additional symbol resolves the two opposite words. -/
def opposite : Sample := ![(false,true),(true,false)]
def special (w : Masked) := decide (w.1 = opposite) && w.2.1
def extra (w : Masked) : Option Pair := if special w then none else some (encode w.1)

def guess (i : Bool) : Option Pair → Fin 2 → Bool
  | none => words 2 read i opposite
  | some u => forecast u

def rare := toss (n.p/4) ⟨by linarith only [n.pos],by linarith only [n.small]⟩

theorem special_mass :
    (experiment n (rare n)).mass special true = n.p^3/16 := by
  rw [experiment,Law.mass,Fintype.sum_prod_type,Finset.sum_eq_single opposite]
  · have prob : ((square n).iid 2).p opposite = n.p^2/4 := by
      rw [Law.iid_apply,Fin.prod_univ_two]
      norm_num [opposite,square,cell]
      ring
    simp only [Fintype.sum_prod_type,Law.prod_apply,special,decide_true,Bool.true_and,
      Fintype.sum_bool,prob]
    norm_num [rare,toss]
    ring
  · intro a _ ne
    simp [special,ne]
  simp

private theorem gains (i : Bool) (w : Masked) :
    (∑ j, Law.miss (bits i w j) (guess i (extra w) j)) =
      (∑ j, Law.miss (bits i w j) (forecast (encode w.1) j)) - if special w then 1 else 0 := by
  by_cases h : special w = true
  · rw [extra,ite_eq_left h,ite_eq_left h]
    have eq : w.1 = opposite := by simpa [special] using (Bool.and_eq_true _ _ |>.mp h).1
    cases i <;> rw [Fin.sum_univ_two,Fin.sum_univ_two] <;>
      norm_num [bits,eq,guess,opposite,words,read,Law.word,combine,encode,forecast,Law.miss]
  simp [extra,h,guess]

theorem extra_mistakes (i : Bool) :
    (experiment n (rare n)).mistakes (bits i) extra (guess i) = n.p - n.p^3/16 := by
  rw [Law.mistakes]
  simp_rw [gains]
  rw [ProbDist.expect_sub,← special_mass,← mistakes n i]
  refine congrArg₂ (· - ·) ?_ ?_
  · exact (((square n).iid 2).prod_fst ((rare n).prod (rare n))).expect
      (fun w => ∑ j, Law.miss (words 2 read i w j) (forecast (encode w) j))
  apply Finset.sum_congr rfl
  intro a _
  cases h : special a <;> simp [h]

theorem extra_side (i : Bool) :
    (experiment n (rare n)).given extra (bits i) ≤ fee n.p + binEntropy (n.p^3/16) := by
  let ρ := experiment n (rare n)
  let x := bits i
  let s := encode ∘ (Prod.fst : Masked → Sample)
  have q : ρ.given s x = fee n.p :=
    ((((square n).iid 2).prod_fst ((rare n).prod (rare n))).given encode (words 2 read i)).trans
      (given n i)
  have reads : ρ.H (fun w => (extra w,x w)) ≤ ρ.H (fun w => ((s w,x w),special w)) := by
    apply ρ.H_mono
    intro u v h
    change ((s u,x u),special u) = ((s v,x v),special v) at h
    simp only [Prod.mk.injEq] at h
    exact Prod.ext (by simp only [extra,h.2,show encode u.1 = encode v.1 from h.1.1]) h.1.2
  have a := reads.trans (ρ.H_pair_le _ _)
  have b : ρ.H special = binEntropy (n.p^3/16) := by rw [Law.H_binary,special_mass]
  change ρ.given extra x ≤ _
  rw [Law.given] at q ⊢
  linarith only [q,a,b]

theorem extra_bound :
    objective (experiment n (rare n)) view extra ≤ fee n.p + binEntropy (n.p^3/16) := by
  have p : (experiment n (rare n)).Push ((square n).iid 2) Prod.fst := Law.prod_fst _ _
  have m := extra_mistakes n false
  have a := objective_of_prediction n p extra (guess false)
    (by change (experiment n (rare n)).mistakes (bits false) _ _ ≤ _
        rw [m]
        norm_num
        have t := n.pos
        linarith only [t,pow_pos t 3])
  refine (objective_refinement (x := words 2 read) (y := view) p
    (fun _ _ _ h => congrArg Prod.fst h) (info_masked _ _ _ _).le extra).trans ?_
  exact a.trans_le (max_le (extra_side n false) (extra_side n true))

/-- A uniform positive margin throughout the low-noise branch. -/
theorem extra_margin (small : n.p ≤ 0.16) :
    fee n.p + binEntropy (n.p^3/16) + n.p^2 / 125 < binEntropy n.p := by
  let m : Noise := ⟨(1-n.p)/2,by linarith only [small],by linarith only [n.pos]⟩
  have c := corr_sq_le m
  rw [show corr m = n.p by unfold corr m; dsimp; ring,information] at c
  change n.p^2 ≤ 4 * (log 2 - binEntropy ((1-n.p)/2)) at c
  have save : (1-n.p)/2 * (log 2 - binEntropy ((1-n.p)/2)) ≥ 0.105*n.p^2 := by
    linarith only [mul_le_mul_of_nonneg_left c (show 0 ≤ 1-n.p by linarith only [small]),
      mul_le_mul_of_nonneg_right small (sq_nonneg n.p)]
  have p := n.pos
  have h := mul_log_lower (show 0 < 4*n.p by positivity)
  rw [log_mul (by norm_num) p.ne',show log 4 = 2 * log 2 by
    rw [show (4:ℝ) = 2^2 by norm_num,log_pow]; norm_num] at h
  have k : n.p * (1 - (3 * log n.p - 4 * log 2)) < 1.55 := by
    linarith only [h,mul_le_mul_of_nonneg_left ln_two.2 p.le,small]
  have hi : n.p^3/16 < 1 := by
    have b := pow_le_pow_left₀ p.le small 3
    linarith only [b]
  have low := mul_log_lower (sub_pos.mpr hi)
  have t : binEntropy (n.p^3/16) < 1.55*n.p^2/16 := by
    rw [binEntropy,log_inv,log_inv,log_div (by positivity) (by norm_num),log_pow,
      show log 16 = 4 * log 2 by rw [show (16:ℝ) = 2^4 by norm_num,log_pow]; norm_num]
    push_cast
    linarith only [low,mul_lt_mul_of_pos_right k (sq_pos_of_pos p)]
  linarith only [saving n,save,t,sq_pos_of_pos p]

theorem low (hi : n.p ≤ star.p) : Improves n := by
  have small : n.p ≤ 0.16 := by linarith only [hi,Trial.peak_precise.2.2]
  have p := n.pos
  refine ⟨rare n,Option Pair,inferInstance,extra,guess,by simp [Pair],?_,fun i => ?_⟩
  · rw [Masks.optimum_eq_pinScore,pinScore_before n hi]
    linarith only [extra_bound n,extra_margin n small,sq_nonneg n.p]
  rw [extra_mistakes,Distortion.onePairFloor,ite_eq_left hi]
  linarith only [pow_pos p 3]

end Rati.Condensation.NoisyParity.Words.Double

/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityPeakEnvelope
import Rati.Condensation.ParityPeakDrop

/-!
# The sharp crossing error from one trial

Let the spread be the range of the gate and the three priority costs.
It controls the error in the noise itself, with a best possible
coefficient determined by the distance from the crossing to independence.
All costs are in nats.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Priority
open Real Set

/-- Width of the four-cost interval, in nats. -/
def peakSpread (n : Noise) (x y : ℝ) := peakUpper n x y - lowerEnd n x y

/-- Slope of the line through the crossing and the limiting spread
at independence. -/
def peakSlope := log 2 / (1 - 2*star.p)

theorem peakSlope_range : peakSlope ∈ Ioo (1 : ℝ) 1.02 := by
  have l : 0.158 ≤ star.p := (show (0.158 : ℝ) ≤ pLo by norm_num [pLo]).trans star.noise.1.le
  have u : star.p ≤ 0.159 := star.noise.2.le.trans (by norm_num [pHi])
  have h : 0 < 1 - 2*star.p := by linarith
  rw [peakSlope,mem_Ioo,lt_div_iff₀ h,div_lt_iff₀ h]
  exact ⟨by linarith only [Weak.ln_two.1,l],by linarith only [Weak.ln_two.2,u]⟩

theorem peakSlope_end : peakSlope * (1 / 2 - star.p) = log 2 / 2 := by
  have h : 0 < 1 - 2*star.p := by linarith [star.hp.2]
  unfold peakSlope
  field_simp

namespace PeakError
open Rati.Learning Rati.Condensation.Bracket
variable {n : Noise} {x y : ℝ}

private theorem slope {p q k : ℝ} (lo : 0 < p) (up : p ≤ q) (hi : q < 1)
    (hk : k ≤ log ((1 - q) / q)) :
    k * (q-p) ≤ binEntropy q - binEntropy p := by
  have qp := lo.trans_le up
  have a := sub_pos.mpr hi
  have b := sub_pos.mpr (up.trans_lt hi)
  have s := sub_le_mul_log_div lo.le qp.le (fun _ => qp.ne')
  have t := sub_le_mul_log_div b.le a.le (fun _ => a.ne')
  rw [log_div lo.ne' qp.ne'] at s
  rw [log_div b.ne' a.ne'] at t
  rw [log_div a.ne' qp.ne'] at hk
  simp only [binEntropy_eq_negMulLog_add_negMulLog_one_sub,negMulLog]
  linarith only [s,t,mul_le_mul_of_nonneg_right hk (sub_nonneg.mpr up)]

private theorem low_slope (lo : n.p ≤ star.p) :
    1.66 * (star.p - n.p) ≤ binEntropy star.p - binEntropy n.p := by
  have h : star.p ≤ 0.159 := star.noise.2.le.trans (by norm_num [pHi])
  refine slope n.pos lo (by linarith) ?_
  have e : Holds ⟨1.66,1.66⟩ ((1.66 : ℚ) : ℝ) := ⟨le_rfl,le_rfl⟩
  have a := e.lt (ln_spec (show (0 : ℚ) < 841 / 159 by decide +kernel)) (by decide +kernel)
  norm_num at a ⊢
  have p := n.pos.trans_le lo
  exact a.le.trans (log_le_log (by norm_num) ((le_div_iff₀ p).mpr (by linarith only [h])))

/-- At low noise the maximum of the three priority costs already
exceeds the gate by the required margin. -/
theorem low (lo : n.p < star.p)
    (hx : x ∈ Icc (0 : ℝ) (1 / 2)) (hy : y ∈ Icc (0 : ℝ) (1 / 2)) :
    peakSlope * (star.p - n.p) < cost n.p x y - binEntropy n.p / 2 := by
  have h := mul_lt_mul_of_pos_right peakSlope_range.2 (sub_pos.mpr lo)
  have a := low_slope lo.le
  rcases cost_before_peak_or lo.le hx hy with big|cheap
  · have b : star.p ≤ 0.159 := star.noise.2.le.trans (by norm_num [pHi])
    linarith only [h,a,b,big,PeakDrop.entropy_bounds.2,n.pos]
  linarith only [h,a,cheap,lo]

private theorem middle (hi : star.p < n.p) (u : n.p ≤ 1 / 5) :
    peakSlope * (n.p - star.p) < binEntropy n.p / 2 - pinScore n := by
  have d := mul_lt_mul_of_pos_right peakSlope_range.2 (sub_pos.mpr hi)
  have a : 1.3 * (n.p-star.p) ≤ binEntropy n.p - binEntropy star.p := by
    refine slope (by linarith [star.hp.1]) hi.le (by linarith) ?_
    have h : 1.3 ≤ log (2^2) := by
      rw [log_pow]
      norm_num
      linarith only [Weak.ln_two.1]
    exact h.trans (log_le_log (by norm_num) ((le_div_iff₀ n.pos).mpr (by linarith)))
  linarith only [d,a,pinScore_drop hi.le,hi]

/-- The silent solution suffices on the last interval. Concavity
joins the strict comparison at 1/5 to equality at independence. -/
private theorem last (l : 1 / 5 ≤ n.p) :
    peakSlope * (n.p - star.p) < binEntropy n.p / 2 - pinScore n := by
  have start : peakSlope * (1 / 5 - star.p) < 3 * binEntropy (1 / 5) / 2 - log 2 := by
    have h := mul_lt_mul_of_pos_right peakSlope_range.2
      (show 0 < 1 / 5 - star.p by linarith only [star.hp.2])
    linarith only [h,star_ge,PeakDrop.at_fifth.1,Weak.ln_two.2]
  have h : n.p ∈ segment ℝ (1 / 5) (1 / 2) := by
    rw [segment_eq_Icc (by norm_num : (1 / 5 : ℝ) ≤ 1 / 2)]
    exact ⟨l,n.small.le⟩
  obtain ⟨a,b,ha,hb,s,e⟩ := h
  have k := strictConcave_binEntropy.concaveOn.2
    (by norm_num : (1 / 5 : ℝ) ∈ Icc 0 1) (by norm_num : (1 / 2 : ℝ) ∈ Icc 0 1) ha hb s
  rw [e,binEntropy_eq_log_two.mpr (by norm_num : (1 / 2 : ℝ) = 2⁻¹)] at k
  simp only [smul_eq_mul] at k e
  have pos : 0 < a := by linarith only [e,s,n.small]
  have cheap : pinScore n ≤ log 2 - binEntropy n.p :=
    ((pinScore_minimum n).2 (Or.inl rfl)).trans (min_le_right _ _)
  have mix : peakSlope * (n.p - star.p) =
      a * (peakSlope * (1 / 5 - star.p)) + b * (log 2 / 2) := by
    rw [← peakSlope_end]
    linear_combination -peakSlope * e + peakSlope * star.p * s
  linarith only [cheap,k,mix,mul_lt_mul_of_pos_left start pos,congrArg (· * log 2) s]

/-- Above the crossing the gate minus the optimum itself supplies
the entire margin, independent of both trial marks. -/
theorem high (hi : star.p < n.p) :
    peakSlope * (n.p - star.p) < binEntropy n.p / 2 - pinScore n := by
  rcases le_total n.p (1 / 5) with l|u
  · exact middle hi l
  exact last u

end PeakError

variable (n : Noise) {x y : ℝ}

/-- Away from the true noise, the error estimate is strict. -/
theorem peakSpread_strict (ne : n.p ≠ star.p)
    (hx : x ∈ Icc (0 : ℝ) (1 / 2)) (hy : y ∈ Icc (0 : ℝ) (1 / 2)) :
    peakSlope * |n.p - star.p| < peakSpread n x y := by
  unfold peakSpread
  rcases ne.lt_or_gt with lo|hi
  · rw [abs_sub_comm,abs_of_pos (sub_pos.mpr lo)]
    exact (PeakError.low lo hx hy).trans_le
      (sub_le_sub (le_max_right _ _) (min_le_left _ _))
  rw [abs_of_pos (sub_pos.mpr hi)]
  have h := (trial_bracket n ⟨hx.1,by linarith only [hx.2]⟩
    ⟨hy.1,by linarith only [hy.2]⟩).1
  rw [optimum_eq_pinScore] at h
  exact (PeakError.high hi).trans_le (sub_le_sub (le_max_left _ _) h)

/-- A single trial bounds the error in the noise, including for marks
equal to zero and for noise arbitrarily close to independence. -/
theorem peakSpread_bound (hx : x ∈ Icc (0 : ℝ) (1 / 2)) (hy : y ∈ Icc (0 : ℝ) (1 / 2)) :
    peakSlope * |n.p - star.p| ≤ peakSpread n x y := by
  by_cases e : n.p = star.p
  · rw [e,sub_self,abs_zero,mul_zero]
    have h := peak_bracket n hx hy
    exact sub_nonneg.mpr (h.1.trans h.2)
  exact (peakSpread_strict n e hx hy).le

/-- In nats the spread itself is a valid error bar, with no need to
know the crossing or evaluate any additional logarithms. -/
theorem noise_error (hx : x ∈ Icc (0 : ℝ) (1 / 2)) (hy : y ∈ Icc (0 : ℝ) (1 / 2)) :
    |n.p - star.p| ≤ peakSpread n x y :=
  (le_mul_of_one_le_left (abs_nonneg _) peakSlope_range.1.le).trans (peakSpread_bound n hx hy)

theorem peakSpread_silent :
    peakSpread n 0 0 = max (binEntropy n.p / 2) (log 2 - binEntropy n.p) := by
  have h := sub_nonneg.mpr (binEntropy_le_log_two (p := n.p))
  have a := div_nonneg (binEntropy_nonneg n.pos.le (by linarith [n.small]))
    (show (0 : ℝ) ≤ 2 by norm_num)
  simp only [peakSpread,peakUpper,lowerEnd,cost,minCost,joint,left,side,entropy,second,
    mul_zero,zero_div,binEntropy_zero,sub_zero,negMulLog_zero,negMulLog_one,add_zero,
    min_self,max_self,max_eq_right h,min_eq_left h,min_eq_right a]

/-- No larger constant works. As p approaches a half, the zero-mark
trials approach the required limiting equality. -/
theorem peakSlope_greatest :
    IsGreatest {c : ℝ | ∀ (m : Noise) (u v : ℝ), u ∈ Icc (0 : ℝ) (1 / 2) →
      v ∈ Icc (0 : ℝ) (1 / 2) → c * |m.p - star.p| ≤ peakSpread m u v} peakSlope := by
  refine ⟨fun m _ _ a b => peakSpread_bound m a b,?_⟩
  intro c hc
  let S := {z : ℝ | c * |z - star.p| ≤ max (binEntropy z / 2) (log 2 - binEntropy z)}
  have cl : IsClosed S := isClosed_le (by fun_prop) (by fun_prop)
  have inc : Ioo (0 : ℝ) (1 / 2) ⊆ S := by
    intro z hz
    let m : Noise := ⟨z,hz.1,hz.2⟩
    exact (hc m 0 0 (by norm_num) (by norm_num)).trans_eq (peakSpread_silent m)
  have all := closure_minimal inc cl
  rw [closure_Ioo (by norm_num : (0 : ℝ) ≠ 1 / 2)] at all
  have h : c * |1 / 2 - star.p| ≤
      max (binEntropy (1 / 2) / 2) (log 2 - binEntropy (1 / 2)) :=
    all (right_mem_Icc.mpr (by norm_num))
  have p : 0 < 1 / 2 - star.p := by linarith only [star.hp.2]
  rw [binEntropy_eq_log_two.mpr (by norm_num : (1 / 2 : ℝ) = 2⁻¹),sub_self,
    max_eq_left (by linarith only [Weak.ln_two.1]),abs_of_pos p,← peakSlope_end] at h
  exact le_of_mul_le_mul_right h p

/-- Sharp coefficient for converting the spread in nats to a
distance in flip probability. -/
def peakFactor := (1 - 2*star.p) / log 2

theorem peakFactor_range : peakFactor ∈ Ioo (0 : ℝ) 1 := by
  have a : 0 < 1 - 2*star.p := by linarith only [star.hp.2]
  have b : 0 < log 2 := by linarith only [Weak.ln_two.1]
  exact ⟨div_pos a b,(div_lt_one b).mpr ((one_lt_div a).mp peakSlope_range.1)⟩

theorem peakFactor_bound (hx : x ∈ Icc (0 : ℝ) (1 / 2)) (hy : y ∈ Icc (0 : ℝ) (1 / 2)) :
    |n.p - star.p| ≤ peakFactor * peakSpread n x y := by
  have h := peakSpread_bound n hx hy
  have a : 0 < 1 - 2*star.p := by linarith only [star.hp.2]
  rw [peakSlope,div_mul_eq_mul_div,div_le_iff₀ a] at h
  rw [peakFactor,div_mul_eq_mul_div,le_div_iff₀ (by linarith only [Weak.ln_two.1])]
  simpa only [mul_comm] using h

/-- The error bar cannot be scaled down uniformly, even if it only
has to work at noises strictly between zero and one half. -/
theorem peakFactor_least :
    IsLeast {c : ℝ | ∀ (m : Noise) (u v : ℝ), u ∈ Icc (0 : ℝ) (1 / 2) →
      v ∈ Icc (0 : ℝ) (1 / 2) → |m.p - star.p| ≤ c * peakSpread m u v} peakFactor := by
  refine ⟨fun m _ _ a b => peakFactor_bound m a b,?_⟩
  intro c hc
  have pos : 0 < c := by
    let m : Noise := ⟨0.1,by norm_num,by norm_num⟩
    have hp : 0 < |m.p-star.p| := abs_pos.mpr (by dsimp [m]; linarith only [star_ge])
    have mem : (0 : ℝ) ∈ Icc 0 (1 / 2) := by norm_num
    exact pos_of_mul_pos_left (hp.trans_le (hc m 0 0 mem mem))
      (hp.le.trans (noise_error m mem mem))
  have h : c⁻¹ ≤ peakSlope := by
    apply peakSlope_greatest.2
    intro m a b ha hb
    rw [inv_mul_le_iff₀ pos]
    exact hc m a b ha hb
  rw [inv_le_iff_one_le_mul₀' pos,peakSlope,← mul_div_assoc,
    le_div_iff₀ (show 0 < 1 - 2*star.p by linarith only [star.hp.2]),one_mul] at h
  exact (div_le_iff₀ (by linarith only [Weak.ln_two.1] : 0 < log 2)).mpr h

theorem peakSpread_zero_iff (hx : x ∈ Icc (0 : ℝ) (1 / 2)) (hy : y ∈ Icc (0 : ℝ) (1 / 2)) :
    peakSpread n x y = 0 ↔ n.p = star.p ∧ x = star.q ∧ y = star.r := by
  have l := peak_lower_eq_iff n ⟨hx.1,by linarith [hx.2]⟩ ⟨hy.1,by linarith [hy.2]⟩
  have u := peak_upper_eq_iff n hx hy
  have h := peak_bracket n hx hy
  unfold peakSpread
  constructor
  · intro e
    exact l.mp (by linarith only [e,h.1,h.2])
  intro e
  rw [l.mpr e,u.mpr e,sub_self]

end Rati.Condensation.NoisyParity.Masks.Priority

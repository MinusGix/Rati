/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityPeakError
import Rati.Condensation.ParityTrial

/-!
# The peak and the crossing from a single rational trial

The four costs enclose the peak. Their spread in nats bounds the
distance in flip probability. Thus three rational guesses suffice
to certify both enclosures.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Priority.Trial
open Real Set Rati.Condensation.Bracket

variable {p q r l u : ℚ}

/-- Enclose all four numbers without choosing a regime. The lower
endpoint is also a lower bound for the value at the trial noise. -/
def peakEstimate (p q r : ℚ) : Bounds := estimateWith max p q r

private theorem half {x : ℚ} (h : x ∈ Ioc (0 : ℚ) (1 / 2)) :
    (x : ℝ) ∈ Icc (0 : ℝ) (1 / 2) :=
  ⟨(Rat.cast_pos.mpr h.1).le,by simpa using (Rat.cast_le (K := ℝ)).mpr h.2⟩

private theorem inside {x : ℚ} (h : x ∈ Ioc (0 : ℚ) (1 / 2)) :
    x ∈ Ioo (0 : ℚ) 1 := ⟨h.1,h.2.trans_lt (by norm_num)⟩

/-- The rational interval contains the real four-cost interval. -/
theorem peakEstimate_spec {n : Noise} (sample : n.p = p)
    (hq : q ∈ Ioc (0 : ℚ) (1 / 2)) (hr : r ∈ Ioc (0 : ℚ) (1 / 2)) :
    ((peakEstimate p q r).lo : ℝ) ≤ lowerEnd n q r ∧
      peakUpper n q r ≤ ((peakEstimate p q r).hi : ℝ) := by
  obtain ⟨a,b,j,g⟩ := cost_estimates sample (inside hq) (inside hr)
  dsimp only [peakEstimate,estimateWith,lowerEnd,peakUpper,minCost,cost]
  rw [sample]
  push_cast
  exact ⟨min_le_min g.1 (min_le_min (min_le_min a.1 b.1) j.1),
    max_le_max g.2 (max_le_max (max_le_max a.2 b.2) j.2)⟩

def checkPeak (p q r l u : ℚ) : Bool :=
  decide (p ∈ Ioo (0 : ℚ) (1 / 2) ∧ q ∈ Ioc (0 : ℚ) (1 / 2) ∧ r ∈ Ioc (0 : ℚ) (1 / 2) ∧
    l ≤ (peakEstimate p q r).lo ∧ (peakEstimate p q r).hi ≤ u)

/-- A single trial encloses the peak and gives a direct error bar
for the noise. No previous noise enclosure is an input to the test. -/
theorem peak_bound (ok : checkPeak p q r l u) :
    binEntropy star.p / 2 ∈ Icc (l : ℝ) u ∧
    star.p ∈ Icc ((p-(u-l) : ℚ) : ℝ) ((p+(u-l) : ℚ) : ℝ) := by
  rw [checkPeak,decide_eq_true_eq] at ok
  obtain ⟨hp,hq,hr,ll,hh⟩ := ok
  let n : Noise := ⟨p,Rat.cast_pos.mpr hp.1,by simpa using (Rat.cast_lt (K := ℝ)).mpr hp.2⟩
  have h := peakEstimate_spec (n := n) (p := p) rfl hq hr
  have a := (Rat.cast_le.mpr ll).trans h.1
  have b := h.2.trans (Rat.cast_le.mpr hh)
  have k := peak_bracket n (half hq) (half hr)
  have t := (noise_error n (half hq) (half hr)).trans (sub_le_sub b a)
  refine ⟨⟨a.trans k.1,k.2.trans b⟩,?_⟩
  rw [abs_le] at t
  dsimp only [n] at t
  push_cast
  exact ⟨by linarith only [t.2],by linarith only [t.1]⟩

/-- A peak enclosure using nine digits in each trial probability. -/
theorem peak_short :
    binEntropy star.p / 2 ∈ Icc (0.2189670492 : ℝ) 0.2189670498 ∧
    star.p ∈ Icc (0.1589556824 : ℝ) 0.1589556836 := by
  have h := peak_bound (p := 0.158955683) (q := 0.126736993) (r := 0.147185986)
    (l := 0.2189670492) (u := 0.2189670498) (by decide +kernel)
  norm_num at h ⊢
  exact h

/-- A longer trial bounds the crossing noise to within 10⁻¹⁸. -/
theorem peak_precise :
    binEntropy star.p / 2 ∈ Icc (0.21896704948339120315 : ℝ) 0.21896704948339120415 ∧
    star.p ∈ Icc (0.15895568287411615623 : ℝ) 0.15895568287411615823 := by
  have h := peak_bound (p := 0.15895568287411615723)
    (q := 0.12673699299473831725) (r := 0.14718598574409702332)
    (l := 0.21896704948339120315) (u := 0.21896704948339120415) (by decide +kernel)
  norm_num at h ⊢
  exact h

/-- Once the spread encloses the noise, check the singleton costs at
two opposite corners. At fixed marks they increase with noise. -/
def checkPeakMarks (p q r l u ε : ℚ) : Bool :=
  let a := p - (u-l)
  let b := p + (u-l)
  checkPeak p q r l u && decide (
    a ∈ Ioo (0 : ℚ) (1 / 2) ∧ b ∈ Ioo (0 : ℚ) (1 / 2) ∧
    q-ε ∈ Ioo (0 : ℚ) 1 ∧ r-ε ∈ Ioo (0 : ℚ) 1 ∧
    q+ε ∈ Ioo (0 : ℚ) 1 ∧ r+ε ∈ Ioo (0 : ℚ) 1 ∧
    (otherB b (q-ε)).hi ≤ l ∧ (firstB b (q-ε) (r-ε)).hi ≤ l ∧
    u ≤ (otherB a (q+ε)).lo ∧ u ≤ (firstB a (q+ε) (r+ε)).lo)

theorem peak_marks {ε : ℚ} (ok : checkPeakMarks p q r l u ε) :
    star.q ∈ Icc ((q-ε : ℚ) : ℝ) ((q+ε : ℚ) : ℝ) ∧
    star.r ∈ Icc ((r-ε : ℚ) : ℝ) ((r+ε : ℚ) : ℝ) := by
  simp only [checkPeakMarks,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨check,ha,hb,hq,hr,hQ,hR,lB,lA,uB,uA⟩ := ok
  obtain ⟨v,h⟩ := peak_bound check
  let a : Noise := ⟨_,Rat.cast_pos.mpr ha.1,by simpa using (Rat.cast_lt (K := ℝ)).mpr ha.2⟩
  let b : Noise := ⟨_,Rat.cast_pos.mpr hb.1,by simpa using (Rat.cast_lt (K := ℝ)).mpr hb.2⟩
  have side_le {n m : Noise} (up : n.p ≤ m.p) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
      side n.p x ≤ side m.p x := by
    simpa only [left_zero] using left_noise up (by norm_num : (0 : ℝ) ∈ Icc 0 1) hx
  have low := estimates _ _ _ (inside (Ioo_subset_Ioc_self hb)) hq hr
  have high := estimates _ _ _ (inside (Ioo_subset_Ioc_self ha)) hQ hR
  rw [← crossing_marks.1,← crossing_marks.2]
  apply (pinScore_pinned crossingNoise le_rfl).enclose (unit hq) (unit hQ) (unit hr) (unit hR)
  · rw [crossing_score]
    exact (side_le (m := b) (n := crossingNoise) h.2 (unit hq)).trans
      (low.2.1.2.trans ((Rat.cast_le.mpr lB).trans v.1))
  · rw [crossing_score]
    exact (left_noise (m := b) (n := crossingNoise) h.2 (unit hq) (unit hr)).trans
      (low.1.2.trans ((Rat.cast_le.mpr lA).trans v.1))
  · rw [crossing_score]
    exact v.2.trans ((Rat.cast_le.mpr uB).trans (high.2.1.1.trans
      (side_le (n := a) (m := crossingNoise) h.1 (unit hQ))))
  rw [crossing_score]
  exact v.2.trans ((Rat.cast_le.mpr uA).trans (high.1.1.trans
    (left_noise (n := a) (m := crossingNoise) h.1 (unit hQ) (unit hR))))

/-- Both crossing marks lie within 10⁻¹⁸ of the long trial. -/
theorem peak_marks_precise :
    star.q ∈ Icc (0.12673699299473831625 : ℝ) 0.12673699299473831825 ∧
    star.r ∈ Icc (0.14718598574409702232 : ℝ) 0.14718598574409702432 := by
  have h := peak_marks (p := 0.15895568287411615723)
    (q := 0.12673699299473831725) (r := 0.14718598574409702332)
    (l := 0.21896704948339120315) (u := 0.21896704948339120415)
    (ε := 0.000000000000000001) (by decide +kernel)
  norm_num at h ⊢
  exact h

/-- The sharp coefficient is just under one when entropy is measured in nats. -/
theorem peak_factor_bounds :
    peakFactor ∈ Ioo (0.98404589008175118 : ℝ) 0.98404589008175120 := by
  have hp := peak_precise.2
  have l : (0.693147180559945309 : ℝ) < log 2 := by
    have h := (Rat.cast_lt (K := ℝ)).mpr
      (show (0.693147180559945309 : ℚ) < (ln 2).lo by decide +kernel)
    have k := h.trans_le two.1
    norm_num at k ⊢
    exact k
  have u : log 2 < 0.693147180559945310 := by
    have h := (Rat.cast_lt (K := ℝ)).mpr
      (show (ln 2).hi < (0.693147180559945310 : ℚ) by decide +kernel)
    have k := two.2.trans_lt h
    norm_num at k ⊢
    exact k
  have pos : 0 < log 2 := by linarith only [l]
  rw [peakFactor,mem_Ioo,lt_div_iff₀ pos,div_lt_iff₀ pos]
  exact ⟨by linarith only [hp.2,u],by linarith only [hp.1,l]⟩

/-- The full unit square would invalidate both the upper bound and
the direct noise error bar. Here the first eligible bit always wins. -/
theorem large_marks {n : Noise} (sample : n.p = 0.01) :
    peakUpper n 1 1 < binEntropy star.p / 2 ∧ peakSpread n 1 1 < |n.p - star.p| := by
  have b := binary_spec (show (0.01 : ℚ) ∈ Ioo 0 1 by decide +kernel)
  have k := b.2.trans_lt ((Rat.cast_lt (K := ℝ)).mpr
    (show (Bracket.binary 0.01).hi < 0.06 by decide +kernel))
  norm_num at k
  have h : binEntropy n.p < 0.06 := by rw [sample]; norm_num; exact k
  have e : lowerEnd n 1 1 = 0 := by
    have a := binEntropy_nonneg n.pos.le (by linarith [n.small])
    simp only [lowerEnd,minCost,joint_one,side,left,mul_one,binEntropy_one_sub,sub_self,
      zero_mul,add_zero]
    rw [min_eq_right (le_min (by linarith) (by linarith)),
      min_eq_right (by linarith)]
  rw [peakSpread,peakUpper_one,e,sub_zero,abs_sub_comm,
    abs_of_pos (by linarith only [star_ge,sample] : 0 < star.p - n.p)]
  exact ⟨by linarith only [h,PeakDrop.entropy_bounds.1],by linarith only [h,star_ge,sample]⟩

end Rati.Condensation.NoisyParity.Masks.Priority.Trial

/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityCorrelation

/-!
# Two entropy chords for silent cells

In an unflagged row the ideal silence probability is one minus the
probability of a column flag. In a flagged row all silent cells are
errors. Their entropy also has to pay for low-density cells, so the
second chord includes the log likelihood.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Weak
open Real Set

variable {u v d r c : ℝ}

/-- A one-sided second-order bound on the entropy of the large atom. -/
theorem large_atom (hu : 0 ≤ u) (hi : u < 1) :
    negMulLog (1-u) ≤ u - u^2 / 2 := by
  have s : 0 - (0:ℝ)^2 / 2 - negMulLog (1-0) ≤ u - u^2 / 2 - negMulLog (1-u) := by
    apply increasing (f := fun x => x - x^2 / 2 - negMulLog (1-x)) hu
    intro x hx
    have d := hasDerivAt_id' x
    have p := sub_pos.mpr (hx.2.trans_lt hi)
    refine ⟨_,(d.sub ((d.pow 2).div_const 2)).sub
      ((hasDerivAt_negMulLog p.ne').comp x (d.const_sub 1)),?_⟩
    norm_num
    linarith only [log_le_sub_one_of_pos p]
  exact sub_nonneg.mp (show 0 ≤ u - u^2 / 2 - negMulLog (1-u) by simpa using s)

private theorem half_atom : negMulLog (1/2) = log 2 / 2 := by
  rw [negMulLog,log_div one_ne_zero two_ne_zero,log_one]
  ring

private theorem quiet_line (hu : u ∈ Icc (0 : ℝ) (1 / 5))
    (lo : u ≤ v) (hi : v ≤ 1 / 2) :
    negMulLog (1-u) + (log 2 - 3/4*u)*(v-u) ≤ negMulLog (1-v) := by
  have edge : negMulLog (1-u) + (log 2 - 3/4*u)*(1/2-u) ≤ negMulLog (1/2) := by
    rw [half_atom]
    linarith only [large_atom hu.1 (by linarith [hu.2]),hu.1,
      mul_le_mul_of_nonneg_right ln_two.1 hu.1,mul_le_mul_of_nonneg_right hu.2 hu.1]
  have mem : 1-v ∈ segment ℝ (1/2) (1-u) := by
    rw [segment_eq_Icc (by linarith [hu.2])]
    constructor <;> linarith
  obtain ⟨a,b,ha,hb,total,e⟩ := mem
  have h := concaveOn_negMulLog.2 (show (1/2 : ℝ) ∈ Ici (0 : ℝ) by norm_num)
    (show 1-u ∈ Ici (0 : ℝ) from
      sub_nonneg.mpr (hu.2.trans (by norm_num : (1 / 5 : ℝ) ≤ 1))) ha hb total
  simp only [smul_eq_mul] at e h
  rw [e] at h
  have w : v-u = a*(1/2-u) := by linarith only [e,total,congrArg (· * u) total]
  rw [w]
  linarith only [h,mul_le_mul_of_nonneg_left edge ha,congrArg (· * negMulLog (1-u)) total]

/-- At most one nat is lost per extra silent cell. The reverse change
is priced by the chord from the ideal frequency to one half. -/
theorem quiet_chord (hu : u ∈ Icc (0 : ℝ) (1 / 5)) (hv : v ∈ Icc (0 : ℝ) (1 / 2))
    (hd : 0 ≤ d) (hr : 0 ≤ r) (eq : v - u = d - r) :
    negMulLog (1-u) + (log 2 - 3/4*u)*d - r ≤ negMulLog (1-v) := by
  have k : log 2 - 3/4*u ≤ 1 := by linarith only [hu.1,ln_two.2]
  rcases le_total u v with h | h
  · have e := quiet_line hu h hv.2
    rw [eq] at e
    linarith only [e,mul_le_mul_of_nonneg_right k hr]
  have p : 0 < 1-u := by linarith [hu.2]
  have q : 0 < 1-v := by linarith [hv.2]
  have a := Rati.Learning.sub_le_mul_log_div p.le q.le (fun _ => q.ne')
  rw [log_div p.ne' q.ne'] at a
  unfold negMulLog
  linarith only [a,eq,mul_le_mul_of_nonneg_right k hd,
    mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr h)
      (log_nonpos q.le (sub_le_self 1 hv.1))]

variable {n : Noise}

private theorem small_silence (hu : 0 ≤ u) (le : u ≤ n.p) :
    u / 2 ≤ negMulLog u + u * log (1 - corr n) := by
  rcases hu.eq_or_lt with e | pos
  · simp [← e]
  have h := log_le_log (mul_pos zero_lt_two pos)
    (show 2*u ≤ 1 - corr n by unfold corr; linarith)
  rw [log_mul two_ne_zero pos.ne'] at h
  rw [negMulLog]
  linarith only [hu,mul_le_mul_of_nonneg_left ln_two.1 hu,mul_le_mul_of_nonneg_left h hu]

/-- Two bounds on the log likelihood of silent cells in a flagged row.
One uses their mass, the other the complement and the total information. -/
theorem flagged_chord (hu : u ∈ Icc (0 : ℝ) (1 / 2))
    (low : u * log (1 - corr n) ≤ c)
    (rest : information n - (1 - u) * log (1 + corr n) ≤ c) :
    u / 2 ≤ negMulLog u + c := by
  rcases le_total u n.p with h | h
  · exact (small_silence hu.1 h).trans (by linarith)
  have a : n.p / 2 ≤ negMulLog n.p + information n - (1-n.p)*log (1 + corr n) := by
    have b := small_silence n.pos.le (le_refl n.p)
    rw [info_eq]
    unfold corr at *
    linarith only [b]
  have b : (1/2 : ℝ)/2 ≤ negMulLog (1/2) + information n - (1-1/2)*log (1 + corr n) := by
    rw [half_atom,info_eq]
    linarith only [half_margin n]
  have mem : u ∈ segment ℝ n.p (1/2) := by
    rw [segment_eq_Icc n.small.le]
    exact ⟨h,hu.2⟩
  obtain ⟨s,t,hs,ht,total,e⟩ := mem
  have g := concaveOn_negMulLog.2 (show n.p ∈ Ici (0 : ℝ) from n.pos.le)
    (show (1/2 : ℝ) ∈ Ici (0 : ℝ) by norm_num) hs ht total
  simp only [smul_eq_mul] at e g
  rw [e] at g
  linarith only [g,mul_le_mul_of_nonneg_left a hs,mul_le_mul_of_nonneg_left b ht,
    rest,e,congrArg (· * log (1 + corr n)) e,congrArg (· * information n) total,
    congrArg (· * log (1 + corr n)) total]

end Rati.Condensation.NoisyParity.Masks.Weak

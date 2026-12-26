/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityCorrelation
import Rati.Condensation.ParityFlagUnion

/-!
# Majority errors and the first restriction on the flag sizes

Before comparing with priority we only know that both singleton
budgets fit inside the original mutual information. The entropy chord
from zero to one half bounds each reader's prediction errors. Thus
their flags can rarely disagree.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Weak
open Real Set Rati.Learning Cells

namespace RareEvent
variable {n : Noise} {I J : Type} [Fintype I] [Fintype J] (E : RareEvent n I J)

private theorem half_chord {x : ℝ} (hx : x ∈ Icc (0 : ℝ) (1 / 2)) :
    2 * log 2 * x ≤ binEntropy x := by
  have h := strictConcave_binEntropy.concaveOn.2
    (show (2 : ℝ)⁻¹ ∈ Icc (0 : ℝ) 1 by norm_num)
    (show (0 : ℝ) ∈ Icc (0 : ℝ) 1 by simp)
    (show 0 ≤ 2*x by linarith [hx.1]) (show 0 ≤ 1-2*x by linarith [hx.2]) (by ring)
  simp only [smul_eq_mul,mul_zero,add_zero,binEntropy_zero,binEntropy_two_inv,
    show 2*x*2⁻¹ = x by ring] at h
  linarith only [h]

private def mistake (w : I × J) :=
  E.d w * (1 - E.majority w.1) + (1 - E.d w) * E.majority w.1

private theorem mistakes : 2 * log 2 * E.P.expect E.mistake ≤ E.singleton := by
  rw [mean_row,← ProbDist.expect_const_mul]
  apply ProbDist.expect_mono
  intro i
  have e : (E.cond i).expect (fun j => E.d (i,j)) = E.freq i := rfl
  simp only [mistake,ProbDist.expect_add,ProbDist.expect_mul_const,ProbDist.expect_sub,
    ProbDist.expect_const,e]
  by_cases h : 1/2 ≤ E.freq i
  · rw [show E.majority i = 1 from ite_eq_left h,sub_self,mul_zero,zero_add,mul_one]
    rw [← binEntropy_one_sub (E.freq i)]
    exact half_chord ⟨sub_nonneg.mpr (E.freq_mem i).2,by linarith⟩
  rw [show E.majority i = 0 from ite_eq_right h,sub_zero,mul_zero,add_zero,mul_one]
  exact half_chord ⟨(E.freq_mem i).1,(not_le.mp h).le⟩

theorem mass_single (h : High n) (a : E.singleton ≤ information n) :
    E.mass ≤ E.size + 0.061 := by
  have d : E.mass ≤ E.size + E.P.expect E.mistake := by
    rw [size,← mean_fst,← ProbDist.expect_add]
    apply ProbDist.expect_mono
    intro w
    rcases E.majority_binary w.1 with r | r <;> rcases E.binary w with s | s <;>
      norm_num [mistake,r,s]
  by_contra! lt
  linarith only [d,lt,E.mistakes,a,h.cap,
    mul_le_mul_of_nonneg_right ln_two.1 (show 0 ≤ E.P.expect E.mistake by linarith)]

private theorem overlap_bound :
    E.P.expect (fun w => E.majority w.1 * E.swap.majority w.2) ≤
      (1 + corr n) * E.size * E.swap.size := by
  rw [mean_row,mul_right_comm,mul_assoc,mul_comm E.swap.size E.size,
    mul_left_comm,size,← ProbDist.expect_mul_const]
  apply ProbDist.expect_mono
  intro i
  simp only [ProbDist.expect_const_mul]
  exact mul_le_mul_of_nonneg_left (E.chance_mem i).2 (E.majority_mem i).1

theorem ideal_lower :
    E.size + E.swap.size - (1 + corr n) * E.size * E.swap.size ≤ E.ideal.mass := by
  change _ ≤ E.P.expect (fun w => E.union w)
  simp only [union,ProbDist.expect_sub,ProbDist.expect_add,E.mean_fst,E.mean_snd]
  exact sub_le_sub_left E.overlap_bound _

private theorem disagreement :
    2 * E.ideal.mass - (E.size + E.swap.size) ≤
      E.P.expect E.mistake + E.swap.P.expect E.swap.mistake := by
  change 2 * E.P.expect E.union - _ ≤ _
  rw [size,size,← mean_fst,show E.swap.x.marginal.p.expect E.swap.majority =
    E.P.expect (fun w => E.swap.majority w.2) from (E.mean_snd _).symm,mean_swap,
    ← ProbDist.expect_const_mul,← ProbDist.expect_add,← ProbDist.expect_sub,
    ← ProbDist.expect_add]
  apply ProbDist.expect_mono
  intro w
  rcases E.majority_binary w.1 with a | a <;> rcases E.swap.majority_binary w.2 with b | b <;>
    rcases E.binary w with c | c <;> norm_num [mistake,union,a,b,c,
      show E.swap.d w.swap = E.d w by rfl]

theorem sum_cap (h : High n) (m : E.mass ≤ 2 * information n)
    (a : E.singleton ≤ information n) (b : E.swap.singleton ≤ information n) :
    E.size + E.swap.size ≤ 0.14 := by
  have d : E.P.expect E.mistake + E.swap.P.expect E.swap.mistake ≤ 0.121 := by
    by_contra! lt
    have pos : 0 ≤ E.P.expect E.mistake + E.swap.P.expect E.swap.mistake := by linarith
    linarith only [E.mistakes,E.swap.mistakes,a,b,h.cap,lt,
      mul_le_mul_of_nonneg_right ln_two.1 pos]
  have s : E.size + E.swap.size ≤ 2/3 := by
    linarith only [E.size_le,E.swap.size_le,E.mass_swap,m,h.cap]
  have o := E.ideal_lower
  have u := mul_le_mul_of_nonneg_right h.bound (mul_nonneg E.size_nonneg E.swap.size_nonneg)
  by_contra! lt
  linarith only [E.disagreement,d,o,u,sq_nonneg (E.size - E.swap.size),
    mul_nonneg (sub_nonneg.mpr lt.le) (sub_nonneg.mpr s),lt]

/-- A rare label with neither reader flagged. -/
def stray := E.P.expect (fun w => E.d w * (1 - E.union w))

/-- The frequent label despite at least one flag. -/
def erasure := E.P.expect (fun w => (1 - E.d w) * E.union w)

/-- A silent column flag in an unflagged row. -/
def hidden (w : I × J) := (1 - E.d w) * (1 - E.majority w.1) * E.swap.majority w.2

def hiddenMass := E.P.expect E.hidden

theorem stray_nonneg : 0 ≤ E.stray := mean_nonneg _ fun w =>
  mul_nonneg (E.d_mem w).1 (sub_nonneg.mpr (E.ideal.d_mem w).2)

theorem erasure_nonneg : 0 ≤ E.erasure := mean_nonneg _ fun w =>
  mul_nonneg (sub_nonneg.mpr (E.d_mem w).2) (E.ideal.d_mem w).1

theorem hidden_nonneg (w : I × J) : 0 ≤ E.hidden w :=
  mul_nonneg (mul_nonneg (sub_nonneg.mpr (E.d_mem w).2)
    (sub_nonneg.mpr (E.majority_mem w.1).2)) (E.swap.majority_mem w.2).1

theorem hiddenMass_nonneg : 0 ≤ E.hiddenMass := mean_nonneg _ E.hidden_nonneg

theorem hidden_total : E.hiddenMass + E.swap.hiddenMass ≤ E.erasure := by
  rw [hiddenMass,hiddenMass,mean_swap,← ProbDist.expect_add]
  apply ProbDist.expect_mono
  intro w
  change (1-E.d w)*(1-E.majority w.1)*E.swap.majority w.2 +
    (1-E.d w)*(1-E.swap.majority w.2)*E.majority w.1 ≤ (1-E.d w)*E.union w
  rw [union]
  linarith only [mul_nonneg (sub_nonneg.mpr (E.d_mem w).2)
    (mul_nonneg (E.majority_mem w.1).1 (E.swap.majority_mem w.2).1)]

theorem error_split : E.error = E.stray + E.erasure := by
  rw [stray,erasure,← ProbDist.expect_add]
  apply congrArg E.P.expect
  funext w
  have b : E.union w = 0 ∨ E.union w = 1 := E.ideal.binary w
  rcases E.binary w with h | h <;> rcases b with d | d <;> norm_num [h,d]

theorem mass_split : E.mass - E.ideal.mass = E.stray - E.erasure := by
  change E.P.expect E.d - E.P.expect E.union = _
  rw [stray,erasure,← ProbDist.expect_sub,← ProbDist.expect_sub]
  apply congrArg E.P.expect
  funext w
  ring

theorem erasure_swap : E.swap.erasure = E.erasure := by
  rw [erasure,mean_swap]
  simp only [union_swap]
  rfl

theorem stray_swap : E.swap.stray = E.stray := by
  rw [stray,mean_swap]
  simp only [union_swap]
  rfl

end RareEvent
end Rati.Condensation.NoisyParity.Masks.Weak

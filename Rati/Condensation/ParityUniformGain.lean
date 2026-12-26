/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityUniformEvent

/-!
# The gain on a subset of labels

Charge the nonsilent labels at the original log density and retain
the exact entropy cost of silence at every report.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Weak
open Real Set
open Rati.Learning TwoReader

variable {U E S : Type} [Fintype U] [Nonempty U] [Fintype E] {n : Noise}

namespace UniformModel
variable (T : UniformModel n U E S)

/-- The information gained over keeping the shared record constant,
evaluated at one outcome. -/
def gain (e : E) := -log (T.ρ.mass T.s (T.s e)) +
  log (T.prob (T.s e) (T.row e)) + log (T.swap.prob (T.s e) (T.swap.row e))

theorem charge (e : E) :
    log (T.prob (T.s e) (T.row e)) = -T.ρ.charge T.s T.row e := by
  rw [prob,log_div (T.ρ.mass_pos (fun w => (T.s w,T.row w)) e).ne'
    (reportMass_pos U).ne',Law.charge,T.row_mass]
  ring

theorem gain_eq : T.P.expect T.gain =
    T.ρ.H T.s - T.ρ.given T.s T.row - T.ρ.given T.s T.swap.row := by
  rw [← T.ρ.expect_charge,← T.ρ.expect_charge]
  change _ = T.P.expect (fun e => -log (T.ρ.mass T.s (T.s e))) - _ - _
  rw [← ProbDist.expect_sub,← ProbDist.expect_sub]
  apply ProbDist.expect_congr
  intro e
  have col : log (T.swap.prob (T.s e) (T.swap.row e)) = -T.ρ.charge T.s T.swap.row e :=
    T.swap.charge e
  rw [gain,T.charge,col]
  ring

private theorem label_bound (z : S) (pos : 0 < T.ρ.mass T.s z) :
    T.P.expect (fun e => T.hit z e * (T.gain e - log (T.ratio e))) ≤ 0 := by
  let f := fun e => T.prob z (T.row e) * T.swap.prob z (T.swap.row e) / T.ratio e
  have mass : T.P.expect f = T.ρ.mass T.s z * T.ρ.mass T.s z := by
    rw [show T.P.expect f = _ from T.product (T.prob z) (T.swap.prob z),
      T.mean_prob,show T.P.expect (fun e => T.swap.prob z (T.swap.row e)) = T.ρ.mass T.s z
        from T.swap.mean_prob z]
  have comp (e : E) : T.hit z e * (T.gain e - log (T.ratio e)) ≤
      f e * (T.ρ.mass T.s z)⁻¹ - T.hit z e := by
    by_cases eq : T.s e = z
    · have first : 0 < T.prob z (T.row e) := eq ▸ T.prob_pos e
      have other : 0 < T.swap.prob z (T.swap.row e) := by
        rw [← eq]
        exact T.swap.prob_pos e
      have r := T.ratio_pos e
      have g := div_pos (mul_pos first other) r
      have h := log_le_sub_one_of_pos (div_pos g pos)
      rw [log_div g.ne' pos.ne',log_div (mul_pos first other).ne' r.ne',
        log_mul first.ne' other.ne',div_eq_mul_inv _ (T.ρ.mass T.s z)] at h
      simp only [hit,gain,eq,↓reduceIte,one_mul,f]
      linarith only [h]
    have k : 0 ≤ f e := div_nonneg (mul_nonneg (T.prob_nonneg _ _)
      (T.swap.prob_nonneg _ _)) (T.ratio_pos _).le
    simp only [hit,eq,↓reduceIte,zero_mul,sub_zero]
    exact mul_nonneg k (inv_nonneg.mpr pos.le)
  have le := T.P.expect_mono comp
  rw [ProbDist.expect_sub,ProbDist.expect_mul_const,mass,T.expect_hit,mul_assoc,
    mul_inv_cancel₀ pos.ne',mul_one,sub_self] at le
  exact le

/-- On all nonsilent labels together, the gain cannot exceed the
average log density of the cells on which these labels occur. -/
theorem rare_bound :
    T.P.expect (fun e => T.rare e * T.gain e) ≤
      T.P.expect (fun e => T.rare e * log (T.ratio e)) := by
  classical
  let A := (Finset.univ.image T.s).erase T.z
  have total (e) : ∑ z ∈ A, T.hit z e = T.rare e := by
    by_cases h : T.s e = T.z <;> simp [hit,rare,A,h]
  have le : ∑ z ∈ A, T.P.expect (fun e => T.hit z e * (T.gain e - log (T.ratio e))) ≤ 0 := by
    apply Finset.sum_nonpos
    intro z hz
    obtain ⟨e,_,rfl⟩ := Finset.mem_image.mp (Finset.mem_erase.mp hz).2
    exact T.label_bound _ (T.ρ.mass_pos _ _)
  simp only [ProbDist.expect] at le
  rw [Finset.sum_comm] at le
  simp only [← Finset.mul_sum,← Finset.sum_mul,total] at le
  rw [← sub_nonpos,← ProbDist.expect_sub]
  simpa only [ProbDist.expect,← mul_sub] using le

/-- Contribution of the silent label to a singleton cost. -/
def loss := T.P.expect (fun e => negMulLog (1 - T.freq (T.row e)))

theorem loss_eq : T.P.expect (fun e => T.hit T.z e * log (T.prob T.z (T.row e))) =
    -T.loss := by
  rw [T.row_test T.z (fun i => log (T.prob T.z i))]
  simp only [loss,freq,sub_sub_cancel,negMulLog,ProbDist.expect,mul_neg,neg_mul,
    Finset.sum_neg_distrib,neg_neg]

theorem silent_gain :
    T.P.expect (fun e => T.hit T.z e * T.gain e) =
      negMulLog (1 - T.mass) - T.loss - T.swap.loss := by
  have eq (e) : T.hit T.z e * T.gain e =
      T.hit T.z e * (-log (T.ρ.mass T.s T.z)) +
      T.hit T.z e * log (T.prob T.z (T.row e)) +
      T.hit T.z e * log (T.swap.prob T.z (T.swap.row e)) := by
    by_cases h : T.s e = T.z <;> simp [hit,h,gain]
  have col : T.P.expect (fun e => T.hit T.z e * log (T.swap.prob T.z (T.swap.row e))) =
      -T.swap.loss := T.swap.loss_eq
  simp only [eq,ProbDist.expect_add,ProbDist.expect_mul_const,T.expect_hit,T.loss_eq,col,
    mass_eq,sub_sub_cancel,negMulLog]
  ring

def removed := T.P.expect (fun e => T.rare e * log (T.ratio e))

theorem entropy_budget (gain : 0 ≤ T.P.expect T.gain) (small : T.mass < 1) :
    T.loss + T.swap.loss ≤ T.mass + T.removed := by
  have high := T.rare_bound
  unfold rare at high
  simp only [sub_mul,one_mul,ProbDist.expect_sub,T.silent_gain] at high
  have lower := mul_log_lower (sub_pos.mpr small)
  unfold removed rare
  simp only [sub_mul,one_mul,ProbDist.expect_sub]
  unfold negMulLog at high
  linarith only [lower,high,gain]

end UniformModel
end Rati.Condensation.NoisyParity.Masks.Weak

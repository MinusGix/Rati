/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityUniformModel

/-!
# Conditional rates of a nonsilent message

All conditional probabilities refer to actual reports. A shared
record can take different values on copies of the same world.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Weak
open Real Set
open Rati.Learning TwoReader

variable {U E S : Type} [Fintype U] [Nonempty U] [Fintype E] {n : Noise}

namespace UniformModel
variable (T : UniformModel n U E S)

open Classical in
def hit (z : S) (e : E) : ℝ := if T.s e = z then 1 else 0

/-- Conditional probability of a label at an original report. -/
def prob (z : S) (i : Bool × U) :=
  T.ρ.mass (fun w => (T.s w, T.row w)) (z, i) / reportMass U

theorem prob_nonneg (z : S) (i : Bool × U) : 0 ≤ T.prob z i :=
  div_nonneg (T.ρ.mass_nonneg _ _) (reportMass_pos U).le

theorem prob_le (z : S) (i : Bool × U) : T.prob z i ≤ 1 := by
  rw [prob,div_le_iff₀ (reportMass_pos U),one_mul,← T.row_mass i]
  apply Finset.sum_le_sum
  intro e _
  by_cases h : T.row e = i <;> by_cases k : T.s e = z <;> simp [h,k,T.P.nonneg]

theorem prob_pos (e : E) : 0 < T.prob (T.s e) (T.row e) :=
  div_pos (T.ρ.mass_pos (fun w => (T.s w,T.row w)) e) (reportMass_pos U)

theorem expect_hit (z : S) : T.P.expect (T.hit z) = T.ρ.mass T.s z := by
  classical
  simp [ProbDist.expect,hit,Law.mass,mul_ite]

theorem row_test (z : S) (f : Bool × U → ℝ) :
    T.P.expect (fun e => T.hit z e * f (T.row e)) =
      T.P.expect (fun e => T.prob z (T.row e) * f (T.row e)) := by
  classical
  rw [T.average (fun i => T.prob z i * f i)]
  simp only [prob,← mul_assoc,mul_div_cancel₀ _ (reportMass_pos U).ne',Law.mass,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro e _
  by_cases h : T.s e = z <;> simp [hit,h,ite_mul]

theorem mean_prob (z : S) :
    T.P.expect (fun e => T.prob z (T.row e)) = T.ρ.mass T.s z := by
  simpa only [mul_one,expect_hit] using (T.row_test z (fun _ => 1)).symm

def rare (e : E) := 1 - T.hit T.z e
def freq (i : Bool × U) := 1 - T.prob T.z i
def mass := T.P.expect T.rare

theorem rare_binary (e : E) : T.rare e = 0 ∨ T.rare e = 1 := by
  unfold rare hit
  split <;> simp

theorem rare_mem (e : E) : T.rare e ∈ Icc (0 : ℝ) 1 := by
  rcases T.rare_binary e with h|h <;> simp [h]

theorem freq_mem (i : Bool × U) : T.freq i ∈ Icc (0 : ℝ) 1 :=
  ⟨sub_nonneg.mpr (T.prob_le _ _),sub_le_self _ (T.prob_nonneg _ _)⟩

theorem mass_eq : T.mass = 1 - T.ρ.mass T.s T.z := by
  unfold mass rare
  rw [ProbDist.expect_sub,ProbDist.expect_const,T.expect_hit]

theorem swap_mass : T.swap.mass = T.mass := rfl

theorem mean_freq : T.P.expect (fun e => T.freq (T.row e)) = T.mass := by
  simp only [freq,ProbDist.expect_sub,ProbDist.expect_const,T.mean_prob,mass_eq]

theorem rare_test (f : Bool × U → ℝ) :
    T.P.expect (fun e => T.rare e * f (T.row e)) =
      T.P.expect (fun e => T.freq (T.row e) * f (T.row e)) := by
  simp only [rare,freq,sub_mul,ProbDist.expect_sub,T.row_test T.z f]

theorem entropy_lower :
    T.P.expect (fun e => binEntropy (T.freq (T.row e))) ≤ T.ρ.given T.s T.row := by
  classical
  let b := fun t => decide (T.s t = T.z)
  have lo : T.ρ.given b T.row ≤ T.ρ.given T.s T.row := by
    unfold Law.given
    apply sub_le_sub_right
    apply T.ρ.H_mono
    intro w v eq
    obtain ⟨l,r⟩ := Prod.mk.inj eq
    simp [b,l,r]
  have m (i) : T.ρ.mass (fun t => (b t,T.row t)) (true,i) = T.ρ.mass T.row i * T.prob T.z i := by
    rw [T.row_mass,prob,mul_div_cancel₀ _ (reportMass_pos U).ne']
    apply Finset.sum_congr rfl
    intro e _
    by_cases a : T.s e = T.z <;> simp [b,a]
  rw [T.ρ.given_binary _ _ _ m] at lo
  rw [T.average (fun i => binEntropy (T.freq i))]
  simpa only [T.row_mass,freq,binEntropy_one_sub] using lo

end UniformModel
end Rati.Condensation.NoisyParity.Masks.Weak

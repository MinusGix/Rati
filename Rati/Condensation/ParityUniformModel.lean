/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityUniformSize

/-!
# The original reports on a random extension

Work on the extension directly. A density correction restores the
product measure. No new report atoms are introduced.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Weak
open Real Set
open Rati.Learning TwoReader

variable {U E S : Type} [Fintype U] [Nonempty U] [Fintype E] {n : Noise}

/-- A bit and a uniform mask give twice as many equally likely reports. -/
def reportMass (U : Type) [Fintype U] := 1 / (2 * Fintype.card U : ℝ)

theorem reportMass_pos (U : Type) [Fintype U] [Nonempty U] : 0 < reportMass U := by
  unfold reportMass
  positivity

/-- A shared label on a finite extension, with one designated silent label. -/
structure UniformModel (n : Noise) (U E S : Type) [Fintype U] [Nonempty U] [Fintype E] where
  ρ : Law E
  proj : E → World U U
  push : ρ.Push (law n (uniform U) (uniform U)) proj
  s : E → S
  z : S

namespace UniformModel
variable (T : UniformModel n U E S)

abbrev P := T.ρ.p
def row (e : E) := (T.proj e).1
def swap : UniformModel n U E S where
  ρ := T.ρ
  proj := Prod.swap ∘ T.proj
  push := T.push.comp (by
    rintro ⟨i,j⟩
    rw [Law.mass,Finset.sum_eq_single (j,i)]
    · simp [law_apply,cell,eq_comm,mul_right_comm]
    · intro w _ ne
      have h : w.swap ≠ (i,j) := fun e => ne (by simpa using congrArg Prod.swap e)
      simp [h]
    simp)
  s := T.s
  z := T.z

theorem swap_P : T.swap.P = T.P := rfl

theorem swap_swap : T.swap.swap = T := rfl
theorem row_mass (i : Bool × U) : T.ρ.mass T.row i = reportMass U := by
  rw [show T.row = Prod.fst ∘ T.proj by rfl,T.push.mass,left_mass]
  simp [reportMass,uniform]
  ring

def density (i j : Bool × U) := 4 * cell n i.1 j.1

def ratio (e : E) := density (n := n) (T.row e) (T.swap.row e)

theorem joint (i j : Bool × U) :
    T.ρ.mass T.proj (i,j) = reportMass U * reportMass U * density (n := n) i j := by
  rw [T.push,law_apply]
  simp [reportMass,uniform,density]
  ring

theorem ratio_range (e : E) : T.ratio e ∈ Icc (1 - corr n) (1 + corr n) := by
  unfold ratio density cell corr
  split <;> constructor <;> linarith [n.small]

theorem ratio_pos (e : E) : 0 < T.ratio e :=
  (sub_pos.mpr (corr_lt n)).trans_le (T.ratio_range e).1

theorem ratio_swap (e : E) : T.swap.ratio e = T.ratio e := by
  simp [ratio,swap_swap,density,cell,eq_comm]

theorem average (f : Bool × U → ℝ) :
    T.P.expect (fun e => f (T.row e)) = ∑ i, reportMass U * f i := by
  rw [ProbDist.expect,← T.ρ.group_on T.row Finset.univ (fun _ => Finset.mem_univ _) f]
  simp_rw [T.row_mass]

theorem average_pair (f : Bool × U → Bool × U → ℝ) :
    T.P.expect (fun e => f (T.row e) (T.swap.row e)) =
      ∑ i, ∑ j, reportMass U * reportMass U * density (n := n) i j * f i j := by
  change (∑ e, T.P e * (fun w : World U U => f w.1 w.2) (T.proj e)) = _
  rw [← T.ρ.group_on T.proj Finset.univ (fun _ => Finset.mem_univ _)
    (fun w => f w.1 w.2),Fintype.sum_prod_type]
  simp_rw [T.joint]

omit [Fintype U] [Nonempty U] in
theorem density_mem (i j : Bool × U) : density (n := n) i j ∈ Icc (1 - corr n) (1 + corr n) := by
  unfold density cell corr
  split <;> constructor <;> linarith [n.small]

theorem product (f g : Bool × U → ℝ) :
    T.P.expect (fun e => f (T.row e) * g (T.swap.row e) / T.ratio e) =
      T.P.expect (fun e => f (T.row e)) * T.P.expect (fun e => g (T.swap.row e)) := by
  unfold ratio
  rw [T.average_pair (fun i j => f i * g j / density (n := n) i j), T.average,
    show T.P.expect (fun e => g (T.swap.row e)) = _ from T.swap.average g,
    Finset.sum_mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  have p := (sub_pos.mpr (corr_lt n)).trans_le (density_mem i j).1
  field_simp

theorem upper (f g : Bool × U → ℝ) (hf : ∀ i, 0 ≤ f i) (hg : ∀ j, 0 ≤ g j) :
    T.P.expect (fun e => f (T.row e) * g (T.swap.row e)) ≤ (1 + corr n) *
      (T.P.expect (fun e => f (T.row e)) * T.P.expect (fun e => g (T.swap.row e))) := by
  rw [← T.product f g,← ProbDist.expect_const_mul]
  apply ProbDist.expect_mono
  intro e
  rw [← mul_div_assoc,le_div_iff₀ (T.ratio_pos e),mul_comm]
  exact mul_le_mul_of_nonneg_right (T.ratio_range e).2 (mul_nonneg (hf _) (hg _))

theorem fair (g : Bool → ℝ) : (∑ i : Bool × U, reportMass U * g i.1) =
    (g true + g false) / 2 := by
  rw [Fintype.sum_prod_type,Fintype.sum_bool]
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,reportMass]
  have p : (0 : ℝ) < Fintype.card U := by exact_mod_cast Fintype.card_pos
  field_simp

/-- Under product weights, one row sees the two possible likelihood
ratios equally often. -/
theorem fair_row (i : Bool × U) (g : ℝ → ℝ) :
    (∑ j, reportMass U * g (density (n := n) i j)) =
      (g (1 + corr n) + g (1 - corr n)) / 2 := by
  unfold density
  rw [fair (U := U) (fun b => g (4 * cell n i.1 b))]
  dsimp only [cell]
  cases i.1 <;> simp only [Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte,
    show 4 * ((1 - n.p) / 2) = 1 + corr n by unfold corr; ring,
    show 4 * (n.p / 2) = 1 - corr n by unfold corr; ring,add_comm]

theorem independence (f : Bool × U → ℝ) (g : ℝ → ℝ) :
    T.P.expect (fun e => f (T.row e) * g (T.ratio e)) =
      T.P.expect (fun e => f (T.row e)) *
        (((1 + corr n) * g (1 + corr n) + (1 - corr n) * g (1 - corr n)) / 2) := by
  unfold ratio
  rw [T.average_pair (fun i j => f i * g (density (n := n) i j)),T.average,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [← fair_row i (fun r => r * g r),Finset.mul_sum]
  exact Finset.sum_congr rfl (fun j _ => by ring)

theorem log_mean (f : Bool × U → ℝ) :
    T.P.expect (fun e => f (T.row e) * log (T.ratio e)) =
      T.P.expect (fun e => f (T.row e)) * information n := by
  rw [T.independence f log,Weak.info_eq]

theorem log_bound (weak : corr n ≤ 1 / 32) (e : E) :
    log (T.ratio e) ∈ Icc (-1 / 30 : ℝ) (1 / 30) := by
  have a := T.ratio_range e
  have b : (T.ratio e)⁻¹ ≤ 32 / 31 := by
    rw [← one_div,div_le_iff₀ (T.ratio_pos e)]
    linarith only [a.1,weak]
  exact ⟨by linarith only [b,one_sub_inv_le_log_of_pos (T.ratio_pos e)],
    by linarith only [log_le_sub_one_of_pos (T.ratio_pos e),a.2,weak]⟩

end UniformModel
end Rati.Condensation.NoisyParity.Masks.Weak

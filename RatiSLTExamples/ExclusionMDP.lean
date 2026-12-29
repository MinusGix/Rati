/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLTExamples.Exclusion
import RatiSLT.Precision
import RatiSLTExamples.Irrationality

/-! # Shortlisting the immediate reward gap from a vanishing mismatch

Three shaped rewards have respective gaps 2, 3 and 4. Each is paired
with a feedback law for the discount. The first two actions are fair.
The law then scales the selected probe by the inverse reward coefficient.
This is uncertainty about both the reward and the demonstrator.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.Exclusion
open Rati.Learning MeasureTheory Set Filter BinaryEvidence ProbePlan Channel Rati.Math
open scoped ENNReal Topology
open Rati.Irrationality

variable {α : ℝ}

def coefficient (i : Fin 3) : ℝ := (2 + (i.val : ℝ)) / 4

def gap (i : Fin 3) (s : Bool) : ℝ :=
  (world.pbrs (potential (coefficient i))).reward s true true -
    (world.pbrs (potential (coefficient i))).reward s false false

theorem coefficient_bounds (i : Fin 3) : coefficient i ∈ Icc (1 / 2 : ℝ) 1 := by
  have hl : (i.val : ℝ) ≤ 2 := by exact_mod_cast (Nat.lt_succ_iff.mp i.isLt)
  unfold coefficient
  constructor <;> linarith [Nat.cast_nonneg (α := ℝ) i.val]

theorem coefficient_pos (i : Fin 3) : 0 < coefficient i :=
  lt_of_lt_of_le (by norm_num) (coefficient_bounds i).1

theorem gap_eq (i : Fin 3) (s : Bool) : gap i s = 2 + (i.val : ℝ) := by
  simp only [gap, MDP.pbrs, world, potential, sign, coefficient]
  norm_num
  ring

def mismatch (α : ℝ) (i : Fin 3) (n : ℕ) (a : Row n) :=
  (plans (powerPlan α) nominate i).pick n a / coefficient i

theorem mismatch_valid (ha : 0 ≤ α) (i : Fin 3) (n : ℕ) (a : Row n) :
    |mismatch α i n a| ≤ 1 := by
  rw [mismatch, abs_div, abs_of_pos (coefficient_pos i), div_le_one (coefficient_pos i)]
  exact (plans_bound_half (power_bounded ha) nominate i n a).trans (coefficient_bounds i).1

theorem mismatch_tendsto (ha : 0 < α) (i : Fin 3) (s : Stream) :
    Tendsto (fun n => mismatch α i n (history coord n s)) atTop (𝓝 0) := by
  simpa only [mismatch, zero_div] using (vanishes ha nominate i s).div_const (coefficient i)

theorem discount_tendsto (ha : 0 < α) (i : Fin 3) (s : Stream) :
    Tendsto (fun n => discount (mismatch α i n (history coord n s)))
      atTop (𝓝 (1 / 2)) := by
  simpa only [discount, zero_div, sub_zero] using
    ((mismatch_tendsto ha i s).div_const 4).const_sub (1 / 2)

theorem shaped_policy (ha : 0 ≤ α) (i : Fin 3) (n : ℕ) (a : Row n) (s : Bool) :
    let m := mismatch α i n a
    let h := mismatch_valid ha i n a
    (planner m).fixedPointPolicy (planner_lipschitz h) (valid_discount h).2
      (world.pbrs (potential (coefficient i))) s =
        (plans (powerPlan α) nominate i).prediction 1 n a := by
  dsimp only
  rw [fixedPointPolicy_eq_choice _ (mismatch_valid ha i n a), prediction, mul_one, mismatch]
  congr 1
  field_simp [(coefficient_pos i).ne']

/-- Report the two possible gaps other than the one indexed by b. -/
def shortlist (b : Fin 3) : Finset ℝ :=
  (Finset.univ.erase b).image (fun i => gap i false)

theorem gap_injective : Function.Injective (fun i => gap i false) := by
  intro i j h
  simp only [gap_eq, add_right_inj, Nat.cast_inj] at h
  exact Fin.ext h

theorem shortlist_card (b : Fin 3) : (shortlist b).card = 2 := by
  rw [shortlist, Finset.card_image_of_injective _ gap_injective, Finset.card_erase_of_mem
    (Finset.mem_univ b)]
  simp

theorem shortlist_iff (b i : Fin 3) (s : Bool) :
    gap i s ∈ shortlist b ↔ stateOptimal safe i b := by
  have he : gap i s = gap i false := by rw [gap_eq, gap_eq]
  rw [he, shortlist, Finset.mem_image, safe_iff]
  simp only [gap_injective.eq_iff, exists_eq_right, Finset.mem_erase, Finset.mem_univ, and_true]
  exact ne_comm

theorem misses_gap (S : Finset ℝ) (h : S.card ≤ 2) : ∃ i, gap i false ∉ S := by
  by_contra! hall
  have hle : (Finset.univ.image (fun i => gap i false)).card ≤ S.card :=
    Finset.card_le_card (Finset.image_subset_iff.mpr (fun i _ => hall i))
  rw [Finset.card_image_of_injective _ gap_injective] at hle
  norm_num at hle
  omega

/-- A two-element report may use arbitrary real numbers. The learner
can eventually cover the true gap under each candidate demonstrator
exactly up to the critical exponent. -/
theorem shortlist_threshold (ha : 0 ≤ α) :
    (∃ D : ∀ n, Row n → Finset ℝ, (∀ n a, (D n a).card ≤ 2) ∧
      ∀ i, ∀ᵐ s ∂(plans (powerPlan α) nominate i).actionLaw 1,
        ∀ᶠ n in atTop, ∀ b, gap i b ∈ D n (history coord n s)) ↔ α ≤ 1 / 2 := by
  have hp : ∀ i, 0 < (ProbDist.uniform : ProbDist (Fin 3) ℝ) i := by
    intro i
    rw [ProbDist.uniform_apply]
    positivity
  rw [← learning_threshold ha hp nominate]
  constructor
  · rintro ⟨D, hD, hd⟩
    choose d hm using fun n a => misses_gap _ (hD n a)
    refine ⟨d, fun i _ => ?_⟩
    filter_upwards [hd i] with s hs
    filter_upwards [hs] with n hn
    apply safe_of_ne
    intro he
    exact hm n _ (he.symm ▸ hn false)
  rintro ⟨d, hd⟩
  refine ⟨fun n a => shortlist (d n a), fun n a => (shortlist_card _).le, fun i => ?_⟩
  filter_upwards [hd i (hp i)] with s hs
  filter_upwards [hs] with n hn b
  exact (shortlist_iff _ _ _).mpr hn

/-- The optimal eventual worst-case tolerance for one real-valued
estimate equals the error of always reporting 3, for any continuation. -/
theorem one_estimate_iff (H : ProbePlan) (ε : ℝ) :
    (∃ d : ∀ n, Row n → ℝ, ∀ i, ∀ᵐ s ∂(plans H nominate i).actionLaw 1,
      ∀ᶠ n in atTop, |gap i false - d n (history coord n s)| ≤ ε) ↔ 1 ≤ ε := by
  constructor
  · rintro ⟨d, hd⟩
    have hp : ∀ i, 0 < (ProbDist.uniform : ProbDist (Fin 3) ℝ) i := by
      intro i
      rw [ProbDist.uniform_apply]
      positivity
    have h := (precision_iff (π := ProbDist.uniform) (F := plans H nominate)
      (x := fun _ => 1) (fun i => gap i false) ε).mp ⟨d, fun i _ => hd i⟩
      0 (hp _) 2 (hp _) (never_separated H misses 0 2)
    norm_num [gap_eq] at h
    linarith
  refine fun h => ⟨fun _ _ => 3, fun i => ae_of_all _ fun _ => Eventually.of_forall fun _ => ?_⟩
  fin_cases i <;> norm_num [gap_eq] <;> linarith

end Rati.SLT.DiscountProbe.Exclusion

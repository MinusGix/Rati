/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Learning.Channel

/-!
# When a message revealing a state or staying silent can simulate another
-/

noncomputable section
namespace Rati.Learning.Channel

variable {Θ Ψ Y Z A B R : Type*} [Fintype Y] [Fintype Z] [Fintype A] [Fintype B]
  [Field R] [LinearOrder R] [IsStrictOrderedRing R]

/-- Independent messages about two possibly different parameters. -/
def parallel (K : Channel Θ Y R) (L : Channel Ψ Z R) : Channel (Θ × Ψ) (Y × Z) R where
  kernel w := (K w.1).prod (L w.2)

@[simp]
lemma parallel_apply (K : Channel Θ Y R) (L : Channel Ψ Z R) (w : Θ × Ψ) (z : Y × Z) :
    K.parallel L w z = K w.1 z.1 * L w.2 z.2 := rfl

theorem parallel_comp (K : Channel Θ Y R) (L : Channel Ψ Z R)
    (U : Channel Y A R) (V : Channel Z B R) :
    (U.parallel V).comp (K.parallel L) = (U.comp K).parallel (V.comp L) := by
  ext w z
  simp only [comp_apply,parallel_apply,Fintype.sum_prod_type,Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y _
  apply Finset.sum_congr rfl
  intro x _
  ring

theorem BlackwellDominates.parallel {K : Channel Θ Y R} {L : Channel Ψ Z R}
    {K' : Channel Θ A R} {L' : Channel Ψ B R}
    (h : K.BlackwellDominates K') (k : L.BlackwellDominates L') :
    (K.parallel L).BlackwellDominates (K'.parallel L') := by
  obtain ⟨U,rfl⟩ := h
  obtain ⟨V,rfl⟩ := k
  exact ⟨U.parallel V,parallel_comp K L U V⟩

variable [Fintype Θ] [DecidableEq Θ] (s : Θ → R) (hs : ∀ θ, 0 ≤ s θ ∧ s θ ≤ 1)

/-- On input θ, stay silent with probability s θ and otherwise
reveal θ exactly. Silence may itself be informative. -/
def disclosure : Channel Θ (Option Θ) R where
  kernel θ := ProbDist.mix (s θ) (hs θ).1 (hs θ).2
    (ProbDist.dirac (some θ)) (ProbDist.dirac none)

@[simp]
theorem disclosure_none (θ : Θ) : disclosure s hs θ none = s θ := by simp [disclosure]

@[simp]
theorem disclosure_some (θ i : Θ) :
    disclosure s hs θ (some i) = if i = θ then 1 - s θ else 0 := by
  by_cases e : i = θ <;> simp [disclosure,e]

theorem comp_disclosure (G : Channel (Option Θ) Y R) (θ : Θ) (y : Y) :
    G.comp (disclosure s hs) θ y = s θ * G none y + (1 - s θ) * G (some θ) y := by
  simp [comp_apply,Fintype.sum_option,ite_mul]

private theorem remainder (μ ν : ProbDist Y R) {t : R} (ht : t ≤ 1)
    (le : ∀ y, t * μ y ≤ ν y) :
    ∃ ρ : ProbDist Y R, ∀ y, t * μ y + (1 - t) * ρ y = ν y := by
  let d (y) := ν y - t * μ y
  have nn (y) : 0 ≤ d y := sub_nonneg.mpr (le y)
  have sum : ∑ y, d y = 1 - t := by
    simp only [d,Finset.sum_sub_distrib,← Finset.mul_sum,μ.sum_eq_one,ν.sum_eq_one,mul_one]
  rcases ht.eq_or_lt with rfl|lt
  · refine ⟨ν,fun y => ?_⟩
    have a := Finset.single_le_sum (fun z _ => nn z) (Finset.mem_univ y)
    rw [sum,sub_self] at a
    simpa [d] using (sub_eq_zero.mp ((nn y).antisymm a).symm).symm
  have h : 0 < ∑ y, d y := sum.symm ▸ sub_pos.mpr lt
  refine ⟨ProbDist.ofNonnegWeights d nn h,fun y => ?_⟩
  rw [ProbDist.ofNonnegWeights_apply,sum,mul_div_cancel₀ _ (sub_pos.mpr lt).ne']
  exact add_sub_cancel _ _

/-- Simulating K after a disclosure amounts to finding one law for
silence. The remaining mass can be generated on the revealed inputs. -/
theorem disclosure_dominates_iff (K : Channel Θ Y R) :
    (disclosure s hs).BlackwellDominates K ↔
      ∃ μ : ProbDist Y R, ∀ θ y, s θ * μ y ≤ K θ y := by
  constructor
  · rintro ⟨G,rfl⟩
    refine ⟨G none,fun θ y => ?_⟩
    rw [comp_disclosure]
    exact le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr (hs θ).2) ((G (some θ)).nonneg y))
  rintro ⟨μ,le⟩
  choose ρ h using fun θ => remainder μ (K θ) (hs θ).2 (le θ)
  let G : Channel (Option Θ) Y R := ⟨fun o => o.elim μ ρ⟩
  refine ⟨G,?_⟩
  ext θ y
  rw [comp_disclosure]
  exact h θ y

section Binary

variable (t : Bool → R) (ht : ∀ b, 0 ≤ t b ∧ t b ≤ 1)

/-- For a binary input a single weighted classification risk
characterizes the garblings of this channel. The weights are the
opposite silence probabilities. -/
theorem binary_disclosure_iff (K : Channel Bool Y R) :
    (disclosure t ht).BlackwellDominates K ↔
      t false * t true ≤ ∑ y, min (t true * K false y) (t false * K true y) := by
  rw [disclosure_dominates_iff]
  have a := (ht false).1
  have b := (ht true).1
  constructor
  · rintro ⟨μ,h⟩
    calc
      _ = ∑ y, t false * t true * μ y := by rw [← Finset.mul_sum,μ.sum_eq_one,mul_one]
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro y _
        apply le_min
        · rw [mul_comm (t false),mul_assoc]
          exact mul_le_mul_of_nonneg_left (h false y) b
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (h true y) a
  intro le
  have simple (i y) : t i * K i y ≤ K i y :=
    mul_le_of_le_one_left ((K i).nonneg y) (ht i).2
  rcases a.eq_or_lt with z|x
  · refine ⟨K true,fun i y => ?_⟩
    cases i
    · rw [← z,zero_mul]
      exact (K false).nonneg _
    exact simple _ _
  rcases b.eq_or_lt with z|y
  · refine ⟨K false,fun i j => ?_⟩
    cases i
    · exact simple _ _
    rw [← z,zero_mul]
    exact (K true).nonneg _
  let w (j) := min (t true * K false j) (t false * K true j)
  have nn (j) : 0 ≤ w j := le_min (mul_nonneg b ((K false).nonneg _))
    (mul_nonneg a ((K true).nonneg _))
  have pos : 0 < ∑ j, w j := (mul_pos x y).trans_le le
  refine ⟨ProbDist.ofNonnegWeights w nn pos,fun i j => ?_⟩
  rw [ProbDist.ofNonnegWeights_apply,← mul_div_assoc,div_le_iff₀ pos]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left le ((K i).nonneg j))
  cases i
  · exact (mul_le_mul_of_nonneg_left (min_le_left _ _) a).trans_eq (by ring)
  exact (mul_le_mul_of_nonneg_left (min_le_right _ _) b).trans_eq (by ring)

end Binary

end Rati.Learning.Channel

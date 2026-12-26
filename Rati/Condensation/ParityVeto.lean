/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityFixedMasks

/-!
# One marked report vetoes the other

Sending only the reply saves part of one singleton budget.
For equal mask rates, the joint test reduces to an entropy comparison.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Weak
open Real Set

open TwoReader
variable {U V : Type} [Fintype U] [Fintype V]
  (n : Noise) (μ : Law U) (ν : Law V) (u : U → Bool) (v : V → Bool)

namespace Veto

/-- Keep only the second announcement of the priority rule. -/
def charge (p q r : ℝ) := r / 2 * binEntropy ((1 - p) * q)

def cost (p q r : ℝ) :=
  let a := Priority.left p q r
  let b := charge p q r
  max (max a b) (log 2 - binEntropy p + a + b - binEntropy (Priority.second p q r))

theorem first : (law n μ ν).given (reply u v) (obs false) =
    Priority.left n.p (μ.mass u true) (ν.mass v true) := by
  rw [← Priority.given_left n μ ν u v,Law.given,Law.given]
  apply congrArg (· - (law n μ ν).H (obs false))
  apply Law.H_congr
  intro w z
  simp only [priority, obs, Bool.false_eq_true, ↓reduceIte, Sum.inl.injEq, Prod.mk.injEq]
  exact ⟨fun h => ⟨⟨by rw [flag, flag, h.2], h.1⟩, h.2⟩,fun h => ⟨h.1.2,h.2⟩⟩

private def chance (q : ℝ) (y : Bool × V) :=
  if y.1 && v y.2 then 1 - (1 - n.p) * q else 0

private theorem conditional (y : Bool × V) :
    (law n μ ν).mass (fun w => (reply u v w,w.2)) (true,y) =
      (law n μ ν).mass Prod.snd y * chance n v (μ.mass u true) y := by
  let ρ := law n μ ν
  by_cases win : (y.1 && v y.2) = true
  · have eq : ρ.mass (fun w => (reply u v w,w.2)) (true,y) +
        ρ.mass (fun w => (flag u w,w.2)) (true,y) = ρ.mass Prod.snd y := by
      simp only [Law.mass,← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro w _
      by_cases h : w.2 = y
      · by_cases b : flag u w = true <;> simp [reply,b,h,win]
      simp [h]
    rw [flag_joint] at eq
    rw [chance,ite_eq_left win]
    have k : y.1 = true := (Bool.and_eq_true _ _).mp win |>.1
    simp only [cell,k,↓reduceIte] at eq
    unfold ρ at eq
    linarith
  rw [chance,ite_eq_right win,mul_zero]
  apply Finset.sum_eq_zero
  intro w _
  by_cases h : w.2 = y <;> simp [reply,h,Bool.and_assoc,win]

theorem other : (law n μ ν).given (reply u v) (obs true) =
    charge n.p (μ.mass u true) (ν.mass v true) := by
  let ρ := law n μ ν
  have eq : ρ.given (reply u v) (obs true) = ρ.given (reply u v) Prod.snd :=
    congrArg₂ (· - ·) (ρ.H_congr (by simp [obs])) (ρ.H_congr (by simp [obs]))
  rw [eq,ρ.given_binary _ _ _ (conditional n μ ν u v),Fintype.sum_prod_type,Fintype.sum_bool]
  simp only [ρ,right_mass,chance,Bool.false_and,Bool.false_eq_true,↓reduceIte,binEntropy_zero,
    mul_zero,Finset.sum_const_zero,add_zero,Bool.true_and,charge]
  conv_rhs => rw [Law.mass,Finset.sum_div,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  cases v j <;> simp [binEntropy_one_sub]

theorem worst_eq :
    worst (law n μ ν) obs (raw obs (reply u v)) = cost n.p (μ.mass u true) (ν.mass v true) := by
  rw [raw_worst,objective,Masks.info_eq,first,other,Law.H_binary,Priority.reply_mass]
  rfl

/-- With equal rates the veto moves exactly the same amount of
conditional entropy from one singleton to the other. -/
theorem split (p q : ℝ) :
    Priority.left p q q + charge p q q = side p q := by
  unfold Priority.left charge side
  ring

theorem equal_cost (p q : ℝ) :
    cost p q q = max (max (side p q - charge p q q) (charge p q q))
      (log 2 - binEntropy p + side p q - binEntropy (Priority.second p q q)) := by
  dsimp only [cost]
  rw [add_assoc (_ - _),split,← eq_sub_of_add_eq (split p q)]

end Veto

variable {n μ ν}

theorem saves (weak : corr n ≤ 1 / 32) {q : ℝ}
    (m : μ.mass u true = q) (l : ν.mass v true = q)
    (a : side n.p q - Veto.charge n.p q q < information n)
    (b : Veto.charge n.p q q < information n)
    (j : side n.p q < binEntropy (Priority.second n.p q q)) :
    CanSave n μ ν := by
  refine ⟨_,_,_,_,_,_,(law n μ ν).push_id,raw_decodes obs (reply u v),?_⟩
  simp only [Function.comp_id]
  rw [Veto.worst_eq,m,l,Veto.equal_cost,target_of_weak weak]
  exact max_lt (max_lt a b) (by unfold information; linarith only [j])

/-- No nonempty subset of a uniform mask can be smaller than a
single atom. Thus testing one atom rules out all one-sided marks. -/
theorem no_disclosure [Nonempty U] (weak : corr n ≤ 1 / 32)
    (expensive : information n ≤ side n.p (1 / Fintype.card U)) :
    ¬ Improves n (uniform U) ν u := by
  let α := uniform U
  have pos : (0 : ℝ) < Fintype.card U := by exact_mod_cast Fintype.card_pos
  have le : 1 / (Fintype.card U : ℝ) ≤ 1 :=
    (div_le_iff₀ pos).mpr (by rw [one_mul]; exact_mod_cast Fintype.card_pos (α := U))
  intro help
  rw [improves_iff] at help
  rcases (α.mass_nonneg u true).eq_or_lt with zero | some
  · rw [← zero,cost,target_of_weak weak] at help
    simp [side,information] at help
  obtain ⟨i,hi⟩ := (α.mass_pos_iff u true).mp some
  have atom : 1 / (Fintype.card U : ℝ) ≤ α.mass u true := by
    unfold Law.mass
    refine le_trans ?_ (Finset.single_le_sum (fun j _ => ?_) (Finset.mem_univ i))
    · simp [α,uniform,hi]
    split <;> simp [α.p.nonneg]
  have top : α.mass u true ≤ 1 := by
    rw [← α.p.sum_eq_one]
    exact Finset.sum_le_sum fun j _ => by split <;> simp [α.p.nonneg]
  have mem : information n ∈ Priority.budgets n :=
    ⟨(info_pos n).le,by linarith only [info_regime weak]⟩
  have bound := Priority.fill_le_iff n mem zero_lt_one ⟨(one_div_pos.mpr pos).le,le⟩
  rw [Priority.left_zero] at bound
  exact ((disclosure_iff weak some top).mp help).not_ge ((bound.mpr expensive).trans atom)

end Rati.Condensation.NoisyParity.Masks.Weak

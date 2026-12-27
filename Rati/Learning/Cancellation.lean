/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Learning.Channel

/-!
# Cancelling common outputs in finite Blackwell comparisons
-/

noncomputable section
namespace Rati.Learning.Channel

variable {Θ Y R : Type*} [Fintype Y] [Field R] [LinearOrder R]
  [IsStrictOrderedRing R]

section
variable [DecidableEq Y]

private theorem fixed_of_one (p : ProbDist Y R) {x : Y} (h : p x = 1) :
    p = ProbDist.dirac x := by
  have q := p.sum_eq_one
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x),h] at q
  have z : ∑ y ∈ Finset.univ.erase x, p y = 0 := add_left_cancel (q.trans (add_zero _).symm)
  ext y
  by_cases e : y = x
  · simp [e,h]
  rw [ProbDist.dirac_apply,ite_eq_right e]
  exact (Finset.single_le_sum (f := p.prob) (fun j _ => p.nonneg j)
    (Finset.mem_erase.mpr ⟨e,Finset.mem_univ _⟩)).trans_eq z |>.antisymm (p.nonneg y)

private def coefficient (G : Channel Y Y R) (x y : Y) :=
  (G y x - ProbDist.dirac y x) / (1-G x x)

private theorem own (G : Channel Y Y R) (x : Y) (h : G x x < 1) :
    coefficient G x x = -1 := by
  rw [coefficient,ProbDist.dirac_apply,ite_eq_left rfl,← neg_sub,neg_div,
    div_self (sub_pos.mpr h).ne']

/-- Remove the detour through x. On x itself send x. Elsewhere
reassign the old probability of sending x proportionally to the
other outputs in the x row. -/
private def bypass (G : Channel Y Y R) (x : Y) (h : G x x < 1) : Channel Y Y R where
  kernel y := {
    prob := fun z => G y z + coefficient G x y * (G x z - ProbDist.dirac x z)
    nonneg := by
      intro z
      by_cases b : y = x
      · subst y
        rw [own _ _ h,neg_one_mul,← sub_eq_add_neg,sub_sub_cancel]
        exact (ProbDist.dirac x).nonneg z
      rw [coefficient,ProbDist.dirac_apply,ite_eq_right (Ne.symm b),sub_zero,
        ProbDist.dirac_apply]
      by_cases c : z = x
      · subst z
        rw [ite_eq_left rfl,← neg_sub (1 : R) (G x x),mul_neg,
          div_mul_cancel₀ _ (sub_pos.mpr h).ne',add_neg_cancel]
      rw [ite_eq_right c,sub_zero]
      exact add_nonneg ((G y).nonneg z)
        (mul_nonneg (div_nonneg ((G y).nonneg x) (sub_pos.mpr h).le) ((G x).nonneg z))
    sum_eq_one := by
      rw [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_sub_distrib,
        (G y).sum_eq_one,(G x).sum_eq_one,(ProbDist.dirac x).sum_eq_one,
        sub_self,mul_zero,add_zero] }

private theorem bypass_comp (G : Channel Y Y R) (x : Y) (h : G x x < 1)
    (K : Channel Θ Y R) (same : ∀ θ, G.comp K θ x = K θ x) :
    (bypass G x h).comp K = G.comp K := by
  ext θ z
  have k : ∑ y, K θ y * coefficient G x y = 0 := by
    simp only [coefficient,← mul_div_assoc,mul_sub,← Finset.sum_div,Finset.sum_sub_distrib,
      ← comp_apply]
    simp [-comp_apply,same,mul_ite]
  rw [comp_apply,comp_apply]
  change ∑ y, K θ y * (G y z + coefficient G x y * (G x z - ProbDist.dirac x z)) = _
  simp only [mul_add,Finset.sum_add_distrib,← mul_assoc,← Finset.sum_mul,k,zero_mul,add_zero]

/-- Every common column can be kept literally unchanged by a
single garbling. This includes repeated, null and certain columns. -/
theorem BlackwellDominates.fix_common {K L : Channel Θ Y R} (d : K.BlackwellDominates L)
    (A : Finset Y) (same : ∀ x ∈ A, ∀ θ, K θ x = L θ x) :
    ∃ G : Channel Y Y R, G.comp K = L ∧ ∀ x ∈ A, G x = ProbDist.dirac x := by
  induction A using Finset.induction_on with
  | empty =>
    obtain ⟨G,k⟩ := d
    exact ⟨G,k,by simp⟩
  | @insert x A _ ih =>
    obtain ⟨G,k,fixed⟩ := ih (fun y hy => same y (Finset.mem_insert_of_mem hy))
    rcases ((G x).le_one x).eq_or_lt with e|h
    · refine ⟨G,k,fun y hy => ?_⟩
      rcases Finset.mem_insert.mp hy with rfl|m
      · exact fixed_of_one _ e
      exact fixed y m
    have t : ∀ θ, G.comp K θ x = K θ x := fun θ => by
      rw [k,same x (Finset.mem_insert_self _ _)]
    refine ⟨bypass G x h,(bypass_comp G x h K t).trans k,?_⟩
    intro y hy
    ext z
    change G y z + coefficient G x y * (G x z - ProbDist.dirac x z) = _
    rcases Finset.mem_insert.mp hy with rfl|b
    · rw [own _ _ h,neg_one_mul,← sub_eq_add_neg,sub_sub_cancel]
    simp only [coefficient,fixed y b,sub_self,zero_div,zero_mul,add_zero]

end

variable {X : Type*} {K L : Channel Θ (Bool × Y) R} {U V : Channel X Y R}

/-- A common tagged branch cancels. On a hit, the experiment depends
only on `f θ`. Each such state must occur on at least one possible hit.
The probability of a hit may depend on the state and even vanish on
some rows. The simulating channel need not respect tags a priori. -/
theorem branch_iff (p : Θ → R) (f : Θ → X)
    (seen : ∀ x, ∃ θ, f θ = x ∧ p θ ≠ 0)
    (miss : ∀ θ y, K θ (false, y) = L θ (false, y))
    (hit : ∀ θ y, K θ (true, y) = p θ * U (f θ) y)
    (hit' : ∀ θ y, L θ (true, y) = p θ * V (f θ) y) :
    K.BlackwellDominates L ↔ U.BlackwellDominates V := by
  classical
  constructor
  · intro d
    let A := Finset.univ.image (fun y : Y => (false, y))
    obtain ⟨G,e,r⟩ := d.fix_common A (by
      intro a ha
      obtain ⟨y,_,rfl⟩ := Finset.mem_image.mp ha
      exact fun θ => miss θ y)
    have fixed (y : Y) := r (false, y) (Finset.mem_image.mpr ⟨y,Finset.mem_univ _,rfl⟩)
    let g : Channel Y Y R := ⟨fun y => (G (true, y)).map Prod.snd⟩
    have row (y z : Y) : g y z = G (true, y) (true, z) + G (true, y) (false, z) := by
      simp [g,ProbDist.map_apply,Fintype.sum_prod_type]
    refine ⟨g,?_⟩
    ext x z
    obtain ⟨θ,rfl,h⟩ := seen x
    have eq (b : Bool) : G.comp K θ (b, z) = L θ (b, z) := by rw [e]
    have ht : ∑ y, p θ * U (f θ) y * G (true, y) (true, z) = p θ * V (f θ) z := by
      simpa [Fintype.sum_prod_type,fixed,mul_ite,hit,hit'] using eq true
    have hf : ∑ y, p θ * U (f θ) y * G (true, y) (false, z) = 0 := by
      simpa [Fintype.sum_prod_type,fixed,mul_ite,hit,miss] using eq false
    apply mul_left_cancel₀ h
    simp only [comp_apply,row,mul_add,Finset.sum_add_distrib,Finset.mul_sum,← mul_assoc]
    rw [ht,hf,add_zero]
  rintro ⟨g,rfl⟩
  let G : Channel (Bool × Y) (Bool × Y) R := ⟨fun a =>
    if a.1 then (g a.2).map (Prod.mk true) else ProbDist.dirac a⟩
  refine ⟨G,?_⟩
  ext θ ⟨b,z⟩
  cases b <;>
    simp [G,Fintype.sum_prod_type,mul_ite,miss,hit,hit',← mul_assoc,Finset.mul_sum]

end Rati.Learning.Channel

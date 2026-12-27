/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Learning.AdvanceChoice

/-!
# A unique optimal public lottery between two competing rules
-/

noncomputable section
namespace Rati.Learning.Choice

open Set

variable {I : Type*} [Fintype I] [DecidableEq I]
  {S : Set I} {T : Set (I → ℝ)} {x y : I} {a b ε : ℝ}

/-- Choose y with probability t and x otherwise. -/
def draw (x y : I) (t : ℝ) (h : t ∈ Icc (0 : ℝ) 1) :=
  ProbDist.mix t h.1 h.2 (ProbDist.dirac x) (ProbDist.dirac y)

namespace Pair

variable (g : Pair S T x y a b)
include g

/-- All attainable guarantees for a two-rule lottery. -/
theorem draw_iff (t : ℝ) (h : t ∈ Icc (0 : ℝ) 1) :
    Guarantees S T (draw x y t h) ε ↔ (1-t)*a ≤ ε ∧ t*b ≤ ε := by
  have e : draw x y t h y = t := by simp [draw,ProbDist.dirac,g.distinct.symm]
  refine ⟨fun r => by simpa only [e] using g.lower r,?_⟩
  rintro ⟨f,k⟩
  constructor
  · intro i n
    have u : x ≠ i := fun r => n (r ▸ g.first)
    have v : y ≠ i := fun r => n (r ▸ g.second)
    simp [draw,ProbDist.dirac,u.symm,v.symm]
  intro u v i d
  rw [draw,ProbDist.expect_mix,ProbDist.expect_dirac,ProbDist.expect_dirac]
  by_cases j : i = y
  · subst i
    have p : u y - u x ≤ a := g.lossX.2 ⟨u,v,rfl⟩
    linarith only [f,mul_le_mul_of_nonneg_left p (sub_nonneg.mpr h.2)]
  have p : u x - u y ≤ b := g.lossY.2 ⟨u,v,rfl⟩
  linarith only [k,mul_le_mul_of_nonneg_left p h.1,g.replaces u v i d j]

omit [DecidableEq I] in
theorem share_forced {p : ProbDist I ℝ} (r : Guarantees S T p (risk a b)) :
    p y = share a b := by
  obtain ⟨f,k⟩ := g.lower r
  refine (le_of_mul_le_mul_right (k.trans_eq g.balance.2.symm) g.posY).antisymm ?_
  have t := le_of_mul_le_mul_right (f.trans_eq g.balance.1.symm) g.posX
  linarith only [t]

omit [DecidableEq I] in
/-- Neither additional dominated rules nor a larger supply of
randomness can improve on the balancing lottery. -/
theorem minimax :
    IsLeast {ε | ∃ P, Guarantees S T P ε} (risk a b) := by
  classical
  let h := Ioo_subset_Icc_self g.share_mem
  have z := g.balance
  refine ⟨⟨_,(g.draw_iff _ h).mpr ⟨z.1.le,z.2.le⟩⟩,?_⟩
  rintro t ⟨P,r⟩
  obtain ⟨f,k⟩ := g.lower r
  rcases le_total (P y) (share a b) with u|u
  · exact z.1.symm.trans_le ((mul_le_mul_of_nonneg_right
      (sub_le_sub_left u 1) g.posX.le).trans f)
  exact z.2.symm.trans_le ((mul_le_mul_of_nonneg_right u g.posY.le).trans k)

/-- If the second worst task separates x strictly from all other
substitutes, the optimal law itself is unique. -/
theorem unique
    (strict : ∀ i ∈ S, i ≠ x → i ≠ y → ∀ u ∈ T, u i - u y < b)
    (P : ProbDist I ℝ) :
    Guarantees S T P (risk a b) ↔ P = draw x y (share a b) (Ioo_subset_Icc_self g.share_mem) := by
  refine ⟨fun r => ?_,fun h => h.symm ▸
    (g.draw_iff _ _).mpr ⟨g.balance.1.le,g.balance.2.le⟩⟩
  obtain ⟨v,c,t⟩ := g.lossY.1
  change v x - v y = b at t
  have u := g.share_forced r
  have k : (1-P y)*v x + P y*v y ≤ P.expect v := by
    have z : P y * (v x - v y) = risk a b := by rw [u,t,g.balance.2]
    linarith only [z,r.2 _ c _ g.first]
  have d (i) (a : i ≠ x) (h : i ≠ y) : P i = 0 := by
    by_contra w
    have iS : i ∈ S := by
      by_contra m
      exact w (r.1 i m)
    have q := strict i iS a h v c
    rw [(g.replace r.1 c).2 k i h w,t] at q
    exact q.false
  have j : P x = 1-share a b := by
    have l : ∑ i, P i = P x + P y := by
      have q : ∑ i, P i = ∑ i ∈ ({x,y} : Finset I), P i := by
        symm
        refine Finset.sum_subset (Finset.subset_univ _) fun i _ h => ?_
        simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at h
        exact d _ h.1 h.2
      rw [q,Finset.sum_pair g.distinct]
    rw [P.sum_eq_one,u] at l
    exact eq_sub_of_add_eq l.symm
  ext i
  by_cases hx : i = x
  · subst i
    simp [draw,ProbDist.dirac,j,g.distinct]
  by_cases hy : i = y
  · subst i
    simp [draw,ProbDist.dirac,u,g.distinct.symm]
  simp [draw,ProbDist.dirac,d i hx hy,hx,hy]

end Pair

end Rati.Learning.Choice

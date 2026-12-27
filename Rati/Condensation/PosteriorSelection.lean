/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.PosteriorCost
import Rati.Condensation.WordDensity

/-!
# Realizing the largest density ratios simultaneously

Condition on an initial message and select fewer than r positions.
Conditional independence lets us realize a maximizing outcome at
each selected position without changing any remaining marginal.
-/

noncomputable section
namespace Rati.Condensation.Law.Local
open Real Set Function Rati.Learning

variable {E F S : Type} [Fintype E] [Fintype F] {n r : ℕ}
    {μ : Law E} {ν : Law F} {z : F → Fin n → E} {s : F → S}
    {A : Finset (Fin n)} {i : Fin n}

omit [Fintype E] in
theorem Independent.reveal_mass (a : Independent ν z s r) (b : A.card ≤ r) (v : F) :
    log (ν.mass (reveal z s A) (reveal z s A v)) =
      log (ν.mass s (s v)) + ∑ i ∈ A, log (post ν z s v i (z v i)) := by
  induction A using Finset.induction_on with
  | empty =>
    have e : ν.mass (reveal z s ∅) (reveal z s ∅ v) = ν.mass s (s v) :=
      mass_congr fun _ => by simp [Local.eq]
    rw [e,Finset.sum_empty,add_zero]
  | @insert i A l ih =>
    rw [Finset.card_insert_of_notMem l] at b
    let g := reveal z s A
    have e : ν.mass (reveal z s (insert i A)) (reveal z s (insert i A) v) =
        ν.mass g (g v) * post ν z s v i (z v i) := by
      rw [post,← a.posterior b l,ν.posterior_weight]
      exact mass_congr fun _ => at_insert.symm
    have p : 0 < post ν z s v i (z v i) := ν.posterior_pos _ _ v
    rw [e,log_mul (ν.mass_pos g v).ne' p.ne',Finset.sum_insert l]
    unfold g
    rw [ih (by omega)]
    ring

variable [Nonempty E]

theorem Independent.select_peak (a : Independent ν z s r) (b : A.card ≤ r) (μ : Law E)
    (v : F) :
    ∃ w, s w = s v ∧ ∀ i ∈ A, peak μ (post ν z s v i) =
      log (post ν z s v i (z w i)) - log (μ.p (z w i)) := by
  induction A using Finset.induction_on with
  | empty => exact ⟨v,rfl,by simp⟩
  | @insert i A l ih =>
    rw [Finset.card_insert_of_notMem l] at b
    obtain ⟨w,e,y⟩ := ih (by omega)
    obtain ⟨u,g,t⟩ := peak_point (ν := ν) (s := s) (x := fresh z i) μ v
    have m : 0 < ν.posterior (fresh z i) (reveal z s A) (reveal z s A w) (fresh z i u) := by
      rw [a.posterior b l,e,← g]
      exact ν.posterior_pos _ _ u
    obtain ⟨j,k,p⟩ := ν.posterior_hit _ _ w _ m
    obtain ⟨f,d⟩ := Local.eq.mp k
    refine ⟨j,d.trans e,?_⟩
    intro x h
    rcases Finset.mem_insert.mp h with rfl|c
    · change z j x = z u x at p
      rw [p]
      exact t
    rw [f _ c]
    exact y _ c

/-- On a selected subset the largest information density replaces
its average. The other letters still pay their full average cost. -/
theorem Independent.surprise (a : Independent ν z s r) (b : A.card < r)
    (h : ν.Push (μ.iid n) z) (v : F) :
    (∑ i, if i ∈ A then peak μ (post ν z s v i) else mean μ (post ν z s v i)) ≤
      -log (ν.mass s (s v)) := by
  obtain ⟨w,e,m⟩ := a.select_peak b.le μ v
  let g := reveal z s A
  have t := individual_bound h g w
  unfold g at t
  rw [a.reveal_mass b.le] at t
  have y : post ν z s w = post ν z s v := by unfold post; rw [e]
  rw [e,y] at t
  have f (i : Fin n) :
      (if i ∈ A then peak μ (post ν z s v i) else mean μ (post ν z s v i)) =
        mean μ (post ν z g w i) +
          if i ∈ A then log (post ν z s v i (z w i)) else 0 := by
    by_cases p : i ∈ A
    · have k : FactorsThrough (fresh z i) g := fun _ _ l => (Local.eq.mp l).1 i p
      rw [ite_eq_left p,ite_eq_left p,m i p]
      unfold post
      rw [mean_known k,fresh]
      ring
    rw [ite_eq_right p,ite_eq_right p,add_zero]
    unfold post g
    rw [a.posterior b p,e]
  simp_rw [f]
  rw [Finset.sum_add_distrib,← Finset.sum_filter,Finset.filter_mem_eq_inter,
    Finset.univ_inter]
  unfold g
  linarith only [t]

end Rati.Condensation.Law.Local

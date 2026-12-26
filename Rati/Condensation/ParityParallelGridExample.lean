/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityParallelGridValue
import Rati.Condensation.ParityParallelAtomBounds

/-!
# Nine uniform outcomes help where ten cannot
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Parallel
open Real Set Priority Priority.Diagonal Local TwoReader

variable {U V : Type} [Fintype U] [Fintype V] {n m : Noise}
  {μ : Law U} {ν : Law V} {d e : ℕ} {q r l j : ℝ}

open Rati.Condensation.Bracket

theorem grid_wins_iff (g : EventGrid μ d) (h : EventGrid ν d) :
    Wins n μ ν ↔ ∃ q, Weak.HasEvent μ q ∧
      side n.p q < plain n ∧ joint n.p q q < plain n := by
  constructor
  · rintro ⟨z,ok,lt⟩
    obtain ⟨x,a,y,b,le⟩ := grid_reduce g h ok
    have p := (maxExcess_mono le).trans_lt lt
    rw [maxExcess,markCosts,max_lt_iff,max_lt_iff] at p
    rcases le_total x y with low|high
    · have t := (event_bounds b).2
      exact ⟨y,(g.2 _).mpr ((h.2 _).mp b),p.1.1,(joint_anti n low t le_rfl t).trans_lt p.2⟩
    have t := (event_bounds a).2
    exact ⟨x,a,p.1.2,(joint_anti n le_rfl t high t).trans_lt p.2⟩
  rintro ⟨x,a,b,k⟩
  refine ⟨_,marks n a ((h.2 _).mpr ((g.2 _).mp a)),?_⟩
  simpa only [markCosts,maxExcess,max_self,max_lt_iff] using And.intro b k

theorem no_event_gap (g : EventGrid μ d) (h : EventGrid ν d)
    (gap : ∀ x, Weak.HasEvent μ x → x ≤ q ∨ r ≤ x)
    (hq : q ≤ 1) (hr : 0 ≤ r) (high : plain n ≤ joint n.p q q)
    (low : plain n ≤ side n.p r) : ¬ Wins n μ ν := by
  intro win
  obtain ⟨x,a,b,c⟩ := (grid_wins_iff g h).mp win
  rcases gap x a with t|t
  · exact c.not_ge (high.trans (joint_anti n t hq t hq))
  have cap := b.trans_le (show plain n ≤ binEntropy n.p from min_le_left _ _)
  have lt := (event_bounds a).2.lt_of_ne fun e => cap.ne (e.symm ▸ side_one _)
  have k := before_end n hr lt (le_min (b.le.trans low) cap.le)
  exact (b.trans_le low).ne (congrArg _ (k.antisymm t))

/-- Increasing a uniform alphabet by one can destroy *every* strict
improvement at the same noise level. -/
theorem nine_ten (e : n.p = 0.09) :
    Wins n (uniform (Fin 9)) (uniform (Fin 9)) ∧
    ¬ Wins n (uniform (Fin 10)) (uniform (Fin 10)) := by
  have sample : n.p = ((0.09 : ℚ) : ℝ) := by norm_num [e]
  have pivotLow : n.p ≤ pivot.p :=
    le_trans (by norm_num [e,pivotLo]) pivot_bracket.1.le
  have f := binary_spec (Trial.noise_mem sample)
  have check (q : ℚ) (h : q ∈ Ioo (0 : ℚ) 1) := Trial.cost_estimates sample h h
  have a := check (2/9) (by decide +kernel)
  have b := check (1/5) (by decide +kernel)
  have c := check (3/10) (by decide +kernel)
  constructor
  · rw [grid_wins_iff (uniform_grid _) (uniform_grid _),plain_bit pivotLow]
    refine ⟨((2/9 : ℚ) : ℝ),((uniform_grid _).2 _).mpr ⟨2,by simp,by norm_num⟩,?_⟩
    rw [sample]
    exact ⟨a.2.1.lt f (by decide +kernel),a.2.2.1.lt f (by decide +kernel)⟩
  apply no_event_gap (uniform_grid _) (uniform_grid _) (q := ((1/5 : ℚ) : ℝ))
    (r := ((3/10 : ℚ) : ℝ)) _ (by norm_num) (by norm_num)
  · rw [plain_bit pivotLow,sample]
    exact (f.lt b.2.2.1 (by decide +kernel)).le
  · rw [plain_bit pivotLow,sample]
    exact (f.lt c.2.1 (by decide +kernel)).le
  intro x hit
  obtain ⟨k,rfl⟩ := event_uniform _ hit
  norm_num
  rcases le_or_gt k 2 with le|lt
  · left
    linarith only [show (k : ℝ) ≤ 2 by exact_mod_cast le]
  right
  linarith only [show (3 : ℝ) ≤ k by exact_mod_cast lt]

end Rati.Condensation.NoisyParity.Masks.Parallel

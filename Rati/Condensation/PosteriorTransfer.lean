/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.MomentPosterior

/-!
# Transferring continuous tests between posterior laws

A fixed accuracy on the finite simplex allows a linear
penalty for the total variation between two posteriors.
-/

noncomputable section
namespace Rati.Condensation.Law
open Real Set Rati.Learning

/-- A continuous test strictly negative on a compact zero set
is bounded above by a fixed multiple of the nonnegative cost. -/
theorem compact_comparison {X : Type} [TopologicalSpace X] {s : Set X}
    {f g : X → ℝ} (c : IsCompact s) (u : Continuous f) (v : Continuous g)
    (l : ∀ x ∈ s, 0 ≤ f x) (e : ∀ x ∈ s, f x = 0 → g x < 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ x ∈ s, g x ≤ C * f x := by
  let t := s ∩ {x | 0 ≤ g x}
  have h : IsCompact t := c.inter_right (isClosed_le continuous_const v)
  by_cases a : t.Nonempty
  · obtain ⟨i,m,d⟩ := h.exists_isMinOn a u.continuousOn
    obtain ⟨j,q,b⟩ := h.exists_isMaxOn a v.continuousOn
    have k : 0 < f i := (l i m.1).lt_of_ne fun z => (e i m.1 z.symm).not_ge m.2
    let C := (g j + 1) / f i
    have p : 0 < C := div_pos (add_pos_of_nonneg_of_pos q.2 zero_lt_one) k
    refine ⟨C,p,fun x y => ?_⟩
    by_cases r : 0 ≤ g x
    · have w : x ∈ t := ⟨y,r⟩
      refine (b w).trans (le_trans ?_ (mul_le_mul_of_nonneg_left (d w) p.le))
      rw [show C * f i = g j + 1 from div_mul_cancel₀ _ k.ne']
      exact le_add_of_nonneg_right zero_le_one
    exact (le_of_not_ge r).trans (mul_nonneg p.le (l x y))
  exact ⟨1,zero_lt_one,fun x y => (le_of_not_ge fun z => a ⟨x,y,z⟩).trans
    (mul_nonneg zero_le_one (l x y))⟩

variable {E : Type} [Fintype E] {f : (E → ℝ) → ℝ} {ε : ℝ}

theorem posterior_control (c : Continuous f) (e : 0 < ε) :
    ∃ L : ℝ, 0 < L ∧ ∀ {F S T : Type} [Fintype F] (ν : Law F)
      (x : F → E) (s : F → S) (t : F → T),
      ν.p.expect (fun v => f (ν.posterior x s (s v))) ≤
        ν.p.expect (fun v => f (ν.posterior x t (t v))) + ε +
        L * ν.p.expect (fun v => tvDist (Local.atMessage ν x s v) (Local.atMessage ν x t v)) := by
  let d := fun x : (E → ℝ) × (E → ℝ) => (1/2:ℝ) * ∑ i, |x.1 i - x.2 i|
  let g := fun x : (E → ℝ) × (E → ℝ) => f x.1 - f x.2 - ε
  have u : Continuous d := by unfold d; fun_prop
  have v : Continuous g :=
    ((c.comp continuous_fst).sub (c.comp continuous_snd)).sub continuous_const
  have a (x : (E → ℝ) × (E → ℝ)) : 0 ≤ d x := by unfold d; positivity
  have z (x : (E → ℝ) × (E → ℝ)) (b : d x = 0) : g x < 0 := by
    have k := (mul_eq_zero.mp b).resolve_left (by norm_num : (1/2:ℝ) ≠ 0)
    have h : x.1 = x.2 := funext fun i => sub_eq_zero.mp (abs_eq_zero.mp
      ((Finset.sum_eq_zero_iff_of_nonneg (fun i _ => abs_nonneg _)).mp k i (Finset.mem_univ _)))
    simp only [g,h,sub_self,zero_sub,neg_lt_zero,e]
  have m := Seed.weights_compact E
  obtain ⟨L,l,k⟩ := compact_comparison (m.prod m) u v (fun x _ => a x) (fun x _ => z x)
  refine ⟨L,l,fun {F S T} _ ν x s t => ?_⟩
  have r := ν.p.expect_mono fun w => k (ν.posterior x s (s w),ν.posterior x t (t w))
    ⟨ν.posterior_simplex x s w,ν.posterior_simplex x t w⟩
  simp only [g,ProbDist.expect_sub,ProbDist.expect_const,ProbDist.expect_const_mul] at r
  rw [sub_le_iff_le_add,sub_le_iff_le_add] at r
  exact r.trans_eq (by unfold d tvDist Local.atMessage; ring)

end Rati.Condensation.Law

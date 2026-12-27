/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ExactAttainable
import Rati.Condensation.ExactRefinement

/-!
# Sharp tolerances and independent private masks

Select one approximating channel on the original output alphabet.
Its row error meets the budget itself. At each positive allowance
in price, realize that same channel exactly on all small tuples.
-/

noncomputable section
namespace Rati.Condensation.TwoReader.Experiment
open Real Set Rati.Learning Law

open Filter

variable {E X D : Type} [Fintype E] [Fintype D] {μ : Law E} {x : Bool → E → X}
    {K : Channel E D ℝ} {v a : ℝ}

theorem Region.realize (h : Region μ x K v a) :
    ∃ L : Channel E D ℝ, ExactAt μ x L v ∧ ∀ z, tvDist (K z) (L z) ≤ a := by
  obtain ⟨F,B,i,j,ν,p,q,g,c,G,b⟩ := h
  exact ⟨_,Dominated.exactAt ⟨F,B,i,j,ν,p,q,g,c,G,rfl⟩,b⟩

theorem Region.sharp (h : Region μ x K v a) {ε : ℝ} (e : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ [NeZero n], Code μ x K n (v + ε) a a := by
  obtain ⟨L,w,f,g⟩ := h.via
  filter_upwards [w.exactAt.fixed e (le_refl 1)] with n c i
  obtain ⟨F,S,j,l,ν,p,s,b,r,u,k⟩ := c.sampled le_rfl
  exact ⟨F,S,j,l,ν,p,s,b,r,by simpa only [zero_add] using u.trans f,
    by simpa only [add_zero] using g.trans k⟩

variable [Nonempty D]

theorem region_iff_exact :
    Region μ x K v a ↔
      ∃ L : Channel E D ℝ, ExactAt μ x L v ∧ ∀ z, tvDist (K z) (L z) ≤ a := by
  refine ⟨Region.realize,?_⟩
  rintro ⟨L,h,b⟩
  obtain ⟨F,B,i,j,ν,p,q,g,c,G,rfl⟩ := exact_iff_dominated.mp h
  exact ⟨F,B,i,j,ν,p,q,g,c,G,b⟩

theorem region_iff_sharp :
    Region μ x K v a ↔ ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ [NeZero n],
      Code μ x K n (v + ε) a a := by
  refine ⟨fun h _ e => h.sharp e,fun h => region_iff.mpr fun ε e => ?_⟩
  filter_upwards [h ε e] with n c i
  exact Code.mono c le_rfl (le_add_of_nonneg_right e.le) (le_add_of_nonneg_right e.le)

section Refinement

variable {A B : ℕ → Type} [∀ n, Fintype (A n)] {ρ : ∀ n, Law (A n)}
    {p : ∀ n, A n → Fin n → E} {w : ∀ n, (ρ n).Push (μ.iid n) (p n)}
    {u : ∀ n, Bool → A n → B n}
    (reads : ∀ n i, Function.FactorsThrough (words n x i ∘ p n) (u n i))
    (same : ∀ n, info (ρ n) (u n) ≤ info (μ.iid n) (words n x))
    (safe : ∀ n, stateGain (words n x) (w n) (u n) = 0)

include reads same safe

theorem exactOn_iff : ExactOn w u K v ↔ Dominated μ x K v :=
  ⟨fun h => h.dominated reads same safe,fun h => h.exactAt.refine reads same⟩

theorem refinement_iff_sharp :
    Region μ x K v a ↔ ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ [NeZero n],
      CodeOn (w n) (u n) K (v + ε) a a := by
  constructor
  · intro h ε e
    filter_upwards [h.sharp e] with n c i
    exact Code.refine c (w n) (reads n) (same n)
  intro h
  apply of_approx
  intro δ d
  obtain ⟨n,k,c⟩ := ((eventually_gt_atTop 0).and (h δ d)).exists
  have : NeZero n := ⟨k.ne'⟩
  exact (CodeOn.region c (reads n) (same n) (safe n)).mono le_rfl (le_add_of_nonneg_right d.le)

end Refinement

variable {U V : ℕ → Type} [∀ n, Fintype (U n)] [∀ n, Fintype (V n)]
    (α : ∀ n, Law (U n)) (β : ∀ n, Law (V n))

theorem exact_masks_iff :
    ExactOn (fun n => (μ.iid n).prod_fst ((α n).prod (β n))) (fun n => masked (words n x)) K v ↔
      Dominated μ x K v :=
  exactOn_iff (fun _ _ _ _ e => congrArg Prod.fst e) (fun _ => (info_masked _ _ _ _).le)
    (fun _ => masked_gain _ _ _ _)

theorem masked_iff_sharp :
    Region μ x K v a ↔ ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ [NeZero n],
      CodeOn ((μ.iid n).prod_fst ((α n).prod (β n))) (masked (words n x)) K (v + ε) a a :=
  refinement_iff_sharp (fun _ _ _ _ e => congrArg Prod.fst e) (fun _ => (info_masked _ _ _ _).le)
    (fun _ => masked_gain _ _ _ _)

end Rati.Condensation.TwoReader.Experiment

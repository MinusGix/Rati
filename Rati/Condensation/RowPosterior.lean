/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.SparseTables
import Rati.Condensation.ProductView

/-!
# Evaluating a conditional product on a public row
-/

noncomputable section
namespace Rati.Condensation.Law.Marginal
open Real Set Rati.Learning

variable {E F D : Type} [Fintype E] [Fintype F] {n r : ℕ}
    {w : Law F} {P : F → Law E} {μ : Law E} {t : F → D}

open Function

open Classical in
def atLabel (w : Law F) (t : F → D) (y : D) (g : F → ℝ) :=
  w.p.expect (fun b => if t b = y then g b else 0) / w.mass t y

open Classical in
theorem slice_mean {A S X : Type} [Fintype A] [Fintype X] {σ : Law A} {μ : Law X}
    {q : X → S} {z : A → X} (a : μ.Slice q σ z) (i : A) (u : X → ℝ) :
    σ.p.expect (u ∘ z) = atLabel μ q (q (z i)) u := by
  rw [atLabel,eq_div_iff (μ.mass_pos q (z i)).ne',mul_comm]
  rw [comp_def,ProbDist.expect,← σ.group_on z Finset.univ (fun _ => Finset.mem_univ _) u,
    Finset.mul_sum,ProbDist.expect]
  refine Finset.sum_congr rfl fun x _ => ?_
  have m := a.pair id i x
  have e : μ.mass (fun v => (id v,q v)) (x,q (z i)) =
      if q x = q (z i) then μ.p x else 0 := by
    rw [mass,Finset.sum_eq_single x]
    · simp
    · intro b _ d
      simp [d]
    simp
  rw [← mul_assoc,show μ.mass q (q (z i)) * σ.mass z x = _ from m.symm,e]
  split <;> simp

theorem posterior_product (w : Law F) (t : F → D) (v : Fin n → F)
    (g : Fin n → F → ℝ) :
    atLabel (w.iid n) (word n t) (word n t v) (fun h => ∏ i, g i (h i)) =
      ∏ i, atLabel w t (t (v i)) (g i) := by
  classical
  have a := w.iid_factor n (fun i b => if t b = t (v i) then g i b else 0)
  simp only [atLabel,iid_mass,Finset.prod_div_distrib,word]
  congr 1
  simpa [Finset.prod_ite_zero,funext_iff,word] using a

theorem Row.average {k : ℕ} {j : Fin k → Fin n} {q : Draw (Fin n → F)}
    (a : Row w t r q) (b : k ≤ r) (p : Injective j) (i : q.Ω) (g : Fin k → F → ℝ) :
    q.eval (fun h => ∏ l, g l (h (j l))) =
      ∏ l, atLabel w t (t (q.get i (j l))) (g l) := by
  classical
  obtain ⟨d,s,e,m⟩ := a.model
  obtain ⟨u⟩ := d.law.nonempty
  let G := extend j g (fun _ _ => (1 : ℝ))
  have a' (h : Fin n → F) : ∏ l, G l (h l) = ∏ l, g l (h (j l)) :=
    extended_product p (fun l => by rw [show G (j l) = g l from p.extend_apply _ _ l])
      fun l y => by unfold G; rw [extend_apply' _ _ _ y]
  have h : Uses (Finset.univ.image j) (fun x => ∏ l, g l (x (j l))) :=
    (uses_view j).comp (fun x => ∏ l, g l (x l))
  rw [m ((view_card j).trans b) _ h]
  simp_rw [← a']
  rw [Draw.eval,slice_mean s u,← e i u,posterior_product]
  refine extended_product p (fun l => by rw [show G (j l) = g l from p.extend_apply _ _ l])
    (fun l y => ?_)
  unfold G
  rw [extend_apply' _ _ _ y]
  have f := (w.mass_pos t (q.get i l)).ne'
  simpa [atLabel,ProbDist.expect,mul_ite,mass] using f

end Rati.Condensation.Law.Marginal

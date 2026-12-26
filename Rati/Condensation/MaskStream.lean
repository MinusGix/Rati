/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.MaskDiffuse
import Rati.Condensation.WordEntropy
import Rati.Condensation.RationalLaw

/-!
# A stream of any nonconstant private random experiment suffices
-/

noncomputable section
namespace Rati.Condensation.Law
open Real Set Rati.Learning

open Filter Topology
variable {U : Type} [Fintype U] (α : Law U) (k : ℕ)

/-- Discard the first draw. -/
def drop (w : Fin (k + 1) → U) (i : Fin k) := w i.succ

theorem drop_push : (α.iid (k + 1)).Push (α.iid k) (drop k) := by
  classical
  intro a
  let f (i : Fin (k+1)) (u : U) : ℝ := Fin.cases 1 (fun j => if u = a j then 1 else (0 : ℝ)) i
  have g (w : Fin (k+1) → U) : (∏ i, f i (w i)) = if drop k w = a then 1 else 0 := by
    rw [Fin.prod_univ_succ]
    simp [f,drop,Finset.prod_ite_zero,funext_iff]
  have t := α.iid_factor (k+1) f
  simp only [g] at t
  rw [Fin.prod_univ_succ] at t
  simp only [ProbDist.expect,iid_apply,mul_ite,mul_one,mul_zero,Fin.cases_zero,
    α.p.sum_eq_one,Fin.cases_succ,Finset.sum_ite_eq',Finset.mem_univ,↓reduceIte,one_mul,
    mass,f] at t ⊢
  rw [← t]
  exact Finset.sum_congr rfl fun w _ => by by_cases e : drop k w = a <;> simp [e]

theorem stream_small [Nontrivial U] {δ : ℝ} (pos : 0 < δ) :
    ∀ᶠ m : ℕ in atTop, ∀ w, (α.iid m).p w < δ := by
  classical
  obtain ⟨a,_,h⟩ := Finset.univ.exists_max_image α.p Finset.univ_nonempty
  obtain ⟨b,ne⟩ := exists_ne a
  have lt : α.p a < 1 := by
    have y : α.p a + α.p b ≤ ∑ i, α.p i := by
      simpa [ne.symm] using (Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.subset_univ ({a,b} : Finset U)) (fun i _ _ => α.p.nonneg i))
    rw [α.p.sum_eq_one] at y
    linarith only [y,α.pos b]
  filter_upwards [(tendsto_pow_atTop_nhds_zero_of_lt_one (α.pos a).le lt).eventually
    (gt_mem_nhds pos)] with m le w
  apply lt_of_le_of_lt _ le
  simpa [iid_apply] using (Finset.prod_le_prod₀ (s := Finset.univ)
    (f := fun i => α.p (w i)) (g := fun _ => α.p a) (fun _ _ => α.p.nonneg _)
    (fun _ _ => h _ (Finset.mem_univ _)))

theorem Rational.iid {γ : Law U} (h : γ.Rational) (k : ℕ) : (γ.iid k).Rational := by
  choose w a using h
  intro z
  exact ⟨∏ i, w (z i),by simp [iid_apply,a]⟩

end Rati.Condensation.Law

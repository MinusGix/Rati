/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.SparseEntropy
import Rati.Condensation.SparseRows
import Rati.Condensation.ObservationProjection

/-!
# Keeping a coarse observation and all small tuples

A sparse table needs one entry per coarse value plus the number
of marginal tests and one extra entry. The label word may involve
arbitrary auxiliary randomness before sparsification.
-/

noncomputable section
namespace Rati.Condensation.Law.Marginal
open Real Set Rati.Learning

open Function
variable {E F S D : Type} [Fintype E] [Fintype F] [Fintype D] {n k r : ℕ}
    {μ : Law E} {ν : Law F} {s : F → S} {y : F → Fin n → D}

omit [Fintype D] in
open Classical in
private theorem thin_coarse {T : Type} [Fintype T]
    (ν : Law F) (s : F → S) (f : T → F → ℝ) :
    ∃ d : Draw F, d.size ≤ (Finset.univ.image (s ∘ d.get)).card + (Fintype.card T + 1) ∧
      d.law.SameLaw (s ∘ d.get) ν s ∧ ∀ i, d.eval (f i) = ν.p.expect (f i) := by
  let a := Finset.univ.image s
  let u : ↥a → F → ℝ := fun i w => if s w = i.val then 1 else 0
  obtain ⟨d,b,_,c⟩ := (Draw.ofLaw ν).thin (Sum.elim u f) (good := fun _ => True)
    (fun _ => trivial)
  have h : d.law.SameLaw (s ∘ d.get) ν s := by
    intro j
    by_cases v : j ∈ a
    · have g : d.law.p.expect (u ⟨j,v⟩ ∘ d.get) = ν.p.expect (u ⟨j,v⟩) :=
        c (Sum.inl ⟨j,v⟩)
      simpa [ProbDist.expect,u,mul_ite,mass] using g
    have g : ∀ w, s w ≠ j := by simpa [a] using v
    simp [mass,g]
  have l : a ⊆ Finset.univ.image (s ∘ d.get) := by
    intro j m
    obtain ⟨w,_,rfl⟩ := Finset.mem_image.mp m
    obtain ⟨i,e⟩ := (d.law.mass_pos_iff _ _).mp (by rw [h]; exact ν.mass_pos s w)
    exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,e⟩
  refine ⟨d,?_,h,fun i => c (Sum.inr i)⟩
  rw [Fintype.card_sum,Fintype.card_coe,add_assoc] at b
  exact b.trans (Nat.add_le_add_right (Finset.card_le_card l) _)

/-- Preserve the original coarse law, the small marginals of the
labels and any pointwise identity on the original space. -/
theorem sparse_labels (ν : Law F) (s : F → S) (y : F → Fin n → D) (r : ℕ) :
    ∃ d : Draw F, d.law.SameLaw (s ∘ d.get) ν s ∧
      (∀ ⦃k : ℕ⦄ (j : Fin k → Fin n), k ≤ r →
        d.law.SameLaw (view j ∘ y ∘ d.get) ν (view j ∘ y)) ∧
      ∀ B, d.law.H id - ν.H s ≤
        listSize (Fintype.card D) n r * exp (-B) + ν.shortfall s B := by
  classical
  obtain ⟨d,b,h,c⟩ := thin_coarse ν s (fun i : Queries D n r => test i ∘ y)
  rw [query_size] at b
  have a : Same r (d.map y) ((Draw.ofLaw ν).map y) := Same.of_tests c
  refine ⟨d,h,fun k j l => SameLaw.of_expect fun g =>
    a ((view_card j).trans l) _ ((uses_view j).comp g),fun B => ?_⟩
  have t := d.law.sparse_shortfall b B
  rwa [d.law.given_of_factor (show FactorsThrough (s ∘ d.get) id
    from fun _ _ e => congrArg (s ∘ d.get) e),h.entropy,h.shortfall] at t

end Rati.Condensation.Law.Marginal

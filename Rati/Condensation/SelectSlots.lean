/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.SelectionDraw

/-!
# An equal pair of disjoint draws supplies distinct input locations
-/

noncomputable section
namespace Rati.Condensation.Law.Marginal
open Real Set Function Rati.Learning

variable {E D F : Type} [Fintype E] [Fintype D] [Fintype F]
    {μ : Law E} {ν : Law F} {n m t k : ℕ}

omit [Fintype D] in
private theorem coordinate_mass (ν : Law F) (v : Fin k → F → D) (a : Fin k → D) :
    (ν.iid k).mass (fun w i => v i (w i)) a = ∏ i, ν.mass (v i) (a i) := by
  classical
  have h := ν.iid_factor k (fun i x => if v i x = a i then 1 else 0)
  simpa [ProbDist.expect, Finset.prod_ite_zero, mass, mul_ite, funext_iff] using h

/-- Two functions of one seed agree in distribution and never agree
pointwise. Their k-fold products supply up to two to the k distinct
locations with identical marginals. -/
theorem selection_of_pair {f g : F → D}
    (z : ∀ x, f x ≠ g x) (l : m ≤ 2 ^ k) :
    ∃ a : (Fin k → F) → Fin m → Fin (Fintype.card D ^ k),
      ∀ ν : Law F, (∀ d, ν.mass f d = ν.mass g d) →
        ∃ s : Selection (ν.iid k) m (Fintype.card D ^ k), s.index = a := by
  classical
  obtain ⟨b⟩ := Embedding.nonempty_of_card_le (α := Fin m) (β := Fin k → Bool)
    (by simpa using l)
  let q : (Fin k → D) ≃ Fin (Fintype.card D ^ k) := Fintype.equivFinOfCardEq (by simp)
  let v (i : Fin m) (j : Fin k) := if b i j then f else g
  let a (w : Fin k → F) (i : Fin m) := q fun j => v i j (w j)
  have inj (w : Fin k → F) : Injective (a w) := by
    intro i r e
    apply b.injective
    funext j
    have y : v i j (w j) = v r j (w j) := congrFun (q.injective e) j
    cases u : b i j <;> cases p : b r j <;> simp [v,u,p,z,Ne.symm (z (w j))] at y ⊢
  refine ⟨a,fun ν h => ⟨⟨a,inj,fun x => ∏ j, ν.mass g (q.symm x j),fun i x => ?_⟩,rfl⟩⟩
  have e : (ν.iid k).mass (fun z => a z i) x =
      (ν.iid k).mass (fun w j => v i j (w j)) (q.symm x) := by
    unfold mass a
    refine Finset.sum_congr rfl fun w _ => ?_
    by_cases z : (fun j => v i j (w j)) = q.symm x <;>
      simp only [← q.eq_symm_apply,z,ite_true,ite_false]
  rw [e, coordinate_mass]
  refine Finset.prod_congr rfl fun j _ => ?_
  unfold v
  split <;> simp [h]

theorem Selection.reindex {r : F ≃ E} (p : ν.Push μ r) (s : Selection ν m n) :
    ∃ a : Selection μ m n, a.index = s.index ∘ r.symm := by
  refine ⟨⟨s.index ∘ r.symm,fun w => s.inj _,s.law,fun i a => ?_⟩,rfl⟩
  rw [← p.mass]
  simp only [comp_def, Equiv.symm_apply_apply]
  exact s.mass i a

/-- Neither the selection functions nor the balanced draw need to be
chosen afresh when the law varies. -/
theorem isolate_row {K : Type} {f g : (Fin t → E) → D}
    (z : ∀ x, f x ≠ g x) (l : m ≤ 2 ^ k) (u : (Fin m → E) → K) :
    ∃ y : (Fin (k * t + Fintype.card D ^ k) → E) → K,
      ∀ (μ : Law E) (κ : K → ℝ), (∀ d, (μ.iid t).mass f d = (μ.iid t).mass g d) →
        (∀ d, CountCentered μ (fun w => hit d (u w) - κ d)) → IsolatedRow μ κ 1 y := by
  obtain ⟨a,h⟩ := selection_of_pair z l
  let e := (Law.append E (k * t) (Fintype.card D ^ k)).symm
  refine ⟨fun w => u (view (a ((Law.flatten E k t).symm (e w).1)) (e w).2), fun μ κ eq b d => ?_⟩
  obtain ⟨s,p⟩ := h (μ.iid t) eq
  obtain ⟨q,v⟩ := s.reindex (μ.iid_groups k t)
  have t := q.centered (b d)
  unfold Selection.run at t
  rw [v,p] at t
  exact t

theorem isolate_of_pair {K : Type} [Fintype K] {f g : (Fin t → E) → D}
    (z : ∀ x, f x ≠ g x) (l : m ≤ 2 ^ k) (u : (Fin m → E) → K) :
    ∃ y : (Fin (k * t + Fintype.card D ^ k) → E) → K,
      ∀ (μ : Law E) (κ : Law K), (∀ d, (μ.iid t).mass f d = (μ.iid t).mass g d) →
        BalancedDraw μ κ u → IsolatedDraw μ κ 1 y := by
  obtain ⟨y,h⟩ := isolate_row z l u
  exact ⟨y,fun μ κ => h μ κ.p⟩

end Rati.Condensation.Law.Marginal

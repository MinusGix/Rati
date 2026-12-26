/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ProductEntropy
import Rati.Condensation.Sparsify

/-!
# A small independent seed over any finite base

Each base point gives one redundant probability. Preserve the other
probabilities and the total mass. Thus m extra positions in a finite
extension require at most m+1 seeds, even on a large base.
-/

noncomputable section
namespace Rati.Condensation.Law
variable {B I K : Type} [Fintype B] [Fintype I] [Fintype K] {α : Law B} {μ : Law I} {π : I → B}

open Classical in
private def chance (α : Law B) (a : B × K → I) (k : K) (i : I) :=
  ∑ b, if a (b,k) = i then α.p b else 0

omit [Fintype I] [Fintype K] in
private theorem average {U : Type} [Fintype U] (α : Law B) (a : B × K → I)
    (ν : Law U) (e : U → K) (i : I) :
    (∑ u, ν.p u * chance α a (e u) i) =
      (α.prod ν).mass (fun w => a (w.1,e w.2)) i := by
  simp only [chance, mass, Fintype.sum_prod_type, Finset.mul_sum, mul_ite, mul_zero, prod_apply]
  rw [Finset.sum_comm]
  simp [mul_comm]

private theorem remaining (ρ : Law K) (a : K → I) (pick : B → I)
    (bit : ∀ b, π (pick b) = b) (base : ρ.Push α (π ∘ a)) (push : μ.Push α π)
    (agree : ∀ i, i ∉ Set.range pick → ρ.mass a i = μ.p i) : ρ.Push μ a := by
  classical
  intro i
  by_cases chosen : i = pick (π i)
  · let t := fun j => if π j = π i then (1 : ℝ) else 0
    have sum : ∑ j, (ρ.mass a j - μ.p j) * t j = 0 := by
      rw [show (∑ j, (ρ.mass a j - μ.p j) * t j) =
         (∑ j, ρ.mass a j * t j) - ∑ j, μ.p j * t j by
          simp only [sub_mul, Finset.sum_sub_distrib],
        ρ.group_on a Finset.univ (fun _ => Finset.mem_univ _) t]
      let g := fun b => if b = π i then (1 : ℝ) else 0
      exact sub_eq_zero.mpr ((base.expect g).trans (push.expect g).symm)
    rw [Finset.sum_eq_single i] at sum
    · simpa [t, sub_eq_zero] using sum
    · intro j _ ne
      by_cases h : π j = π i
      · have out (b) (eq : j = pick b) : False := by
          apply ne
          have k : π i = b := h.symm.trans ((congrArg π eq).trans (bit b))
          exact eq.trans ((congrArg pick k.symm).trans chosen.symm)
        rw [agree j (by rintro ⟨b,rfl⟩; exact out b rfl), sub_self, zero_mul]
      · simp [t, h]
    · simp
  · apply agree
    rintro ⟨b,rfl⟩
    exact chosen (by rw [bit])

/-- Represent a finite random extension exactly using an independent
seed with at most one more value than the number of extra rows. -/
theorem Push.small_seed (push : μ.Push α π) :
    ∃ (U : Type) (_ : Fintype U) (ν : Law U) (read : B × U → I),
      (α.prod ν).Push μ read ∧ (∀ w, π (read w) = w.1) ∧
        Fintype.card U + Fintype.card B ≤ Fintype.card I + 1 := by
  classical
  choose pick bit using push.surjective
  have inj : Function.Injective pick := Function.LeftInverse.injective bit
  let S := (Finset.univ.image pick)ᶜ
  have size : Fintype.card (Option S) + Fintype.card B = Fintype.card I + 1 := by
    have h : S.card + Fintype.card B = Fintype.card I := by
      simpa only [Finset.card_image_of_injective _ inj,Finset.card_univ] using
        Finset.card_compl_add_card (Finset.univ.image pick)
    rw [Fintype.card_option,Fintype.card_coe]
    omega
  obtain ⟨K,_,κ,a,law,baseRead⟩ := push.independent_seed
  let f := fun k (i : Option S) => i.elim 1 (fun j => chance α a k j)
  obtain ⟨U,_,e,u,card,pos,h,_⟩ := sparsify f (fun _ => 0) none (fun _ => rfl) κ.p κ.pos
  let ν : Law U := {
    p := {
      prob := u
      nonneg := fun j => (pos j).le
      sum_eq_one := by simpa [f, κ.p.sum_eq_one] using h none }
    pos := pos }
  let read := fun w : B × U => a (w.1,e w.2)
  have same (w) : π (read w) = w.1 := baseRead _
  refine ⟨U,inferInstance,ν,read,?_,same,(Nat.add_le_add_right card (Fintype.card B)).trans_eq size⟩
  have base : (α.prod ν).Push α (π ∘ read) := by
    rw [show π ∘ read = Prod.fst from funext same]
    exact α.prod_fst ν
  apply remaining _ _ pick bit base push
  intro i missing
  have mem : i ∈ S := by simpa [S,Set.mem_range] using missing
  exact (average α a ν e i).symm.trans ((h (some ⟨i,mem⟩)).trans
    ((average α a κ id i).trans (law i)))

end Rati.Condensation.Law

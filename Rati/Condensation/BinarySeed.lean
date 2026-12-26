/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ProductEntropy
import Rati.Condensation.Sparsify

/-!
# A small independent seed for a binary base

One report probability per bit is redundant. Preserve the remaining
probabilities and total mass, giving a seed with at most one fewer
value than the number of reports.
-/

noncomputable section
namespace Rati.Condensation.Law
variable {I K : Type} [Fintype I] [Fintype K] {α : Law Bool} {μ : Law I} {π : I → Bool}

open Classical in
private def chance (α : Law Bool) (a : Bool × K → I) (k : K) (i : I) :=
  ∑ b, if a (b,k) = i then α.p b else 0

omit [Fintype I] [Fintype K] in
private theorem average {U : Type} [Fintype U] (α : Law Bool) (a : Bool × K → I)
    (ν : Law U) (e : U → K) (i : I) :
    (∑ u, ν.p u * chance α a (e u) i) =
      (α.prod ν).mass (fun w => a (w.1,e w.2)) i := by
  simp only [chance, mass, Fintype.sum_prod_type, Finset.mul_sum, mul_ite, mul_zero, prod_apply]
  rw [Finset.sum_comm]
  simp [mul_comm]

private theorem remaining (ρ : Law K) (a : K → I) (pick : Bool → I)
    (bit : ∀ b, π (pick b) = b) (base : ρ.Push α (π ∘ a)) (push : μ.Push α π)
    (agree : ∀ i, i ≠ pick false → i ≠ pick true → ρ.mass a i = μ.p i) : ρ.Push μ a := by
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
        rw [agree j (out false) (out true), sub_self, zero_mul]
      · simp [t, h]
    · simp
  · exact agree i (fun eq => chosen (by rw [eq, bit])) (fun eq => chosen (by rw [eq, bit]))

theorem Push.binary_seed (push : μ.Push α π) :
    ∃ (U : Type) (_ : Fintype U) (ν : Law U) (read : Bool × U → I),
      (α.prod ν).Push μ read ∧ (∀ w, π (read w) = w.1) ∧ Fintype.card U + 1 ≤ Fintype.card I := by
  classical
  choose pick bit using push.surjective
  have ne : pick true ≠ pick false := fun eq => by
    have := congrArg π eq
    simp only [bit, Bool.true_eq_false] at this
  let S := (Finset.univ.erase (pick false)).erase (pick true)
  have size : Fintype.card (Option S) + 1 = Fintype.card I := by
    rw [Fintype.card_option, Fintype.card_coe, Finset.card_erase_add_one (by simp [ne]),
      Finset.card_erase_add_one (Finset.mem_univ _), Finset.card_univ]
  obtain ⟨K,_,κ,a,law,parity⟩ := push.independent_seed
  let f := fun k (i : Option S) => i.elim 1 (fun j => chance α a k j)
  obtain ⟨U,_,e,u,card,pos,h,_⟩ := sparsify f (fun _ => 0) none (fun _ => rfl) κ.p κ.pos
  let ν : Law U := {
    p := {
      prob := u
      nonneg := fun j => (pos j).le
      sum_eq_one := by simpa [f, κ.p.sum_eq_one] using h none }
    pos := pos }
  let read := fun w : Bool × U => a (w.1,e w.2)
  have same (w) : π (read w) = w.1 := parity _
  refine ⟨U,inferInstance,ν,read,?_,same,(Nat.add_le_add_right card 1).trans_eq size⟩
  have base : (α.prod ν).Push α (π ∘ read) := by
    rw [show π ∘ read = Prod.fst from funext same]
    exact α.prod_fst ν
  apply remaining _ _ pick bit base push
  intro i left right
  have mem : i ∈ S := by simp [S,left,right]
  exact (average α a ν e i).symm.trans ((h (some ⟨i,mem⟩)).trans
    ((average α a κ id i).trans (law i)))

end Rati.Condensation.Law

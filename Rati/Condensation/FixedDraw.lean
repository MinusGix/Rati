/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.IsolatedDraw

/-!
# Testing independence after fixing each single input
-/

noncomputable section
namespace Rati.Condensation.Law.Marginal
open Real Set Function Rati.Learning

variable {E : Type} [Fintype E] {μ : Law E} {m : ℕ}

/-- It suffices to fix one input at a time and average over
the others. This includes independence of the empty set. -/
theorem centered_of_update (l : 0 < m) {u : (Fin m → E) → ℝ}
    (h : ∀ i c, (μ.iid m).p.expect (fun w => u (update w i c)) = 0) :
    Centered (fun _ => μ) 1 u := by
  intro A k v a
  obtain ⟨i, b⟩ : ∃ i, A ⊆ ({i} : Finset (Fin m)) := by
    rcases A.eq_empty_or_nonempty with rfl | ⟨i, e⟩
    · exact ⟨⟨0, l⟩, Finset.empty_subset _⟩
    exact ⟨i, fun j q => Finset.mem_singleton.mpr (Finset.card_le_one.mp k j q i e)⟩
  obtain ⟨w⟩ := (μ.iid m).nonempty
  have t (x : Fin m → E) (c : E) : v (update x i c) = v (update w i c) :=
    a.mono b (fun j y => by rw [Finset.mem_singleton.mp y, update_self, update_self])
  rw [← avg_expect _ i]
  let g := fun z : (Fin m → E) × E => u (update z.1 i z.2) * v (update z.1 i z.2)
  change (μ.iid m).p.expect (fun x => μ.p.expect (fun c => g (x, c))) = 0
  rw [← prod_expect]
  refine Eq.trans (((μ.iid m).prod_swap μ).expect g).symm ?_
  change (μ.prod (μ.iid m)).p.expect (g ∘ Prod.swap) = 0
  rw [prod_expect]
  simp only [g, comp_apply, Prod.fst_swap, Prod.snd_swap]
  refine Eq.trans ?_ (μ.p.expect_const 0)
  exact μ.p.expect_congr fun c => by
    conv_lhs => arg 2; ext x; rw [t x]
    rw [ProbDist.expect_mul_const, h, zero_mul]

theorem bool_draw {κ : Law Bool} {f : (Fin m → E) → Bool} (l : 0 < m)
    (h : ∀ i c, (μ.iid m).mass (fun w => f (update w i c)) true = κ.p true) :
    IsolatedDraw μ κ 1 f := by
  intro d
  apply centered_of_update l
  intro i c
  have t : (μ.iid m).p.expect (fun w => hit true (f (update w i c))) = κ.p true := by
    refine Eq.trans ?_ (h i c)
    exact Finset.sum_congr rfl fun w _ => by by_cases e : f (update w i c) = true <;> simp [hit, e]
  rw [ProbDist.expect_sub, ProbDist.expect_const]
  cases d
  · have a (x : Bool) : hit false x = 1 - hit true x := by cases x <;> simp [hit]
    simp_rw [a]
    rw [ProbDist.expect_sub, ProbDist.expect_const, t]
    have q := κ.p.sum_eq_one
    rw [Fintype.sum_bool] at q
    linarith only [q]
  rw [t, sub_self]

end Rati.Condensation.Law.Marginal

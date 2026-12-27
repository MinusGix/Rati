/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.JointDraws
import Rati.Condensation.InputLines

/-!
# Use intersecting lines to supply all positions simultaneously
-/

noncomputable section
namespace Rati.Condensation.Law.Marginal
open Real Set Function Rati.Learning

variable {n m k r : ℕ} {j : Fin k → Fin n}

/-- The other inspected positions together meet at most
k minus one coordinates of any one draw. -/
theorem Arrangement.overlap (b : Arrangement n m) (p : Injective j) (l : k ≤ r + 1)
    (i : Fin k) :
    (touched (b.pick (j i))
      (Finset.univ.image j ∪ zone (b.pick ∘ j) (Finset.univ.erase i))).card ≤ r := by
  let U (v : Fin k) := Finset.univ.filter (fun x =>
    b.pick (j i) x = j v ∨ ∃ a, b.pick (j v) a = b.pick (j i) x)
  let S := Finset.univ.erase i
  have u (v) (h : v ∈ S) : (U v).card ≤ 1 := by
    refine Finset.card_le_one.mpr fun x a y g => b.meet
      (p.ne (Finset.mem_erase.mp h).1.symm) x y (Finset.mem_filter.mp a).2
        (Finset.mem_filter.mp g).2
  refine le_trans (b := (S.biUnion U).card) (Finset.card_le_card ?_) ?_
  · intro x a
    rw [mem_touched, Finset.mem_union, Finset.mem_image, mem_zone] at a
    rcases a with ⟨v, h, y⟩ | ⟨v, h, w⟩
    · have ne : v ≠ i := fun t => b.other (j i) x (y.symm.trans (congrArg j t))
      exact Finset.mem_biUnion.mpr ⟨v, Finset.mem_erase.mpr ⟨ne, h⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl y.symm⟩⟩
    exact Finset.mem_biUnion.mpr ⟨v, h,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr w⟩⟩
  apply Finset.card_biUnion_le.trans
  have w : S.card + 1 = k := (Finset.card_erase_add_one
    (Finset.mem_univ i)).trans (by simp)
  exact (Finset.sum_le_sum u).trans (by simpa using (show S.card ≤ r by omega))

variable {E D : Type} [Fintype E] [Fintype D] {μ : Law E} {κ : Law D}
    {f : (Fin m → E) → D}

omit [Fintype D] in
/-- The current letter can choose the row, since the input part
of any prescribed tuple fixes all those choices. -/
theorem spread_rows {G : Type} [Fintype G] {ρ : Law G} {t : G → E × D}
    {q : E → D → ℝ} {g : E → (Fin m → E) → D}
    (h : ∀ e d, Centered (fun _ => μ) r (fun w => hit d (g e w) - q e d))
    (a : ∀ e d, ρ.mass t (e, d) = μ.p e * q e d) (b : Arrangement n m) :
    Tuples (μ.iid n) (fun w i => (w i, g (w i) (view (b.pick i) w))) ρ t (r + 1) := by
  classical
  intro k j p l v
  let x := Prod.fst ∘ v
  let y := Prod.snd ∘ v
  let u := hit x ∘ view j
  have z := multiply_rows (g := g ∘ x) (d := y) (q := fun i => q (x i) (y i))
    (fun i => h (x i) (y i)) (fun i => b.inj (j i)) ((uses_view j).comp (hit x))
    (fun i _ => b.overlap p l i)
  have c : (μ.iid n).p.expect u = (μ.iid k).p x := by
    apply Eq.trans ((tensor_view (fun _ => μ) p).expect (hit x))
    simp [hit, mul_ite, tensor_apply, iid_apply]
  change (μ.iid n).mass _ v = (ρ.iid k).mass (word k t) v
  rw [iid_mass,show (∏ i, ρ.mass t (v i)) = ∏ i, μ.p (x i) * q (x i) (y i)
    from Finset.prod_congr rfl fun i _ => a _ _,Finset.prod_mul_distrib]
  change _ = (μ.iid k).p x * ∏ i, q (x i) (y i)
  rw [← c]
  refine Eq.trans ?_ z
  rw [Law.mass,ProbDist.expect]
  refine Finset.sum_congr rfl fun w _ => ?_
  have o : (∏ i, hit (y i) (g (x i) (view (b.pick (j i)) w))) =
      hit y (fun i => g (x i) (view (b.pick (j i)) w)) := prod_hit _ _
  simp only [comp_apply] at o ⊢
  rw [o]
  by_cases e : ∀ i, w (j i) = (v i).1 <;>
    simp [hit, view, x, y, funext_iff, Prod.ext_iff, forall_and, mul_ite, e]

theorem IsolatedDraw.spread (h : IsolatedDraw μ κ r f)
    (b : Arrangement n m) :
    Tuples (μ.iid n) (fun w i => (w i, f (view (b.pick i) w))) (μ.prod κ) id (r + 1) :=
  spread_rows (q := fun _ => κ.p) (g := fun _ => f) (fun _ => h)
    (fun e d => by rw [Law.push_id,prod_apply]) b

end Rati.Condensation.Law.Marginal

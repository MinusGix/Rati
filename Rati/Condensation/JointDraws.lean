/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.IsolatedDraw

/-!
# Multiply deterministic draws whose neighborhoods overlap only on tested inputs
-/

noncomputable section
namespace Rati.Condensation.Law.Marginal
open Real Set Function Rati.Learning

open Function
variable {E D F : Type} [Fintype E] [Fintype D] [Fintype F]
    {μ : Law E} {κ : Law D} {ν : Law F}
    {n m k r s : ℕ} {f : (Fin m → E) → D}
    {j : Fin m → Fin n} {A : Finset (Fin n)}
variable {I : Type} {ι : I → Fin m → Fin n} {S : Finset I}

/-- All raw inputs read by the selected draws. -/
def zone (ι : I → Fin m → Fin n) (S : Finset I) :=
  S.biUnion (fun i => Finset.univ.image (ι i))

@[simp] theorem mem_zone (x : Fin n) :
    x ∈ zone ι S ↔ ∃ i ∈ S, ∃ a, ι i a = x := by simp [zone]

theorem zone_mono {T : Finset I} (ι : I → Fin m → Fin n) (a : S ⊆ T) :
    zone ι S ⊆ zone ι T := by
  intro x e
  obtain ⟨i, b, y⟩ := (mem_zone x).mp e
  exact (mem_zone x).mpr ⟨i, a b, y⟩

omit [Fintype E] [Fintype D] in
theorem uses_draws (ι : I → Fin m → Fin n) (f : (Fin m → E) → D) (d : I → D) (S : Finset I) :
    Uses (zone ι S) (fun w => ∏ i ∈ S, hit (d i) (f (view (ι i) w))) := by
  intro x y e
  refine Finset.prod_congr rfl fun i a => ?_
  have t : view (ι i) x = view (ι i) y :=
    funext fun j => e _ ((mem_zone _).mpr ⟨i, a, j, rfl⟩)
  rw [t]

theorem IsolatedDraw.multiply [DecidableEq I] (a : IsolatedDraw μ κ r f)
    (l : ∀ i, Injective (ι i)) {v : (Fin n → E) → ℝ} (u : Uses A v)
    (b : ∀ i ∈ S, (touched (ι i) (A ∪ zone ι (S.erase i))).card ≤ r) (d : I → D) :
    (μ.iid n).p.expect (fun w => v w * ∏ i ∈ S, hit (d i) (f (view (ι i) w))) =
      (μ.iid n).p.expect v * ∏ i ∈ S, κ.p (d i) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i T m ih =>
    have k : (touched (ι i) (A ∪ zone ι T)).card ≤ r := by
      simpa only [Finset.erase_insert m] using b i (Finset.mem_insert_self _ _)
    have c (j) (p : j ∈ T) : (touched (ι j) (A ∪ zone ι (T.erase j))).card ≤ r :=
      (Finset.card_le_card (touched_mono _ (Finset.union_subset_union_right
        (zone_mono ι (Finset.erase_subset_erase _ (Finset.subset_insert _ _)))))).trans
          (b j (Finset.mem_insert_of_mem p))
    have e := a.test (l i) (u.mul (uses_draws ι f d T)) k (d i)
    simp_rw [Finset.prod_insert m, mul_left_comm (v _) (hit _ _)]
    rw [e, ih c, mul_left_comm]

omit [Fintype D] in
theorem prod_hit [Fintype I] (a b : I → D) :
    (∏ i, hit (a i) (b i)) = hit a b := by
  classical
  simp [hit, Fintype.prod_boole, funext_iff]

end Rati.Condensation.Law.Marginal

/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ExposedBlocks

/-!
# Pass input tests through a layer of independent blocks
-/

noncomputable section
namespace Rati.Condensation.Law.Marginal
open Real Set Function Rati.Learning

open Function
variable {E D F : Type} [Fintype E] [Fintype D] [Fintype F]
    {μ : Law E} {κ : Law D} {ν : Law F}
    {n m k r s : ℕ} {f : (Fin m → E) → D}
    {j : Fin m → Fin n} {A : Finset (Fin n)}
variable {ι : Fin k → Fin m → Fin n} {v : (Fin n → E) → ℝ}

/-- Group an expectation by the value of a deterministic map. -/
theorem group_hit (μ : Law E) (z : E → D) (g : D → ℝ) (v : E → ℝ) :
    μ.p.expect (fun x => g (z x) * v x) =
      ∑ d, g d * μ.p.expect (fun x => v x * hit d (z x)) := by
  classical
  simp only [ProbDist.expect, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun x _ => by simp [hit, mul_ite, mul_left_comm]

/-- Given a test of the input word, its conditional mean on
the draws only uses the blocks where it exceeds order r. -/
theorem IsolatedDraw.pull_test (a : IsolatedDraw μ κ r f) (u : Injective (uncurry ι))
    (p : Uses A v) :
    ∃ w : (Fin k → D) → ℝ, Uses (exposed ι r A) w ∧ ∀ g : (Fin k → D) → ℝ,
      (μ.iid n).p.expect (fun x => g (fun i => f (view (ι i) x)) * v x) =
        (κ.iid k).p.expect (fun y => g y * w y) := by
  let T := exposed ι r A
  let z := fun x i => f (view (ι i) x)
  let b (y : Fin k → D) := fun x => v x * ∏ i ∈ T, hit (y i) (z x i)
  let q (y : Fin k → D) := ∏ i ∈ T, κ.p (y i)
  let w (y : Fin k → D) := (μ.iid n).p.expect (b y) / q y
  refine ⟨w, ?_, fun g => ?_⟩
  · intro x y h
    have e : b x = b y := funext fun a => congrArg (v a * ·)
      (Finset.prod_congr rfl fun i c => by rw [h i c])
    have d : q x = q y := Finset.prod_congr rfl fun i c => by rw [h i c]
    unfold w
    rw [e, d]
  rw [group_hit (μ.iid n) z, ProbDist.expect]
  refine Finset.sum_congr rfl fun y _ => ?_
  have c (i) (h : i ∈ Tᶜ) : (touched (ι i)
      (A ∪ zone ι T ∪ zone ι (Tᶜ.erase i))).card ≤ r := by
    have d := Finset.mem_compl.mp h
    have o : (touched (ι i) A).card ≤ r := by simpa [T, exposed] using d
    exact (Finset.card_le_card (disjoint_touched u (Finset.notMem_erase _ _))).trans
      ((Finset.card_le_card (disjoint_touched u d)).trans o)
  have e := a.multiply (block_injective u) (p.mul (uses_draws ι f y T)) c y
  have d : (μ.iid n).p.expect (fun x => v x * hit y (z x)) =
      (μ.iid n).p.expect (b y) * ∏ i ∈ Tᶜ, κ.p (y i) := by
    refine Eq.trans ?_ e
    refine (μ.iid n).p.expect_congr fun x => ?_
    rw [← prod_hit, ← Finset.prod_mul_prod_compl T, ← mul_assoc]
  have pos : 0 < q y := Finset.prod_pos fun i _ => κ.pos _
  rw [d, iid_apply, ← Finset.prod_mul_prod_compl T]
  change _ = (q y * _) * (g y * ((μ.iid n).p.expect (b y) / q y))
  field_simp

end Rati.Condensation.Law.Marginal

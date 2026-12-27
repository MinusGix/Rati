/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.GatedIndex
import Rati.Condensation.LetterTests

/-!
# Two table plans with different input lengths and index alphabets

The branch and its index share the second block. For each fixed
branch the first block implements the same target law. For each
fixed first block the index has the required conditional scores.
-/

noncomputable section
namespace Rati.Condensation.Law.Marginal.Table
open Finset Function Rati.Learning

open BitPoly
variable {E D X Y : Type} [Fintype E] [Fintype D] [Fintype X] [Fintype Y]
    {μ : Law E} {κ : Law D} {α : Law X} {β : Law Y} {n m k l r s : ℕ}

theorem joint_center {H G : (Fin m → E) → (Fin k → E) → ℝ}
    (a : ∀ x, OrthogonalBelow μ r (fun y => H x y - G x y))
    (b : ∀ y, OrthogonalBelow μ r (fun x => G x y)) :
    OrthogonalBelow μ r (fun w : Fin (m + k) → E =>
      H (w ∘ firstBlock m k) (w ∘ lastBlock m k)) := by
  intro A h v u
  rw [← (μ.iid_append m k).mean,prod_expect]
  simp only [append_first,append_last]
  have d := touched_blocks A
  calc
    _ = (μ.iid m).p.expect (fun x => (μ.iid k).p.expect
        (fun y => G x y * v (append E m k (x,y)))) := by
      refine ProbDist.expect_congr _ fun x => ?_
      have e := a x (s := touched (lastBlock m k) A) (by omega) _ (u.lastBlock x)
      simpa only [sub_mul,ProbDist.expect_sub,sub_eq_zero] using e
    _ = 0 := by
      rw [swap_means,← (μ.iid k).p.expect_const 0]
      exact ProbDist.expect_congr _ fun y =>
        b y (s := touched (firstBlock m k) A) (by omega) _ (u.firstBlock y)

theorem Plan.extend {f : (Fin m → E) → X → Fin n → D}
    (a : Plan μ κ α r s f) (l : m ≤ k) : ∃ g : (Fin k → E) → X → Fin n → D, Plan μ κ α r s g := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le l
  exact ⟨fun w => f (w ∘ firstBlock m d),fun _ c v e => (a c v e).pad d⟩

theorem Plan.supply {f : (Fin m → E) → X → Fin n → D}
    (a : Plan μ κ α r s f) {z : (Fin k → E) → X} (h : IsolatedDraw μ α r z) :
    ∃ v : (Fin (m + k) → E) → Fin n → D, SeparateTuples μ κ r s v :=
  ⟨fun w => f (w ∘ firstBlock m k) (z (w ∘ lastBlock m k)),fun _ c g e =>
    estimated_sample (g := fun x y => g (f x y)) (a c g e) h (fun _ => rfl)⟩

theorem alternative {p : (Fin k → E) → Bool} {u : (Fin k → E) → X} {v : (Fin k → E) → Y}
    (a : Gated μ α r p u) (b : Gated μ β r (fun x => !p x) v) (g : X → ℝ) (h : Y → ℝ)
    (z : ℝ) :
    OrthogonalBelow μ (r+1) (fun x =>
      ((if p x then g (u x) else h (v x)) - z) -
      ((if p x then α.p.expect g else β.p.expect h) - z)) := by
  have e := (a g).sub ((b h).scale (-1))
  convert e using 1
  funext x
  cases m : p x <;> simp [m]

theorem Plan.choose {f : (Fin m → E) → X → Fin n → D} {g : (Fin l → E) → Y → Fin n → D}
    (a : Plan μ κ α r s f) (b : Plan μ κ β r s g)
    {p : (Fin k → E) → Bool} {u : (Fin k → E) → X} {v : (Fin k → E) → Y}
    (h : Gated μ α r p u) (t : Gated μ β r (fun x => !p x) v) :
    ∃ z : (Fin (max m l + k) → E) → Fin n → D, SeparateTuples μ κ r s z := by
  obtain ⟨f,c⟩ := a.extend (le_max_left m l)
  obtain ⟨g,d⟩ := b.extend (le_max_right m l)
  let Z (x : Fin (max m l) → E) (y) := if p y then f x (u y) else g x (v y)
  refine ⟨fun w => Z (w ∘ firstBlock (max m l) k) (w ∘ lastBlock (max m l) k),
    fun A q score e => ?_⟩
  let z := (κ.iid n).p.expect score
  let G (x : Fin (max m l) → E) y := (if p y then α.p.expect (fun i => score (f x i))
    else β.p.expect (fun j => score (g x j))) - z
  refine joint_center (H := fun x y => score (Z x y) - z) (G := G) (fun x => ?_) (fun y => ?_)
  · simp only [Z,apply_ite score]
    exact alternative h t (fun i => score (f x i)) (fun j => score (g x j)) z
  cases m : p y
  · simpa only [G,m,Bool.false_eq_true,↓reduceIte] using d q score e
  · simpa only [G,m,↓reduceIte] using c q score e

end Rati.Condensation.Law.Marginal.Table

/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.IsolatedEvent

/-!
# How much of a deterministic draw can another test see?
-/

noncomputable section
namespace Rati.Condensation.Law.Marginal
open Real Set Function Rati.Learning

open Function
variable {E D F : Type} [Fintype E] [Fintype D] [Fintype F]
    {μ : Law E} {κ : Law D} {ν : Law F}
    {n m k r s : ℕ} {f : (Fin m → E) → D}
    {j : Fin m → Fin n} {A : Finset (Fin n)}

/-- The input coordinates of a subword that can be seen from A. -/
def touched (j : Fin m → Fin n) (A : Finset (Fin n)) :=
  Finset.univ.filter (fun i => j i ∈ A)

@[simp] theorem mem_touched (i : Fin m) : i ∈ touched j A ↔ j i ∈ A := by simp [touched]

theorem touched_mono {B : Finset (Fin n)} (j : Fin m → Fin n) (h : A ⊆ B) :
    touched j A ⊆ touched j B :=
  fun _ i => mem_touched _ |>.mpr (h ((mem_touched _).mp i))

/-- Average out irrelevant coordinates before pulling a test back along j. -/
theorem Centered.overlap {u : (Fin m → E) → ℝ} (h : Centered (fun _ => μ) r u)
    (l : Injective j) {v : (Fin n → E) → ℝ} (a : Uses A v)
    (p : (touched j A).card ≤ r) :
    (μ.iid n).p.expect (fun w => u (view j w) * v w) = 0 := by
  classical
  induction A using Finset.strongInductionOn generalizing v
  rename_i A ih
  by_cases q : ∀ i ∈ A, i ∈ Set.range j
  · obtain ⟨e⟩ := μ.nonempty
    let g := fun z : Fin m → E => v (extend j z (fun _ => e))
    have b : Uses (touched j A) g := by
      intro x y eq
      refine a fun i iA => ?_
      obtain ⟨t, rfl⟩ := q i iA
      rw [l.extend_apply, l.extend_apply, eq _ ((mem_touched _).mpr iA)]
    have z (w : Fin n → E) : g (view j w) = v w := by
      refine a fun i iA => ?_
      obtain ⟨t, rfl⟩ := q i iA
      rw [l.extend_apply]
      rfl
    have k := ((tensor_view (fun _ => μ) l).expect (fun x => u x * g x)).trans (h p g b)
    simp only [z] at k
    exact k
  push Not at q
  obtain ⟨i, iA, o⟩ := q
  have w := ih _ (Finset.erase_ssubset iA) (a.avg (fun _ => μ) i)
    ((Finset.card_le_card (touched_mono j (Finset.erase_subset _ _))).trans p)
  have c : Marginal.avg (fun _ => μ) i (u ∘ view j) = u ∘ view j := by
    ext x
    have d : i ∉ Finset.univ.image j := by simpa [Set.range] using o
    simp only [Marginal.avg, ((uses_view j).comp u).update_other d, ProbDist.expect_const]
  have z := avg_adjoint (fun _ => μ) i (u ∘ view j) v
  rw [c] at z
  exact z.trans w

end Rati.Condensation.Law.Marginal

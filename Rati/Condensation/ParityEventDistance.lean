/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityEventSize

/-!
# Approximating events on a finite mask

Represent events by subset sums, including on a closed simplex
where some of the coordinates may be zero.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Stability
open Real Set Rati.Learning TwoReader

/-- An open condition on a vector of weights. -/
def near {U : Type} (w : U → ℝ) (x δ : ℝ) :=
  ∃ s : Finset U, |(∑ i ∈ s, w i) - x| < δ

variable {U A : Type} [Fintype U] [Finite A] {μ : Law U}
    {x δ η : ℝ}

omit [Fintype U] in
theorem open_near (x δ : ℝ) :
    IsOpen {w : U → ℝ | near w x δ} := by
  simp only [near,ofPred_exists]
  exact isOpen_iUnion fun _ => isOpen_lt (by fun_prop) continuous_const

omit [Fintype U] in
theorem near.mono {w : U → ℝ} (a : near w x δ) (h : δ ≤ η) : near w x η := by
  obtain ⟨s,hx⟩ := a
  exact ⟨s,hx.trans_le h⟩

/-- An event on the support of a vector is a subset sum on the
ambient alphabet, regardless of the number of zero entries. -/
theorem event_embedding (e : U ↪ A) :
    Weak.HasEvent μ x ↔ ∃ s : Finset A, (∑ i ∈ s, μ.mass e i) = x := by
  classical
  let := Fintype.ofFinite A
  have eq (s : Finset A) :
      (∑ i ∈ s, μ.mass e i) = μ.mass (fun u => decide (e u ∈ s)) true := by
    have a := μ.group_on e Finset.univ (fun _ => Finset.mem_univ _)
      (fun i => if i ∈ s then 1 else 0)
    simpa [Law.mass,mul_ite] using a
  constructor
  · rintro ⟨f,rfl⟩
    refine ⟨(Finset.univ.filter (fun u => f u = true)).image e,?_⟩
    rw [eq]
    congr 2
    funext i
    simp
  rintro ⟨s,rfl⟩
  exact ⟨_,(eq s).symm⟩

theorem event_sum :
    Weak.HasEvent μ x ↔ ∃ s : Finset U, (∑ i ∈ s, μ.p i) = x := by
  have h := event_embedding (μ := μ) (x := x) (Function.Embedding.refl U)
  change Weak.HasEvent μ x ↔ ∃ s : Finset U, (∑ i ∈ s, μ.mass id i) = x at h
  rwa [show μ.mass id = μ.p from funext μ.push_id] at h

theorem of_embedding (e : U ↪ A) (h : Weak.HasEvent μ x) (d : 0 < δ) :
    near (μ.mass e) x δ := by
  obtain ⟨s,a⟩ := (event_embedding e).mp h
  exact ⟨s,by simpa [a] using d⟩

theorem near_iff : near μ.p x δ ↔ ∃ a, Weak.HasEvent μ a ∧ |a-x| < δ := by
  constructor
  · rintro ⟨s,h⟩
    exact ⟨_,event_sum.mpr ⟨s,rfl⟩,h⟩
  rintro ⟨a,h,k⟩
  obtain ⟨s,rfl⟩ := event_sum.mp h
  exact ⟨s,k⟩

theorem near_embedding (e : U ↪ A) (x δ : ℝ) :
    near (μ.mass e) x δ ↔ near μ.p x δ := by
  rw [near_iff]
  constructor
  · rintro ⟨s,h⟩
    exact ⟨_,(event_embedding e).mpr ⟨s,rfl⟩,h⟩
  rintro ⟨a,h,k⟩
  obtain ⟨s,rfl⟩ := (event_embedding e).mp h
  exact ⟨s,k⟩

end Rati.Condensation.NoisyParity.Masks.Stability

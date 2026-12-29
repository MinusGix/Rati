/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Learning.DecisionStorage
import Rati.Math.MaximalFamily

/-!
# The largest memory needed to preserve every learnable decision

Maximal persistent groups form an antichain. Every layer is attained
by reporting a uniformly selected set of a given size containing the
hidden state. The worst case is a middle layer.
-/

noncomputable section
namespace Rati.Learning.Channel.JointOverlap
open Set Filter Rati.Math
open scoped Topology

variable {Θ : Type} [Fintype Θ] {Y : ℕ → Type} [∀ n, Fintype (Y n)]
  {k : ℕ}

theorem upper (F : ∀ n, Channel Θ (Y n) ℝ) :
    Nat.card (Group F) ≤ (Fintype.card Θ).choose (Fintype.card Θ / 2) :=
  maximal_bound _

omit [Fintype Θ] in
/-- Realize any family of possible reports whose union covers the states. -/
theorem realize {D : Type} [Fintype D] (ok : Θ → D → Prop) (a : ∀ i, ∃ d, ok i d) :
    ∃ K : Channel Θ D ℝ, ∀ i d, 0 < K i d ↔ ok i d := by
  classical
  let w := fun i d => if ok i d then (1 : ℝ) else 0
  have b (i d) : 0 ≤ w i d := by unfold w; split <;> norm_num
  have p (i) : 0 < ∑ d, w i d := by
    obtain ⟨d, h⟩ := a i
    exact Finset.sum_pos' (fun z _ => b i z) ⟨d, Finset.mem_univ d, by simp [w, h]⟩
  refine ⟨⟨fun i => ProbDist.ofNonnegWeights (w i) (b i) (p i)⟩, fun i d => ?_⟩
  simp only [ProbDist.ofNonnegWeights_apply]
  by_cases h : ok i d
  · exact iff_of_true (div_pos (by simp [w, h]) (p i)) h
  simp [w, h]

theorem layer (Θ : Type) [Fintype Θ] (p : 0 < k) (q : k ≤ Fintype.card Θ) :
    ∃ K : Channel Θ (Finset Θ) ℝ,
      (∀ i T, 0 < K i T ↔ i ∈ T ∧ T.card = k) ∧
      (∀ S, Persists (fun _ => K) S ↔ S.Nonempty ∧ S.card ≤ k) ∧
      Nat.card (Group (fun _ => K)) = (Fintype.card Θ).choose k := by
  classical
  have a (i : Θ) : ∃ T : Finset Θ, i ∈ T ∧ T.card = k := by
    obtain ⟨T, h, e⟩ := Finset.exists_superset_card_eq
      (show ({i} : Finset Θ).card ≤ k by rw [Finset.card_singleton]; exact p) q
    exact ⟨T, h (Finset.mem_singleton_self _), e⟩
  obtain ⟨K, h⟩ := realize (fun i (T : Finset Θ) => i ∈ T ∧ T.card = k) a
  have l (S) : Persists (fun _ => K) S ↔ S.Nonempty ∧ S.card ≤ k := by
    constructor
    · intro b
      have v := b.nonempty
      obtain ⟨T, g⟩ := (positive K v).mp ((fixed K).mp b)
      have j : S ⊆ T := fun i e => ((h i T).mp (g i e)).1
      obtain ⟨i, u⟩ := v
      exact ⟨⟨i, u⟩, (Finset.card_le_card j).trans_eq ((h i T).mp (g i u)).2⟩
    rintro ⟨v, b⟩
    obtain ⟨T, j, e⟩ := Finset.exists_superset_card_eq b q
    exact (fixed K).mpr ((positive K v).mpr ⟨T, fun i r => (h i T).mpr ⟨j r, e⟩⟩)
  exact ⟨K, h, l, maximal_count l p q⟩

variable [Nonempty Θ] {M : Type} [Fintype M]

/-- For an experiment on n states this is a sufficient alphabet,
even if the sequence of observations does not refine. -/
theorem enough [DecidableEq M] (F : ∀ n, Channel Θ (Y n) ℝ)
    (h : (Fintype.card Θ).choose (Fintype.card Θ / 2) ≤ Fintype.card M) :
    ∃ d : ∀ n, Y n → M, Retains F (fun n => Channel.ofDet (d n)) := by
  let _ := Fintype.ofFinite (Group F)
  have b := (upper F).trans h
  rw [Nat.card_eq_fintype_card] at b
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le b
  exact deterministic e

/-- The bound is sharp even for a fixed finite experiment. -/
theorem worst (Θ : Type) [Fintype Θ] [Nonempty Θ] :
    ∃ K : Channel Θ (Finset Θ) ℝ,
      ∀ m : ℕ, (∃ G : ℕ → Channel (Finset Θ) (Fin m) ℝ, Retains (fun _ => K) G) ↔
        (Fintype.card Θ).choose (Fintype.card Θ / 2) ≤ m := by
  classical
  let k := max 1 (Fintype.card Θ / 2)
  have a : k ≤ Fintype.card Θ := max_le Fintype.card_pos (Nat.div_le_self _ _)
  obtain ⟨K, _, _, e⟩ := layer Θ (show 0 < k by unfold k; omega) a
  refine ⟨K, fun m => ?_⟩
  have h : Refining (fun _ => K) := fun _ _ _ => BlackwellDominates.refl _
  rw [storage_iff h, e, Fintype.card_fin]
  unfold k
  rcases le_total 1 (Fintype.card Θ / 2) with b | b
  · rw [max_eq_right b]
  rw [max_eq_left b]
  have z := Fintype.card_pos (α := Θ)
  have c : Fintype.card Θ = 1 ∨ Fintype.card Θ / 2 = 1 := by omega
  rcases c with v | v <;> simp [v]

end Rati.Learning.Channel.JointOverlap

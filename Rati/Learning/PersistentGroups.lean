/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Learning.UniversalReport
import Rati.Learning.RefiningExperiments

/-!
# The maximal groups of states that remain jointly possible

For accumulating evidence, each persistent group has a positive
lower bound on its overlap at every horizon. The group family can
also be read off at any finite limit experiment.
-/

noncomputable section
namespace Rati.Learning.Channel.JointOverlap
open Set Filter Rati.Math
open scoped Topology

variable {Θ : Type} {Y Z : ℕ → Type} [∀ n, Fintype (Y n)] [∀ n, Fintype (Z n)]
  {F : ∀ n, Channel Θ (Y n) ℝ} {G : ∀ n, Channel Θ (Z n) ℝ} {S : Finset Θ}

theorem antitone (h : Refining F) (S : Finset Θ) :
    Antitone (fun n => mass (F n) S) := by
  intro m n e
  obtain ⟨L, a⟩ := h e
  change mass (F n) S ≤ mass (F m) S
  rw [← a]
  exact post _ _ _

theorem bounded_iff (h : Refining F) :
    Persists F S ↔ ∃ r > 0, ∀ n, r ≤ mass (F n) S := by
  constructor
  · intro a
    by_contra! k
    apply a
    refine tendsto_order.mpr ⟨fun t ht => Eventually.of_forall fun n =>
      ht.trans_le (mass_nonneg _ _), fun t ht => ?_⟩
    obtain ⟨n, d⟩ := k t ht
    exact (eventually_ge_atTop n).mono fun m e => ((antitone h S) e).trans_lt d
  rintro ⟨r, a, b⟩ d
  exact a.not_ge (ge_of_tendsto d (Eventually.of_forall b))

theorem Persists.transfer (p : Persists F S) {r : ℕ → ℝ}
    (l : Tendsto r atTop (𝓝 0)) (a : ∀ n, (F n).Simulates (G n) (r n)) :
    Persists G S := by
  intro e
  apply p
  refine squeeze_zero (fun n => mass_nonneg (F n) S) (fun n => compare (a n) S) ?_
  simpa using e.add (l.const_mul (S.card : ℝ))

theorem readout (L : ∀ n, Channel (Y n) (Z n) ℝ) (p : Persists F S) :
    Persists (fun n => (L n).comp (F n)) S :=
  fun h => p (squeeze_zero (fun n => mass_nonneg (F n) S)
    (fun n => post _ (L n) S) h)

theorem fixed {D : Type} [Fintype D] (K : Channel Θ D ℝ) :
    Persists (fun _ => K) S ↔ 0 < mass K S := by
  constructor
  · intro h
    exact (mass_nonneg K S).lt_of_ne fun e => h (e ▸ tendsto_const_nhds)
  intro e h
  exact e.ne (tendsto_nhds_unique h tendsto_const_nhds)

theorem at_limit [Fintype Θ] [Nonempty Θ] [∀ n, Nonempty (Y n)] {D : Type}
    [Fintype D] [Nonempty D] {K : Channel Θ D ℝ} (h : LimitExperiment F K) :
    Persists F S ↔ 0 < mass K S := by
  rw [← fixed]
  exact ⟨fun p => p.transfer h.1 fun n => (best_simulation (F n) K).1,
    fun p => p.transfer h.2 fun n => (best_simulation K (F n)).1⟩

abbrev Group (F : ∀ n, Channel Θ (Y n) ℝ) := {S // Maximal (Persists F) S}

variable [Finite Θ] [Nonempty Θ]

/-- Maximal groups alone suffice. Every listed group is necessary
if all reported groups have to remain jointly possible. -/
theorem maximal_cover (F : ∀ n, Channel Θ (Y n) ℝ) : Covers (Maximal (Persists F)) F := by
  apply covers_iff.mpr
  intro S h
  obtain ⟨T, b, e⟩ := Finite.exists_le_maximal h
  exact ⟨T, e, b⟩

theorem maximal_iff {A : Type} {ok : Θ → A → Prop} :
    Works ok F ↔ ∀ T : Group F, Agrees ok T.val :=
  ⟨fun h T => h.allows _ T.property.1, fun h =>
    (maximal_cover F).decide fun S a => h ⟨S, a⟩⟩

end Rati.Learning.Channel.JointOverlap

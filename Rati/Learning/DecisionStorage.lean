/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Learning.PersistentGroups

/-!
# The exact alphabet for all learnable decisions

On refining experiments, retain every task with vanishing error
using one label per maximal persistent group. Even stochastic
encoders require that many labels. The sole task of naming a
maximal group containing the state already forces this bound.
-/

noncomputable section
namespace Rati.Learning.Channel.JointOverlap
open Set Filter Rati.Math
open scoped Topology

variable {Θ M : Type} [Fintype M] {Y : ℕ → Type} [∀ n, Fintype (Y n)]
  {F : ∀ n, Channel Θ (Y n) ℝ}

/-- The same randomized record must serve every subsequent choice.
The prediction rules can depend on the task and horizon. -/
def Retains (F : ∀ n, Channel Θ (Y n) ℝ) (G : ∀ n, Channel (Y n) M ℝ) :=
  ∀ {A : Type} (ok : Θ → A → Prop), Works ok F →
    Works ok (fun n => (G n).comp (F n))

/-- Any successful rule taking values in A can be saved verbatim
in a larger alphabet and then decoded without increasing error. -/
theorem Works.encode {A : Type} [Nonempty A] [DecidableEq M] {ok : Θ → A → Prop}
    (p : Works ok F) (e : A ↪ M) :
    ∃ d : ∀ n, Y n → M, Works ok (fun n => (Channel.ofDet (d n)).comp (F n)) := by
  obtain ⟨d, a⟩ := p
  let g := Function.invFun e
  refine ⟨fun n y => e (d n y), fun _ => g, fun i => ?_⟩
  have l (x) : g (e x) = x := Function.leftInverse_invFun e.injective x
  apply (a i).congr
  intro n
  simp only [ProbDist.chance, comp, ofDet, ProbDist.expect_bind, ProbDist.expect_dirac]
  apply congrArg (F n i).expect
  funext y
  split_ifs with h k k <;> first | rfl | (simp only [l] at k; contradiction)

variable [Finite Θ] [Nonempty Θ]

/-- It is enough to test just the group report. -/
theorem retains_iff (G : ∀ n, Channel (Y n) M ℝ) :
    Retains F G ↔ Covers (Maximal (Persists F)) (fun n => (G n).comp (F n)) :=
  ⟨fun h => h _ (maximal_cover F), fun h _ _ a =>
    h.decide fun S k => a.allows S k.1⟩

omit [Nonempty Θ] in
/-- With accumulating evidence the decoder must eventually use
every group name. This allows horizon-dependent relabelling. -/
theorem onto (h : Refining F) (G : ∀ n, Channel (Y n) M ℝ)
    (d : ∀ _ : ℕ, M → Group F)
    (e : ∀ i, Tendsto (fun n => ((G n).comp (F n) i).chance
      (fun m => i ∉ (d n m).val)) atTop (𝓝 0)) :
    ∀ᶠ n in atTop, Function.Surjective (d n) := by
  unfold Function.Surjective
  apply eventually_all.mpr
  intro T
  obtain ⟨r, a, b⟩ := (bounded_iff h).mp T.property.1
  have l : Tendsto (fun n => ∑ i ∈ T.val, ((G n).comp (F n) i).chance
      (fun m => i ∉ (d n m).val)) atTop (𝓝 0) := by
    simpa using tendsto_finsetSum T.val fun i _ => e i
  filter_upwards [l.eventually (gt_mem_nhds a)] with n k
  by_contra q
  have z : ¬ Agrees (fun i m => i ∈ (d n m).val) T.val := by
    rintro ⟨m, u⟩
    have j : T.val ≤ (d n m).val := fun _ w => u _ w
    exact q ⟨m, Subtype.ext (le_antisymm
      (T.property.le_of_ge (d n m).property.1 j) j)⟩
  have t := deterministic_lower ((G n).comp (F n)) z (fun m => m)
  exact k.not_ge ((b n).trans ((post (F n) (G n) T.val).trans t))

theorem card_lower (h : Refining F) {G : ∀ n, Channel (Y n) M ℝ} (p : Retains F G) :
    Nat.card (Group F) ≤ Fintype.card M := by
  obtain ⟨d, e⟩ := (retains_iff G).mp p
  obtain ⟨n, l⟩ := (onto h G d e).exists
  let _ := Fintype.ofFinite (Group F)
  rw [Nat.card_eq_fintype_card]
  exact Fintype.card_le_of_surjective _ l

theorem deterministic [DecidableEq M] (e : Group F ↪ M) :
    ∃ d : ∀ n, Y n → M, Retains F (fun n => Channel.ofDet (d n)) := by
  have _ : Nonempty (Group F) := by
    obtain ⟨T, _, h⟩ := Finite.exists_le_maximal
      (persists_singleton F (Classical.arbitrary Θ))
    exact ⟨T, h⟩
  obtain ⟨d, h⟩ := Works.encode (maximal_cover F) e
  exact ⟨d, (retains_iff _).mpr h⟩

/-- Exact minimum number of labels. The upper direction needs no
refinement assumption. -/
theorem storage_iff (h : Refining F) :
    (∃ G : ∀ n, Channel (Y n) M ℝ, Retains F G) ↔
      Nat.card (Group F) ≤ Fintype.card M := by
  classical
  refine ⟨fun ⟨_, a⟩ => card_lower h a, fun e => ?_⟩
  let _ := Fintype.ofFinite (Group F)
  rw [Nat.card_eq_fintype_card] at e
  obtain ⟨b⟩ := Function.Embedding.nonempty_of_card_le e
  obtain ⟨d, t⟩ := deterministic b
  exact ⟨_, t⟩

end Rati.Learning.Channel.JointOverlap

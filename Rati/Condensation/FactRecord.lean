/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.LearnablePart
import Rati.Learning.DecisionStorage

/-!
# Facts as a special case of reliable choices

The maximal groups of jointly persistent states can overlap. For a
fixed fact they must all be monochromatic. Chaining pairs therefore
gives the optimal record precisely in this special case.
-/

noncomputable section
namespace Rati.Condensation.Record
open Set Filter Rati.Learning
open Rati.Learning.Channel JointOverlap CommonRecovery
open scoped Topology

variable {Θ A : Type} [Finite Θ] [Nonempty Θ] {Y : ℕ → Type} [∀ n, Fintype (Y n)]
  (F : ∀ n, Channel Θ (Y n) ℝ)

/-- The most informative deterministic fact about the world. -/
def classes := learnablePart ({()} : Finset Unit) (fun _ => F)

abbrev Fact := Set.range (classes F)

def tag : Θ → Fact F := Set.rangeFactorization (classes F)

def Knows (f : Θ → A) := Works (fun i a => f i = a) F

omit [Finite Θ] [Nonempty Θ] in
theorem via_pairs (f : Θ → A) :
    Function.FactorsThrough f (tag F) ↔
    ∀ i j, (¬ Tendsto (fun n => tvDist (F n i) (F n j)) atTop (𝓝 1)) → f i = f j := by
  have e : Function.FactorsThrough f (tag F) ↔ Function.FactorsThrough f (classes F) :=
    ⟨fun h _ _ a => h (Subtype.ext a), fun h _ _ a => h (congrArg Subtype.val a)⟩
  rw [e, classes, learnablePart, factors]
  simp [persistent]

theorem knows_iff (f : Θ → A) :
    Knows F f ↔ Function.FactorsThrough f (tag F) := by
  classical
  rw [Knows, criterion, via_pairs]
  constructor
  · intro h i j e
    obtain ⟨a, d⟩ := h _ ((persists_pair F i j).mpr e)
    exact (d i (by simp)).trans (d j (by simp)).symm
  intro h S e
  obtain ⟨i, k⟩ := e.nonempty
  refine ⟨f i, fun j l => h j i ((persists_pair F j i).mp ?_)⟩
  exact e.subset (by simp) (Finset.insert_subset l (Finset.singleton_subset_iff.mpr k))

theorem tag_known : Knows F (tag F) := (knows_iff _ _).mpr fun _ _ a => a

omit [Finite Θ] in
theorem label_iff [Fintype Θ] [Fintype A] [Nonempty A] [DecidableEq A] (f : Θ → A) :
    Knows F f ↔ Tendsto (fun n => (F n).deficiency (Channel.ofDet f)) atTop (𝓝 0) := by
  rw [knows_iff, via_pairs, label_recovery_iff]
  exact ⟨fun h i j e => by_contra fun k => e (h i j k),
    fun h i j e => by_contra fun k => e (h i j k)⟩

variable {F} {M : Type} [Fintype M]

def Keeps (F : ∀ n, Channel Θ (Y n) ℝ) (G : ∀ n, Channel (Y n) M ℝ) :=
  ∀ {A : Type} (f : Θ → A), Knows F f → Knows (fun n => (G n).comp (F n)) f

theorem keeps_iff {G : ∀ n, Channel (Y n) M ℝ} :
    Keeps F G ↔ Knows (fun n => (G n).comp (F n)) (tag F) := by
  refine ⟨fun h => h _ (tag_known F), fun h _ f k => ?_⟩
  rw [knows_iff] at h k ⊢
  exact fun _ _ e => k (h e)

omit [Finite Θ] [Nonempty Θ] in
theorem keeps_of_retains {G : ∀ n, Channel (Y n) M ℝ} (h : Retains F G) : Keeps F G :=
  fun _ a => h _ a

/-- A decoder for the component must eventually use every component
name, whether or not the observations refine. -/
theorem card_lower {G : ∀ n, Channel (Y n) M ℝ} (h : Keeps F G) :
    Nat.card (Fact F) ≤ Fintype.card M := by
  obtain ⟨d, a⟩ := keeps_iff.mp h
  have l : ∀ᶠ n in atTop, ∀ i, ∃ m, d n m = tag F i := by
    apply eventually_all.mpr
    intro i
    filter_upwards [(a i).eventually (gt_mem_nhds zero_lt_one)] with n k
    by_contra! e
    have t (m : M) : ¬ tag F i = d n m := Ne.symm (e m)
    have u : ((G n).comp (F n) i).chance (fun m => ¬ tag F i = d n m) = 1 := by
      simp [ProbDist.chance, t, ProbDist.expect_const]
    exact k.ne u
  obtain ⟨n, q⟩ := l.exists
  have s : Function.Surjective (d n) := by
    rintro ⟨_, i, rfl⟩
    exact q i
  let _ := Fintype.ofFinite (Fact F)
  rw [Nat.card_eq_fintype_card]
  exact Fintype.card_le_of_surjective _ s

theorem deterministic [DecidableEq M] (e : Fact F ↪ M) :
    ∃ d : ∀ n, Y n → M, Keeps F (fun n => Channel.ofDet (d n)) := by
  have _ : Nonempty (Fact F) := ⟨tag F (Classical.arbitrary Θ)⟩
  obtain ⟨d, h⟩ := Works.encode (tag_known F) e
  exact ⟨d, keeps_iff.mpr h⟩

theorem storage_iff :
    (∃ G : ∀ n, Channel (Y n) M ℝ, Keeps F G) ↔ Nat.card (Fact F) ≤ Fintype.card M := by
  classical
  refine ⟨fun ⟨_, h⟩ => card_lower h, fun p => ?_⟩
  let _ := Fintype.ofFinite (Fact F)
  rw [Nat.card_eq_fintype_card] at p
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le p
  obtain ⟨d, h⟩ := deterministic e
  exact ⟨_, h⟩

end Rati.Condensation.Record

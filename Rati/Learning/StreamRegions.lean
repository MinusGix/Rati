/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.ConfidenceSequence

/-!
# Confidence regions from tests on a stream

An arbitrary sequence of tests examines prefixes, possibly of
different lengths. Keep all the checks so far, dropping the fewest
initial checks needed to restore a nonempty set of answers. If the
truth never fails, it stays in every report. If it fails finitely
often, every sufficiently late check still constrains future reports.

Compactness makes pointwise exclusion of incompatible parameters
sufficient to narrow the answers to a fixed finite menu.
-/

noncomputable section
namespace Rati.Learning.Classification

open Function Set Filter Topology MeasureTheory ProbDist

variable {Θ W E A : Type*}

/-- One open neighborhood of an entire set of observationally
compatible parameters can be answered with a list of size m. -/
def MenuAround [TopologicalSpace W] (q : Θ → W) (f : Θ → A) (V : Set W) (m : ℕ) : Prop :=
  ∃ U : Set W, IsOpen U ∧ V ⊆ U ∧ ∃ s : Finset A, s.card ≤ m ∧
    ∀ θ, q θ ∈ U → f θ ∈ s

/-- Lifetime coverage for a family of stream laws. -/
def StreamConfidence [MeasurableSpace E] (P : Θ → Measure (ℕ → E))
    (f : Θ → A) (C : Regions E A) (δ : ℝ) : Prop :=
  ∀ θ, (P θ).real (C.excludes (f θ)).ever ≤ δ

namespace Checkpoints

variable {N : ℕ → ℕ} (B : ∀ j, (Fin (N j) → E) → Set W)
  (q : Θ → W) (f : Θ → A)

/-- At most the first n+1 tests are used by time n. -/
def fits {n : ℕ} (a : Fin n → E) (k : ℕ) (v : W) :=
  ∀ j ≥ k, j ≤ n → ∀ h : N j ≤ n, v ∈ B j (a ∘ Fin.castLE h)

def answers {n : ℕ} (a : Fin n → E) (k : ℕ) :=
  f '' {θ | fits B a k (q θ)}

open Classical in
def regions : Regions E A := fun _ a =>
  if h : ∃ k, (answers B q f a k).Nonempty then answers B q f a (Nat.find h) else ∅

variable {n k : ℕ} {a : Fin n → E} {x : ℕ → E}

theorem respects (h : (answers B q f a k).Nonempty) :
    (regions B q f n a).Nonempty ∧ regions B q f n a ⊆ answers B q f a k := by
  classical
  have he : ∃ i, (answers B q f a i).Nonempty := ⟨k,h⟩
  rw [regions, dite_eq_left he]
  refine ⟨Nat.find_spec he, image_mono fun θ ht j hj => ?_⟩
  exact ht j ((Nat.find_min' he h).trans hj)

theorem includes (θ : Θ) (h : fits B a 0 (q θ)) : f θ ∈ regions B q f n a := by
  classical
  have he : ∃ k, (answers B q f a k).Nonempty := ⟨0, f θ, θ, h, rfl⟩
  rw [regions, dite_eq_left he]
  exact ⟨θ, fun j _ => h j (Nat.zero_le _), rfl⟩

theorem excludes_subset (θ : Θ) :
    ((regions B q f).excludes (f θ)).ever ⊆
      ⋃ j, {x | q θ ∉ B j (samplePrefix (N j) x)} := by
  rintro x ⟨n,hn⟩
  by_contra he
  exact hn (includes B q f θ fun j _ _ _ => by
    by_contra h
    exact he (mem_iUnion.mpr ⟨j, h⟩))

theorem snapshot {v : W} :
    fits B (samplePrefix n x) k v ↔
      ∀ j ≥ k, j ≤ n → N j ≤ n → v ∈ B j (samplePrefix (N j) x) :=
  Iff.rfl

variable [TopologicalSpace W] {K U : Set W}

theorem eventually_inside (hc : ∀ j a, IsClosed (B j a)) (hk : IsCompact K)
    (hu : IsOpen U) (h : ∀ v ∈ K, (∀ j ≥ k, v ∈ B j (samplePrefix (N j) x)) → v ∈ U) :
    ∀ᶠ n in atTop, ∀ v ∈ K, fits B (samplePrefix n x) k v → v ∈ U := by
  let V (j : ℕ) := (B j (samplePrefix (N j) x))ᶜ
  have hs : K ∩ Uᶜ ⊆ ⋃ j ∈ Ici k, V j := by
    rintro v ⟨hv, hn⟩
    by_contra he
    exact hn (h v hv fun j hj => by
      by_contra hx
      exact he (mem_iUnion₂.mpr ⟨j, hj, hx⟩))
  obtain ⟨t, ht, hf, he⟩ := (hk.inter_right hu.isClosed_compl).elim_finite_subcover_image (c := V)
    (fun j _ => (hc _ _).isOpen_compl) hs
  have hl : ∀ᶠ n in atTop, ∀ j ∈ t, j ≤ n ∧ N j ≤ n :=
    (eventually_all_finite hf).mpr fun j _ =>
      (eventually_ge_atTop j).and (eventually_ge_atTop (N j))
  filter_upwards [hl] with n hn v hv hg
  by_contra h'
  obtain ⟨j, hj, he'⟩ := mem_iUnion₂.mp (he ⟨hv, h'⟩)
  exact he' ((snapshot B).mp hg j (ht hj) (hn j hj).1 (hn j hj).2)

theorem eventually_short (hc : ∀ j a, IsClosed (B j a)) (hk : IsCompact K)
    (hq : ∀ θ, q θ ∈ K) (θ : Θ) {V : Set W} {m : ℕ}
    (hm : MenuAround q f V m)
    (hg : ∀ᶠ j in atTop, q θ ∈ B j (samplePrefix (N j) x))
    (he : ∀ v ∈ K, (∀ᶠ j in atTop, v ∈ B j (samplePrefix (N j) x)) → v ∈ V) :
    ∀ᶠ n in atTop, Short m (regions B q f n (samplePrefix n x)) := by
  obtain ⟨k, hk'⟩ := eventually_atTop.mp hg
  obtain ⟨U, hu, hv, s, hs, ht⟩ := hm
  have hh : ∀ v ∈ K, (∀ j ≥ k, v ∈ B j (samplePrefix (N j) x)) → v ∈ U :=
    fun v h' h => hv (he v h' (eventually_atTop.mpr ⟨k,h⟩))
  filter_upwards [eventually_inside B hc hk hu hh] with n hn
  have hp : (answers B q f (samplePrefix n x) k).Nonempty :=
    ⟨f θ, θ, (snapshot B).mpr (fun j hj _ _ => hk' j hj), rfl⟩
  obtain ⟨h₁, h₂⟩ := respects B q f hp
  refine ⟨h₁,s,hs,Subset.trans h₂ ?_⟩
  rintro _ ⟨u, hu', rfl⟩
  exact ht u (hn _ (hq u) hu')

end Checkpoints

end Rati.Learning.Classification

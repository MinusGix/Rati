/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.UniversalGroupFamily
import Rati.LogicalInduction.UniversalGroupRates
import Rati.LogicalInduction.UniversalGroupSpan

/-!
# Two different thresholds for sharing a reconstruction rule

Use eventual domination of functions ℕ → ℕ. The smallest family of
individually decodable streams without a common reader has the size
of the smallest unbounded family (the bounding number). The smallest
menu of readers covering all individually decodable streams has the
size of the smallest dominating family (the dominating number).

We prove both comparisons for every index type directly, without any
identification of either cardinal with the continuum. The lower bounds
use only constant evidence and a single active finite interval at a time.
The upper bounds use a fixed noisy scalar scan on moving evidence.
-/

namespace Rati.LogicalInduction.Universal.Groups

open Finset

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
  {S : Set (Finset ℕ)} {P Q : Market ℕ R} {k m n i j : ℕ}
  {p q : ℕ → R} {A : Finset ℕ}
variable {W : WorldStream (ℕ → R)} {block : ℕ → ℕ} {y : ℕ → R}
variable {ι : Type*}

/-- One reader fixes both the observation policy and the causal rule
for publishing the next forecast. It gets no extra access to W. -/
structure Reader (R : Type*) [Field R] [LinearOrder R] [IsStrictOrderedRing R] where
  observer : Probe ℕ R
  valid : observer.Valid
  output : (ℕ → R) → Market ℕ R
  causal : Probe.Causal output

def Reader.Works (r : Reader R) (W : WorldStream (ℕ → R)) : Prop :=
  r.observer.Decodes W eval r.output

/-- One executable transformation from a rate to a publication calendar. -/
noncomputable def Reader.ofRate (R : Type*) [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    (g : ℕ → ℕ) : Reader R :=
  ⟨Refresh.coordinates R, Refresh.valid R, decode (release g), Groups.causal (release_late g)⟩

/-- Eventual domination, without prescribing the exceptional prefix. -/
def Below (f g : ℕ → ℕ) : Prop := ∃ m, ∀ n ≥ m, f n ≤ g n

/-- The size of the index type is strictly below the bounding number. -/
def BoundedFamilies (ι : Type*) : Prop :=
  ∀ f : ι → ℕ → ℕ, ∃ g, ∀ a, Below (f a) g

/-- The size of the index type is at least the dominating number. -/
def DominatingFamily (ι : Type*) : Prop :=
  ∃ g : ι → ℕ → ℕ, ∀ f, ∃ a, Below f (g a)

/-- Countable families always have a common upper bound. -/
theorem bounded_countable [Countable ι] : BoundedFamilies ι :=
  fun f => countable_wait f

/-- No countable list is dominating. -/
theorem not_dominating_countable [Countable ι] : ¬ DominatingFamily ι := by
  rintro ⟨g, all⟩
  obtain ⟨h, high⟩ := bounded_countable g
  obtain ⟨a, m, first⟩ := all (fun n => h n + 1)
  obtain ⟨k, second⟩ := high a
  exact (Nat.not_succ_le_self _)
    ((first (max m k) (le_max_left ..)).trans (second _ (le_max_right ..)))

variable [Archimedean R]

/-- A family of static markets indexed by rates. All are decodable. -/
noncomputable def testStream (R : Type*) [Field R] [LinearOrder R] (f : ℕ → ℕ) :=
  stream R (oneBlock (spanBlock f))

theorem test_possible (R : Type*) [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    [Archimedean R] (f : ℕ → ℕ) : HasDecoder (testStream R f) :=
  possible_iff.mpr ⟨⟨_, full_oneBlock _ 0⟩, grouped_oneBlock (spanBlock_spec f).2.1⟩

/-- Each reader can handle only an eventually bounded set of test rates. -/
theorem Reader.bound (r : Reader R) :
    ∃ g, ∀ f, r.Works (testStream R f) → Below f g := by
  let C := {S | r.Works (stream R S)}
  have shared : Shared R C :=
    ⟨r.observer, r.valid, r.output, r.causal, fun _ h => h⟩
  exact dominates_oneBlock (shared_iff.mp shared).2

/-- **Bounding number.** The index types on which every collection of
individually decodable streams admits one shared reader. -/
theorem shared_size_iff (R ι : Type*) [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    [Archimedean R] :
    (∀ family : ι → WorldStream (ℕ → R), (∀ a, Boxes (family a)) →
      (∀ a, HasDecoder (family a)) → ∃ r : Reader R, ∀ a, r.Works (family a)) ↔
    BoundedFamilies ι := by
  constructor
  · intro share f
    obtain ⟨r, all⟩ := share (fun a => testStream R (f a)) (fun _ => boxes _)
      (fun _ => test_possible R _)
    obtain ⟨g, bound⟩ := r.bound
    exact ⟨g, fun a => bound _ (all a)⟩
  intro bounded family box possible
  choose f works using fun a => (box a).decoder_rate (possible a)
  obtain ⟨g, high⟩ := bounded f
  exact ⟨Reader.ofRate R g, fun a => works a g (high a)⟩

/-- **Dominating number.** The index types large enough to supply
a menu of readers covering every individually decodable stream. -/
theorem menu_size_iff (R ι : Type*) [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    [Archimedean R] :
    (∃ menu : ι → Reader R, ∀ W, Boxes W → HasDecoder W → ∃ a, (menu a).Works W) ↔
    DominatingFamily ι := by
  constructor
  · rintro ⟨menu, all⟩
    choose g bound using fun a => (menu a).bound
    refine ⟨g, fun f => ?_⟩
    obtain ⟨a, good⟩ := all (testStream R f) (boxes _) (test_possible R f)
    exact ⟨a, bound a f good⟩
  rintro ⟨g, covers⟩
  refine ⟨fun a => Reader.ofRate R (g a), fun W box possible => ?_⟩
  obtain ⟨f, works⟩ := box.decoder_rate possible
  obtain ⟨a, high⟩ := covers f
  exact ⟨a, works (g a) high⟩

end Rati.LogicalInduction.Universal.Groups

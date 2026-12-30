/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.UniversalGroupBlindTarget
import Rati.LogicalInduction.UniversalGroupNecessity

/-!
# A learner cannot be independent of the grouping

Each unrestricted dyadic code is a safe target both in the market of
all finite supports and in some market of consecutive finite groups.
Success in the latter transfers to success in the former. A single local
learner working for every grouping would therefore succeed on every code
in the market of all finite supports, contradicting the necessity theorem.
-/

namespace Rati.LogicalInduction.Universal.Groups

open Finset

/-- An infinite set whose every finite subset can be active together
would visit arbitrarily many classes of any partition into finite groups. -/
theorem Grouped.bounded {S : Set (Finset ℕ)} (groups : Grouped S) (A : ℕ → Prop)
    (fits : ∀ F : Finset ℕ, (∀ j ∈ F, A j) → F ∈ S) :
    ∃ m, ∀ j, A j → j < m := by
  by_contra! unbounded
  obtain ⟨block, finite, K, cap⟩ := groups
  choose N bound using finite
  have many (n : ℕ) : ∃ F : Finset ℕ, (∀ j ∈ F, A j) ∧ n ≤ (F.image block).card := by
    induction n with
    | zero => exact ⟨∅, by simp, Nat.zero_le _⟩
    | succ n ih =>
      obtain ⟨F, inside, size⟩ := ih
      obtain ⟨j, aj, late⟩ := unbounded ((F.image block).sup N)
      have miss : block j ∉ F.image block :=
        fun mem => (bound _ j rfl).not_ge ((le_sup (f := N) mem).trans late)
      refine ⟨insert j F, fun k hk => ?_, ?_⟩
      · rcases mem_insert.mp hk with rfl | mem
        · exact aj
        exact inside k mem
      rw [image_insert, card_insert_of_notMem miss]
      exact Nat.succ_le_succ size
  obtain ⟨F, inside, large⟩ := many (K + 1)
  exact (Nat.not_succ_le_self K) (large.trans (cap F (fits F inside)))

theorem not_grouped_univ : ¬ Grouped Set.univ := by
  intro groups
  obtain ⟨m, bound⟩ := groups.bounded (fun _ => True) (fun _ _ => Set.mem_univ _)
  exact (bound m trivial).false

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R] [Archimedean R]
  {L : (ℕ → R) → Market ℕ R}

/-- Enlarging the set of worlds weakens both the variation tests
and the accuracy tests. Depth comes from the target in the larger
market, so this transfer needs safety there for the target itself. -/
theorem enlarge {W V : WorldStream (ℕ → R)} {P Q : Market ℕ R}
    (live : ∀ i, (W.atDay i).Nonempty) (sub : ∀ i, W.atDay i ⊆ V.atDay i)
    (target : IsLogicalInductorStream V eval Set.univ P)
    (safe : IsLogicalInductorStream W eval Set.univ Q) (near : Approaches W eval P Q) :
    IsLogicalInductorStream V eval Set.univ Q ∧ Approaches V eval P Q := by
  have close : Approaches V eval P Q := by
    intro ε pos
    obtain ⟨m, bound⟩ := near ε pos
    exact ⟨m, fun i hi q d hd width => bound i hi q d hd (width.mono (sub i))⟩
  obtain ⟨cap, ⟨a, K, one, deep⟩, _⟩ := unrestricted_iff.mp target
  obtain ⟨b, _, later⟩ := close.depth (zero_le_one.trans one) deep (lt_add_one K)
  obtain ⟨m, B, var⟩ := variation_of_li safe
  refine ⟨unrestricted_iff.mpr ⟨cap, ⟨b, K + 1, by linarith, later⟩, m, B, ?_⟩, close⟩
  exact fun n hn _ H width =>
    var n hn (live n) H fun i hi => (width i hi).mono (sub i)

/-- The failure on the full family is witnessed by one dyadic code. -/
theorem code_failure (loc : Local L) :
    ∃ x : Coding.Code Set.univ,
      ¬ (IsLogicalInductorStream (stream R Set.univ) eval Set.univ (L (Coding.price R x)) ∧
        Approaches (stream R Set.univ) eval (fun _ => Coding.price R x)
          (L (Coding.price R x))) := by
  by_contra all
  have full : Full Set.univ := fun _ => Set.mem_univ _
  exact not_grouped_univ (grouped_of_codes (W := stream R Set.univ) ⟨_, full 0⟩
    (live full) (coordinate _) loc fun x => not_not.mp fun bad => all ⟨x, bad⟩)

/-- For each fixed local learner, some partition and some small
vanishing target on it defeat either safety or uniform accuracy. -/
theorem blind_counterexample (loc : Local L) :
    ∃ (block : ℕ → ℕ) (p : ℕ → R), Monotone block ∧
      (∀ b, ∃ m, ∀ j, block j = b → j < m) ∧ (∀ j, |p j| ≤ 1 / 2) ∧
      (∀ ε : R, 0 < ε → ∃ m, ∀ j ≥ m, |p j| ≤ ε) ∧
      IsLogicalInductorStream (stream R (oneBlock block)) eval Set.univ (fun _ => p) ∧
      ¬ (IsLogicalInductorStream (stream R (oneBlock block)) eval Set.univ (L p) ∧
        Approaches (stream R (oneBlock block)) eval (fun _ => p) (L p)) := by
  obtain ⟨x, bad⟩ := code_failure loc
  obtain ⟨block, mono, finite, safe⟩ := Coding.safe_oneBlock (R := R) x
  have sub (i : ℕ) :
      (stream R (oneBlock block)).atDay i ⊆ (stream R Set.univ).atDay i := by
    rintro w ⟨cube, F, _, off⟩
    exact ⟨cube, F, Set.mem_univ _, off⟩
  refine ⟨block, Coding.price R x, mono, finite, Coding.price_small x,
    Coding.price_vanishes x, safe, fun success => bad ?_⟩
  exact enlarge (live (full_oneBlock _)) sub (Coding.safe (fun _ => Set.mem_univ _) x)
    success.1 success.2

/-- Failure already occurs when groups are consecutive and each
possible world is supported inside just one group. -/
theorem blind_failure (loc : Local L) :
    ∃ block : ℕ → ℕ, Monotone block ∧ (∀ b, ∃ m, ∀ j, block j = b → j < m) ∧
      ¬ Learns (oneBlock block) L := by
  obtain ⟨block, p, mono, finite, _, _, safe, bad⟩ := blind_counterexample loc
  exact ⟨block, mono, finite, fun learn => bad (learn p safe)⟩

/-- There is no choice of local learner that works for all full,
groupable support families. -/
theorem no_blind_learner (loc : Local L) :
    ¬ ∀ S, Full S → Grouped S → Learns S L := by
  obtain ⟨block, _, finite, bad⟩ := blind_failure loc
  exact fun all => bad (all _ (full_oneBlock block) (grouped_oneBlock finite))

end Rati.LogicalInduction.Universal.Groups

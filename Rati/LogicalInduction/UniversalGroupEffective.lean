/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.UniversalGroupCompile
import Rati.LogicalInduction.UniversalGroupInference
import Rati.LogicalInduction.UniversalGroupTotal
import Rati.LogicalInduction.UniversalGroupTestWait

/-!
# Effective reconstruction of rational markets

Suppose the exclusions on finite supports can be enumerated. A learner
on truthful constant inputs exists exactly when the support law is
nonempty and admits a computable grouping schedule. Necessity even
produces a monotone schedule. For sufficiency one fixed noisy scan
works, with total programs on all well-formed histories.
-/

namespace Rati.LogicalInduction.Universal.Groups

open Nat.Partrec (Code)
open Finset

/-- A computable deadline for each coordinate. What counts is the
number of different deadlines present on a single support. -/
def EffectiveGrouping (S : Set (Finset ℕ)) : Prop :=
  ∃ b : ℕ → ℕ, Computable b ∧ (∀ j, j < b j) ∧ ∃ K : ℕ, ∀ F ∈ S, (F.image b).card ≤ K

/-- Finite negative evidence can be enumerated. -/
def Exclusions (S : Set (Finset ℕ)) : Prop :=
  REPred fun xs : List ℕ => ¬ Allowed S xs.toFinset

variable {S : Set (Finset ℕ)} {W : WorldStream (ℕ → ℚ)} {ask publish : Code}

theorem EffectiveGrouping.of_bounded_size {K : ℕ} (bound : ∀ F ∈ S, F.card ≤ K) :
    EffectiveGrouping S :=
  ⟨Nat.succ, Computable.succ, Nat.lt_succ_self, K, fun F mem => card_image_le.trans (bound F mem)⟩

theorem EffectiveGrouping.grouped (h : EffectiveGrouping S) : Grouped S := by
  obtain ⟨b, _, late, bound⟩ := h
  exact ⟨b, fun a => ⟨a, fun j hj => (late j).trans_eq hj⟩, bound⟩

namespace Program

/-- Adaptive programs required to work only on truthful constant inputs. -/
def Effective (S : Set (Finset ℕ)) : Prop := ∃ ask publish, Succeeds S ask publish

/-- Fixed coordinate questions, a monotone computable publication schedule,
total programs and a guarantee for moving targets with noisy observations. -/
def Scan (W : WorldStream (ℕ → ℚ)) : Prop :=
  ∃ (b : ℕ → ℕ) (ask publish : Code), Computable b ∧ Monotone b ∧ (∀ j, j < b j) ∧
    Implements ask publish (Refresh.coordinates ℚ) (decode b) ∧
    (Refresh.coordinates ℚ).Decodes W eval (decode b)

theorem Scan.succeeds (h : Scan W) : ∃ ask publish, SucceedsOn W ask publish := by
  obtain ⟨_, ask, publish, _, _, _, impl, dec⟩ := h
  exact ⟨ask, publish, impl.succeedsOn (Refresh.valid ℚ) dec⟩

/-- Any persistent sublaw with enumerable exclusions must admit an
effective schedule. No oracle for the original evidence stream is used
by the waiting program. -/
theorem SucceedsOn.grouping (success : SucceedsOn W ask publish) (boxes : Boxes W)
    (base : S.Nonempty) (kept : ∀ i, (stream ℚ S).atDay i ⊆ W.atDay i)
    (enum : Exclusions S) : EffectiveGrouping S := by
  obtain ⟨a, c, pass, wait⟩ := wait_of_success_on success boxes base kept
  obtain ⟨g, comp, rate⟩ := wait.bound enum
  exact ⟨_, release_computable (comp.comp Computable.succ), release_late _,
    Trial.Rate.overlap rate pass⟩

theorem Effective.necessary (h : Effective S) (enum : Exclusions S) :
    S.Nonempty ∧ EffectiveGrouping S := by
  obtain ⟨ask, publish, success⟩ := h
  have base := (constants_iff.mp
    ⟨_, local_of_probe (oracle ask) (causal publish), simulated success⟩).1
  exact ⟨base, success.grouping (boxes S) base (fun _ => Set.Subset.rfl) enum⟩

end Program

theorem EffectiveGrouping.scan (group : EffectiveGrouping S) (base : S.Nonempty) :
    Program.Scan (stream ℚ S) := by
  obtain ⟨b, comp, late, K, overlap⟩ := group
  obtain ⟨L, bound⟩ := release_overlap (g := b) late ⟨0, fun _ _ => le_rfl⟩
  have eff := release_computable comp
  obtain ⟨ask, publish, impl⟩ := Program.compile eff (release_late b)
  exact ⟨_, ask, publish, eff, release_mono b, release_late b, impl,
    decodes base (release_late b) (K := L + 2 * K)
      fun F mem => (bound F).trans (by gcongr; exact overlap F mem)⟩

namespace Program

/-- **Effective reconstruction criterion.** An equivalence of existence
statements. Extracting a schedule uses a finite trial whose existence
was proved by a category argument. -/
theorem effective_iff (enum : Exclusions S) :
    Effective S ↔ S.Nonempty ∧ EffectiveGrouping S :=
  ⟨fun h => h.necessary enum, fun ⟨base, group⟩ => (group.scan base).succeeds⟩

theorem scan_iff (enum : Exclusions S) :
    Scan (stream ℚ S) ↔ Effective S :=
  ⟨fun h => h.succeeds, fun h =>
    ((h.necessary enum).2.scan (h.necessary enum).1)⟩

end Program

end Rati.LogicalInduction.Universal.Groups

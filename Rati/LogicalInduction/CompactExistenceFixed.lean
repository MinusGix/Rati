/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.CompactExistencePaths

/-!
# Finitely many admissible markets

If there are only finitely many paths, searching for a market adds
no expressive power to one unrestricted trader or to a countable
family. The lower bounds ignore which market is chosen.
-/

namespace Rati.LogicalInduction.Compact

open Finset

namespace Existence

open Profile (Bits Path Strategy quote tape)
open OpenFrontier Universal.Effective

variable {I : Type*} {T : Family I} {D : Prices}
  {u v : Bits} {P Q : Path} {i n j k : ℕ} {L : Bits → List ℕ → Prop}
variable {S : Set Bits} {a : ℕ → ℕ}

theorem single_union {A : I → Set Bits} [Finite I] (h : ∀ i, Profile.Single (A i)) :
    Profile.Single {u | ∃ i, u ∈ A i} := by
  classical
  let := Fintype.ofFinite I
  unfold Profile.Single at h
  choose B C b c law using h
  refine ⟨_, {u | ∀ i, u ∈ C i}, Profile.fsigma_any b, ?_, fun u => ?_⟩
  · simpa using Profile.fsigma_all c univ
  simpa only [Set.mem_ofPred_eq, not_forall, exists_or] using
    (exists_congr fun i => law i u)

theorem fixed_one (live : Live D) (few : (Many D).Finite) (thin : FiniteMenus D) :
    Profile.Single S ↔
      ∃ T : Family Unit, Local T ∧ Timely T ∧ region T D = S := by
  constructor
  · obtain ⟨P, legal⟩ := live
    rintro ⟨B, C, b, c, law⟩
    obtain ⟨f, pf, ok⟩ := b.schedule
    obtain ⟨g, pg, yes⟩ := c.schedule
    let F (u : Bits) (_ : Unit) (_ : Path) := f u
    let G (u : Bits) (_ : Unit) (_ : Path) := g u
    have a : Read F := fun _ j => (pf.read j).comp (u := parameter) param_reads
    have d : Read G := fun _ j => (pg.read j).comp (u := parameter) param_reads
    refine ⟨_, a.wager d, Early.wager (fun _ _ _ _ _ _ => rfl) (fun _ _ _ _ _ _ => rfl), ?_⟩
    ext u
    rw [law, ok, yes]
    constructor
    · rintro ⟨Q, _, safe⟩
      exact wager_iff.mp safe ()
    exact fun hit => ⟨P, legal, wager_iff.mpr fun _ => hit⟩
  rintro ⟨T, h, _, rfl⟩
  let := finite_paths few thin
  rw [path_union]
  exact single_union fun P => h.at_one P.val

theorem fixed_family (live : Live D) (few : (Many D).Finite) (thin : FiniteMenus D) :
    Profile.PiThree S ↔
      ∃ T : Family ℕ, Local T ∧ Timely T ∧ Funded T ∧ region T D = S := by
  constructor
  · obtain ⟨P, legal⟩ := live
    rintro ⟨A, good, law⟩
    choose f past ok using fun i => (good i).schedule
    let F (u : Bits) (i : ℕ) (_ : Path) := f i u
    have read : Read F := fun i j => ((past i).read j).comp (u := parameter) param_reads
    have time : Early F := fun _ _ _ _ _ _ => rfl
    refine ⟨_, read.locality, time.causal, bet_funded _, ?_⟩
    ext u
    rw [law]
    constructor
    · rintro ⟨Q, _, safe⟩
      exact fun i => (ok i _).mpr (bet_iff.mp safe i)
    exact fun hit => ⟨P, legal, bet_iff.mpr fun i => (ok i _).mp (hit i)⟩
  rintro ⟨T, h, _, _, rfl⟩
  let := finite_paths few thin
  rw [path_union]
  exact Profile.PiThree.some_mem fun P => h.at_many P.val

end Existence

end Rati.LogicalInduction.Compact

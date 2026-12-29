/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.UniversalGroupWait
import Rati.LogicalInduction.UniversalGroupChallenge
import Rati.LogicalInduction.UniversalGroupBlindTarget

/-!
# A computable support law defeating effective waits

The same labeling defeats all programs, all starts and all finite
variation caps. Choose the quota only after the cap is given. Every
list built by the assigned row lies inside a single allowed support.
-/

namespace Rati.LogicalInduction.Universal.Groups.Trial

open Finset
open Nat.Partrec (Code)
open Encodable (encode)

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
  {S : Set (Finset ℕ)} {D : (ℕ → R) → Market ℕ R} {a : Trial}
  {i j n k t : ℕ} {F G : Finset ℕ} {xs : List ℕ}

private theorem fits_label {b : ℕ → ℕ} (same : ∀ j ∈ xs, b j = k) :
    Allowed (oneBlock b) xs.toFinset := by
  have sub : xs.toFinset.image b ⊆ {k} := by
    intro t ht
    obtain ⟨j, hj, rfl⟩ := mem_image.mp ht
    exact mem_singleton.mpr (same j (List.mem_toFinset.mp hj))
  exact ⟨_, (card_le_card sub).trans_eq (card_singleton _), Subset.rfl⟩

/-- A single finite test defeats the proposed waiting program. -/
theorem no_wait [Archimedean R]
    (pass : ∀ F, Allowed (oneBlock Challenge.label) F → a.Pass D F)
    (c : Code) : ¬ a.Waits D (oneBlock Challenge.label) c := by
  intro wait
  obtain ⟨r, high⟩ := Archimedean.arch ((a.cap : R) + 1)
    (div_pos (Coding.mass_pos R a.steps) (by norm_num : (0 : R) < 4))
  rw [nsmul_eq_mul] at high
  obtain ⟨label, fill⟩ := Challenge.realize c r
  have step (xs : List ℕ) (_ : xs.length < r)
      (same : ∀ j ∈ xs, Challenge.label j = label) (paid : a.Charged D xs) :
      ∃ n ∈ c.eval (encode xs), ∀ j ≥ n, Challenge.label j = label → a.Charged D (j :: xs) := by
    obtain ⟨n, out, _, done⟩ := wait xs (fits_label same)
    exact ⟨n, out, fun _ later _ => paid.extend done later⟩
  obtain ⟨xs, size, same, F, sub, cost⟩ := fill _ (charged_nil a D) step
  obtain ⟨n, _, i, ready⟩ := wait xs (fits_label same)
  obtain ⟨f, low⟩ := cost i n ready
  obtain ⟨G, mem, incl⟩ := fits_label same
  have bound := low.trans ((pass F ⟨G, mem, sub.trans incl⟩).2 i ready.started f)
  rw [size] at bound
  exact (lt_add_one _).not_ge (high.trans bound)

end Rati.LogicalInduction.Universal.Groups.Trial

/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.UniversalLookahead

/-!
# Exactly when arbitrary sufficiently late samples work

A sampling rule specifies one horizon per quote date. At each horizon
the choice of a live world is completely free. Uniform resolution
at each starting date is necessary even to ensure bounded variation
for every such sequence. Add persistence and local finite upside to
obtain safety. Mere existence of a market then needs no assumption
on the cardinality of the claim language.
-/

namespace Rati.LogicalInduction.Universal

open Finset

variable {Φ World R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
  {W : WorldStream World} {eval : World → Φ → R} {P Q : Market Φ R}
  {K B V d : R} {L m n t : ℕ} {T : Trader Φ R}


variable {f : ℕ → ℕ} [Archimedean R]

/-- If directions of disagreement can be found however late we look,
take pairs of samples on consecutive quote dates. -/
theorem samples_resolve (all : ∀ P, Samples W eval f P → FiniteVariation W eval P) :
    UniformlyResolves W eval := by
  by_contra fail
  unfold UniformlyResolves Spread at fail
  push Not at fail
  obtain ⟨m, ε, pos, miss⟩ := fail
  let t (i : ℕ) := max m (max (f (2*i)) (f (2*i+1)))
  choose q wide x hx y hy apart using fun i => miss (t i) (le_max_left ..)
  let z (i : ℕ) := if i % 2 = 0 then y (i/2) else x (i/2)
  have even (i : ℕ) : z (2*i) = y i := by
    simp [z, show (2*i) % 2 = 0 by omega, show (2*i)/2 = i by omega]
  have odd (i : ℕ) : z (2*i+1) = x i := by
    simp [z, show (2*i+1) % 2 = 1 by omega, show (2*i+1)/2 = i by omega]
  have hz (i) : z i ∈ W.atDay (f i) := by
    by_cases eq : i = 2 * (i/2)
    · rw [eq, even]
      exact W.anti ((le_max_left ..).trans (le_max_right ..)) (hy _)
    rw [show i = 2 * (i/2) + 1 by omega, odd]
    exact W.anti ((le_max_right ..).trans (le_max_right ..)) (hx _)
  let P : Market Φ R := fun i => eval (z i)
  obtain ⟨i, late, var⟩ := (all P fun j => ⟨z j, hz j, rfl⟩).small m pos
  have hi : i ≤ 2*i := by omega
  have live : (W.atDay (2*i+1)).Nonempty := by
    obtain ⟨_, _, w, hw, _⟩ := miss _ (show m ≤ 2*i+1 by omega)
    exact ⟨w, hw⟩
  have unit : Spread (W.atDay (2*i)) eval (q i) 1 :=
    fun a ha b hb => wide i a (W.anti (late.trans hi) ha) b (W.anti (late.trans hi) hb)
  have close := (var.later hi).distance (Nat.le_succ _) live zero_lt_one unit
  simp only [P, odd, even, one_mul] at close
  exact (apart i).not_ge (abs_le.mp close).2

theorem samples_iff (W : WorldStream World) (eval : World → Φ → R) :
    (∃ f, ∀ P, Samples W eval f P → FiniteVariation W eval P) ↔
      UniformlyResolves W eval := by
  refine ⟨fun ⟨_, ok⟩ => samples_resolve ok, fun h => ?_⟩
  obtain ⟨f, rule⟩ := h.horizon (e := fun i => (1 / 2 : R) ^ (i+1)) (fun _ => by positivity)
  exact ⟨f, fun _ => rule.variation half_cost⟩

theorem safe_samples_iff (live : ∀ i, (W.atDay i).Nonempty) :
    (∃ f, ∀ P, Samples W eval f P → IsLogicalInductorStream W eval Set.univ P) ↔
      UniformlyResolves W eval ∧ (∀ n, FiniteUpside (W.atDay n) eval Set.univ) ∧
        Persists W eval := by
  constructor
  · rintro ⟨f, safe⟩
    obtain ⟨P, sample⟩ := samples_exist live eval f
    exact ⟨samples_resolve (f := f) fun _ h => variation_of_li (safe _ h),
      (unrestricted_iff.mp (safe P sample)).1, persists_of_safe (safe P sample)⟩
  rintro ⟨all, cap, keep⟩
  obtain ⟨f, rule⟩ := all.horizon (e := fun i => (1 / 2 : R) ^ (i+1)) (fun _ => by positivity)
  exact ⟨f, fun _ => rule.safe half_cost all.resolves cap keep⟩

theorem UniformlyResolves.exists_iff (all : UniformlyResolves W eval)
    (live : ∀ i, (W.atDay i).Nonempty) :
    (∃ P, IsLogicalInductorStream W eval Set.univ P) ↔
      (∀ n, FiniteUpside (W.atDay n) eval Set.univ) ∧ Persists W eval := by
  refine ⟨fun ⟨_, safe⟩ => ⟨(unrestricted_iff.mp safe).1, persists_of_safe safe⟩, fun ok => ?_⟩
  obtain ⟨f, works⟩ := (safe_samples_iff live).mpr ⟨all, ok⟩
  obtain ⟨P, sample⟩ := samples_exist live eval f
  exact ⟨P, works P sample⟩

end Rati.LogicalInduction.Universal

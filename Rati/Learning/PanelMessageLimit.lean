/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Learning.PanelLimits

/-!
# Total communication must diverge for an infinite target range

At a fixed precision, a central collector needs at least one
possible message per pairwise separated target. No independence
between individual messages is assumed. The encoder can inspect
the whole panel at once.
-/

noncomputable section
namespace Rati.Learning.Panel
open Filter Set Classification
open scoped Topology

variable {Θ D : Type*} {E : ℕ → Type*} [∀ n, Fintype (E n)] [∀ n, DecidableEq (E n)]
    {P : Design Θ E} {F : Θ → D} [MetricSpace D] {n N : ℕ → ℕ}
    {M : ℕ → Type*} [∀ i, Fintype (M i)]
    {encode : ∀ i, (Fin (N i) → E (n i)) → M i} {decode : ∀ i, M i → D}

omit [∀ i, Fintype (M i)] in
theorem Consistent.represent
    (h : Consistent P F (fun i w => decode i (encode i w))) {ε : ℝ} (hε : 0 < ε)
    {y : D} (hy : y ∈ range F) : ∀ᶠ i in atTop, ∃ m, dist (decode i m) y < ε := by
  obtain ⟨x, rfl⟩ := hy
  filter_upwards [(h x ε hε).eventually_lt_const zero_lt_one] with i e
  by_contra! g
  apply e.not_ge
  unfold error ProbDist.chance
  simp only [ite_eq_left (g _), ProbDist.expect_const, le_refl]

theorem packing_radius (S : Finset D) :
    ∃ ε > (0 : ℝ), ∀ x y : S, x ≠ y → 2 * ε < dist x.val y.val := by
  have sep : ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ x y : S, x ≠ y → 2 * ε < dist x.val y.val := by
    refine eventually_all.mpr fun x => eventually_all.mpr fun y => ?_
    by_cases e : x = y
    · exact Eventually.of_forall fun _ ne => (ne e).elim
    have p := dist_pos.mpr (show x.val ≠ y.val from fun a => e (Subtype.ext a))
    filter_upwards [mem_nhdsWithin_of_mem_nhds (eventually_lt_nhds (half_pos p))] with ε he _
    linarith
  obtain ⟨ε, hε, e⟩ := (eventually_mem_nhdsWithin.and sep).exists
  exact ⟨ε, hε, e⟩

theorem Consistent.packing
    (h : Consistent P F (fun i w => decode i (encode i w)))
    {S : Finset D} (hs : (S : Set D) ⊆ range F) :
    ∀ᶠ i in atTop, S.card ≤ Fintype.card (M i) := by
  obtain ⟨ε, hε, e⟩ := packing_radius S
  have g : ∀ᶠ i in atTop, ∀ x : S, ∃ m, dist (decode i m) x.val < ε :=
    eventually_all.mpr fun x => h.represent hε (hs x.property)
  filter_upwards [g] with i hi
  choose m hm using hi
  rw [← Fintype.card_coe]
  apply Fintype.card_le_of_injective m
  intro x y a
  by_contra ne
  have t := hm x
  rw [a, dist_comm] at t
  linarith only [dist_triangle x.val (decode i (m y)) y.val, t, hm y, e x y ne]

theorem Consistent.messages_grow
    (h : Consistent P F (fun i w => decode i (encode i w))) (a : (range F).Infinite) :
    Tendsto (fun i => Fintype.card (M i)) atTop atTop := by
  refine tendsto_atTop.mpr fun k => ?_
  obtain ⟨S, p, e⟩ := a.exists_subset_card_eq k
  rw [← e]
  exact h.packing p

theorem Consistent.bits_grow {B : ℕ → ℕ}
    {send : ∀ i, (Fin (N i) → E (n i)) → (Fin (B i) → Bool)}
    {receive : ∀ i, (Fin (B i) → Bool) → D}
    (h : Consistent P F (fun i w => receive i (send i w))) (a : (range F).Infinite) :
    Tendsto B atTop atTop := by
  refine tendsto_atTop.mpr fun k => ?_
  filter_upwards [(h.messages_grow a).eventually (eventually_ge_atTop (2 ^ k))] with i hi
  simp only [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool] at hi
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hi

end Rati.Learning.Panel

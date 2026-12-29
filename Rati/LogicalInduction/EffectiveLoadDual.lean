/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.EffectiveLoadCover
import Rati.LogicalInduction.EffectiveLoadMixture

/-!
# Countable covers and uniform tails

A countable sequence of finite mixtures covers all purchases when each
coordinate is covered by some finite prefix. Its total weight can be
bounded by any strict upper bound on feasible packing values, provided
all feasible positions have uniformly cheap tails. Conversely, any
finite-total cover ensures uniform tails because its early rows expire.
All statements use only finite rational sums.
-/

namespace Rati.LogicalInduction.Universal.Effective.Load

open Finset

variable {World : Type*} {W : WorldStream World} {pay : World → ℕ → ℚ}
  {a x : ℕ → ℚ} {z : ℕ → Mixture W} {B H : ℚ}

/-- Every coordinate has a finite witnessing prefix, with no common
deadline required. -/
def Covers (W : WorldStream World) (pay : World → ℕ → ℚ) (a : ℕ → ℚ)
    (z : ℕ → Mixture W) : Prop :=
  ∀ i, ∃ N, a i ≤ ∑ j ∈ range N, (z j).sum i (fun w => 1 - pay w i)

namespace Mixture

variable (m : Mixture W)

theorem loss_eq (pay : World → ℕ → ℚ) (i : ℕ) :
    m.sum i (fun w => 1 - pay w i) = ∑ j, m.weight * row pay (m.rows j) i := by
  exact sum_congr rfl fun j _ => by simp [coeff, row, ite_mul, mul_ite]

theorem loss_nn (h : OpenDays W pay) (i : ℕ) :
    0 ≤ m.sum i (fun w => 1 - pay w i) :=
  m.nonneg fun _ hw => (h.loss hw le_rfl).1

theorem bounds (h : OpenDays W pay) (hx : Feasible W pay x) (S : Finset ℕ) :
    ∑ i ∈ S, x i * m.sum i (fun w => 1 - pay w i) ≤ m.total := by
  let c : Cover W pay S (fun i => m.sum i (fun w => 1 - pay w i)) :=
    ⟨m.size, m.rows, m.live, m.weight, m.nn, fun i _ => (m.loss_eq pay i).le⟩
  exact c.bounds h hx

theorem expires : ∃ n, ∀ i ≥ n, ∀ f : World → ℚ, m.sum i f = 0 := by
  refine ⟨univ.sup (fun j => (m.rows j).1) + 1, fun i hi f => ?_⟩
  apply sum_eq_zero
  intro j _
  have past : (m.rows j).1 < i :=
    lt_of_lt_of_le (Nat.lt_succ_of_le (le_sup (f := fun k => (m.rows k).1) (mem_univ j))) hi
  simp [coeff, past.not_ge]

end Mixture

namespace Covers

/-- After any expired prefix, one finite partial sum of the remaining
weights suffices for any finite group of purchases. -/
private theorem test (cover : Covers W pay a z) (h : OpenDays W pay)
    (hx : Feasible W pay x) (S : Finset ℕ) (k : ℕ)
    (expired : ∀ i ∈ S, ∀ j < k, (z j).sum i (fun w => 1 - pay w i) = 0)
    (cap : ∀ N ≥ k, ∑ j ∈ Ico k N, (z j).total ≤ B) :
    ∑ i ∈ S, x i * a i ≤ B := by
  choose finish full using cover
  let N := max k (S.sup finish)
  have kn : k ≤ N := le_max_left _ _
  have enough (i : ℕ) (hi : i ∈ S) :
      a i ≤ ∑ j ∈ Ico k N, (z j).sum i (fun w => 1 - pay w i) := by
    have early : ∑ j ∈ range k, (z j).sum i (fun w => 1 - pay w i) = 0 :=
      sum_eq_zero fun j hj => expired i hi j (mem_range.mp hj)
    rw [← zero_add (∑ j ∈ Ico k N, _), ← early, sum_range_add_sum_Ico _ kn]
    have le : finish i ≤ N := (le_sup hi).trans (le_max_right _ _)
    exact (full i).trans (sum_le_sum_of_subset_of_nonneg (range_mono le)
      fun j _ _ => (z j).loss_nn h i)
  calc
    _ ≤ ∑ i ∈ S, x i * ∑ j ∈ Ico k N, (z j).sum i (fun w => 1 - pay w i) :=
      sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (enough i hi) (hx.1 i)
    _ ≤ ∑ j ∈ Ico k N, (z j).total := by
      simp_rw [mul_sum]
      rw [sum_comm]
      exact sum_le_sum fun j _ => (z j).bounds h hx S
    _ ≤ _ := cap N kn

theorem bounds (cover : Covers W pay a z) (h : OpenDays W pay)
    (paid : ∀ N, ∑ j ∈ range N, (z j).total ≤ B)
    (hx : Feasible W pay x) (S : Finset ℕ) : ∑ i ∈ S, x i * a i ≤ B :=
  cover.test h hx S 0 (fun _ _ j hj => (Nat.not_lt_zero j hj).elim)
    (fun N _ => by simpa using paid N)

/-- A finite initial batch expires by one common date. The remaining
weight then controls every feasible continuation. -/
theorem tails (cover : Covers W pay a z) (h : OpenDays W pay) (nn : ∀ i, 0 ≤ a i)
    (paid : ∀ N, ∑ j ∈ range N, (z j).total ≤ B) : Tails W pay a := by
  refine ⟨⟨nn, B, fun _ hx n => cover.bounds h paid hx (range n)⟩, ?_⟩
  intro m ε pos
  obtain ⟨k, _, cap⟩ := quiet_tail (fun j => (z j).total_nn) paid 0 pos
  choose last gone using fun j => (z j).expires
  let n := max m ((range k).sup last)
  refine ⟨n, le_max_left _ _, fun _ hx t _ => cover.test h hx (Ico n t) k ?_ (cap k le_rfl)⟩
  intro i hi j hj
  have le : last j ≤ n := (le_sup (mem_range.mpr hj)).trans (le_max_right _ _)
  exact gone j i (le.trans (mem_Ico.mp hi).1) _

end Covers

/-- Geometric interval budgets can start at any prescribed positive scale. -/
theorem Tails.intervals (tails : Tails W pay a) (h : OpenDays W pay) {c : ℚ} (pos : 0 < c) :
    ∃ D : ℕ → ℕ, StrictMono D ∧ ∀ k, ∃ z : Cover W pay (Ico (D k) (D (k + 1))) a,
      z.total = c * (1 / 2 : ℚ) ^ k := by
  let e (k : ℕ) := c * (1 / 2 : ℚ) ^ k
  have ep (k) : 0 < e k := mul_pos pos (by positivity)
  choose next le small using fun k m => tails.2 m (half_pos (ep k))
  let d : ℕ → ℕ := Nat.rec 0 (fun k n => next k (n + 1))
  have inc : StrictMono d := strictMono_nat_of_lt_succ fun k => le k (d k + 1)
  let D (k : ℕ) := d (k + 1)
  have strict : StrictMono D := fun _ _ lt => inc (Nat.succ_lt_succ lt)
  refine ⟨D, strict, fun k => ?_⟩
  apply (finite_duality (B := e k / 2) h).mp _ _ (half_lt_self (ep k))
  exact fun x hx => small k (d k + 1) x hx (D (k + 1)) (strict (Nat.lt_succ_self k)).le

private theorem enough {S : Finset ℕ} (c : Cover W pay S a) {i : ℕ} (hi : i ∈ S) :
    a i ≤ c.mixture.sum i (fun w => 1 - pay w i) := by
  rw [Mixture.loss_eq]
  exact c.covers i hi

/-- Spend part of the slack on the first finite prefix. The rest pays
for a geometrically decreasing sequence of tail covers. -/
theorem Tails.countable_cover (tails : Tails W pay a) (h : OpenDays W pay)
    (cap : ∀ x, Feasible W pay x → ∀ n, ∑ i ∈ range n, x i * a i ≤ B)
    (slack : B < H) :
    ∃ z : ℕ → Mixture W, (∀ N, ∑ j ∈ range N, (z j).total ≤ H) ∧ Covers W pay a z := by
  obtain ⟨P, bp, ph⟩ := exists_between slack
  let c := (H - P) / 2
  have pos : 0 < c := half_pos (sub_pos.mpr ph)
  obtain ⟨D, inc, blocks⟩ := tails.intervals h pos
  choose t wt using blocks
  obtain ⟨p, wp⟩ := (finite_duality (S := range (D 0)) (a := a) h).mp
    (fun x hx => cap x hx (D 0)) P bp
  let b : ℕ → Mixture W := fun k => Nat.casesOn k p.mixture (fun j => (t j).mixture)
  have head : (b 0).total = P := wp
  have next (k : ℕ) : (b (k + 1)).total = c * Moving.Gate.mesh k := wt k
  refine ⟨b, ?_, ?_⟩
  · rintro (_ | n)
    · simpa using (b 0).total_nn.trans (head.trans_le ph.le)
    rw [sum_range_succ', head]
    simp_rw [next, ← mul_sum]
    have small : ∑ j ∈ range n, Moving.Gate.mesh j ≤ 2 := by
      linarith only [Moving.Gate.mesh_sum n, Moving.Gate.mesh_pos n]
    exact (add_le_add_left (mul_le_mul_of_nonneg_left small pos.le) P).trans_eq (by
      unfold c
      ring)
  intro i
  have hit (k : ℕ) (lt : i < D k) :
      ∃ j, a i ≤ (b j).sum i (fun w => 1 - pay w i) := by
    induction k with
    | zero => exact ⟨0, enough p (mem_range.mpr lt)⟩
    | succ k ih =>
      rcases lt_or_ge i (D k) with early | late
      · exact ih early
      exact ⟨k + 1, enough (t k) (mem_Ico.mpr ⟨late, lt⟩)⟩
  obtain ⟨j, full⟩ := hit (i + 1) ((Nat.lt_succ_self i).trans_le (inc.id_le _))
  exact ⟨j + 1, full.trans (single_le_sum
    (f := fun k => (b k).sum i (fun w => 1 - pay w i))
    (fun k _ => (b k).loss_nn h i) (mem_range.mpr (Nat.lt_succ_self _)))⟩

/-- The same sharp packing bound governs countable covers under uniform
tail control. Each finite witness may use its own cutoff. -/
theorem countable_duality (h : OpenDays W pay) (nn : ∀ i, 0 ≤ a i) :
    (Tails W pay a ∧ ∀ x, Feasible W pay x → ∀ n, ∑ i ∈ range n, x i * a i ≤ B) ↔
    ∀ H : ℚ, B < H → ∃ z : ℕ → Mixture W,
      (∀ N, ∑ j ∈ range N, (z j).total ≤ H) ∧ Covers W pay a z := by
  constructor
  · exact fun ⟨tails, cap⟩ _ slack => tails.countable_cover h cap slack
  intro all
  constructor
  · obtain ⟨z, paid, cover⟩ := all (B + 1) (lt_add_one _)
    exact cover.tails h nn paid
  intro x hx n
  by_contra! large
  obtain ⟨H, slack, small⟩ := exists_between large
  obtain ⟨z, paid, cover⟩ := all H slack
  exact small.not_ge (cover.bounds h paid hx (range n))

/-- A single finite-total cover is equivalent to uniform tails.
No settlement or convergence in a complete price field is needed. -/
theorem tails_iff_cover (h : OpenDays W pay) (nn : ∀ i, 0 ≤ a i) :
    Tails W pay a ↔ ∃ z : ℕ → Mixture W,
      FiniteCost (fun j => (z j).total) ∧ Covers W pay a z := by
  constructor
  · intro tails
    obtain ⟨B, cap⟩ := tails.1.2
    obtain ⟨z, paid, cover⟩ := tails.countable_cover h cap (lt_add_one B)
    exact ⟨z, ⟨fun j => (z j).total_nn, B + 1, paid⟩, cover⟩
  rintro ⟨z, ⟨_, _, paid⟩, cover⟩
  exact cover.tails h nn paid

end Rati.LogicalInduction.Universal.Effective.Load

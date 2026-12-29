/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.BooleanFrontierDimension
import Rati.LogicalInduction.UniversalExistence

/-!
# Uniform depth on infinite sets of rational profiles

Every finite-dimensional space of rational payoffs admits a constant
price safe against all schedules on a static set of worlds, provided the
claims are countable and every payoff bounded below is bounded above.
We can approach the dimension bound as closely as desired. We give a
one-claim example where rational prices cannot attain that bound.
-/

namespace Rati.LogicalInduction.BooleanFrontier.Dual

open Universal (Centered Balanced balanced_of_finite_quotes Ticket centered_floor_iff FiniteUpside)

variable {H Φ : Type} {s : Set H} {v : H → Φ → ℚ} {K δ : ℚ}

/-- The finite sets used to test portfolios may be enlarged before
choosing their centers. Every chosen winner must be retained. -/
theorem balanced_of_samples (pos : 0 < K + 1)
    (fit : ∀ t : Finset H, t.Nonempty → ↑t ⊆ s →
      ∃ u : Set H, ↑t ⊆ u ∧ u ⊆ s ∧ ∃ p, Centered u v p K) :
    Balanced (.const s) v 0 (K + 1) := by
  classical
  apply balanced_of_finite_quotes
  intro ts
  rcases ts.eq_nil_or_concat with rfl | ⟨xs, a, rfl⟩
  · exact ⟨0, by simp⟩
  let ts := xs.concat a
  let t := (ts.map Ticket.winner).toFinset
  have mem (b) (hb : b ∈ ts) : b.winner ∈ t :=
    List.mem_toFinset.mpr (List.mem_map.mpr ⟨b, hb, rfl⟩)
  have sub : ↑t ⊆ s := by
    intro w hw
    obtain ⟨b, _, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hw)
    exact b.possible
  obtain ⟨u, inc, live, p, c⟩ := fit t ⟨_, mem a (by simp [ts])⟩ sub
  refine ⟨p, fun b hb => (b.demand_le pos).mpr ?_⟩
  exact centered_floor_iff.mp c b.shares b.floor (fun w hw => b.valid w (live hw))
    b.winner (inc (mem b hb))

variable [Countable Φ]

theorem approximate_of_samples (pos : 0 < K + 1)
    (localCap : FiniteUpside s v Set.univ)
    (fit : ∀ t : Finset H, t.Nonempty → ↑t ⊆ s →
      ∃ u : Set H, ↑t ⊆ u ∧ u ⊆ s ∧ ∃ p, Centered u v p K)
    (slack : 0 < δ) : ∃ p, Centered s v p (K + δ) := by
  obtain ⟨P, deep, _⟩ := (balanced_of_samples pos fit).approximate pos (fun _ _ => localCap)
    slack zero_lt_one
  exact ⟨P 0, by simpa only [add_sub_cancel_right, WorldStream.const] using deep 0 le_rfl⟩

omit [Countable Φ] in
private theorem centered_subtype {u : Finset H} {p : Φ → ℚ}
    (c : Centered Set.univ (fun i : u => v i.val) p K) :
    Centered (↑u : Set H) v p K :=
  fun q risk i hi => c q (fun j _ => risk _ j.property) ⟨i, hi⟩ trivial

/-- An infinite set of worlds is allowed as long as finitely many
determine the space of payoffs. -/
theorem rank_approx [Nonempty H] {a : Finset H} (test : Determines v a)
    (localCap : FiniteUpside Set.univ v Set.univ) (slack : 0 < δ) :
    ∃ p, Centered Set.univ v p ((a.card : ℚ) - 1 + δ) := by
  classical
  have nz : a.Nonempty := by
    by_contra! empty
    simpa using test (1, 0) (by simp [empty]) (Classical.arbitrary H)
  have pos : (0 : ℚ) < a.card := by exact_mod_cast Finset.card_pos.mpr nz
  apply approximate_of_samples (by linarith) localCap _ slack
  intro t _ _
  let u := t ∪ a
  let embed : ↥a → ↥u := fun i => ⟨i.val, Finset.mem_union_right t i.property⟩
  let b := a.attach.image embed
  have small : b.card ≤ a.card := Finset.card_image_le.trans_eq Finset.card_attach
  have det : Determines (fun i : u => v i.val) b := by
    intro g vanish i
    exact test g (fun j hj => vanish (embed ⟨j, hj⟩)
      (Finset.mem_image_of_mem _ (Finset.mem_attach ..))) i.val
  have : Nonempty ↥u := ⟨embed ⟨nz.choose, nz.choose_spec⟩⟩
  obtain ⟨p, c⟩ := dimension_bound det
  refine ⟨↑u, fun _ hi => Finset.mem_union_left a hi, Set.subset_univ _, p,
    fun q risk i hi => (centered_subtype c q risk i hi).trans ?_⟩
  exact sub_le_sub_right (by exact_mod_cast small) _

omit [Countable Φ] in
/-- In particular the number of claims bounds the infimum of depth
whenever one-sided unbounded payoffs are excluded. -/
theorem claim_approx [Fintype Φ] (localCap : FiniteUpside s v Set.univ)
    (slack : 0 < δ) : ∃ p, Centered s v p ((Fintype.card Φ : ℚ) + δ) := by
  apply approximate_of_samples (by positivity) localCap _ slack
  intro t live sub
  have : Nonempty ↥t := ⟨⟨live.choose, live.choose_spec⟩⟩
  obtain ⟨p, c⟩ := claim_bound (fun i : t => v i.val)
  exact ⟨↑t, Set.Subset.rfl, sub, p, centered_subtype c⟩

omit [Countable Φ] in
/-- The local obstruction is the only one for a finite language on a static support. -/
theorem finite_claims_iff [Finite Φ] :
    (∃ P, IsLogicalInductorStream (.const s) v Set.univ P) ↔ FiniteUpside s v Set.univ := by
  constructor
  · rintro ⟨P, safe⟩
    exact (Universal.unrestricted_iff.mp safe).1 0
  intro localCap
  let _ := Fintype.ofFinite Φ
  obtain ⟨p, center⟩ := claim_approx localCap zero_lt_one
  exact ⟨fun _ => p, Universal.li_of_centered center⟩

end Rati.LogicalInduction.BooleanFrontier.Dual

namespace Rati.LogicalInduction.BooleanFrontier.OpenCut

open Universal (Centered)

/-- A single bounded claim worth half the world index. -/
def eval (x : ℚ) (_ : Unit) : ℚ := x / 2

/-- Rational indices below the positive square root of two. -/
def worlds : Set ℚ := {x | 0 ≤ x ∧ x * x < 2}

theorem unit (x : ℚ) (hx : x ∈ worlds) (a : Unit) : 0 ≤ eval x a ∧ eval x a ≤ 1 := by
  obtain ⟨lo, hi⟩ := hx
  unfold eval
  constructor
  · positivity
  · nlinarith [sq_nonneg (x - 1)]

private theorem no_root (x : ℚ) : x * x ≠ 2 := by
  intro e
  have h : IsSquare ((2 : ℕ) : ℚ) := ⟨x, by simpa using e.symm⟩
  obtain ⟨n, eq⟩ := Rat.isSquare_natCast_iff.mp h
  rcases le_or_gt n 1 with lo | hi
  · have := Nat.mul_le_mul lo lo
    omega
  · have := Nat.mul_le_mul (show 2 ≤ n by omega) (show 2 ≤ n by omega)
    omega

/-- The map z ↦ (2z+2)/(z+2) moves either side of the cut strictly
toward it while remaining on that side. -/
theorem no_lub (z : ℚ) : ¬ IsLUB worlds z := by
  intro lub
  have hz : 0 ≤ z := lub.1 (show (0 : ℚ) ∈ worlds by norm_num [worlds])
  have den : 0 < z + 2 := by positivity
  let y := (2 * z + 2) / (z + 2)
  have pos : 0 < y := by unfold y; positivity
  have sq : (y * y - 2) * (z + 2)^2 = 2 * (z * z - 2) := by
    unfold y
    field_simp
    ring
  rcases (no_root z).lt_or_gt with lt | gt
  · have small : y * y < 2 := by
      apply sub_neg.mp
      exact neg_of_mul_neg_left (by linarith only [sq, lt]) (sq_nonneg (z + 2))
    have more : z < y := (lt_div_iff₀ den).mpr (by linarith)
    exact more.not_ge (lub.1 (show y ∈ worlds from ⟨pos.le, small⟩))
  · have large : 2 < y * y := by
      apply sub_pos.mp
      exact pos_of_mul_pos_left (by linarith only [sq, gt]) (sq_nonneg (z + 2))
    have less : y < z := (div_lt_iff₀ den).mpr (by linarith)
    apply less.not_ge
    apply lub.2
    intro x hx
    by_contra! high
    exact (hx.2.trans large).not_ge (mul_self_le_mul_self pos.le high.le)

/-- Any price of depth one would reveal the missing rational endpoint. -/
theorem no_exact (p : Unit → ℚ) : ¬ Centered worlds eval p 1 := by
  intro center
  apply no_lub (4 * p ())
  have h := centered_iff.mp center
  constructor
  · intro x hx
    have up := h (0, Finsupp.single () 1)
      (by intro y hy; simpa [value] using (unit y hy ()).1) x hx
    simp [value, eval] at up
    linarith
  · intro b hb
    have down := h (b / 2, Finsupp.single () (-1)) (by
      intro y hy
      simp only [value, eval, Finsupp.sum_single_index, zero_mul]
      linarith [show y ≤ b from hb hy]) 0 (by norm_num [worlds])
    simp only [value, eval, Finsupp.sum_single_index, zero_mul] at down
    linarith

/-- There is an infimum but no optimal rational price. This already
happens for one claim in the unit interval. -/
theorem strict_depth_iff (K : ℚ) : (∃ p, Centered worlds eval p K) ↔ 1 < K := by
  constructor
  · rintro ⟨p, center⟩
    by_contra! le
    exact no_exact p (fun g risk w hw => (center g risk w hw).trans le)
  intro lt
  have bounded (a) : ∃ b : ℚ, ∀ w ∈ worlds, |eval w a| ≤ b := by
    refine ⟨1, fun w hw => ?_⟩
    obtain ⟨lo, hi⟩ := unit w hw a
    rwa [abs_of_nonneg lo]
  simpa using Dual.claim_approx (Universal.finiteUpside_of_bounded bounded) (sub_pos.mpr lt)

end Rati.LogicalInduction.BooleanFrontier.OpenCut

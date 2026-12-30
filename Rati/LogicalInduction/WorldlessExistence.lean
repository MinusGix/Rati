/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.WorldlessEnvelope

/-!
# Market existence without a representation by scalar worlds

The residual test produces a single consistent family of comparisons.
Realize it approximately on each day's scalar solutions. These solutions
need not capture all the evidence. Actual floor and ceiling certificates
suffice to control both approximation error and total movement.
-/

namespace Rati.LogicalInduction.Worldless

open Universal

variable {Φ R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
  {C : QuoteCone Φ R} {A : ℕ → QuoteCone Φ R} {P : Market Φ R}
  {q : Portfolio Φ R} {p : Φ → R} {K b c δ : R} {m n : ℕ}
  {D ε τ : R}

private theorem width (low : (q, b) ∈ C) (high : (-q, -c) ∈ C) :
    Spread (profiles C) id q (c-b) := by
  intro u hu v hv
  have h := hu _ _ high
  rw [value_neg, neg_le_neg_iff] at h
  exact sub_le_sub h (hv _ _ low)

/-- When a threshold fails to be a ceiling, improve it to within a
prescribed distance of a certified ceiling. -/
private theorem near_ceiling [Archimedean R] (ok : Coherent C) (both : TwoSided C)
    (low : (q, b) ∈ C) (miss : (-q, -c) ∉ C) (pos : 0 < δ) :
    ∃ t, (-q, -t) ∉ C ∧ (-q, -(t+δ)) ∈ C ∧ c < t+δ := by
  let S := {t | (-q, -t) ∉ C}
  obtain ⟨u, cap⟩ := both q b low
  have bound : BddAbove S := ⟨u, fun _ h => le_of_not_ge fun le => h
    (ok.weaken cap (neg_le_neg le))⟩
  obtain ⟨t, ht, near⟩ := near_max (show S.Nonempty from ⟨c, miss⟩) bound (half_pos pos)
  refine ⟨t, ht, ?_, (near c miss).trans_lt (by linarith)⟩
  by_contra bad
  linarith [near _ bad]

private theorem center_of_track [Archimedean R] (ok : Coherent (A n))
    (both : TwoSided (A n)) (hn : m ≤ n)
    (cover : ∀ t : Bet A m, (t.shares, t.demand D) ∈ C)
    (track : Tracks C (profiles (A n)) id ε p) (pos : 0 < D)
    (slack : 0 < δ) (small : D * ε * (D + δ) ≤ δ / 2) :
    Center (A n) p (D-1+δ) := by
  intro q low
  by_contra miss
  obtain ⟨t, ht, cap, bigger⟩ := near_ceiling ok both low miss (half_pos slack)
  let b := -1 + value p q
  let d := t+δ/2-b
  have hd : 0 ≤ d := ok.compare low cap |> sub_nonneg.mpr
  let bet : Bet A m := ⟨n, hn, q, b, low, t, ht⟩
  have bill := track _ _ (cover bet) d hd (width low cap)
  change b + (t-b) / D ≤ value p q + ε*d at bill
  have le : t-b ≤ D * (1 + ε*d) := by
    rw [mul_comm, ← div_le_iff₀ pos]
    unfold b at bill ⊢
    linarith
  have below : D*ε < 1 := by
    apply lt_of_mul_lt_mul_right _ (by positivity : 0 ≤ D+δ)
    linarith
  have lim : d ≤ D+δ := by
    apply le_of_mul_le_mul_left _ (sub_pos.mpr below)
    have eq : d = t+δ/2-b := rfl
    linarith only [le, small, eq]
  unfold d b at lim
  linarith

/-- The cost at each step uses only the upper and lower bounds already
certified at that step. The set of compatible scalar readings can shrink
arbitrarily. -/
private theorem costs_of_track (mono : Monotone A) (ok : ∀ n, Coherent (A n))
    (complete : Decides C) {e : ℕ → R}
    (track : ∀ n, Tracks C (profiles (A n)) id (e n) (P n)) (i : ℕ) :
    Cost A P i (e i + e (i+1)) := by
  intro q b c low high
  have h := Nat.le_succ i
  have nn := sub_nonneg.mpr ((ok i).compare low high)
  rw [add_mul]
  exact complete.distance (track i) (track (i+1)) nn (width low high) nn
    (width (mono h low) (mono h high))


/-- Simultaneously approach the packing constant and keep total movement
below an arbitrary positive budget. -/
theorem Checks.approximate [Archimedean R] [Countable Φ]
    (mono : Monotone A) (ok : ∀ n, Coherent (A n)) (both : ∀ n ≥ m, TwoSided (A n))
    (test : Checks A m D) (pos : 0 < D) (slack : 0 < δ) (budget : 0 < τ) :
    ∃ (P : Market Φ R) (g : ℕ → R), (∀ i ≥ m, Center (A i) (P i) (D-1+δ)) ∧
      (∀ i, 0 ≤ g i) ∧ (∀ n, ∑ i ∈ Finset.range n, g i ≤ τ) ∧
      ∀ i, Cost A P i (g i) := by
  obtain ⟨C, coherent, complete, cover, valid⟩ := test.decide mono ok
  let η := min (τ/2) ((δ/2)/(D*(D+δ)))
  have he : 0 < η := by unfold η; positivity
  let e (i : ℕ) := η * (1/2 : R)^(i+1)
  have ep (i) : 0 < e i := by unfold e; positivity
  choose P track using fun i => coherent.tracks (valid i) (test.live i) (ep i)
  refine ⟨P, fun i => e i + e (i+1), ?_, fun i => (add_pos (ep i) (ep _)).le, ?_,
    costs_of_track mono ok complete track⟩
  · intro i hi
    refine center_of_track (ok i) (both i hi) hi cover (track i) pos slack ?_
    have lim := (le_div_iff₀ (by positivity : 0 < D*(D+δ))).mp
      (show η ≤ (δ/2)/(D*(D+δ)) from min_le_right ..)
    have le : e i ≤ η := mul_le_of_le_one_right he.le
      (pow_le_one₀ (by norm_num) (by norm_num))
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left le pos.le)
      (by positivity : 0 ≤ D+δ)).trans (by linarith)
  intro n
  have bound (k : ℕ) : ∑ i ∈ Finset.range k, e i ≤ η := by
    cases k with
    | zero => simpa using he.le
    | succ k =>
      unfold e
      rw [← Finset.mul_sum, Rati.Math.sum_half_pow_succ, mul_sub, mul_one]
      exact sub_le_self _ (by positivity)
  rw [Finset.sum_add_distrib]
  have next := bound (n+1)
  rw [Finset.sum_range_succ'] at next
  linarith [bound n, ep 0, show η ≤ τ/2 from min_le_left ..]

/-- **Existence criterion over a countable language.** Allow arbitrary
Archimedean ordered fields, unrestricted schedules, and arbitrary monotone
coherent evidence. Neither order units nor scalar representation are assumed. -/
theorem exists_iff_checks [Archimedean R] [Countable Φ]
    (mono : Monotone A) (ok : ∀ n, Coherent (A n)) :
    (∃ P, Safe A P Set.univ) ↔
      (∀ n, TwoSided (A n)) ∧ ∃ m D, 1 ≤ D ∧ Checks A m D := by
  constructor
  · rintro ⟨P, safe⟩
    obtain ⟨m, K, one, win⟩ := windows_of_safe mono ok safe
    exact ⟨twoSided_of_safe mono ok safe, m, K+1, by linarith,
      win.checks mono ok (zero_lt_one.trans_le one)⟩
  rintro ⟨both, m, D, one, test⟩
  obtain ⟨P, g, center, nn, cap, cost⟩ := test.approximate mono ok (fun n _ => both n)
    (zero_lt_one.trans_le one) zero_lt_one zero_lt_one
  refine ⟨P, (safe_iff_controlled mono ok).mpr ⟨both, ⟨m, _, ?_, center⟩,
    m, g, 1, nn, cap, fun i _ => cost i⟩⟩
  linarith

/-- A scalar feasibility test on finite windows is also exact. The
solutions on different windows need not be compatible. -/
theorem exists_iff_windows [Archimedean R] [Countable Φ]
    (mono : Monotone A) (ok : ∀ n, Coherent (A n)) :
    (∃ P, Safe A P Set.univ) ↔
      (∀ n, TwoSided (A n)) ∧ ∃ m K, 1 ≤ K ∧ Windows A m K := by
  refine ⟨fun ⟨_, h⟩ => ⟨twoSided_of_safe mono ok h, windows_of_safe mono ok h⟩, ?_⟩
  rintro ⟨both, m, K, one, win⟩
  exact (exists_iff_checks mono ok).mpr
    ⟨both, m, K+1, by linarith, win.checks mono ok (zero_lt_one.trans_le one)⟩

end Rati.LogicalInduction.Worldless

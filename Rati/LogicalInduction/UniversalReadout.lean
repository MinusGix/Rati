/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.UniversalJointFits
import Rati.LogicalInduction.UniversalDensityLift

/-!
# How often and how accurately must an observer read the dictionary?

The error budget applies to every bounded linear combination in units
of payoff spread. Only dates in the observation schedule are tested.
There are three regimes, according as exact readings recur, arbitrarily
fine positive readings recur, or precision is bounded on a tail.
-/

namespace Rati.LogicalInduction.Universal

variable {Φ World R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
  {W : WorldStream World} {eval : World → Φ → R} {P Q : Market Φ R}
  {s : Set World} {p p' p'' : Φ → R} {q : Portfolio Φ R}
  {K L d e ε B V : R} {i m n : ℕ} {g : ℕ → R}
  {r u v : ℕ → R} {s₀ a b c D G : R}
  {C E : QuoteCone Φ R}
  {ι : Type*} {books : ι → Portfolio Φ R} {Z : Market ι R}
  {days : Set ℕ}

omit [IsStrictOrderedRing R] in
theorem Within.earlier (h : Within (W.atDay n) eval p p' d) (le : i ≤ n) :
    Within (W.atDay i) eval p p' d :=
  fun _ _ nn width => h _ _ nn (width.mono (W.anti le))

omit [IsStrictOrderedRing R] in
theorem Within.read (h : Within s eval p p' d) (books : ι → Portfolio Φ R) :
    Within s (Dictionary.payoff eval books)
      (fun j => value p (books j)) (fun j => value p' (books j)) d := by
  intro u t nn width
  rw [← Dictionary.value_combination, ← Dictionary.value_combination]
  apply h _ _ nn
  intro w hw z hz
  rw [Dictionary.value_combination, Dictionary.value_combination]
  exact width w hw z hz

namespace Dictionary

/-- The observer checks all bounded combinations of readings. An
unobserved date imposes no condition. -/
def samples (W : WorldStream World) (eval : World → Φ → R)
    (books : ι → Portfolio Φ R) (days : Set ℕ) (g : ℕ → R)
    (i : ℕ) (p p' : Φ → R) : Prop :=
  i ∈ days → Within (W.atDay i) (payoff eval books)
    (fun j => value p (books j)) (fun j => value p' (books j)) (g i)

/-- A full schedule with zero tolerance. Bounded combinations must
cost exactly the same. Unbounded directions are not tested. -/
def Exact (W : WorldStream World) (eval : World → Φ → R)
    (books : ι → Portfolio Φ R) : Prop :=
  Identifies W eval (samples W eval books Set.univ 0)

variable [Archimedean R]

/-- Arbitrary languages and fields. Determine when separation of
attainable price comparisons survives restriction to the dictionary. -/
theorem determines_iff_compatible (live : ∀ i, (W.atDay i).Nonempty)
    (cap : ∀ i, FiniteUpside (W.atDay i) eval Set.univ) :
    Determines W eval books ↔ ∀ C E, Attainable W eval C → Attainable W eval E →
      Compatible W (payoff eval books) (pull C books) (pull E books) → Compatible W eval C E := by
  constructor
  · intro test C E a b agree
    obtain ⟨P, psafe, h⟩ := a.market cap
    obtain ⟨Q, qsafe, k⟩ := b.market cap
    have near := ((follows_read h books).approaches_iff (follows_read k books)
      (pull_decides a.2.1 books) (pull_decides b.2.1 books) live).mpr agree
    exact h.compatible k live (test P Q psafe qsafe near)
  intro all P Q psafe qsafe near
  obtain ⟨C, a, h⟩ := attainable_of_safe psafe
  obtain ⟨E, b, k⟩ := attainable_of_safe qsafe
  exact (h.approaches_iff k a.2.1 b.2.1 live).mpr
    (all C E a b ((follows_read h books).compatible (follows_read k books) live near))

theorem exact_iff_jointFits (live : ∀ i, (W.atDay i).Nonempty)
    (cap : ∀ i, FiniteUpside (W.atDay i) eval Set.univ) :
    Exact W eval books ↔ ∀ C E, Attainable W eval C → Attainable W eval E →
      JointFits W eval C E (samples W eval books Set.univ 0) → Compatible W eval C E :=
  identifies_iff_jointFits live cap fun i m =>
    ⟨max i m, le_max_right .., fun _ _ h _ => (h trivial).earlier (le_max_left ..)⟩

/-- Exact observations on any cofinal set of dates are equivalent to
exact observations every day. All other readings can be discarded. -/
theorem samples_iff_exact (live : ∀ i, (W.atDay i).Nonempty)
    (nn : ∀ i ∈ days, 0 ≤ g i)
    (often : ∀ m, ∃ i ≥ m, i ∈ days ∧ g i = 0) :
    Identifies W eval (samples W eval books days g) ↔ Exact W eval books := by
  constructor
  · rintro test P Q psafe qsafe ⟨m, pass⟩
    exact test P Q psafe qsafe ⟨m, fun i hi mem => (pass i hi trivial).mono (nn i mem)⟩
  rintro (test : Identifies _ _ _) P Q psafe qsafe ⟨m, pass⟩
  apply test.repeated live psafe qsafe
  intro i j
  obtain ⟨n, hn, mem, eq⟩ := often (m + i + j)
  have h := pass n (by omega) mem
  rw [eq] at h
  exact ⟨n, by omega, fun _ => h.earlier (by omega)⟩

/-- An observer allowing positive error on every sufficiently late
observation must succeed even against asymptotically agreeing reports. -/
theorem determines_of_samples (live : ∀ i, (W.atDay i).Nonempty)
    (pos : ∃ m, ∀ i ≥ m, i ∈ days → 0 < g i)
    (test : Identifies W eval (samples W eval books days g)) : Determines W eval books := by
  obtain ⟨k, hk⟩ := pos
  have late : Identifies W eval (fun i p p' => k ≤ i → samples W eval books days g i p p') := by
    rintro P Q a b ⟨m, pass⟩
    exact test P Q a b ⟨max k m, fun i hi =>
      pass _ ((le_max_right ..).trans hi) ((le_max_left ..).trans hi)⟩
  intro P Q psafe qsafe agree
  apply late.repeated live psafe qsafe
  intro i j
  by_cases h : k ≤ i ∧ i ∈ days
  · obtain ⟨m, near⟩ := agree _ (hk i h.1 h.2)
    let n := m + i + j
    refine ⟨n, by unfold n; omega, fun _ _ => ?_⟩
    exact (near n (by unfold n; omega)).earlier (by unfold n; omega)
  exact ⟨j, le_rfl, fun after mem => (h ⟨after, mem⟩).elim⟩

/-- Arbitrarily fine reports suffice. No frequency condition or rate
of convergence is needed. -/
theorem Determines.samples (test : Determines W eval books)
    (live : ∀ i, (W.atDay i).Nonempty)
    (fine : ∀ m, ∀ ε : R, 0 < ε → ∃ i ≥ m, i ∈ days ∧ g i ≤ ε) :
    Identifies W eval (samples W eval books days g) := by
  rintro P Q psafe qsafe ⟨m, pass⟩
  apply test P Q psafe qsafe
  apply (approaches_iff live (safe_read psafe books) (safe_read qsafe books)).mpr
  intro i u width ε pos
  obtain ⟨n, hn, mem, small⟩ := fine (max i m) ε pos
  have le := (le_max_left ..).trans hn
  have h := (pass _ ((le_max_right ..).trans hn) mem).mono small u 1 zero_le_one
    (width.mono (W.anti le))
  rw [mul_one] at h
  exact ⟨n, le, h⟩

theorem samples_iff_determines (live : ∀ i, (W.atDay i).Nonempty)
    (pos : ∃ m, ∀ i ≥ m, i ∈ days → 0 < g i)
    (fine : ∀ m, ∀ ε : R, 0 < ε → ∃ i ≥ m, i ∈ days ∧ g i ≤ ε) :
    Identifies W eval (samples W eval books days g) ↔ Determines W eval books :=
  ⟨determines_of_samples live pos, fun test => test.samples live fine⟩

/-- At permanently limited precision even observing *all* the claims
can only work if agreement follows from safety alone. -/
theorem samples_iff_consensus (live : ∀ i, (W.atDay i).Nonempty)
    (coarse : ∃ m, ∃ ε : R, 0 < ε ∧ ∀ i ≥ m, i ∈ days → ε ≤ g i) :
    Identifies W eval (samples W eval books days g) ↔ Consensus W eval := by
  refine ⟨fun test P Q psafe qsafe => ?_, fun all P Q a b _ => all P Q a b⟩
  obtain ⟨m, ε, pos, floor⟩ := coarse
  obtain ⟨a, pa⟩ := (daily_of_safe psafe).feasible
  obtain ⟨b, pb⟩ := (daily_of_safe qsafe).feasible
  obtain ⟨δ, hδ, tilt⟩ := (direction_of_safe live psafe qsafe).tilt_ball psafe
  let c := min δ ε
  have hc : 0 < c := lt_min hδ pos
  have le : |c| ≤ δ := (abs_of_pos hc).trans_le (min_le_left ..)
  apply approaches_sub_iff.mp
  apply (approaches_tilt_iff hc.ne').mp
  apply test P _ psafe (tilt c le)
  refine ⟨m + a + b, fun i hi mem => ?_⟩
  have gap := (pa i (by omega)).within_one (pb i (by omega)) (live _)
  have bound := (within_sub_iff.mpr gap).tilt (P i) c
  rw [mul_one, abs_of_pos hc] at bound
  exact (bound.mono ((min_le_right ..).trans (floor i (by omega) mem))).read books

theorem Determines.exact (test : Determines W eval books)
    (live : ∀ i, (W.atDay i).Nonempty) : Exact W eval books :=
  test.samples live (fun m _ pos => ⟨m, le_rfl, trivial, pos.le⟩)

end Dictionary
end Rati.LogicalInduction.Universal

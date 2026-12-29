/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.ClassifierError
import Rati.Learning.SampleMap

/-! # Estimation from independent records of increasing length

Each member of a panel supplies one record. The record law at a
longer horizon can be reduced to the law at any shorter horizon.
For a compact parameter family, population identification by all
record laws already gives a finite horizon at every fixed precision.
-/

noncomputable section
namespace Rati.Learning.Panel
open Filter Set Classification
open scoped Topology

variable {Θ D : Type*} {E : ℕ → Type*} [∀ n, Fintype (E n)] [∀ n, DecidableEq (E n)]

/-- An experiment at each horizon, with deterministic truncation.
Individual records may have arbitrary internal dependence. -/
structure Design (Θ : Type*) (E : ℕ → Type*) [∀ n, Fintype (E n)] [∀ n, DecidableEq (E n)] where
  law : (n : ℕ) → Θ → ProbDist (E n) ℝ
  take : ∀ {k n : ℕ}, k ≤ n → E n → E k
  truncate : ∀ {k n : ℕ} (h : k ≤ n) (x : Θ), (law n x).map (take h) = law k x

variable {P : Design Θ E} {F : Θ → D}

/-- The target is constant on every class of indistinguishable parameters. -/
def Identified (P : Design Θ E) (F : Θ → D) : Prop :=
  ∀ x y, (∀ n, P.law n x = P.law n y) → F x = F y

/-- Only record lengths eventually available along the schedule count.
The horizons need not be monotone. -/
def IdentifiedAlong (P : Design Θ E) (F : Θ → D) (n : ℕ → ℕ) : Prop :=
  ∀ x y, (∀ k, (∀ᶠ i in atTop, k ≤ n i) → P.law k x = P.law k y) → F x = F y

theorem Identified.along (h : Identified P F) {n : ℕ → ℕ} (hn : Tendsto n atTop atTop) :
    IdentifiedAlong P F n :=
  fun x y he => h x y fun k => he k (hn.eventually (eventually_ge_atTop k))

theorem Design.nonempty (P : Design Θ E) [Nonempty Θ] (k : ℕ) : Nonempty (E k) := by
  by_contra! h
  have e := (P.law k (Classical.arbitrary Θ)).sum_eq_one
  simp at e

theorem Design.earlier (P : Design Θ E) {x y : Θ} {k n : ℕ} (h : k ≤ n)
    (he : P.law n x = P.law n y) : P.law k x = P.law k y := by
  rw [← P.truncate h, ← P.truncate h, he]

variable [TopologicalSpace Θ] [PseudoMetricSpace D]

def Regular (P : Design Θ E) : Prop :=
  ∀ n, Continuous fun x => (P.law n x).prob

variable [CompactSpace Θ] {ε : ℝ} {length : ℕ → ℕ}

/-- There is a finite horizon at which any two parameters differing
by at least ε in target have record laws uniformly separated. -/
theorem IdentifiedAlong.gap (h : IdentifiedAlong P F length) (hc : Regular P)
    (hf : Continuous F)
    (hε : 0 < ε) :
    ∃ n, (∀ᶠ i in atTop, n ≤ length i) ∧ ∃ r ∈ Ioc (0 : ℝ) 1, ∀ x y,
      dist (P.law n x).prob (P.law n y).prob < 2 * r → dist (F x) (F y) < ε := by
  let K := {p : Θ × Θ | ε ≤ dist (F p.1) (F p.2)}
  have hk : IsCompact K :=
    (isClosed_le continuous_const
      ((hf.comp continuous_fst).dist (hf.comp continuous_snd))).isCompact
  by_cases hne : K.Nonempty
  · let I := {k : ℕ // ∀ᶠ i in atTop, k ≤ length i}
    have : Nonempty I := ⟨⟨0, .of_forall fun _ => Nat.zero_le _⟩⟩
    let U := fun n : I => {p : Θ × Θ | (P.law n.val p.1).prob ≠ (P.law n.val p.2).prob}
    have hu (n : I) : IsOpen (U n) :=
      isOpen_ne_fun ((hc n.val).comp continuous_fst) ((hc n.val).comp continuous_snd)
    have hU : K ⊆ ⋃ n, U n := by
      intro p hp
      by_contra he
      have heq : ∀ n, (∀ᶠ i in atTop, n ≤ length i) → P.law n p.1 = P.law n p.2 := by
        intro n hn
        have hx : (P.law n p.1).prob = (P.law n p.2).prob :=
          by_contra fun hx => he (mem_iUnion.mpr ⟨⟨n, hn⟩, hx⟩)
        ext a
        exact congrFun hx a
      have hlo : ε ≤ dist (F p.1) (F p.2) := hp
      rw [h _ _ heq, dist_self] at hlo
      exact hε.not_ge hlo
    have hmono : Monotone U := by
      intro i j hij p hp he
      have hl : P.law j.val p.1 = P.law j.val p.2 := by
        ext a
        exact congrFun he a
      exact hp (congrArg ProbDist.prob (P.earlier hij hl))
    have hdU : Directed (· ⊆ ·) U := by
      intro i j
      rcases le_total i j with h | h
      · exact ⟨j, hmono h, Subset.rfl⟩
      · exact ⟨i, Subset.rfl, hmono h⟩
    obtain ⟨⟨n, hav⟩, hn⟩ := hk.elim_directed_cover U hu hU hdU
    let d (p : Θ × Θ) := dist (P.law n p.1).prob (P.law n p.2).prob
    have hd : Continuous d :=
      ((hc n).comp continuous_fst).dist ((hc n).comp continuous_snd)
    obtain ⟨p, hp, hm⟩ := hk.exists_isMinOn hne hd.continuousOn
    have hpos : 0 < d p := dist_pos.mpr (hn hp)
    refine ⟨n, hav, min (d p / 2) 1, ⟨by positivity, min_le_right _ _⟩, fun x y he => ?_⟩
    by_contra! ht
    have hle : d p ≤ d (x, y) := hm (show (x, y) ∈ K from ht)
    exact he.not_ge (le_trans (by linarith [min_le_left (d p / 2) 1] :
      2 * min (d p / 2) 1 ≤ d p) hle)
  exact ⟨0, .of_forall (fun _ => Nat.zero_le _), 1, ⟨zero_lt_one, le_rfl⟩, fun x y _ =>
    lt_of_not_ge fun he => hne ⟨(x, y), he⟩⟩

variable [Nonempty Θ]

/-- A table of estimates can come from disjoint subpanels and need
not sum to one. Fit directly in the sup norm. -/
theorem Regular.exists_fit_table (hc : Regular P) (k : ℕ) (q : E k → ℝ) :
    ∃ x, ∀ y, dist (P.law k x).prob q ≤ dist (P.law k y).prob q := by
  obtain ⟨x, _, h⟩ := isCompact_univ.exists_isMinOn univ_nonempty
    ((hc k).dist (continuous_const (y := q))).continuousOn
  exact ⟨x, fun y => h (mem_univ y)⟩

/-- Use the same robustness argument for a full empirical distribution
and a table assembled from separately transmitted entries. -/
theorem Regular.fit_close (hc : Regular P) {k : ℕ} {r : ℝ}
    (g : ∀ x y, dist (P.law k x).prob (P.law k y).prob < 2 * r → dist (F x) (F y) < ε)
    {x : Θ} {q : E k → ℝ} (near : dist q (P.law k x).prob < r) :
    dist (F (hc.exists_fit_table k q).choose) (F x) < ε := by
  have best := (hc.exists_fit_table k q).choose_spec x
  rw [dist_comm (P.law k x).prob] at best
  apply g
  exact (dist_triangle _ q _).trans_lt (by linarith only [near, best])

theorem Regular.exists_fit (hc : Regular P) (k : ℕ) (q : ProbDist (E k) ℝ) :
    ∃ x, ∀ y, dist (P.law k x).prob q.prob ≤ dist (P.law k y).prob q.prob :=
  hc.exists_fit_table k q.prob

/-- A minimum-distance fit to one empirical distribution. -/
def Regular.fit (hc : Regular P) (k : ℕ) (q : ProbDist (E k) ℝ) : Θ :=
  Classical.choose (hc.exists_fit k q)

theorem Regular.fit_le (hc : Regular P) (k : ℕ) (q : ProbDist (E k) ℝ) (x : Θ) :
    dist (P.law k (hc.fit k q)).prob q.prob ≤ dist (P.law k x).prob q.prob :=
  Classical.choose_spec (hc.exists_fit k q) x

/-- Use only the first k entries of each record. A fallback makes the
rule total for empty panels and insufficient horizons. -/
def Regular.report (hc : Regular P) (F : Θ → D) (k : ℕ) {n N : ℕ}
    (w : Fin N → E n) : D :=
  if h : k ≤ n ∧ N ≠ 0 then
    let _ : NeZero N := ⟨h.2⟩
    F (hc.fit k (ProbDist.empirical (P.take h.1 ∘ w)))
  else F (Classical.arbitrary Θ)

/-- Fixed precision needs only a fixed record length. The bound is
uniform in the true parameter and exponential in the panel size N. -/
theorem IdentifiedAlong.exponential (h : IdentifiedAlong P F length) (hc : Regular P)
    (hf : Continuous F)
    (hε : 0 < ε) :
    ∃ k, (∀ᶠ i in atTop, k ≤ length i) ∧
      ∃ r ∈ Ioc (0 : ℝ) 1, ∀ n ≥ k, ∀ N : ℕ, 0 < N → ∀ x,
      ((P.law n x).iid N).chance (fun w => ε ≤ dist (hc.report F k w) (F x)) ≤
        errorBound (E k) N r := by
  obtain ⟨k, hav, r, hr, hd⟩ := h.gap hc hf hε
  refine ⟨k, hav, r, hr, fun n hn N hN x => ?_⟩
  let _ : NeZero N := ⟨hN.ne'⟩
  have ht := (P.law k x).empirical_tail N hr
  rw [← P.truncate hn x, ProbDist.iid_map_chance] at ht
  refine le_trans (ProbDist.chance_mono _ ?_) ht
  intro w hw
  by_contra! he
  let q := ProbDist.empirical (P.take hn ∘ w)
  have ha : dist q.prob (P.law k x).prob < r := by
    rw [← P.truncate hn x]
    exact he
  rw [Regular.report, dite_eq_left (And.intro hn hN.ne')] at hw
  exact hw.not_gt (hc.fit_close hd ha)

end Rati.Learning.Panel

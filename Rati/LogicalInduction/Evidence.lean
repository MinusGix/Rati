/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.MovingClaims

/-!
# Evidence, finite certificates and changing market tests

A claim may be a pair of raw syntax and an observation on its meaning. Reports
restrict plausible models. Their release dates determine which premises a trader
can use. A certificate separates the date of availability from semantic validity.

In a finite model space, a valid inequality has a certificate with at most one
report per violating model. Checking a proposed set of reports is executable
given an enumeration of models and decidable acceptance. Finding those reports
in an arbitrary stream can still require unbounded search.
-/

namespace Rati.LogicalInduction

open Complete MovingClaims

/-- Reports may include deductions, observations or constraints on several
claims at once. The models encode any background laws known from the start. -/
structure Evidence (World Claim Report : Type*) where
  eval : World → Claim → ℚ
  unit : ∀ w c, 0 ≤ eval w c ∧ eval w c ≤ 1
  accepts : Report → World → Prop
  release : ℕ → Set Report

namespace Evidence

variable {World Claim Report : Type*} (D : Evidence World Claim Report)

/-- A report is available on its release day and every later day. -/
def Available (n : ℕ) (r : Report) := ∃ d ≤ n, r ∈ D.release d

theorem Available.mono {D : Evidence World Claim Report} {m n : ℕ} {r : Report}
    (h : D.Available m r) (hmn : m ≤ n) : D.Available n r := by
  obtain ⟨d, hd, hr⟩ := h
  exact ⟨d, hd.trans hmn, hr⟩

def stream : WorldStream World where
  atDay n := {w | ∀ r, D.Available n r → D.accepts r w}
  anti _ _ h _ hw r hr := hw r (hr.mono h)

/-- A single model satisfying every released report witnesses consistency. -/
def Survives (w : World) := ∀ d, ∀ r ∈ D.release d, D.accepts r w

theorem mem_limit (w : World) : w ∈ D.stream.limit ↔ D.Survives w := by
  rw [WorldStream.limit, Set.mem_iInter]
  constructor
  · exact fun h d r hr => h d r ⟨d, le_rfl, hr⟩
  · rintro h n r ⟨d, _, hr⟩
    exact h d r hr

/-- A finite justification for a proposition about the world. -/
structure Support (day : ℕ) (goal : World → Prop) where
  premises : Finset Report
  available : ∀ r ∈ premises, D.Available day r
  sound : ∀ w, (∀ r ∈ premises, D.accepts r w) → goal w

/-- A one-sided bound on a linear combination. -/
abbrev Certificate (day : ℕ) (t : Test Claim) :=
  D.Support day (fun w => t.quote (D.eval w) ≤ t.upper)

/-- Both signs of this test share one set of premises. -/
abbrev Identity (day : ℕ) (t : Test Claim) :=
  D.Support day (fun w => t.quote (D.eval w) = t.upper)

variable {D} {n : ℕ} {t : Test Claim} {goal : World → Prop}

theorem Support.valid (c : D.Support n goal) :
    ∀ w ∈ D.stream.atDay n, goal w :=
  fun w hw => c.sound w (fun r hr => hw r (c.available r hr))

/-- The same justification can be used later without reissuing reports. -/
def Support.later (c : D.Support n goal) {m : ℕ} (hn : n ≤ m) : D.Support m goal :=
  { c with available := fun r hr => (c.available r hr).mono hn }

def Support.map {other : World → Prop} (c : D.Support n goal)
    (h : ∀ w, goal w → other w) : D.Support n other :=
  { c with sound := fun w hw => h w (c.sound w hw) }

/-- A semantic law needs no released premises. -/
def law (h : ∀ w, goal w) : D.Support n goal :=
  ⟨∅, by simp, fun w _ => h w⟩

section Finite

variable [Fintype World]

/-- Exclude each model violating the test with one available report. This also
works when there are infinitely many reports on a given day. -/
theorem finite_certificate (h : ∀ w ∈ D.stream.atDay n, t.quote (D.eval w) ≤ t.upper) :
    ∃ c : D.Certificate n t,
      c.premises.card ≤ Fintype.card {w // t.upper < t.quote (D.eval w)} := by
  classical
  let Bad := {w // t.upper < t.quote (D.eval w)}
  have excluded (w : Bad) : ∃ r, D.Available n r ∧ ¬ D.accepts r w.val := by
    by_contra! hall
    exact w.property.not_ge (h w.val hall)
  choose report issued rejects using excluded
  let c : D.Certificate n t := {
    premises := Finset.univ.image report
    available := by
      intro r hr
      obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp hr
      exact issued w
    sound := by
      intro w hw
      by_contra! bad
      exact rejects ⟨w, bad⟩ (hw _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))) }
  exact ⟨c, Finset.card_image_le.trans (Finset.card_le_univ _)⟩

variable (D) [∀ r, DecidablePred (D.accepts r)]

/-- The semantic part of certificate checking. Release dates are checked separately. -/
def countermodels (premises : Finset Report) (test : Test Claim) : Finset World :=
  Finset.univ.filter fun w =>
    (∀ r ∈ premises, D.accepts r w) ∧ test.upper < test.quote (D.eval w)

theorem countermodels_empty (premises : Finset Report) (test : Test Claim) :
    D.countermodels premises test = ∅ ↔
      ∀ w, (∀ r ∈ premises, D.accepts r w) → test.quote (D.eval w) ≤ test.upper := by
  simp [countermodels, Finset.filter_eq_empty_iff]

end Finite

/-- The pool is fixed before the market. A test schedule earns a loss bound
once each day's test has a certificate using evidence available on that day. -/
theorem market [Countable Claim] {w : World} (hw : D.Survives w)
    (pool : ℕ → ℕ → Test Claim) :
    ∃ P : Market Claim ℚ,
      IsLogicalInductorStream D.stream D.eval
        ((withTests completeEfficiencyClass pool).toTraderClass P) P ∧
      SatisfiesCompleteLIA D.stream D.eval P ∧
      ∀ k, (∀ d, Nonempty (D.Certificate d (pool k d))) →
        ∃ C : ℚ, ∀ N, ∑ d ∈ Finset.range (N + 1), (pool k d).loss (P d) ≤ C := by
  obtain ⟨P, li, core, loss⟩ := joint_market ⟨w, (D.mem_limit w).mpr hw⟩
    (fun v _ => D.unit v) pool
  refine ⟨P, li, core, fun k cert => loss k (fun d => ?_)⟩
  obtain ⟨c⟩ := cert d
  exact c.valid

end Evidence

namespace MovingClaims.Test

variable {Claim : Type*}

/-- The opposite inequality with the same weight. -/
def reverse (t : Test Claim) : Test Claim :=
  { t with terms := t.terms.map (fun p => (p.1, -p.2)), upper := -t.upper }

theorem reverse_quote (t : Test Claim) (v : Claim → ℚ) :
    t.reverse.quote v = -t.quote v := by
  simp only [reverse, quote, List.map_map]
  rw [List.sum_neg]
  simp [Function.comp_def]

theorem loss_pair (t : Test Claim) (v : Claim → ℚ) :
    t.loss v + t.reverse.loss v = t.weight * (t.quote v - t.upper) ^ 2 := by
  unfold loss excess
  rw [reverse_quote]
  change t.weight * _ + t.weight * (max 0 (-t.quote v - -t.upper)) ^ 2 = _
  rcases le_total (t.quote v) t.upper with h | h
  · rw [max_eq_left (sub_nonpos.mpr h), max_eq_right (sub_nonneg.mpr (neg_le_neg h))]
    ring
  · rw [max_eq_right (sub_nonneg.mpr h), max_eq_left (sub_nonpos.mpr (neg_le_neg h))]
    ring

/-- Embed two tests for each identity into a single enumeration. -/
def paired (pool : ℕ → ℕ → Test Claim) (k d : ℕ) : Test Claim :=
  if k % 2 = 0 then pool (k / 2) d else (pool (k / 2) d).reverse

@[simp] theorem paired_left (pool : ℕ → ℕ → Test Claim) (k d : ℕ) :
    paired pool (2 * k) d = pool k d := by simp [paired]

@[simp] theorem paired_right (pool : ℕ → ℕ → Test Claim) (k d : ℕ) :
    paired pool (2 * k + 1) d = (pool k d).reverse := by
  unfold paired
  rw [ite_eq_right (show (2 * k + 1) % 2 ≠ 0 by omega), show (2 * k + 1) / 2 = k by omega]

end MovingClaims.Test

namespace Evidence

variable {World Claim Report : Type*} {D : Evidence World Claim Report}

/-- One market controls the total weighted squared residual for each justified
family of equations. Only the premises released by each trade date are used. -/
theorem equality_market [Countable Claim] {w : World} (hw : D.Survives w)
    (pool : ℕ → ℕ → Test Claim) :
    ∃ P : Market Claim ℚ,
      IsLogicalInductorStream D.stream D.eval
        ((withTests completeEfficiencyClass (Test.paired pool)).toTraderClass P) P ∧
      SatisfiesCompleteLIA D.stream D.eval P ∧
      ∀ k, (∀ d, Nonempty (D.Identity d (pool k d))) →
        ∃ C : ℚ, ∀ N, ∑ d ∈ Finset.range (N + 1),
          (pool k d).weight * ((pool k d).quote (P d) - (pool k d).upper) ^ 2 ≤ C := by
  obtain ⟨P, li, core, loss⟩ := market hw (Test.paired pool)
  refine ⟨P, li, core, ?_⟩
  intro k cert
  obtain ⟨a, ha⟩ := loss (2 * k) (fun d => by
    rw [Test.paired_left]
    obtain ⟨c⟩ := cert d
    exact ⟨c.map (fun _ he => he.le)⟩)
  obtain ⟨b, hb⟩ := loss (2 * k + 1) (fun d => by
    rw [Test.paired_right]
    obtain ⟨c⟩ := cert d
    refine ⟨c.map (fun v he => ?_)⟩
    rw [Test.reverse_quote, he]
    exact le_rfl)
  refine ⟨a + b, fun N => ?_⟩
  simpa only [Test.paired_left, Test.paired_right, ← Finset.sum_add_distrib, Test.loss_pair]
    using add_le_add (ha N) (hb N)

end Evidence

end Rati.LogicalInduction

/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.Propositional
import Rati.LogicalInduction.Evidence
import Rati.LogicalInduction.Structure

/-!
# Four-valued evidence and logical induction

In Belnap–Dunn semantics, positive and negative support for a proposition are
separate bits. Both or neither can hold. Each is an ordinary Boolean security
even when the underlying logic permits contradictory reports.

The moving test tracks the identity relating the four observations. For one
fixed atom we also characterize exactly which constant quotes are safe against
all traders on the full four-state space.
-/

namespace Rati.LogicalInduction.FourValued

open Complete MovingClaims

abbrev State := Bool × Bool

inductive Connective
  | conj
  | disj
  deriving Countable, DecidableEq

abbrev Formula (α : Type*) := PropExpr α Connective

def Formula.conj {α : Type*} (x y : Formula α) : Formula α := .binary .conj x y
def Formula.disj {α : Type*} (x y : Formula α) : Formula α := .binary .disj x y

inductive Observation where
  | positive
  | negative
  | both
  | neither
  deriving Countable, DecidableEq

open Observation

variable {α : Type*}

def combine : Connective → State → State → State
  | .conj, x, y => (x.1 && y.1, x.2 || y.2)
  | .disj, x, y => (x.1 || y.1, x.2 && y.2)

def interpret (v : α → State) : Formula α → State := PropExpr.fold v Prod.swap combine

def observe (s : State) : Observation → Bool
  | .positive => s.1
  | .negative => s.2
  | .both => s.1 && s.2
  | .neither => !(s.1 || s.2)

def payoff (s : State) (o : Observation) : ℚ := if observe s o then 1 else 0

abbrev Claim (α : Type*) := Formula α × Observation

/-- Releasing a formula asserts positive support. Releasing its negation
asserts negative support and does not retract the earlier report. -/
def system (release : ℕ → Set (Formula α)) :
    Evidence (α → State) (Claim α) (Formula α) where
  eval v c := payoff (interpret v c.1) c.2
  unit _ _ := by unfold payoff; split <;> norm_num
  accepts x v := (interpret v x).1 = true
  release := release

instance (release : ℕ → Set (Formula α)) (x : Formula α) :
    DecidablePred ((system release).accepts x) :=
  fun v => inferInstanceAs (Decidable ((interpret v x).1 = true))

theorem all_both (x : Formula α) : interpret (fun _ => (true, true)) x = (true, true) := by
  refine PropExpr.invariant _ _ _ (fun s => s = (true, true))
    (fun _ => rfl) ?_ ?_ x
  · rintro _ rfl
    rfl
  · rintro op _ _ rfl rfl
    cases op <;> rfl

theorem survives (release : ℕ → Set (Formula α)) :
    (system release).Survives (fun _ => (true, true)) :=
  fun _ x _ => congrArg Prod.fst (all_both x)

/-- The claim for conflict is definable in the object language. -/
theorem conflict (v : α → State) (x : Formula α) :
    observe (interpret v x) both = observe (interpret v (.conj x (.neg x))) positive := rfl

/-- Neither sign is supported exactly when excluded middle lacks positive support. -/
theorem gap (v : α → State) (x : Formula α) :
    observe (interpret v x) neither = !(observe (interpret v (.disj x (.neg x))) positive) := rfl

/-- A single atom may be supported and refuted without forcing a distinct atom. -/
theorem nonexplosion (a b : α) (hne : a ≠ b) :
    ∃ v ∈ (system (fun _ => {.atom a, .neg (.atom a)})).stream.limit,
      interpret v (.atom a) = (true, true) ∧ interpret v (.atom b) = (false, false) := by
  classical
  let v (i : α) : State := (decide (i = a), decide (i = a))
  refine ⟨v, ?_, by simp [interpret, PropExpr.fold, v],
    by simp [interpret, PropExpr.fold, v, hne.symm]⟩
  rw [Evidence.mem_limit]
  intro d x hx
  change x = .atom a ∨ x = .neg (.atom a) at hx
  rcases hx with rfl | rfl <;> simp [system, interpret, PropExpr.fold, v]

/-- Positive + negative + neither − both = 1. -/
def balance (x : Formula α) : Test (Claim α) where
  terms := [((x, positive), 1), ((x, negative), 1), ((x, neither), 1), ((x, both), -1)]
  upper := 1
  weight := 1
  nonneg := zero_le_one

theorem balance_quote (x : Formula α) (q : Claim α → ℚ) :
    (balance x).quote q = q (x, positive) + q (x, negative) + q (x, neither) - q (x, both) := by
  simp [balance, Test.quote]
  ring

def balance_identity (release : ℕ → Set (Formula α)) (n : ℕ) (x : Formula α) :
    (system release).Identity n (balance x) := by
  apply Evidence.law
  intro v
  rw [balance_quote]
  change payoff (interpret v x) positive + payoff (interpret v x) negative +
    payoff (interpret v x) neither - payoff (interpret v x) both = 1
  obtain ⟨p, q⟩ := interpret v x
  cases p <;> cases q <;> norm_num [payoff, observe]

/-- Fresh formulas may vary by schedule and day. The same market controls
each schedule's total squared violation, with a possibly different constant. -/
theorem balance_market [Countable α] (release : ℕ → Set (Formula α))
    (queries : ℕ → ℕ → Formula α) :
    ∃ P : Market (Claim α) ℚ,
      SatisfiesCompleteLIA (system release).stream (system release).eval P ∧
      ∀ k, ∃ B : ℚ, ∀ N, ∑ n ∈ Finset.range (N + 1),
        (P n (queries k n, positive) + P n (queries k n, negative) +
         P n (queries k n, neither) - P n (queries k n, both) - 1)^2 ≤ B := by
  obtain ⟨P, _, core, h⟩ := Evidence.equality_market (survives release)
    (fun k n => balance (queries k n))
  refine ⟨P, core, fun k => ?_⟩
  have hweight (x : Formula α) : (balance x).weight = 1 := rfl
  have hupper (x : Formula α) : (balance x).upper = 1 := rfl
  simpa only [balance_quote, hweight, hupper, one_mul] using
    h k (fun n => ⟨balance_identity release n (queries k n)⟩)

/-! ## Exactly which joint prices can two marginals hide? -/

/-- A static market for the four observations of one atom, with all four
states remaining plausible and unrestricted trading. -/
def Safe (q : Observation → ℚ) :=
  IsLogicalInductorStream (WorldStream.const Set.univ) payoff Set.univ (fun _ => q)

/-- State prices inferred by replication. -/
def mass (q : Observation → ℚ) : State → ℚ
  | (true, true) => q both
  | (true, false) => q positive - q both
  | (false, true) => q negative - q both
  | (false, false) => q neither

/-- A ticket delivers one unit precisely when the state is realized. -/
noncomputable def ticket : State → Portfolio Observation ℚ
  | (true, true) => Finsupp.single both 1
  | (true, false) => Finsupp.single positive 1 + Finsupp.single both (-1)
  | (false, true) => Finsupp.single negative 1 + Finsupp.single both (-1)
  | (false, false) => Finsupp.single neither 1

theorem ticket_profit (q : Observation → ℚ) (s w : State) (n : ℕ) :
    portfolioProfit (fun _ => q) payoff (ticket s) w n =
      (if w = s then 1 else 0) - mass q s := by
  rcases s with ⟨a, b⟩
  rcases w with ⟨c, d⟩
  cases a <;> cases b <;> cases c <;> cases d <;>
    simp [ticket, portfolioProfit_add, portfolioProfit_single, portfolioProfit_neg,
      mass, payoff, observe] <;> ring

/-- A trade that never loses cannot earn strictly positive profit in any state. -/
theorem Safe.no_gain {q : Observation → ℚ} (hq : Safe q) (p : Portfolio Observation ℚ)
    (h : ∀ n w, 0 ≤ portfolioProfit (fun _ => q) payoff p w n) (s : State) :
    portfolioProfit (fun _ => q) payoff p s 0 ≤ 0 := by
  by_contra! pos
  apply hq (fun _ => p) (Set.mem_univ _)
  have live : s ∈ (WorldStream.const (Set.univ : Set State)).limit := by simp
  exact exploitsStream_of_nonneg_and_inf_gain live pos (fun n w _ => h n w)
    (fun N => ⟨N, le_rfl, le_rfl⟩)

theorem Safe.pos {q : Observation → ℚ} (hq : Safe q) (s : State) : 0 < mass q s := by
  by_contra! h
  have no := hq.no_gain (ticket s) (fun n w => by
    rw [ticket_profit]
    split <;> linarith) s
  rw [ticket_profit, ite_eq_left rfl] at no
  linarith

theorem Safe.normalized {q : Observation → ℚ} (hq : Safe q) :
    ∑ s, mass q s = 1 := by
  let p := ticket (true, true) + ticket (true, false) + ticket (false, true) + ticket (false, false)
  have price (n : ℕ) (w : State) :
      portfolioProfit (fun _ => q) payoff p w n = 1 - ∑ s, mass q s := by
    rcases w with ⟨a, b⟩
    cases a <;> cases b <;>
      simp [p, portfolioProfit_add, ticket_profit, Fintype.sum_prod_type] <;> ring
  rcases lt_trichotomy (∑ s, mass q s) 1 with lt | eq | gt
  · have no := hq.no_gain p (fun n w => by rw [price]; linarith) (true, true)
    rw [price] at no
    linarith
  · exact eq
  · have no := hq.no_gain (-p)
      (fun n w => by rw [portfolioProfit_neg, price]; linarith) (true, true)
    rw [portfolioProfit_neg, price] at no
    linarith

/-- State prices are a positive probability law exactly in safe static markets. -/
theorem safe_iff (q : Observation → ℚ) :
    Safe q ↔ (∀ s, 0 < mass q s) ∧ ∑ s, mass q s = 1 := by
  refine ⟨fun h => ⟨h.pos, h.normalized⟩, ?_⟩
  rintro ⟨pos, norm⟩
  have li := probMeasure_isLogicalInductor Finset.univ (mass q) (fun s _ => pos s) payoff
  have repr (o : Observation) : ∑ s, mass q s * payoff s o = q o := by
    cases o <;>
      simp [Fintype.sum_prod_type, mass, payoff, observe]
  simpa only [Safe, norm, repr, div_one, Finset.coe_univ] using li

/-- A proposed joint price z for marginals p and n determines the price
of neither by the balance law. -/
def quotes (p n z : ℚ) : Observation → ℚ
  | .positive => p
  | .negative => n
  | .both => z
  | .neither => 1 - p - n + z

/-- The strict Fréchet bounds are exact here. At an endpoint one state has
a free ticket, and buying it repeatedly exploits the market. -/
theorem safe_quotes (p n z : ℚ) :
    Safe (quotes p n z) ↔ max 0 (p + n - 1) < z ∧ z < min p n := by
  rw [safe_iff, max_lt_iff, lt_min_iff]
  constructor
  · rintro ⟨h, _⟩
    have tt := h (true, true)
    have tf := h (true, false)
    have ft := h (false, true)
    have ff := h (false, false)
    simp only [mass, quotes] at tt tf ft ff
    exact ⟨⟨tt, by linarith⟩, by linarith, by linarith⟩
  · rintro ⟨⟨h₁, h₂⟩, h₃, h₄⟩
    constructor
    · rintro ⟨a, b⟩
      cases a <;> cases b <;> simp only [mass, quotes] <;> linarith
    · simp [Fintype.sum_prod_type, mass, quotes]

/-- One additional joint quote determines every state price. -/
theorem Safe.determined {q : Observation → ℚ} (hq : Safe q) :
    q = quotes (q positive) (q negative) (q both) := by
  have h := hq.normalized
  simp [Fintype.sum_prod_type, mass] at h
  funext o
  cases o <;> simp [quotes]
  linarith

/-- An intervention costs 1/2 and earns a unit on either conflict or lack of
support. The two unrestricted markets agree on both marginal prices but
suggest opposite decisions. -/
theorem opposite_decisions :
    ∃ q r : Observation → ℚ, Safe q ∧ Safe r ∧
      q positive = r positive ∧ q negative = r negative ∧
      q both + q neither < 1 / 2 ∧ 1 / 2 < r both + r neither := by
  refine ⟨quotes (1/2) (1/2) (1/8), quotes (1/2) (1/2) (3/8), ?_, ?_, rfl, rfl, ?_, ?_⟩ <;>
    norm_num [safe_quotes, quotes, max_lt_iff, lt_min_iff]

end Rati.LogicalInduction.FourValued

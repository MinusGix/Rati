/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.CompactPanelAmplified

/-!
# The amplified tests in evidence form

Every price check has two finite parts. A row must cover future
floors on the first panel and price constant portfolios accurately
at the requested scales on the second. No prices outside the given
menu, benchmark market or trading programs enter this definition.
-/

namespace Rati.LogicalInduction.Compact

open Finset

namespace Panel

open Universal
open Adaptive (Policy)

variable {Φ World C V : Type*} {W : WorldStream World} {eval : World → Φ → ℚ}
  {D : ℕ → Set (Φ → ℚ)} {A : Set (Φ → ℚ)} {s : Set World} {p r : Φ → ℚ}
  {P Q : Market Φ ℚ} {e : ℕ → ℚ} {q : Portfolio Φ ℚ}
  {m n i : ℕ} {a b d ε : ℚ}

open Filter
open Universal

variable {u : Ultrafilter (Φ → ℚ)} {F : Finset Φ}
  {H : (Φ → ℚ) → Portfolio Φ ℚ} {y z : (Φ → ℚ) → ℚ}

namespace Scaled


/-- Test today's identities at the sizes specified in E. -/
def allowed (s : Set World) (eval : World → Φ → ℚ)
    (A : Set (Φ → ℚ)) (E : Finset (Check Φ)) :=
  {p ∈ A | ∀ x ∈ E, ∀ w ∈ s, Pass s eval (eval w) p x}

def FutureTest (W : WorldStream World) (eval : World → Φ → ℚ)
    (i : ℕ) (A : Set (Φ → ℚ)) (a : ℚ) :=
  ∀ E, Panel.FutureTest W eval i (allowed (W.atDay i) eval A E) a

def FutureBudget (W : WorldStream World) (eval : World → Φ → ℚ)
    (D : ℕ → Set (Φ → ℚ)) :=
  (∀ n, (D n).Nonempty) ∧ ∃ m e, FiniteCost e ∧
    ∀ n ≥ m, FutureTest W eval n (D n) (e n)

def Priceable (W : WorldStream World) (eval : World → Φ → ℚ)
    (D : ℕ → Set (Φ → ℚ)) :=
  (∀ n, (D n).Nonempty) ∧ (∀ n, FiniteUpside (W.atDay n) eval Set.univ) ∧
    ((∀ n, (W.atDay n).Nonempty) → Persists W eval ∧ FutureBudget W eval D)

theorem allowed_eq {w} (hw : w ∈ s) (E : Finset (Check Φ)) :
    allowed s eval A E = restrict s eval (eval w) A E := by
  ext p
  refine ⟨fun h => ⟨h.1, fun x hx => h.2 x hx w hw⟩, fun h => ⟨h.1, ?_⟩⟩
  intro x hx v hv flat
  rw [edge, flat_eq flat hv hw]
  exact h.2 x hx flat

theorem future_iff {f : ℕ → ℕ} (rule : Horizon W eval f e) (cost : FiniteCost e)
    (sample : Samples W eval f Q) (live : ∀ n, (W.atDay n).Nonempty) :
    FutureBudget W eval D ↔ Budget W eval Q D := by
  have eq (n) (E) : allowed (W.atDay n) eval (D n) E =
      restrict (W.atDay n) eval (Q n) (D n) E := by
    obtain ⟨w, hw, hit⟩ := sample n
    rw [hit]
    exact allowed_eq (W.anti (rule.later n) hw) _
  constructor
  · rintro ⟨filled, m, g, paid, pass⟩
    refine ⟨filled, m, _, paid.add cost, fun n late E => ?_⟩
    rw [← eq n E]
    exact (pass n late E).test rule sample
  rintro ⟨filled, m, g, paid, pass⟩
  refine ⟨filled, m, _, paid.add cost, fun n late E => ?_⟩
  rw [eq n E]
  exact (pass n late E).future rule sample live

theorem FutureBudget.select (live : ∀ n, (W.atDay n).Nonempty)
    (all : UniformlyResolves W eval) (cap : ∀ n, FiniteUpside (W.atDay n) eval Set.univ)
    (keep : Persists W eval) (pass : FutureBudget W eval D) :
    Selects C V W eval D := by
  obtain ⟨f, rule⟩ := all.horizon (e := fun i => (1 / 2 : ℚ) ^ (i+1)) (fun _ => by positivity)
  obtain ⟨Q, sample⟩ := samples_exist live eval f
  exact Budget.select (rule.safe half_cost all.resolves cap keep sample)
    ((future_iff rule half_cost sample live).mp pass)

theorem Priceable.select (all : UniformlyResolves W eval) (ok : Priceable W eval D) :
    Selects C V W eval D := by
  obtain ⟨filled, cap, tail⟩ := ok
  by_cases live : ∀ n, (W.atDay n).Nonempty
  case neg => exact ((stopped live).mpr (And.intro filled cap)).select
  exact (tail live).2.select live all cap (tail live).1

theorem future_attack (live : ∀ n, (W.atDay n).Nonempty)
    (contracts : Contracts W eval) (fail : ¬ FutureBudget W eval D) :
    ∃ z, Risk.Backed W eval z ∧ Wins W eval D z := by
  obtain ⟨f, rule⟩ := contracts.horizon
  obtain ⟨Q, sample⟩ := samples_exist live eval f
  exact attack (funding contracts rule half_cost sample)
    (fun ok => fail ((future_iff rule half_cost sample live).mpr ok))

theorem necessary (live : ∀ n, (W.atDay n).Nonempty)
    (contracts : Contracts W eval) (ok : Individual W eval D) :
    FutureBudget W eval D := by
  by_contra bad
  obtain ⟨_, low, high⟩ := future_attack live contracts bad
  exact ok.reject low (high.forces live)

theorem future_criterion [Nonempty (C → V)] (live : ∀ n, (W.atDay n).Nonempty)
    (contracts : Contracts W eval)
    (cap : ∀ n, FiniteUpside (W.atDay n) eval Set.univ) (keep : Persists W eval) :
    (Individual W eval D ↔ FutureBudget W eval D) ∧
    (Joint W eval D ↔ FutureBudget W eval D) ∧
    (Selects C V W eval D ↔ FutureBudget W eval D) ∧
    ((∃ z, Risk.Backed W eval z ∧ Wins W eval D z) ↔ ¬ FutureBudget W eval D) := by
  have sel : FutureBudget W eval D → Selects C V W eval D :=
    FutureBudget.select live contracts.uniform cap keep
  have need : Individual W eval D → FutureBudget W eval D := necessary live contracts
  exact ⟨⟨need, fun ok => (sel ok).joint.individual⟩,
    ⟨fun h => need h.individual, fun ok => (sel ok).joint⟩, ⟨fun h => need h.joint.individual, sel⟩,
    ⟨fun ⟨_, low, high⟩ ok => (sel ok).joint.individual.reject low (high.forces live),
      future_attack live contracts⟩⟩

end Scaled
end Panel

end Rati.LogicalInduction.Compact

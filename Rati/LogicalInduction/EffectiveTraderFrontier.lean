/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.EffectiveTraderReach
import Rati.LogicalInduction.EffectiveBarrier

/-!
# Exactly when a retreating set of winners defeats a trader class

All claims are free. One world pays nothing. Every other possible world
pays one on a single claim with index at least the current eligibility
cutoff. For any class with matching bounds on the names it can reach
and the purchases it can make, the criterion is eventual domination.
-/

namespace Rati.LogicalInduction.Universal.Effective.Frontier

open Finset
open scoped Groups.Program

variable {g f : ℕ → ℕ} {T : Trader ℕ ℚ} {A : Set (Trader ℕ ℚ)} {B : Set (ℕ → ℕ)}

/-- World zero survives forever. World j + 1 pays on claim j. -/
def worlds (mono : Monotone g) : WorldStream ℕ where
  atDay i := {w | w = 0 ∨ g i < w}
  anti := by
    intro i k le w mem
    exact mem.imp_right (lt_of_le_of_lt (mono le))

def payoff (w j : ℕ) : ℚ := if w = j + 1 then 1 else 0

theorem payoff_prim : Primrec₂ payoff :=
  Primrec.ite (Primrec.eq.comp Primrec.fst (Primrec.succ.comp Primrec.snd))
    (Primrec.const 1) (Primrec.const 0)

theorem limit (inc : StrictMono g) : (worlds inc.monotone).limit = {0} := by
  ext w
  rw [WorldStream.limit, Set.mem_iInter]
  exact ⟨fun h => (h w).resolve_right (not_lt_of_ge (inc.id_le _)), fun h _ => Or.inl h⟩

theorem unit (w j : ℕ) : |payoff w j| ≤ 1 := by
  unfold payoff
  split <;> simp

/-- A bound through n includes the names of earlier purchases. -/
def Within (T : Trader ℕ ℚ) (f : ℕ → ℕ) : Prop :=
  ∀ n, ∀ i ≤ n, ∀ j ∈ (T i).support, j < f n

theorem zero_profit (mono : Monotone g) (bound : Within T f) (n : ℕ) (passed : f n ≤ g n)
    (w : ℕ) (mem : w ∈ (worlds mono).atDay n) : worldProfit 0 payoff T w n = 0 := by
  refine sum_eq_zero fun i hi => ?_
  have le := Nat.le_of_lt_succ (mem_range.mp hi)
  refine sum_eq_zero fun j hj => ?_
  have ne : w ≠ j + 1 := by
    have reach := bound n i le j hj
    rcases mem with zero | large <;> omega
  simp [payoff, ne]

theorem no_gain (mono : Monotone g) (bound : Within T f) (passed : ∃ N, ∀ n ≥ N, f n ≤ g n) :
    ¬ ExploitsStream (worlds mono) payoff 0 T := by
  obtain ⟨N, past⟩ := passed
  rintro ⟨⟨b, risk⟩, gains⟩
  have localCap (i : ℕ) : FiniteUpside ((worlds mono).atDay i) payoff Set.univ :=
    finiteUpside_of_bounded (fun j => ⟨1, fun w _ => unit w j⟩)
  obtain ⟨K, nn, bounded⟩ := upper_prefix localCap (fun _ => trivial) risk N
  obtain ⟨n, w, live, big⟩ := gains K
  rcases le_total n N with le | le
  · exact big.not_ge (bounded _ le _ live).2
  exact big.not_ge ((zero_profit mono bound n (past _ le) w live).symm ▸ nn)

/-- The order used for necessity has one name, and quantity n at date n. -/
noncomputable def buy (f : ℕ → ℕ) : Trader ℕ ℚ := fun n => Finsupp.single (f n) n

theorem exploits (mono : Monotone g) (hits : ∀ N, ∃ n ≥ N, g n ≤ f n) :
    ExploitsStream (worlds mono) payoff 0 (buy f) := by
  have gain (w n) : 0 ≤ dayProfit 0 payoff (buy f) w n := by
    simp only [dayProfit, buy, portfolioProfit_single, Pi.zero_apply, sub_zero, payoff]
    split <;> positivity
  refine ⟨⟨0, fun n w _ => by rw [neg_zero]; exact sum_nonneg fun i _ => gain w i⟩, fun M => ?_⟩
  obtain ⟨N, lt⟩ := exists_nat_gt M
  obtain ⟨n, le, hit⟩ := hits N
  have here : dayProfit 0 payoff (buy f) (f n + 1) n = n := by
    simp [dayProfit, buy, payoff]
  exact ⟨n, f n + 1, Or.inr (Nat.lt_succ_of_le hit),
    (lt.trans_le (Nat.cast_le.mpr le)).trans_le
      (here.symm.le.trans (single_le_sum (fun i _ => gain (f n + 1) i)
        (mem_range.mpr (Nat.lt_succ_self _))))⟩

/-- The threshold for any class with a matching family of name bounds.
There is no common date by which all traders need to have been excluded. -/
theorem criterion (mono : Monotone g)
    (bounded : ∀ T ∈ A, ∃ f ∈ B, Within T f) (orders : ∀ f ∈ B, buy f ∈ A) :
    IsLogicalInductorStream (worlds mono) payoff A 0 ↔
      ∀ f ∈ B, ∃ N, ∀ n ≥ N, f n < g n := by
  constructor
  · intro safe f hf
    by_contra! hits
    exact safe _ (orders _ hf) (exploits mono hits)
  intro large T ht
  obtain ⟨f, hf, bound⟩ := bounded T ht
  obtain ⟨N, late⟩ := large f hf
  exact no_gain mono bound ⟨N, fun n hn => (late n hn).le⟩

/-- Regardless of how quickly the possible winners retreat, one
mathematical schedule buys a winner at each date. -/
theorem not_unrestricted (mono : Monotone g) :
    ¬ IsLogicalInductorStream (worlds mono) payoff Set.univ 0 :=
  fun safe => safe (buy g) trivial (exploits mono fun N => ⟨N, le_rfl, le_rfl⟩)

/-- This market has a surviving zero world and entirely computable
prices and payoffs. Every effective portfolio eventually pays zero
on every remaining world. -/
theorem separation :
    (worlds barrier_strict.monotone).limit = {0} ∧
    IsLogicalInductorStream (worlds barrier_strict.monotone) payoff (schedules ℕ) 0 ∧
    ¬ IsLogicalInductorStream (worlds barrier_strict.monotone) payoff Set.univ 0 := by
  refine ⟨limit barrier_strict, fun T ht => ?_, not_unrestricted _⟩
  obtain ⟨f, comp, bound⟩ := bounded_names ht
  obtain ⟨N, late⟩ := barrier_dominates f comp
  exact no_gain _ bound ⟨N, fun n hn => (late n hn).le⟩

end Rati.LogicalInduction.Universal.Effective.Frontier

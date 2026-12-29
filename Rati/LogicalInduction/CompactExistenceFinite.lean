/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.CompactExistenceOrder

/-!
# Finite menus and finitely many funded traders

Once losses have a lower bound, safety for a finite team is equivalent
to a common integer profit ceiling. At fixed ceiling, compactness of the
independent finite price menus makes the parameter set closed. A single
funded trader already realizes every countable union of closed sets.
-/

namespace Rati.LogicalInduction.Compact

open Finset

namespace Existence

open Profile (Bits Path Strategy quote tape)
open OpenFrontier Universal.Effective

variable {I : Type*} {T : Family I} {D : Prices}
  {u v : Bits} {P Q : Path} {i n j k : ℕ} {L : Bits → List ℕ → Prop}
variable {S : Set Bits} {a : ℕ → ℕ}

def capped (T : Family I) (D : Prices) (k : ℕ) : Set Bits :=
  {u | ∃ P, Admits D P ∧ ∀ i n w, w ∈ bits.atDay n →
    worldProfit P bitPayoff (T u i P) w n ≤ k}

def FiniteMenus (D : Prices) := ∀ n j, (D n j).Finite

theorem mark_read (h : Local T) (i : I) (n : ℕ) :
    Reads fun x w => worldProfit (market x) bitPayoff (T (parameter x) i (market x)) w n :=
  through_day price_reads (h i) bitPayoff n

theorem capped_closed (h : Local T) (finite : FiniteMenus D) (k : ℕ) :
    Profile.Closed (capped T D k) := by
  classical
  intro u out
  by_contra! approx
  let menu (c : ℕ × ℕ) := (finite c.1 c.2).toFinset
  let pass (m : ℕ) (x : ℕ × ℕ → ℚ) :=
    ∃ v, Profile.Same m u v ∧ ∀ i n w, w ∈ bits.atDay n →
      worldProfit (Function.curry x) bitPayoff (T v i (Function.curry x)) w n ≤ k
  have trials (S : Finset ℕ) (F : Finset (ℕ × ℕ)) :
      ∃ x, (∀ m ∈ S, pass m x) ∧ ∀ c ∈ F, x c ∈ menu c := by
    obtain ⟨v, same, P, ok, cap⟩ := approx (S.sup id)
    exact ⟨Function.uncurry P, fun m hm => ⟨v, same.mono (le_sup (f := id) hm), cap⟩,
      fun c _ => (finite c.1 c.2).mem_toFinset.mpr (ok c.1 c.2)⟩
  obtain ⟨x, allowed, hits⟩ := select menu pass trials
  let P := Function.curry x
  apply out
  refine ⟨P, fun n j => (finite n j).mem_toFinset.mp (allowed (n, j)), fun i n w live => ?_⟩
  obtain ⟨F, read⟩ := mark_read h i n (merge u P)
  let m := F.sup id + 1
  obtain ⟨y, good, agree⟩ := hits {m} (F.image Nat.unpair)
  obtain ⟨v, same, cap⟩ := good m (mem_singleton_self _)
  have eq := read (merge v (Function.curry y)) fun j hj =>
    Prod.ext (same j (Nat.lt_succ_of_le (le_sup (f := id) hj)))
      (agree _ (mem_image_of_mem _ hj))
  have val := congrFun eq w
  simp only [market_merge, parameter_merge] at val
  exact val.trans_le (cap i n w live)

/-- Only pointwise existence of a loss bound is needed. The bound
can depend on both the market and the external parameter. -/
theorem common_iff [Finite I]
    (low : ∀ u i P, Admits D P → BoundedBelowStream bits bitPayoff P (T u i P)) :
    ∀ u, u ∈ region T D ↔ ∃ k, u ∈ capped T D k := by
  classical
  let := Fintype.ofFinite I
  intro u
  constructor
  · rintro ⟨P, legal, ok⟩
    have ceiling (i) : ∃ k : ℕ, ∀ n w, w ∈ bits.atDay n →
        worldProfit P bitPayoff (T u i P) w n ≤ k := by
      have cap : ¬ UnboundedAboveStream bits bitPayoff P (T u i P) :=
        fun big => protects_iff.mp ok i ⟨low u i P legal, big⟩
      unfold UnboundedAboveStream at cap
      push Not at cap
      obtain ⟨B, bound⟩ := cap
      obtain ⟨k, le⟩ := exists_nat_ge B
      exact ⟨k, fun n w hw => (bound n w hw).trans le⟩
    choose k upper using ceiling
    exact ⟨univ.sup k, P, legal, fun i n w live =>
      (upper i n w live).trans (Nat.cast_le.mpr (le_sup (mem_univ i)))⟩
  rintro ⟨k, P, hp, cap⟩
  refine ⟨P, hp, protects_iff.mpr fun i win => ?_⟩
  obtain ⟨n, w, live, over⟩ := win.2 k
  exact over.not_ge (cap _ _ _ live)

theorem finite_upper [Finite I] (h : Local T) (finite : FiniteMenus D)
    (low : ∀ u i P, Admits D P → BoundedBelowStream bits bitPayoff P (T u i P)) :
    Profile.FSigma (region T D) :=
  ⟨_, capped_closed h finite, common_iff low⟩

theorem binary_finite : FiniteMenus binary := by
  intro n j
  exact (Set.finite_singleton (1 : ℚ)).insert 0

theorem binary_quote (u : Bits) : Admits binary (quote u) := by
  intro n j
  change quote u n j = 0 ∨ quote u n j = 1
  unfold quote
  split <;> simp

theorem quiet_realization (live : ∃ P, Admits D P) (h : Profile.FSigma S) :
    ∃ T : Family Unit, Local T ∧ Timely T ∧ Funded T ∧ region T D = S := by
  obtain ⟨P, prices⟩ := live
  obtain ⟨f, past, law⟩ := h.schedule
  let F (u : Bits) (_ : Unit) (_ : Path) := f u
  have read : Read F := fun _ j => (past.read j).comp (u := parameter) param_reads
  have start : Early F := fun _ _ _ _ _ _ => rfl
  refine ⟨_, read.locality, start.causal, bet_funded _, ?_⟩
  ext u
  rw [law]
  constructor
  · rintro ⟨Q, _, ok⟩
    exact bet_iff.mp ok ()
  exact fun ok => ⟨P, prices, bet_iff.mpr fun _ => ok⟩

theorem finite_iff : Profile.FSigma S ↔
    ∃ T : Family Unit, Local T ∧ Timely T ∧ Funded T ∧ region T binary = S := by
  constructor
  · exact quiet_realization ⟨_, binary_quote (fun _ => false)⟩
  rintro ⟨T, read, _, floor, rfl⟩
  exact finite_upper read binary_finite fun u i P _ => ⟨1, floor u i P⟩

end Existence

end Rati.LogicalInduction.Compact

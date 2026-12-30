/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.CompactBandWindow

/-!
# Trading the sampled diagonal on separated dates

Replace every price read on virtual date `i` by the actual quote for
claim `t i` on date `s i`. Place the order on that cell and leave the
intervening dates empty. By the next order, the previous claim has
settled true. At each trading date the attainable cumulative profits
are exactly those of the virtual trader on the sampled path.
-/

namespace Rati.LogicalInduction.Compact.Band

open Finset OpenFrontier
open Profile (Bits Path)
open Profile.Syntax (Code Feature Legal code)

variable {s t : ℕ → ℕ} {r : ℕ → Feature} {i n : ℕ}

/-- The virtual market offers the same sampled price across each row. -/
def sample (s t : ℕ → ℕ) (P : Path) : Path := fun i _ => P (s i) (t i)

/-- A possible gain strictly above the threshold before the deadline. -/
def Peaks (P : Path) (T : Trader ℕ ℚ) (B : ℚ) (N : ℕ) : Prop :=
  ∃ n < N, ∃ w ∈ bits.atDay n, B < worldProfit P bitPayoff T w n

namespace Transport

theorem dates (plan : Itinerary s t) : StrictMono s :=
  strictMono_nat_of_lt_succ fun i => (plan.1 i).trans_lt (plan.2 i)

theorem claims (plan : Itinerary s t) : StrictMono t :=
  strictMono_nat_of_lt_succ fun i => (plan.2 i).trans_le (plan.1 _)

def lift (s t : ℕ → ℕ) : Feature → Feature
  | .const a => .const a
  | .price i _ => .price (s i) (t i)
  | .add x y => .add (lift s t x) (lift s t y)
  | .mul x y => .mul (lift s t x) (lift s t y)
  | .max x y => .max (lift s t x) (lift s t y)
  | .safeInv x => .safeInv (lift s t x)

theorem evaluate (s t : ℕ → ℕ) (P : Path) (x : Feature) :
    (lift s t x).eval P = x.eval (sample s t P) := by
  induction x <;> simp [lift, ExpressibleFeature.eval, sample, *]

theorem rank (plan : Itinerary s t) (x : Feature) : (lift s t x).rank ≤ s x.rank := by
  induction x with
  | const => exact Nat.zero_le _
  | price => exact le_rfl
  | safeInv _ h => exact h
  | add _ _ a b | mul _ _ a b | max _ _ a b =>
    exact max_le (a.trans ((dates plan).monotone (le_max_left ..)))
      (b.trans ((dates plan).monotone (le_max_right ..)))

/-- Bounded search suffices because a strictly increasing date map satisfies i ≤ s i. -/
def index (s : ℕ → ℕ) (n : ℕ) := Nat.findGreatest (fun i => s i = n) n

theorem index_at (inc : StrictMono s) (i : ℕ) : index s (s i) = i :=
  inc.injective (Nat.findGreatest_spec (P := fun j => s j = s i) (inc.id_le i) rfl)

def row (s t : ℕ → ℕ) (r : ℕ → Feature) (n : ℕ) : DayStrategy ℕ ℚ :=
  let i := index s n
  if s i = n then ⟨[(t i, lift s t (r i))]⟩ else ⟨[]⟩

def compile (plan : Itinerary s t) (ok : Legal r) : Code where
  day := row s t r
  causal n := by
    unfold row
    dsimp only
    split
    · next h =>
      exact max_le (((rank plan _).trans ((dates plan).monotone (ok _))).trans_eq h)
        (Nat.zero_le _)
    exact Nat.zero_le _

variable (plan : Itinerary s t) (ok : Legal r) (P : Path) (v : Bits)

theorem active (i : ℕ) :
    dayProfit P bitPayoff ((compile plan ok).toTrader P) v (s i) =
      dayProfit (sample s t P) bitPayoff ((code ok).toTrader (sample s t P)) (v ∘ t) i := by
  simp [dayProfit, compile, row, index_at (dates plan), Profile.Syntax.code, ExprStrategy.toTrader,
    DayStrategy.toPortfolio, evaluate, bitPayoff, sample]

theorem idle (miss : ¬ ∃ i, s i = n) :
    dayProfit P bitPayoff ((compile plan ok).toTrader P) v n = 0 := by
  have off : s (index s n) ≠ n := fun h => miss ⟨_, h⟩
  simp [dayProfit, compile, row, off, ExprStrategy.toTrader, DayStrategy.toPortfolio]

/-- Equality holds even for arbitrary assignments of the actual bits. -/
theorem profit (i : ℕ) :
    worldProfit P bitPayoff ((compile plan ok).toTrader P) v (s i) =
      worldProfit (sample s t P) bitPayoff ((code ok).toTrader (sample s t P)) (v ∘ t) i := by
  have inc := dates plan
  have sub : (range (i+1)).image s ⊆ range (s i + 1) := by
    intro n hn
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hn
    exact mem_range.mpr <| Nat.lt_succ_of_le (inc.monotone (Nat.le_of_lt_succ (mem_range.mp hj)))
  rw [worldProfit, worldProfit, ← sum_subset sub, sum_image inc.injective.injOn]
  · exact sum_congr rfl fun j _ => active plan ok P v j
  intro n hn miss
  apply idle
  rintro ⟨j, rfl⟩
  have le := inc.le_iff_le.mp (Nat.le_of_lt_succ (mem_range.mp hn))
  exact miss (mem_image.mpr ⟨j, mem_range.mpr (Nat.lt_succ_of_le le), rfl⟩)

include plan in
theorem live (hw : v ∈ bits.atDay (s i)) : v ∘ t ∈ bits.atDay i :=
  fun j lt => hw _ ((plan.2 j).trans_le ((dates plan).monotone lt))

/-- Any virtual settlement at i can occur at the corresponding actual trade. -/
theorem attain {w : Bits} (hw : w ∈ bits.atDay i) :
    ∃ v ∈ bits.atDay (s i), worldProfit P bitPayoff ((compile plan ok).toTrader P) v (s i) =
      worldProfit (sample s t P) bitPayoff ((code ok).toTrader (sample s t P)) w i := by
  let v : Bits := fun j => if j < s i then true else w (index t j)
  have eq : v ∘ t = w := by
    funext j
    simp only [Function.comp_apply, v, index_at (claims plan)]
    split
    · next lt => exact (hw j ((dates plan).lt_iff_lt.mp ((plan.1 j).trans_lt lt))).symm
    rfl
  exact ⟨v, fun _ h => ite_eq_left h, (profit plan ok P v i).trans (by rw [eq])⟩

theorem funded (fund : Profile.Funded (code ok).toTrader) :
    Profile.Funded (compile plan ok).toTrader := by
  intro P n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro v hv
    by_cases hit : ∃ i, s i = n
    · obtain ⟨i, rfl⟩ := hit
      rw [profit]
      exact fund _ _ _ (live plan v hv)
    cases n with
    | zero => rw [worldProfit_zero, idle plan ok P v hit]; norm_num
    | succ n =>
      rw [worldProfit_succ, idle plan ok P v hit, add_zero]
      exact ih n (Nat.lt_succ_self _) v (bits.anti (Nat.le_succ n) hv)

theorem peaks (B : ℚ) (N : ℕ)
    (hit : Peaks (sample s t P) ((code ok).toTrader (sample s t P)) B N) :
    Peaks P ((compile plan ok).toTrader P) B (s N) := by
  obtain ⟨i, lt, w, hw, high⟩ := hit
  obtain ⟨v, hv, eq⟩ := attain plan ok P hw
  exact ⟨s i, dates plan lt, v, hv, high.trans_eq eq.symm⟩

end Transport

theorem transport_peaks (plan : Itinerary s t) (ok : Legal r)
    (fund : Profile.Funded (code ok).toTrader) :
    ∃ C : Code, Profile.Funded C.toTrader ∧ ∀ (P : Path) (B : ℚ) (N : ℕ),
      Peaks (sample s t P) ((code ok).toTrader (sample s t P)) B N →
      Peaks P (C.toTrader P) B (s N) :=
  ⟨_, Transport.funded plan ok fund, Transport.peaks plan ok⟩

theorem transport (plan : Itinerary s t) (ok : Legal r)
    (fund : Profile.Funded (code ok).toTrader) :
    ∃ C : Code, Profile.Funded C.toTrader ∧ ∀ P : Path,
      ExploitsStream bits bitPayoff (sample s t P) ((code ok).toTrader (sample s t P)) →
      ExploitsStream bits bitPayoff P (C.toTrader P) := by
  obtain ⟨C, safe, high⟩ := transport_peaks plan ok fund
  refine ⟨C, safe, fun P h => ⟨⟨1, safe P⟩, fun B => ?_⟩⟩
  obtain ⟨n, w, hw, big⟩ := h.2 B
  obtain ⟨j, _, win⟩ := high P B (n + 1) ⟨n, Nat.lt_succ_self _, w, hw, big⟩
  exact ⟨j, win⟩

end Rati.LogicalInduction.Compact.Band

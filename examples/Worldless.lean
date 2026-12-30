import Rati.LogicalInduction.WorldlessSegment
import Rati.LogicalInduction.BooleanFrontierInfinite
import Rati.LogicalInduction.FinitePosterior

/-!
# Which facts about possible worlds can be discarded?

Two markets share every single-claim payoff set yet differ on safety.
Over the rationals, one missing cut separates three properties. A
decided world passes every packing test but permits no safe market.
Adding the origin permits scalar quotes but still fails the residual test.
Reflection instead gives a safe market with no exact scalar representation.
-/

namespace WorldlessExamples

open Rati.LogicalInduction Universal Worldless

namespace Marginals

def same (w : Bool) (_ : Bool) : ℚ := if w then 1 else 0

def opposite (w x : Bool) : ℚ := if w = x then 1 else 0

def evidence : WorldStream Bool := .const Set.univ

def quote : Market Bool ℚ := fun _ _ => 1/4

/-- Even the whole set of attainable payoffs agrees for each claim. -/
theorem marginal (x : Bool) :
    Set.range (fun w => same w x) = Set.range (fun w => opposite w x) := by
  ext b
  constructor <;> rintro ⟨w, rfl⟩ <;> refine ⟨if x then w else !w, ?_⟩ <;>
    cases x <;> cases w <;> rfl

/-- The quote is safe on 00 and 11. Weight the former three times as much. -/
theorem protected_same : Safe (cuts evidence same) quote Set.univ := by
  let μ := fun w : Bool => if w then (1 : ℚ) else 3
  apply (safe_iff quote evidence same _).mpr
  refine FinitePosterior.all_traders (μ := μ) ?_ (by intro w _; cases w <;> decide)
  intro n x
  have live : FinitePosterior.live evidence n = Finset.univ := Finset.ext (by
    simp [evidence])
  norm_num [live, Fintype.sum_bool, μ, quote, same]

/-- The same quotes on 01 and 10 sell a certain unit payoff for a half. -/
theorem not_protected : ¬ Safe (cuts evidence opposite) quote Set.univ := by
  rw [safe_iff]
  intro safe
  let buy : Trader Bool ℚ := fun _ => Finsupp.single true 1 + Finsupp.single false 1
  have gain (n : ℕ) (w : Bool) : dayProfit quote opposite buy w n = 1/2 := by
    unfold dayProfit buy
    rw [portfolioProfit_add, portfolioProfit_single, portfolioProfit_single]
    cases w <;> norm_num [opposite, quote]
  exact safe buy (Set.mem_univ _) (exploitsStream_of_nonneg_and_inf_gain (w := true)
    (by simp [evidence]) (ε := 1/2) (by norm_num)
    (fun n w _ => (gain n w).trans_ge (by norm_num))
    (fun n => ⟨n, le_rfl, (gain n true).ge⟩))

theorem different : cuts evidence same ≠ cuts evidence opposite := by
  intro eq
  exact not_protected (eq ▸ protected_same)

end Marginals

namespace Gap

open Rati.LogicalInduction.BooleanFrontier.OpenCut (worlds no_lub)

/-- The initial segment of nonnegative rationals with square less than two
can be respected by a cut world but has no scalar reading. -/
theorem missing : ∃ w : CutWorld Unit ℚ, ¬ (profiles w.cone).Nonempty := by
  have live : worlds.Nonempty := ⟨0, by norm_num [worlds]⟩
  have cap : BddAbove worlds := by
    refine ⟨2, fun x hx => ?_⟩
    nlinarith [hx.2, sq_nonneg (x - 1)]
  obtain ⟨w, h⟩ := Endpoint.encode live cap
  exact ⟨w, fun ⟨p, hp⟩ => no_lub _ (h p hp)⟩

/-- Every finite packing test passes, but there is no protected path. -/
theorem no_market :
    ∃ C : QuoteCone Unit ℚ, Regular C ∧ Decides C ∧
      (∀ m, Packs (fun _ => C) m 1) ∧ ¬ ∃ P, Safe (fun _ => C) P Set.univ := by
  obtain ⟨w, gap⟩ := missing
  exact ⟨w.cone, w.regular, w.decides, packs_decided w, fun h => gap ((singleton_iff w).mp h)⟩

/-- Having a compatible scalar quote, even at every date, does not repair
cancellation alone. The missing obstruction has one uncancelled share. -/
theorem live_no_market :
    ∃ C : QuoteCone Bool ℚ, Regular C ∧ (profiles C).Nonempty ∧
      (∀ m, Packs (fun _ => C) m 2) ∧ (∀ m D, 0 < D → ¬ Checks (fun _ => C) m D) ∧
      ¬ ∃ P, Safe (fun _ => C) P Set.univ := by
  obtain ⟨w, gap⟩ := missing
  exact ⟨Segment.evidence w, Segment.regular w, Segment.live w, Segment.packs w,
    fun m _ => Segment.fails w gap m, Segment.no_market w gap⟩

/-- Even a protected constant price does not suffice to recover a family
of rational profiles representing every bound. -/
theorem safe_without_representation :
    ∃ C : QuoteCone Bool ℚ, Regular C ∧ Safe (fun _ => C) (fun _ _ => 0) Set.univ ∧
      ¬ ∃ s : Set (Bool → ℚ), bounds s id = C := by
  obtain ⟨w, gap⟩ := missing
  exact ⟨Symmetry.mirror w, Symmetry.regular w, Symmetry.safe w,
    fun ⟨s, h⟩ => Symmetry.no_representation w gap s id h⟩

end Gap

end WorldlessExamples

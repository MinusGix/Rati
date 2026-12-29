/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.GradedClaims
import Rati.LogicalInduction.Proposer

/-!
# Checked proposals for graded claims

A model sees ordinary published prices. The checker works with dated, finite
precision copies and a projection stream for their joint valuations. If those
projections, the enumeration, the claim codes and the model are executable,
the market is executable too. The protection theorem concerns the original
payoffs, including claims with infinite image on every day.
-/

namespace Rati.LogicalInduction.GradedProposer

open Existence GradedClaims

variable {Φ World : Type*} {W : WorldStream World} {eval : World → Φ → ℚ}
  (enum : ℕ → ExprStrategy Φ ℚ)

namespace Grid

variable (m : ℕ → ℕ)

/-- A tuple of bin indices, with a separate precision for each label. -/
abbrev Bins (S : Finset (ℕ × Φ)) := (x : S) → Fin (m x.val.1 + 1)

/-- Joint realizability matters even when all marginal bins are possible. -/
def Realized (W : WorldStream World) (eval : World → Φ → ℚ)
    (n : ℕ) (S : Finset (ℕ × Φ)) (b : Bins m S) : Prop :=
  ∃ w ∈ W.atDay n, ∀ x : S, bin (m x.val.1) (eval w x.val.2) = b x

variable [DecidableEq Φ]

-- An embedding lets us enumerate valuations without deciding equality of
-- functions on the (possibly infinite) auxiliary claim language.
private def valuation (pos : ∀ i, 0 < (m i : ℚ)) (S : Finset (ℕ × Φ)) :
    Bins m S ↪ ((ℕ × Φ) → ℚ) where
  toFun b x := if h : x ∈ S then ((b ⟨x, h⟩).val : ℚ) / m x.1 else 0
  inj' := by
    intro b c eq
    funext x
    have h := congrFun eq x.val
    simp only [x.property, ↓reduceDIte] at h
    apply Fin.ext
    exact_mod_cast (div_left_inj₀ (pos x.val.1).ne').mp h

/-- Enumerate only jointly feasible tuples. A decision procedure for finite
bin constraints suffices, without enumerating the underlying worlds. -/
def projection (pos : ∀ i, 0 < (m i : ℚ))
    (dec : ∀ n S b, Decidable (Realized m W eval n S b)) :
    FiniteProjectionStream W (fun w (x : ℕ × Φ) => rounded (m x.1) (eval w x.2)) where
  proj n S :=
    letI : DecidablePred (Realized m W eval n S) := dec n S
    (Finset.univ.filter (Realized m W eval n S)).map (valuation m pos S)
  proj_sound n S _ hv := by
    obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp hv
    obtain ⟨w, hw, he⟩ := (Finset.mem_filter.mp hb).2
    refine ⟨w, hw, fun x hx => ?_⟩
    simp only [rounded, valuation, Function.Embedding.coeFn_mk, hx, ↓reduceDIte]
    rw [← he ⟨x, hx⟩]
  proj_complete n S w hw := by
    let b : Bins m S := fun x => bin (m x.val.1) (eval w x.val.2)
    exact ⟨valuation m pos S b, Finset.mem_map.mpr
      ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ b, w, hw, fun _ => rfl⟩, rfl⟩,
      fun x hx => by simp [valuation, rounded, hx, b]⟩

end Grid

/-- The fixed-strategy special case indexes the grids by date. -/
abbrev Bins := @Grid.Bins Φ (ticks enum)

abbrev Realized (W : WorldStream World) (eval : World → Φ → ℚ)
    (n : ℕ) (S : Finset (ℕ × Φ)) (b : Bins enum S) :=
  Grid.Realized (ticks enum) W eval n S b

variable [DecidableEq Φ]

def projection (dec : ∀ n S b, Decidable (Realized enum W eval n S b)) :
    FiniteProjectionStream W (quantized eval enum) :=
  Grid.projection (ticks enum) (ticks_pos enum) dec

private theorem tag_mem (copy : ℕ → ℕ) (n : ℕ) (φ : Φ) (f : ExpressibleFeature Φ ℚ) :
    (copy n, φ) ∈ (tagAt copy f).dayClaims n ↔ φ ∈ f.dayClaims n := by
  induction f with
  | price d ψ =>
    by_cases h : d = n <;> simp [tagAt, ExpressibleFeature.dayClaims, h]
  | _ => simp_all [tagAt, ExpressibleFeature.dayClaims]

theorem ordersAt_mem (copy : ℕ → ℕ) (n : ℕ) (φ : Φ) (s : DayStrategy Φ ℚ) :
    (copy n, φ) ∈ (ordersAt copy n s).dayClaims n ↔ φ ∈ s.dayClaims n := by
  rcases s with ⟨l⟩
  simp only [DayStrategy.dayClaims, DayStrategy.tradedClaims, ordersAt,
    Finset.mem_union]
  apply or_congr
  · simp
  · induction l <;> simp_all [tag_mem]

/-- The active diagonal coordinates are exactly the original active claims. -/
theorem active_iff (n : ℕ) (φ : Φ) :
    (n, φ) ∈ tradingFirmClaims (lifted enum) n ↔ φ ∈ tradingFirmClaims enum n := by
  simp only [tradingFirmClaims, Finset.mem_biUnion]
  apply exists_congr
  intro k
  apply and_congr_right
  intro hk
  have kn := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
  simp only [lifted, ExprStrategy.shift, kn, ↓reduceIte, translate]
  exact ordersAt_mem id n φ _

variable [Encodable Φ] (fp : FiniteProjectionStream W (quantized eval enum))
  (propose : ℕ → Market Φ ℚ → Φ → ℚ)

private def model (n : ℕ) (h : Market (ℕ × Φ) ℚ) (x : ℕ × Φ) : ℚ :=
  propose n (diagonal h) x.2

/-- The model sees the diagonal of past published prices and zeros from today on. -/
def history (n : ℕ) : Market Φ ℚ :=
  diagonal (Proposer.history fp (fun w _ => quantized_unit eval enum w)
    (lifted enum) (model propose) n).val

/-- Publish the checked price of today's copy of each claim. -/
def market : Market Φ ℚ :=
  diagonal (Proposer.market fp (fun w _ => quantized_unit eval enum w)
    (lifted enum) (model propose))

theorem history_past (n d : ℕ) (hd : d < n) :
    history enum fp propose n d = market enum fp propose d := by
  funext φ
  exact congrFun (Proposer.history_past fp (fun w _ => quantized_unit eval enum w)
    (lifted enum) (model propose) n d hd) (d, φ)

theorem history_future (n d : ℕ) (hd : n ≤ d) :
    history enum fp propose n d = fun _ => 0 := by
  funext φ
  exact congrFun (Proposer.history_future fp (fun w _ => quantized_unit eval enum w)
    (lifted enum) (model propose) n d hd) (d, φ)

theorem market_unit (n : ℕ) (φ : Φ) :
    0 ≤ market enum fp propose n φ ∧ market enum fp propose n φ ≤ 1 :=
  Proposer.market_unit fp (fun w _ => quantized_unit eval enum w)
    (lifted enum) (model propose) n (n, φ)

theorem market_inactive (n : ℕ) (φ : Φ) (inactive : φ ∉ tradingFirmClaims enum n) :
    market enum fp propose n φ =
      (Proposer.clip (propose n (history enum fp propose n))).val φ :=
  Proposer.market_inactive fp (fun w _ => quantized_unit eval enum w)
    (lifted enum) (model propose) n (n, φ) (fun h => inactive ((active_iff enum n φ).mp h))

/-- Non-exploitation on the original payoffs for every covered class. -/
theorem market_li (h01 : ∀ w ∈ W.atDay 0, ∀ φ, 0 ≤ eval w φ ∧ eval w φ ≤ 1)
    (E : EfficiencyClass Φ ℚ) (covers : ∀ S ∈ E.strategies, ∃ k, enum k = S) :
    IsLogicalInductorStream W eval (E.toTraderClass (market enum fp propose))
      (market enum fp propose) :=
  diagonal_li h01 E enum covers _
    (Proposer.market_unit fp (fun w _ => quantized_unit eval enum w)
      (lifted enum) (model propose))
    (Proposer.market_li fp (fun w _ => quantized_unit eval enum w)
      (lifted enum) (model propose) (liftedClass enum) (fun _ h => h))

/-- Specializing to the executable core enumeration yields all ten core properties. -/
theorem core_properties (fp : FiniteProjectionStream W (quantized eval Proposer.coreEnum))
    (h01 : ∀ w ∈ W.atDay 0, ∀ φ, 0 ≤ eval w φ ∧ eval w φ ≤ 1)
    (live : W.limit.Nonempty) :
    Complete.SatisfiesCompleteLIA W eval (market Proposer.coreEnum fp propose) :=
  Complete.satisfiesCompleteLIA_of_isLI live h01 (market_unit Proposer.coreEnum fp propose)
    (market_li Proposer.coreEnum fp propose h01 Complete.completeEfficiencyClass
      Proposer.coreEnum_covers)

end Rati.LogicalInduction.GradedProposer

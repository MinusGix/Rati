/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ContextLearning
import Rati.LogicalInduction.FinitePosterior

/-!
# Which distinctions must a logical inductor remember?

Store a record about an expression before learning how it will be used.
Can one record support a logical inductor after *any* restriction of the
hypotheses, for *any* future expression context? For finitely many hypotheses
the exact criterion is preservation of their entire future payoff vectors.
Sufficiency uses conditional means. Necessity uses just two opposite orders
and a constant singleton stream. It makes no Bayesian assumption.
-/

namespace Rati.Bridge.ContextMarket

open Rati.Condensation.ContextLearning Rati.LogicalInduction
open Rati.LogicalInduction.FinitePosterior

variable {X A H I M : Type} (step : X → A → X) (out : X → H → ℚ)

def payoff (w : H) (q : X × List A) : ℚ := future step out q.1 q.2 w

/-- Only the record is shared across streams. Each market may use its own
history, the date and the requested continuation without any space limit. -/
def Supports (store : X → M) : Prop :=
  ∀ W : WorldStream H, ∃ P : Market (X × List A) ℚ,
    IsLogicalInductorStream W (payoff step out) Set.univ P ∧
    ∀ n z, Function.FactorsThrough (fun x => P n (x, z)) store

/-- Equal prices for two claims in a known world force equal payoffs.
Otherwise a time-independent spread earns a strictly positive amount daily. -/
private theorem same {Φ : Type} (v : H → Φ → ℚ) (w : H) (P : Market Φ ℚ)
    (li : IsLogicalInductorStream (.const {w}) v Set.univ P)
    (x y : Φ) (eq : ∀ n, P n x = P n y) : v w x ≤ v w y := by
  classical
  by_contra! gt
  let T : Trader Φ ℚ := fun _ => Finsupp.single x 1 + Finsupp.single y (-1)
  have gain (n : ℕ) : dayProfit P v T w n = v w x - v w y := by
    unfold dayProfit T
    rw [portfolioProfit_add, portfolioProfit_single,
      portfolioProfit_single, eq n]
    ring
  have hw : w ∈ (WorldStream.const {w}).limit := Set.mem_iInter.mpr fun _ => rfl
  exact li T (Set.mem_univ _)
    (exploitsStream_of_nonneg_and_inf_gain hw (sub_pos.mpr gt)
      (fun n u hu => by
        obtain rfl : u = w := hu
        exact (gain n).symm ▸ (sub_pos.mpr gt).le)
      (fun n => ⟨n, le_rfl, (gain n).ge⟩))

theorem necessary (store : X → M) (ok : Supports step out store) :
    Function.FactorsThrough (future step out) store := by
  intro x y h
  funext z w
  obtain ⟨P, li, factors⟩ := ok (.const {w})
  exact le_antisymm (same _ w P li (x, z) (y, z) (fun n => factors n z h))
    (same _ w P li (y, z) (x, z) (fun n => factors n z h.symm))

variable [Finite H]

theorem supports_iff (store : X → M) :
    Supports step out store ↔ Function.FactorsThrough (future step out) store := by
  refine ⟨necessary step out store, fun h W => ?_⟩
  refine ⟨uniform W (payoff step out),
    all_traders (uniform_fair W (payoff step out)) (fun _ _ => zero_lt_one), ?_⟩
  intro n z x y sameRecord
  simp only [uniform, payoff, h sameRecord]

variable (rep : I → X)

/-- The finite stability check is an exact market test under behavioral coverage. -/
theorem stable_iff_supports (cover : Covers step out rep) (E : Finset (List A))
    (base : [] ∈ E) :
    Stable step out rep E ↔ Supports step out (row step out E) :=
  (stable_iff step out rep cover base).trans (supports_iff step out _).symm

variable [Fintype I] [Nonempty I]

/-- The same learned record supports all streams. Its number of distinct
training rows lower-bounds the state count of every other sufficient record. -/
theorem learn_minimal (cover : Covers step out rep) :
    ∃ E : Finset (List A), [] ∈ E ∧ E.card ≤ width step out rep E ∧
      (∀ z ∈ E, z.length < E.card) ∧ Stable step out rep E ∧
      Supports step out (row step out E) ∧
      ∀ (B : Type) [Fintype B] (store : X → B), Supports step out store →
        width step out rep E ≤ Fintype.card B := by
  obtain ⟨E, base, size, depth, stable, h⟩ := learn step out rep cover
  exact ⟨E, base, size, depth, stable, (supports_iff step out _).mpr h,
    fun _ _ store ok => width_le_memory step out rep E store (necessary step out store ok)⟩

omit [Nonempty I] in
/-- The minimum is attained. Encode only signatures actually reached on the
training set. Coverage gives every new expression one of those signatures. -/
theorem capacity_iff [Fintype M] (cover : Covers step out rep)
    (E : Finset (List A)) (base : [] ∈ E) (ok : Stable step out rep E) :
    (∃ store : X → M, Supports step out store) ↔ width step out rep E ≤ Fintype.card M := by
  classical
  constructor
  · rintro ⟨store, h⟩
    exact width_le_memory step out rep E store (necessary step out store h)
  · intro enough
    let sig := row step out E
    have mem (x : X) : sig x ∈ Set.range (sig ∘ rep) := by
      obtain ⟨i, hi⟩ := cover x
      exact ⟨i, funext fun z => congrFun hi.symm z.val⟩
    have card : Fintype.card (Set.range (sig ∘ rep)) ≤ Fintype.card M := enough
    obtain ⟨enc⟩ := Function.Embedding.nonempty_of_card_le card
    refine ⟨fun x => enc ⟨sig x, mem x⟩, (supports_iff step out _).mpr ?_⟩
    intro x y h
    exact (stable_iff step out rep cover base).mp ok (congrArg Subtype.val (enc.injective h))

end Rati.Bridge.ContextMarket

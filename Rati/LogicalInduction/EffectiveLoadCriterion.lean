/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.EffectiveLoadExistence
import Rati.LogicalInduction.EffectiveLoadCostStake
import Rati.LogicalInduction.EffectiveLoadGate
import Rati.LogicalInduction.EffectiveMovingWidth
import Rati.LogicalInduction.EffectiveReaderFrontier

/-!
# A sharp signal criterion with delays and common risks

Normalize each observation by its current width. The cost of the missing
left ends of its dense windows is measured against simultaneous losses.
The attack direction does not require eventual confirmation. The positive
direction allows arbitrary delays, repeated claims and other securities.
-/

namespace Rati.LogicalInduction.Universal.Effective.Load

open Adaptive Moving

variable {σ Φ World : Type*} {W : WorldStream World} {eval : World → Φ → ℚ}
  {s : ℕ → ℚ → σ} {claim : ℕ → Φ} {u : ℕ → ℚ} {pay : World → ℕ → ℚ}

theorem open_normalized (width : Width W eval claim u) :
    OpenDays W (normalized eval claim u) := by
  refine ⟨width.normalized_unit, fun n => ?_⟩
  obtain ⟨w, hw, bot⟩ := width.extendedEval_zero n
  exact ⟨w, hw, (width.extendedEval_eq hw).symm.trans bot⟩

theorem normalized_settles (proof : Reader.Confirmed W eval claim) (u : ℕ → ℚ) :
    Settles W (normalized eval claim u) := by
  intro n
  obtain ⟨m, yes⟩ := proof n
  exact ⟨m, fun w hw => by simp [normalized, yes w hw]⟩

/-- One policy beats every rational market, including quotes outside
the payoff range. No promise about future evidence is needed. -/
theorem attack (width : Width W eval claim u)
    (lack : ¬ Load.Windows W (normalized eval claim u) (scale s u)) :
    ∃ r : σ → Policy Φ, ∀ P : Market Φ ℚ,
      ExploitsStream W eval P (Moving.execute s claim r P) := by
  obtain ⟨x, hx, grow⟩ := exists_stake (open_normalized width) lack
  obtain ⟨r, win⟩ := exploits (open_normalized width) hx grow
  refine ⟨(Width.rescale claim u).compile r, fun P => ?_⟩
  let Q := (Width.rescale claim u).market P
  have read : ∀ n, scale s u n (1 - Q n (id n)) = s n (1 - P n (claim n)) := by
    intro n
    rw [scale, show Q n (id n) = _ from Width.rescale_quote claim u n (P n) n,
      sub_sub_cancel, mul_div_cancel₀ _ (width.pos n).ne']
  have realize (i : ℕ) (w : World) (_ : w ∈ W.atDay i) (j : ℕ) :
      normalized eval claim u w j = (Width.rescale claim u).quote i (eval w) j :=
    (Width.rescale_quote claim u i (eval w) j).symm
  exact (Width.rescale claim u).exploits realize read r (win Q)

/-- With no additional securities the constant unit price vector is
a suitable reference whenever it respects the daily portfolio bounds. -/
theorem direct_iff_of_tails (h : OpenDays W pay)
    (regular : ∀ a, Cost W pay a → Tails W pay a)
    (unit : ∀ w ∈ W.atDay 0, ∀ j, 0 ≤ pay w j ∧ pay w j ≤ 1)
    (ref : ∀ n, Respects (W.atDay n) pay (fun _ => 1)) :
    Moving.Protects W pay s id ↔ Load.Windows W pay s := by
  refine ⟨fun can => ?_, fun ok =>
    (ok.tailWindows regular).protects h unit (fun _ _ _ => rfl)
    ref (fun _ => ⟨zero_le_one, le_rfl⟩) (fun _ => rfl)⟩
  by_contra lack
  obtain ⟨x, hx, grow⟩ := exists_stake h lack
  obtain ⟨r, win⟩ := exploits h hx grow
  obtain ⟨P, _, safe⟩ := can _ (Set.countable_singleton r)
  exact safe _ ⟨r, rfl, rfl⟩ (win P)

/-- With just the observed securities every finite portfolio eventually
pays its face value. The infinite intersection of worlds may be empty. -/
theorem direct_iff (h : OpenDays W pay) (settle : Settles W pay)
    (unit : ∀ w ∈ W.atDay 0, ∀ j, 0 ≤ pay w j ∧ pay w j ≤ 1) :
    Moving.Protects W pay s id ↔ Load.Windows W pay s := by
  have ref : ∀ n, Respects (W.atDay n) pay (fun _ => 1) := by
    intro n q b lo _
    choose date yes using settle
    let m := max n (q.support.sup date)
    obtain ⟨w, hw, _⟩ := h.zero m
    have eq : value (pay w) q = value (fun _ => 1) q :=
      value_congr fun i hi => yes i w (W.anti
        ((Finset.le_sup (f := date) hi).trans (le_max_right ..)) hw)
    exact (lo w (W.anti (le_max_left ..) hw)).trans_eq eq
  exact direct_iff_of_tails h (fun _ c => c.tails h settle.renews) unit ref

theorem necessary (width : Width W eval claim u)
    (can : Moving.Protects W eval s claim) :
    Load.Windows W (normalized eval claim u) (scale s u) := by
  by_contra lack
  obtain ⟨r, win⟩ := attack width lack
  obtain ⟨P, _, safe⟩ := can _ (Set.countable_singleton r)
  exact safe _ ⟨r, rfl, rfl⟩ (win P)

/-- It suffices to cover the missing intervals by a single cheap tail.
The reference world need only pay the observed claims in full. -/
theorem sufficient (width : Width W eval claim u)
    (unit : ∀ w ∈ W.atDay 0, ∀ j, 0 ≤ eval w j ∧ eval w j ≤ 1)
    {v : World} (live : v ∈ W.limit) (top : ∀ n, eval v (claim n) = 1)
    (rich : TailWindows W (normalized eval claim u) (scale s u)) :
    Moving.Protects W eval s claim := by
  have auxUnit := extendedEval_unit claim u unit
  apply width.protects
  exact rich.protects (open_normalized width)
    auxUnit (fun _ _ hw => (width.extendedEval_eq hw).symm)
    (p := extendedEval eval claim u v) (fun n _ _ lo _ => lo v (Set.mem_iInter.mp live n))
    (auxUnit v (Set.mem_iInter.mp live 0)) (extendedEval_top u top)

/-- An analytic hypothesis on the set of possible losses suffices for
the characterization, even with persistent uncertainty. -/
theorem protects_iff_of_tails (width : Width W eval claim u)
    (regular : ∀ a, Cost W (normalized eval claim u) a → Tails W (normalized eval claim u) a)
    (unit : ∀ w ∈ W.atDay 0, ∀ j, 0 ≤ eval w j ∧ eval w j ≤ 1)
    {v : World} (live : v ∈ W.limit) (top : ∀ n, eval v (claim n) = 1) :
    Moving.Protects W eval s claim ↔
      Load.Windows W (normalized eval claim u) (scale s u) :=
  ⟨necessary width, fun ok => sufficient width unit live top (ok.tailWindows regular)⟩

theorem protects_iff_of_renewal (width : Width W eval claim u)
    (renew : Renews W (normalized eval claim u))
    (unit : ∀ w ∈ W.atDay 0, ∀ j, 0 ≤ eval w j ∧ eval w j ≤ 1)
    {v : World} (live : v ∈ W.limit) (top : ∀ n, eval v (claim n) = 1) :
    Moving.Protects W eval s claim ↔
      Load.Windows W (normalized eval claim u) (scale s u) :=
  protects_iff_of_tails width (fun _ cost =>
    cost.tails (open_normalized width) renew) unit live top

/-- Classification for arbitrary claim languages and observation schedules. -/
theorem protects_iff (width : Width W eval claim u) (proof : Reader.Confirmed W eval claim)
    (unit : ∀ w ∈ W.atDay 0, ∀ j, 0 ≤ eval w j ∧ eval w j ≤ 1)
    (live : W.limit.Nonempty) :
    Moving.Protects W eval s claim ↔
      Load.Windows W (normalized eval claim u) (scale s u) := by
  obtain ⟨v, hv⟩ := live
  exact protects_iff_of_renewal width (normalized_settles proof u).renews unit hv (proof.top hv)

/-- The failure of collective protection is witnessed by one rule
even if markets facing just one rule are allowed unbounded quotes. -/
theorem individual_iff (width : Width W eval claim u) (proof : Reader.Confirmed W eval claim)
    (unit : ∀ w ∈ W.atDay 0, ∀ j, 0 ≤ eval w j ∧ eval w j ≤ 1)
    (live : W.limit.Nonempty) :
    (∀ r : σ → Policy Φ, ∃ P : Market Φ ℚ,
      ¬ ExploitsStream W eval P (Moving.execute s claim r P)) ↔
      Moving.Protects W eval s claim := by
  constructor
  · intro each
    rw [protects_iff width proof unit live]
    by_contra lack
    obtain ⟨r, win⟩ := attack width lack
    obtain ⟨P, safe⟩ := each r
    exact safe (win P)
  intro can r
  obtain ⟨P, _, safe⟩ := can _ (Set.countable_singleton r)
  exact ⟨P, safe _ ⟨r, rfl, rfl⟩⟩

end Rati.LogicalInduction.Universal.Effective.Load

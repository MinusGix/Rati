/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.EffectiveHandoffOrders
import Rati.LogicalInduction.EffectivePersonalProtection
import Rati.LogicalInduction.EffectiveMixedCriterion

/-!
# One additional calendar alongside personal horizons

With a uniform bound on its lookahead, the extra calendar can be
used by countably many readers on either side. To witness failure
it suffices to have one reader on that calendar and one reader per
auxiliary stage, each observing a single digit.
-/

namespace Rati.LogicalInduction.Universal.Effective.Corner.Handoff

open Adaptive Reader

variable {h : ℕ → ℕ}

/-- Protect one designated reference reader together with both
countable families of readers having individual finite horizons. -/
def Protects (h : ℕ → ℕ) : Prop :=
  ∀ (d : Calendar.Menu h) (L R : Set Personal.Menu), L.Countable → R.Countable →
    ∃ P : Prices, UnitPrices P ∧
      ¬ ExploitsStream stream payout P (d.run false P) ∧
      IsLogicalInductorStream stream payout ((fun m => m.reader.run false P) '' L) P ∧
      IsLogicalInductorStream stream payout ((fun m => m.reader.run true P) '' R) P

/-- Enlarge only the permitted set of destinations. The chosen orders
and their dependence on all current quotes are unchanged. -/
def personal {H : ℕ} (bound : ∀ n, h n ≤ n + H) (d : Calendar.Menu h) : Personal.Menu where
  horizon := H
  reader := {
    choose := d.choose
    finite := d.finite
    listed := fun x n hist j late => d.listed x n hist j ((bound n).trans_lt late) }

theorem personal_run {H : ℕ} (bound : ∀ n, h n ≤ n + H) (d : Calendar.Menu h)
    (s : Bool) (P : Prices) : (personal bound d).reader.run s P = d.run s P := rfl

/-- A single price path also protects countably many users of the
additional calendar on each side whenever its lookahead is bounded. -/
theorem protects_countable (lim : Limited h) {D E : Set (Calendar.Menu h)}
    {L R : Set Personal.Menu} (dl : D.Countable) (er : E.Countable)
    (left : L.Countable) (right : R.Countable) :
    ∃ P : Prices, UnitPrices P ∧
      IsLogicalInductorStream stream payout ((fun d => d.run false P) '' D) P ∧
      IsLogicalInductorStream stream payout ((fun d => d.run true P) '' E) P ∧
      IsLogicalInductorStream stream payout ((fun m => m.reader.run false P) '' L) P ∧
      IsLogicalInductorStream stream payout ((fun m => m.reader.run true P) '' R) P := by
  obtain ⟨_, cap⟩ := lim
  obtain ⟨P, prices, ls, rs⟩ := Personal.protects
    (left.union (dl.image (personal cap))) (right.union (er.image (personal cap)))
  refine ⟨P, prices, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨d, hd, rfl⟩
    exact ls _ ⟨personal cap d, .inr ⟨d, hd, rfl⟩, rfl⟩
  · rintro _ ⟨d, hd, rfl⟩
    exact rs _ ⟨personal cap d, .inr ⟨d, hd, rfl⟩, rfl⟩
  · rintro _ ⟨m, hm, rfl⟩
    exact ls _ ⟨m, .inl hm, rfl⟩
  rintro _ ⟨m, hm, rfl⟩
  exact rs _ ⟨m, .inl hm, rfl⟩

theorem protects_of_limited (lim : Limited h) : Protects h := by
  intro d L R left right
  obtain ⟨P, prices, ds, _, ls, rs⟩ := protects_countable lim
    (Set.countable_singleton d) Set.countable_empty left right
  exact ⟨P, prices, ds _ ⟨d, rfl, rfl⟩, ls, rs⟩

/-- On date `n` each reader may use only digit `n` of its own quote
to choose between the two order lists. -/
def Defeat (h : ℕ → ℕ) : Prop :=
  ∃ family : (p : Person) → Mixed.Bits (p.calendar h),
    ∀ P : Prices, UnitPrices P → ∃ p,
      ExploitsStream stream payout P ((family p).run id p.side P)

/-- The exact-price selector can compute the required digit at the
current date. Its range of day strategies has at most two elements. -/
def menu (r : Mixed.Bits h) : Calendar.Menu h where
  choose x := {
    day := fun n => (r.choose (digit n x)).day n
    causal := fun n => (r.choose (digit n x)).causal n }
  finite n hist := by
    refine (Set.finite_range fun z => (r.choose z).day n hist).subset ?_
    rintro _ ⟨x, rfl⟩
    exact ⟨digit n x, rfl⟩
  listed x n hist j := r.listed (digit n x) n hist j

theorem menu_run (r : Mixed.Bits h) (s : Bool) (P : Prices) :
    (menu r).run s P = r.run id s P := rfl

theorem Defeat.impossible (win : Defeat h) : ¬ Protects h := by
  rintro can
  obtain ⟨family, attack⟩ := win
  let helpers (k : ℕ) : Personal.Menu := ⟨length k, menu (family (.helper k))⟩
  let right : Personal.Menu := ⟨0, menu (family .current)⟩
  obtain ⟨P, prices, lead, ls, rs⟩ := can (menu (family .lead)) (Set.range helpers) {right}
    (Set.countable_range _) (Set.countable_singleton _)
  obtain ⟨p, gain⟩ := attack P prices
  cases p with
  | lead => exact lead gain
  | current => exact rs _ ⟨right, rfl, rfl⟩ gain
  | helper k => exact ls _ ⟨helpers k, ⟨k, rfl⟩, rfl⟩ gain

end Rati.LogicalInduction.Universal.Effective.Corner.Handoff

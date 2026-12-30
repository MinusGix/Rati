/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.CompactLedger
import Rati.LogicalInduction.CompactCeilings

/-!
# Compactness for the logical inductor criterion

A position may change discontinuously when one quote changes. It
need only be determined, on each path and each date, by finitely
many quotes. World streams, payoff ranges and the number of traders
are unrestricted.
-/

namespace Rati.LogicalInduction.Compact

open Finset

variable {Φ R World I : Type*} [CommRing R]
  {W : WorldStream World} {eval : World → Φ → R}
  {T : I → Market Φ R → Trader Φ R} {menu : ℕ × Φ → Finset R}

def LocalOrders (T : I → Market Φ R → Trader Φ R) : Prop :=
  ∀ i n, Reads (fun x : (ℕ × Φ) → R => T i (Function.curry x) n)

def ledger (W : WorldStream World) (eval : World → Φ → R)
    (T : I → Market Φ R → Trader Φ R) : Table (ℕ × Φ) R I World R :=
  records (fun _ _ => W) (fun _ => eval) (fun _ => Function.curry)
    (fun i x => T i (Function.curry x))

def Listed (menu : ℕ × Φ → Finset R) (P : Market Φ R) := ∀ n j, P n j ∈ menu (n, j)

theorem LocalOrders.daily (read : LocalOrders T) : Daily (ledger W eval T) :=
  records_daily (fun _ n j => Reads.get (n, j)) read (fun _ n => Reads.const (W.atDay n))

variable [LinearOrder R]

def Protects (W : WorldStream World) (eval : World → Φ → R)
    (T : I → Market Φ R → Trader Φ R) (P : Market Φ R) :=
  IsLogicalInductorStream W eval (Set.range fun i => T i P) P

theorem protects_iff {P : Market Φ R} :
    Protects W eval T P ↔ ∀ i, ¬ ExploitsStream W eval P (T i P) :=
  ⟨fun ok i => ok _ ⟨i, rfl⟩, by rintro ok _ ⟨i, rfl⟩; exact ok i⟩

theorem market_iff :
    (∃ P, Listed menu P ∧ Protects W eval T P) ↔
      ∃ x, Allowed menu x ∧ Safe (ledger W eval T) x := by
  constructor
  · rintro ⟨P, legal, ok⟩
    exact ⟨Function.uncurry P, fun c => legal c.1 c.2, protects_iff.mp ok⟩
  rintro ⟨x, legal, ok⟩
  exact ⟨Function.curry x, fun n j => legal (n, j), protects_iff.mpr ok⟩

theorem market_deadlines_iff (read : LocalOrders T) :
    (∃ P, Listed menu P ∧ Protects W eval T P) ↔
      ∃ (b : I → R) (d : I → R → ℕ), Trials menu (ledger W eval T) b (byDate d) :=
  market_iff.trans (deadlines_iff read.daily)

theorem market_samples_iff (read : LocalOrders T) :
    (∃ P, Listed menu P ∧ Protects W eval T P) ↔
      ∃ (b : I → R) (F : I → R → Finset (ℕ × World)),
        (∀ i a, (F i a).card ≤ 1) ∧ Trials menu (ledger W eval T) b (fun i a => F i a) :=
  market_iff.trans (samples_iff read.daily.pointwise)

theorem market_funded_iff (read : LocalOrders T)
    (floor : ∀ P, Listed menu P → ∀ i, BoundedBelowStream W eval P (T i P)) :
    (∃ P, Listed menu P ∧ Protects W eval T P) ↔
      ∃ b : I → R, FiniteChecks menu (ledger W eval T) b :=
  market_iff.trans (funded_iff read.daily.pointwise
    (fun x legal => floor (Function.curry x) (fun n j => legal (n, j))))

/-- A finite selection of dates and worlds is enough to refute
any candidate list of profit ceilings. -/
theorem market_escape (read : LocalOrders T)
    (fail : ¬ ∃ P, Listed menu P ∧ Protects W eval T P) (b : I → R) :
    ∃ S : Finset (Spot I World), ∀ P, Listed menu P → ∃ q ∈ S,
      q.2.2 ∈ W.atDay q.2.1 ∧ b q.1 < worldProfit P eval (T q.1 P) q.2.2 q.2.1 := by
  obtain ⟨S, hits⟩ := escape read.daily.pointwise (market_iff.not.mp fail) b
  exact ⟨S, fun P legal => hits (Function.uncurry P) fun c => legal c.1 c.2⟩

end Rati.LogicalInduction.Compact

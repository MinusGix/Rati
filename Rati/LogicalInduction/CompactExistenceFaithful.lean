/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.CompactExistenceCompile
import Rati.LogicalInduction.CompactExistenceCell

/-!
# Preserving all safe answers to a search problem

Compile the two kinds of activity schedules. On the binary menu
the compiled programs preserve every acceptable market, hence also
every acceptable value of a single quote.
-/

namespace Rati.LogicalInduction.Compact

open Finset

namespace Existence

open Profile (Bits Path Strategy quote tape)
open OpenFrontier Universal.Effective

variable {I : Type*} {T : Family I} {D : Prices}
  {u v : Bits} {P Q : Path} {i n j k : ℕ} {L : Bits → List ℕ → Prop}
variable {S : Set Bits} {a : ℕ → ℕ}

variable {J : Type*} {V : Family J} {z : ℕ × ℕ}

def Faithful (T : Family I) (V : Family J) (D : Prices) :=
  ∀ u P, Admits D P →
    (Protects bits bitPayoff (T u) P ↔ Protects bits bitPayoff (V u) P)

theorem Faithful.eq (h : Faithful T V D) : region T D = region V D :=
  Set.ext fun u => exists_congr fun P => and_congr_right (h u P)

theorem Faithful.transfer (h : Faithful T V D) (hard : HardAt V D z) : HardAt T D z := by
  refine ⟨h.eq.trans hard.1, fun ⟨f, visible, answer⟩ => hard.2 ⟨f, visible, ?_⟩⟩
  intro u hit
  obtain ⟨P, legal, ok, same⟩ := answer u (h.eq.symm ▸ hit)
  exact ⟨P, legal, (h u P legal).mp ok, same⟩

theorem Faithful.trans {K : Type*} {U : Family K} (h : Faithful T V D) (k : Faithful V U D) :
    Faithful T U D := fun u P ok => (h u P ok).trans (k u P ok)

theorem faithful_orders {U : Family I} (h : ∀ u i P, Admits D P → T u i P = U u i P) :
    Faithful T U D := by
  intro u P legal
  rw [protects_iff, protects_iff]
  exact forall_congr' fun i => by rw [h u i P legal]

namespace Language

open Diagonal (orders)
variable {F : Bits → I → Path → Bits} {G : Bits → Unit → Path → Bits}

theorem bet_current (F : Bits → I → Path → Bits) : Current (bet F) := by
  intro u i P n
  simp only [bet, Pulse.trade_eq, orders, Finsupp.single_eq_same]

theorem bet_diag (h : Early F) : OnDiagonal (bet F) := by
  intro u i P Q n eq
  exact Pulse.congr (fun j le => h u i j P Q fun k lt => eq k (lt.le.trans le)) eq

theorem bet_free (F : Bits → I → Path → Bits) : Free (bet F) := by
  intro u i v n
  simp only [bet, Pulse.trade_eq, orders, Finsupp.single_eq_same]
  exact Profile.Syntax.free (fun _ => F u i (quote v)) v n

theorem bet_faithful (h : Early F) :
    Faithful (traders (secure (bet F))) (bet F) binary :=
  faithful_orders fun u i _ legal =>
    secure_copy (bet_current _) (bet_diag h) (bet_free _) u i legal

theorem risk_current (G : Bits → Unit → Path → Bits) : Current (risk G) := by
  intro u i P n
  simp only [risk, wager, Profile.Downside.trade, orders, Finsupp.single_eq_same]

theorem risk_diag (h : Early G) : OnDiagonal (risk G) := by
  intro u i P Q n eq
  exact risk_eq (fun j le => h u i j P Q fun k lt => eq k (lt.le.trans le)) eq

theorem risk_faithful (h : Early G) :
    Faithful (traders (emit (risk G))) (risk G) binary :=
  faithful_orders fun u i _ legal => emit_copy (risk_current _) (risk_diag h) u i legal

theorem parallel (L : Bits → List ℕ → Prop) :
    Faithful (traders (emit (risk (successes (watch L))))) (bet (watch L)) binary := by
  refine (risk_faithful (watch_early _).successes).trans ?_
  intro u P _
  exact risk_iff.trans (progress_iff L u P)

end Language

end Existence

end Rati.LogicalInduction.Compact

/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.CompactExistenceChannel
import Rati.LogicalInduction.CompactExistenceRisk

/-!
# Simulating an earlier quote tape on a sparse calendar

Only occurrences matter to the pulse and loss tests. Insert idle
days until a full prefix of the scattered data has arrived, then
test the simulated prefix on the actual market.
-/

namespace Rati.LogicalInduction.Compact

open Finset

namespace Existence

open Profile (Bits Path Strategy quote tape)
open OpenFrontier Universal.Effective

variable {I : Type*} {T : Family I} {D : Prices}
  {u v : Bits} {P Q : Path} {i n j k : ℕ} {L : Bits → List ℕ → Prop}
variable {S : Set Bits} {a : ℕ → ℕ}
variable {α : Type*} {F : Bits → I → Path → Bits}

def OnTime (F : Bits → I → Path → Bits) :=
  ∀ u i n P Q, (∀ j ≤ n, P j = Q j) → F u i P n = F u i Q n

theorem OnTime.causal (h : OnTime F) : Timely (bet F) := by
  intro u i P Q n eq
  exact Pulse.congr (fun j le => h u i j P Q fun k lt => eq k (lt.trans le))
    (fun j le => congrFun (eq j le) j)

theorem OnTime.risk {G : Bits → Unit → Path → Bits} (h : OnTime G) : Timely (risk G) := by
  intro u i P Q n eq
  exact risk_eq (fun j le => h u i j P Q fun k lt => eq k (lt.trans le))
    (fun j le => congrFun (eq j le) j)

namespace Channel

variable (c : Channel D α) (f : α → ℚ)

open Classical in
noncomputable def delay (H : Bits) (n : ℕ) : Bool :=
  if ∃ i, c.clock i = n then H (Function.invFun c.clock n) else false

theorem delay_eq (H : Bits) (n : ℕ) : c.delay H (c.clock n) = H n := by
  rw [delay, ite_eq_left (show ∃ i, c.clock i = c.clock n from ⟨n, rfl⟩),
    Function.leftInverse_invFun c.increasing.injective n]

theorem delay_miss (H : Bits) (miss : ¬ ∃ i, c.clock i = n) : c.delay H n = false := by
  rw [delay, ite_eq_right miss]

theorem delay_quiet (H : Bits) : Profile.Quiet (c.delay H) ↔ Profile.Quiet H := by
  constructor
  · rintro ⟨N, ok⟩
    exact ⟨N, fun n le => (c.delay_eq H n).symm.trans
      (ok _ (le.trans (c.increasing.id_le n)))⟩
  rintro ⟨N, ok⟩
  refine ⟨c.clock N, fun n le => ?_⟩
  by_cases hit : ∃ j, c.clock j = n
  · obtain ⟨j, rfl⟩ := hit
    exact (c.delay_eq H j).trans (ok j (c.increasing.le_iff_le.mp le))
  exact c.delay_miss H hit

noncomputable def simulate (F : Bits → I → Path → Bits) (u : Bits) (i : I) (P : Path) : Bits :=
  c.delay (F u i (c.view f P))

theorem simulate_read (h : Read F) : Read (c.simulate f F) := by
  intro i n
  by_cases hit : ∃ j, c.clock j = n
  · obtain ⟨j, rfl⟩ := hit
    simp only [simulate, delay_eq]
    have read (t) : Reads fun x => merge (parameter x) (c.view f (market x)) t :=
      (param_reads t).pair ((price_reads (c.cell t.unpair.1).1 (c.cell t.unpair.1).2).map
        (fun p => f (c.get t.unpair.1 p)))
    have ok := (h i j).comp (u := fun x => merge (parameter x) (c.view f (market x))) read
    simp only [parameter_merge, market_merge] at ok
    exact ok
  simp only [simulate, delay_miss _ _ hit]
  exact Reads.const _

theorem simulate_time (h : Early F) : OnTime (c.simulate f F) := by
  intro u i n P Q eq
  by_cases hit : ∃ j, c.clock j = n
  · obtain ⟨j, rfl⟩ := hit
    simp only [simulate, delay_eq]
    apply h
    intro k lt
    simp only [view, data, eq _ (c.ready lt).le]
  simp only [simulate, delay_miss _ _ hit]

theorem bet_sim (F : Bits → I → Path → Bits) (u : Bits) (P : Path) :
    Protects bits bitPayoff (bet (c.simulate f F) u) P ↔
      Protects bits bitPayoff (bet F u) (c.view f P) := by
  rw [bet_iff, bet_iff]
  exact forall_congr' fun _ => c.delay_quiet _

theorem risk_sim (F : Bits → Unit → Path → Bits) (u : Bits) (P : Path) :
    Protects bits bitPayoff (risk (c.simulate f F) u) P ↔
      Protects bits bitPayoff (risk F u) (c.view f P) := by
  rw [risk_iff, risk_iff]
  exact (c.delay_quiet _).not

end Channel

end Existence

end Rati.LogicalInduction.Compact

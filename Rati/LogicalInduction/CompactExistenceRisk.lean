/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.CompactExistenceProgress
import Rati.LogicalInduction.CompactExistenceWager

/-!
# One unrestricted trader suffices even at binary prices

Every advance calls for an order with an increasingly bad plausible
loss. On all other days the trader uses the funded active strategy.
If advances continue forever the trader has no lower bound. If they
stop, the trader exploits. This construction uses the loss clause in
the definition of exploitation.
-/

namespace Rati.LogicalInduction.Compact

open Finset

namespace Existence

open Profile (Bits Path Strategy quote tape)
open OpenFrontier Universal.Effective

variable {I : Type*} {T : Family I} {D : Prices}
  {u v : Bits} {P Q : Path} {i n j k : ℕ} {L : Bits → List ℕ → Prop}
variable {S : Set Bits} {a : ℕ → ℕ}

open Profile
variable {F : Bits → Unit → Path → Bits}

def always : Bits → Bits := fun _ _ => true

def nonstop : Bits → Unit → Path → Bits := fun _ _ _ _ => true

noncomputable def risk (F : Bits → Unit → Path → Bits) : Family Unit :=
  wager nonstop F

theorem risk_eq (orders : ∀ j ≤ n, u j = v j) (eq : ∀ j ≤ n, P j j = Q j j) :
    Downside.trade always (fun _ => u) P n = Downside.trade always (fun _ => v) Q n :=
  wager_eq (s := fun _ => true) (t := fun _ => true) (fun _ _ => rfl) orders eq

theorem Early.risk (h : Early F) : Timely (risk F) :=
  Early.wager (F := nonstop) (fun _ _ _ _ _ _ => rfl) h

theorem Read.risk (h : Read F) : Local (risk F) :=
  Read.wager (F := nonstop) (fun _ _ => Reads.const _) h

theorem risk_iff : Protects bits bitPayoff (risk F u) P ↔ ¬ Profile.Quiet (F u () P) := by
  have live (w) : ¬ Profile.Quiet (always w) := by
    rintro ⟨N, stop⟩
    exact Bool.noConfusion (stop N le_rfl)
  rw [protects_iff]
  constructor
  · intro safe
    exact ((Downside.safe ..).mp (safe ())).resolve_left (live u)
  exact fun ok _ => (Downside.safe ..).mpr (.inr ok)

theorem progress_law (L : Bits → List ℕ → Prop) (D : Prices) :
    region (risk (successes (watch L))) D = region (bet (watch L)) D := by
  ext u
  exact exists_congr fun P => and_congr_right fun _ =>
    risk_iff.trans (progress_iff L u P)

theorem risk_binary_iff :
    Analytic S ↔ ∃ T : Family Unit, Local T ∧ Timely T ∧ region T binary = S := by
  constructor
  · intro h
    obtain ⟨L, level, law⟩ := h.tree
    exact ⟨_, (watch_read level.read).successes.risk, (watch_early _).successes.risk,
      (progress_law L _).trans ((binary_law L).trans (Set.ext law).symm)⟩
  rintro ⟨T, read, _, rfl⟩
  exact upper_one read _

theorem risk_universal :
    Local (risk (successes query)) ∧ Timely (risk (successes query)) ∧
      region (risk (successes query)) binary = trees ∧
      ¬ Borel (region (risk (successes query)) binary) := by
  rw [query_eq, progress_law, binary_law]
  exact ⟨(watch_read lookup_local).successes.risk, (watch_early _).successes.risk,
    rfl, trees_not_borel⟩

end Existence

end Rati.LogicalInduction.Compact

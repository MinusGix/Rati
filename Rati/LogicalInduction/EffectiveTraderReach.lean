/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.EffectiveTrader
import Rati.LogicalInduction.UniversalGroupTotalLists

/-!
# How far can a computable trader reach?

The code of a nonempty order is larger than every claim code in that
order. Take the running maximum through the settlement date. This bounds
all names in an account, including positions purchased much earlier.
-/

namespace Rati.LogicalInduction.Universal.Effective

open Finset
open scoped Groups.Program

variable {Φ World : Type*} {W : WorldStream World} {eval : World → Φ → ℚ}
  {P : Market Φ ℚ} {T : Trader Φ ℚ} {allowed : ℕ → Set (Portfolio Φ ℚ)}

open Encodable (encode)

theorem name_lt [Primcodable Φ] (o : Order Φ) (j : Φ) (hj : j ∈ (shares o).support) :
    encode j < encode o := by
  classical
  induction o with
  | nil => simp at hj
  | cons x o ih =>
    rw [Encodable.encode_list_cons]
    by_cases eq : j = x.1
    · rw [eq]
      apply Nat.lt_succ_of_le
      apply le_trans _ (Nat.left_le_pair ..)
      rw [Encodable.encode_prod_val]
      exact Nat.left_le_pair ..
    have mem : j ∈ (shares o).support := by
      simpa only [shares_cons, Finsupp.mem_support_iff, Finsupp.add_apply,
        Finsupp.single_eq_of_ne eq, zero_add] using hj
    exact Nat.lt_succ_of_le ((ih mem).le.trans (Nat.right_le_pair ..))

theorem bounded_codes [Primcodable Φ] (ht : T ∈ schedules Φ) :
    ∃ f : ℕ → ℕ, Computable f ∧ ∀ n, ∀ i ≤ n, ∀ j ∈ (T i).support, encode j < f n := by
  obtain ⟨o, comp, same⟩ := ht
  have eff := Primrec.encode.to_comp.comp comp
  have running := Groups.range_sup_computable (f := fun _ i => encode (o i))
    (eff.comp Computable.snd) Computable.succ
  refine ⟨_, running, fun n i hi j hj => ?_⟩
  rw [← same] at hj
  exact (name_lt _ _ hj).trans_le (le_sup (f := fun t => encode (o t))
    (mem_range.mpr (Nat.lt_succ_of_le hi)))

theorem bounded_names {T : Trader ℕ ℚ} (ht : T ∈ schedules ℕ) :
    ∃ f : ℕ → ℕ, Computable f ∧ ∀ n, ∀ i ≤ n, ∀ j ∈ (T i).support, j < f n :=
  bounded_codes ht

end Rati.LogicalInduction.Universal.Effective

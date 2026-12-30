/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.UniversalBounds
import Rati.LogicalInduction.UniversalGroupRational
import Mathlib.Computability.RE

/-!
# Computable trading schedules

The input is a date. The output must be a finite list of rational
orders on a computably named language. Order matters only to the
encoding. Multiple entries for one claim add up. No bound is placed
on the time to produce the list or the number of entries.
-/

namespace Rati.LogicalInduction.Universal.Effective

open Finset
open scoped Groups.Program

variable {Φ World : Type*} {W : WorldStream World} {eval : World → Φ → ℚ}
  {P : Market Φ ℚ} {T : Trader Φ ℚ} {allowed : ℕ → Set (Portfolio Φ ℚ)}

abbrev Order (Φ : Type*) := List (Φ × ℚ)

noncomputable def shares (o : Order Φ) : Portfolio Φ ℚ :=
  (o.map fun v => Finsupp.single v.1 v.2).sum

@[simp] theorem shares_nil : shares ([] : Order Φ) = 0 := rfl

@[simp] theorem shares_cons (u : Φ × ℚ) (o : Order Φ) :
    shares (u :: o) = Finsupp.single u.1 u.2 + shares o := by
  simp [shares]

theorem shares_append (o r : Order Φ) : shares (o ++ r) = shares o + shares r := by
  simp [shares]

theorem shares_surjective (q : Portfolio Φ ℚ) : ∃ o : Order Φ, shares o = q := by
  classical
  induction q using Finsupp.induction with
  | zero => exact ⟨[], rfl⟩
  | single_add x a q _ _ ih =>
    obtain ⟨o, rfl⟩ := ih
    exact ⟨(x, a) :: o, shares_cons ..⟩

variable [Primcodable Φ]

/-- Every day's entire order can be computed, including its finite support. -/
def schedules (Φ : Type*) [Primcodable Φ] : Set (Trader Φ ℚ) :=
  {T | ∃ f : ℕ → Order Φ, Computable f ∧ ∀ n, shares (f n) = T n}

theorem one_day (n : ℕ) (q : Portfolio Φ ℚ) :
    (fun i => if i = n then q else 0) ∈ schedules Φ := by
  obtain ⟨o, rfl⟩ := shares_surjective q
  exact ⟨_, (Primrec.ite (Primrec.eq.comp .id (.const n)) (.const o) (.const [])).to_comp,
    fun i => by by_cases eq : i = n <;> simp [eq]⟩

open Computable in
/-- Lists of orders obtained by iterating a total program. -/
theorem append_range {α : Type*} [Primcodable α] {f : α → ℕ → Order Φ} {m : α → ℕ}
    (hf : Computable₂ f) (hm : Computable m) :
    ∃ u : α → Order Φ, Computable u ∧
      ∀ a, shares (u a) = ∑ i ∈ range (m a), shares (f a i) := by
  let step (a : α) (s : ℕ × Order Φ) := s.2 ++ f a s.1
  have hs : Computable₂ step := list_append.comp (snd.comp snd) (hf.comp fst (fst.comp snd))
  refine ⟨_, nat_rec hm (const []) hs, fun a => ?_⟩
  induction m a with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ]
    exact (shares_append ..).trans (congrArg (· + _) ih)

theorem diagonal_sum {g : ℕ → ℕ → Order Φ} (h : Computable₂ g) :
    (fun n => ∑ i ∈ range (n + 1), shares (g i n)) ∈ schedules Φ :=
  append_range (f := fun n i => g i n) (h.comp Computable.snd Computable.fst) Computable.succ

end Rati.LogicalInduction.Universal.Effective

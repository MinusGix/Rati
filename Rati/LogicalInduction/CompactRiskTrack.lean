/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.CompactRiskCriterion
import Rati.LogicalInduction.EffectiveLoadExamples

/-!
# A menu on one designated claim per date

Which other claims are available to trade is unrestricted. On a
designated claim the price must belong to a specified set. Feasible
positions in these cells are exactly finite restrictions of feasible
stakes in the single-observation model.
-/

namespace Rati.LogicalInduction.Compact

open Finset

namespace Risk

open Universal Universal.Effective
open Adaptive (Policy)

variable {Φ World : Type*} {W : WorldStream World} {eval : World → Φ → ℚ}
  {D : ℕ → Φ → Set ℚ} {S : Finset (ℕ × Φ)} {x d : ℕ × Φ → ℚ}
  {m n : ℕ} {c B : ℚ} {A : Set ℚ}

namespace Track

variable {q : ℕ → Φ} {M : ℕ → Set ℚ} {a y : ℕ → ℚ} {T : Finset ℕ}
  {i : ℕ × Φ}

def pay (eval : World → Φ → ℚ) (q : ℕ → Φ) (w : World) (n : ℕ) := eval w (q n)

def menus (q : ℕ → Φ) (M : ℕ → Set ℚ) (n : ℕ) (j : Φ) :=
  {p | j = q n → p ∈ M n}

def cell (q : ℕ → Φ) (n : ℕ) := (n, q n)

theorem inj (q : ℕ → Φ) : Function.Injective (cell q) :=
  fun _ _ eq => congrArg Prod.fst eq

theorem on_track (hole : Hole (menus q M i.1 i.2) c B) : cell q i.1 = i := by
  obtain ⟨p, out⟩ := hole.meets
  have eq : i.2 = q i.1 := of_not_not fun ne => out fun e => (ne e).elim
  exact Prod.ext rfl eq.symm

theorem here (q : ℕ → Φ) (M : ℕ → Set ℚ) (n : ℕ) : menus q M n (q n) = M n := by
  ext p
  simp [menus]

open Classical in
theorem project (h : Load.OpenDays W (pay eval q))
    (fit : Load.Feasible W (pay eval q) y) (T : Finset ℕ) :
    Feasible W eval (T.image (cell q)) (fun i => y i.1) := by
  refine ⟨fun i _ => fit.1 i.1, fun n w hw => ?_⟩
  rw [sum_image (inj q).injOn]
  apply le_trans (b := ∑ i ∈ T with i ≤ n, y i * (1 - pay eval q w i))
  · apply le_of_eq
    rw [sum_filter]
    exact sum_congr rfl fun i _ => by
      by_cases past : i ≤ n <;> simp [cell, pay, loss, past]
  apply le_trans _ (fit.2 n w hw)
  refine sum_le_sum_of_subset_of_nonneg (fun i hi =>
    mem_range.mpr (Nat.lt_succ_of_le (mem_filter.mp hi).2)) ?_
  intro i hi _
  have past := Nat.le_of_lt_succ (mem_range.mp hi)
  exact mul_nonneg (fit.1 i) (h.loss hw past).1

open Classical in
noncomputable def stake (q : ℕ → Φ) (S : Finset (ℕ × Φ)) (x : ℕ × Φ → ℚ) (n : ℕ) :=
  if cell q n ∈ S then x (cell q n) else 0

theorem extend (h : Ceiling W eval) (ok : Feasible W eval S x) (q : ℕ → Φ) :
    Load.Feasible W (pay eval q) (stake q S x) := by
  classical
  have eq (n : ℕ) (w : World) : ∑ k ∈ range (n + 1),
      stake q S x k * (1 - pay eval q w k) =
      ∑ i ∈ ((range (n+1)).filter (fun k => cell q k ∈ S)).image (cell q),
        x i * loss eval n w i := by
    rw [sum_image (inj q).injOn, sum_filter]
    refine sum_congr rfl fun i hi => ?_
    by_cases here : (i, q i) ∈ S <;>
      simp [stake, pay, cell, loss, Nat.le_of_lt_succ (mem_range.mp hi), here]
  refine ⟨fun i => ?_, fun n w hw => ?_⟩
  · by_cases mem : cell q i ∈ S <;> simp [stake, mem, ok.1]
  rw [eq n w]
  apply le_trans _ (ok.2 n w hw)
  refine sum_le_sum_of_subset_of_nonneg ?_ ?_
  · rintro i hi
    obtain ⟨_, mem, rfl⟩ := mem_image.mp hi
    exact (mem_filter.mp mem).2
  intro i hi _
  apply mul_nonneg (ok.1 i hi)
  unfold loss
  split
  · exact sub_nonneg.mpr (h.top w (W.anti (Nat.zero_le _) hw) i.2)
  exact le_rfl

theorem read_sum (q : ℕ → Φ) (a : ℕ → ℚ) (S : Finset (ℕ × Φ)) (x : ℕ × Φ → ℚ)
    (onLine : ∀ i ∈ S, cell q i.1 = i) :
    ∑ i ∈ S, x i * a i.1 =
      ∑ k ∈ range (S.sup Prod.fst + 1), stake q S x k * a k := by
  classical
  let T := (range (S.sup Prod.fst + 1)).filter fun k => cell q k ∈ S
  have eq : S = T.image (cell q) := by
    ext i
    constructor
    · intro hi
      exact mem_image.mpr ⟨i.1, mem_filter.mpr
        ⟨mem_range.mpr (Nat.lt_succ_of_le (le_sup hi)), by rwa [onLine _ hi]⟩, onLine _ hi⟩
    intro hi
    obtain ⟨_, hk, rfl⟩ := mem_image.mp hi
    exact (mem_filter.mp hk).2
  conv => lhs; rw [eq, sum_image (inj q).injOn]
  simp only [T, sum_filter, stake, ite_mul, zero_mul]
  rfl

end Track
end Risk

end Rati.LogicalInduction.Compact

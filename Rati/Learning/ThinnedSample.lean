/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.CountBlocks
import Rati.Learning.Subsample

/-!
# A fixed supply for independently retained observations

Draw the mask first. Read a distinct observation at every
retained position. When the supply is exhausted, the procedure
may fail. Its joint simulation error is at most the probability
of that event.
-/

noncomputable section
namespace Rati.Learning.SampleConversion
open Set Real ProbDist

open CountSimulation

variable {Θ A B : Type*} [Fintype A] [Fintype B] [DecidableEq B]
    {m n : ℕ} (Q : ProbDist Bool ℝ) (b : B) (f : A → B)

def expose (x : Bool × A) := if x.1 then f x.2 else b

def thin (K : Channel Θ A ℝ) : Channel Θ B ℝ :=
  ⟨fun t => (Q.prod (K t)).map (expose b f)⟩

def rank (w : Word n) : {i // w i = true} ≃ Fin (ones w) :=
  Fintype.equivFinOfCardEq (Fintype.card_subtype _)

def positions (w : Word n) : Fin (ones w) ↪ Fin n :=
  ⟨fun i => ((rank w).symm i).val, fun _ _ h => (rank w).symm.injective (Subtype.ext h)⟩

def place (w : Word n) (x : Fin (ones w) → A) (i : Fin n) :=
  if h : w i = true then f (x (rank w ⟨i,h⟩)) else b

def output (w : Word n) (x : Fin m → A) : Fin n → B :=
  if h : ones w ≤ m then place b f w (x ∘ Fin.castLEEmb h) else fun _ => b

omit [Fintype A] [Fintype B] [DecidableEq B] in
theorem place_exact (w : Word n) (x : Fin n → A) :
    place b f w (x ∘ positions w) = expose b f ∘ (fun i => (w i, x i)) := by
  funext i
  by_cases h : w i = true
  · simp only [place, h, dite_eq_left, Function.comp_apply, expose, ↓reduceIte]
    change f (x (((rank w).symm (rank w ⟨i,h⟩)).val)) = _
    rw [Equiv.symm_apply_apply]
  simp [place, h, expose]

omit [Fintype B] [DecidableEq B] in
theorem placement (P : ProbDist A ℝ) (w : Word n) (h : ones w ≤ m)
    (z : (Fin n → B) → ℝ) :
    (P.iid n).expect (fun x => z (expose b f ∘ (fun i => (w i, x i)))) =
      (P.iid m).expect (fun x => z (output b f w x)) := by
  classical
  have he {j} (g : Fin (ones w) ↪ Fin j) :
      (P.iid j).expect (fun x => z (place b f w (x ∘ g))) =
        (P.iid (ones w)).expect (fun x => z (place b f w x)) := by
    rw [← P.iid_select g, expect_map]
  simp_rw [← place_exact, output, dite_eq_left h]
  exact (he (positions w)).trans (he (Fin.castLEEmb h)).symm

def supply (m n : ℕ) : Channel (Fin m → A) (Fin n → B) ℝ :=
  ⟨fun x => (Q.iid n).map (fun w => output b f w x)⟩

theorem overflow (K : Channel Θ A ℝ) :
    (K.iid m).Simulates ((thin Q b f K).iid n)
      ((Q.iid n).chance (fun w => m < ones w)) := by
  classical
  refine ⟨supply Q b f m n, fun t => tv_test (fun z hz => ?_)⟩
  let P := K t
  change (((Q.prod P).map (expose b f)).iid n).expect z ≤
    ((P.iid m).bind (fun x => (Q.iid n).map (fun w => output b f w x))).expect z + _
  rw [← iid_map, expect_map, ← joint_law Q P (fun w => z (expose b f ∘ w)), expect_bind]
  simp_rw [expect_map]
  rw [expect_swap (P.iid m) (Q.iid n) (fun x w => z (output b f w x)), chance, ← expect_add]
  apply expect_mono
  intro w
  split
  · exact (test_mem _ (fun _ => hz _)).2.trans
      (le_add_of_nonneg_left (test_mem _ (fun _ => hz _)).1)
  rename_i h
  rw [add_zero]
  exact (placement b f P w (Nat.le_of_not_gt h) z).le

theorem overflow_le {c : ℝ} (hc : 0 < c) (hn : 0 < n)
    (hm : Q true * n + c * √n ≤ m) :
    (Q.iid n).chance (fun w => m < ones w) ≤ 1 / c^2 := by
  have hp : 0 < c * √n := by positivity
  have he := (Q.iid n).chance_sq (fun w => count w - n * Q true) hp
  rw [count_variance, mul_pow, sq_sqrt (Nat.cast_nonneg n)] at he
  have hu : coinVar (Q true) ≤ 1 := by
    unfold coinVar
    nlinarith only [sq_nonneg (Q true - 1/2)]
  refine le_trans ((Q.iid n).chance_mono (Q := fun w =>
    c * √n ≤ |count w - n * Q true|) ?_) ?_
  · intro w hw
    have ht : (m:ℝ) < ones w := by exact_mod_cast hw
    refine le_trans ?_ (le_abs_self _)
    rw [count_eq]
    linarith only [ht, hm]
  rw [le_div_iff₀ (by positivity : 0 < c^2)]
  apply le_of_mul_le_mul_right _ (by positivity : 0 < (n:ℝ))
  linarith only [he, mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg n)]

end Rati.Learning.SampleConversion

/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.CompactRiskDensity

/-!
# Even separately chosen finite menus require a common decision date

There is no bound on the number of different menus, on their sizes,
or on their rates of growth. At each sufficiently late open cell the
menu has to be dense in some interval. Thus on a live fading stream,
a different finite menu in every cell works precisely when the correct
price is allowed on a tail and every claim is then settled.
-/

namespace Rati.LogicalInduction.Compact

open Finset

namespace Risk

open Universal Universal.Effective
open Adaptive (Policy)

variable {Φ World : Type*} {W : WorldStream World} {eval : World → Φ → ℚ}
  {D : ℕ → Φ → Set ℚ} {S : Finset (ℕ × Φ)} {x d : ℕ × Φ → ℚ}
  {m n : ℕ} {c B : ℚ} {A : Set ℚ}

variable {C V : Type*}

/-- The uniformity is across all cells. Each menu which is thin
after the cutoff must correspond to a settled claim. -/
theorem Small.settled (h : Limits W eval) (ok : Small W eval D) :
    ∃ m, ∀ n ≥ m, ∀ j, Thin (D n j) → Known W eval (n, j) := by
  obtain ⟨u, scale⟩ := h.scale
  obtain ⟨c, pos, _, dense⟩ := ok.window scale
  obtain ⟨m, late⟩ := dense _ (half_pos pos)
  exact ⟨m, fun n hn j thin => of_not_not fun active =>
    thin _ _ (mul_lt_mul_of_pos_right (half_lt_self pos) (scale.pos n j))
      (late n hn j active)⟩

theorem force_thin (h : Limits W eval) (renew : Renews W eval D)
    (often : ∀ m, ∃ n ≥ m, ∃ j, Open W eval (n, j) ∧ Thin (D n j)) :
    ∃ q, Backed W eval q ∧ Forces W eval D q := by
  apply obstruction h
  intro ok
  obtain ⟨m, fixed⟩ := (ok.2.2.small renew).settled h
  obtain ⟨n, late, j, openNow, thin⟩ := often m
  exact openNow (fixed n late j thin)

theorem thin_iff (h : Limits W eval) (renew : Renews W eval D)
    (thin : ∀ n j, Thin (D n j)) :
    Admissible W eval D ↔ (∀ n j, (D n j).Nonempty) ∧
      ∃ m, ∀ n ≥ m, ∀ j, Known W eval (n, j) ∧ Band.close (D n j) := by
  constructor
  · rintro ⟨filled, ⟨t, price⟩, cap⟩
    obtain ⟨k, fixed⟩ := (cap.small renew).settled h
    refine ⟨filled, max k t, fun n hn j => ?_⟩
    have old := fixed n (max_le_iff.mp hn).1 j (thin n j)
    exact ⟨old, price n (max_le_iff.mp hn).2 j old⟩
  rintro ⟨filled, m, done⟩
  refine ⟨filled, ⟨m, fun n hn j _ => (done n hn j).2⟩,
    1, one_pos, le_rfl, m, 0, fun S x d good => ?_⟩
  have empty : S = ∅ := by
    apply eq_empty_of_forall_notMem
    intro i hi
    obtain ⟨late, w, hw, r, dp, lt, top, _⟩ := good.2 i hi
    have same : eval w i.2 = 1 := (done i.1 late i.2).1 w hw
    rw [same, sub_self, mul_zero] at top
    exact (dp.trans lt).not_ge top.le
  simp [empty]

theorem thin [Nonempty (C → V)] (h : Limits W eval) (renew : Renews W eval D)
    (sparse : ∀ n j, Thin (D n j)) :
    Classifies C V W eval D ((∀ n j, (D n j).Nonempty) ∧
      ∃ m, ∀ n ≥ m, ∀ j, Known W eval (n, j) ∧ Band.close (D n j)) := by
  have fade := (renews_iff_fades h (fun j k => ⟨k, le_rfl, sparse k j⟩)).mp renew
  rw [← propext (thin_iff h renew sparse)]
  exact classify (Admissible.select_of_renewal h (fade.face h.live) renew) (obstruction h)

private theorem isolated (finite : A.Finite) :
    ∃ ε : ℚ, 0 < ε ∧ ∀ p ∈ A, |1 - p| ≤ ε → p = 1 := by
  classical
  induction A, finite using Set.Finite.induction_on with
  | empty => exact ⟨1, one_pos, by simp⟩
  | @insert x A _ _ ih =>
    obtain ⟨ε, pos, test⟩ := ih
    by_cases eq : x = 1
    · refine ⟨ε, pos, ?_⟩
      rintro p (hit | mem) low
      · exact hit.trans eq
      exact test _ mem low
    have good := abs_pos.mpr (sub_ne_zero.mpr (Ne.symm eq))
    refine ⟨min ε (|1 - x| / 2), lt_min pos (half_pos good), ?_⟩
    rintro p (hit | mem) low
    · subst p
      exact ((half_lt_self good).not_ge (low.trans (min_le_right ..))).elim
    exact test _ mem (low.trans (min_le_left ..))

theorem close_finite (finite : A.Finite) : Band.close A ↔ 1 ∈ A := by
  refine ⟨fun close => ?_, fun mem ε ep => ⟨1, mem, by simpa using ep.le⟩⟩
  obtain ⟨ε, pos, test⟩ := isolated finite
  obtain ⟨p, fit, low⟩ := close ε pos
  rwa [← test p fit low]

theorem finite [Nonempty (C → V)] (h : Ceiling W eval)
    (grids : ∀ n j, (D n j).Finite) :
    Classifies C V W eval D ((∀ n j, (D n j).Nonempty) ∧
      ∃ m, ∀ n ≥ m, ∀ j, Known W eval (n, j) ∧ 1 ∈ D n j) := by
  have result := thin (C := C) (V := V) h.toLimits h.fades.renews
    (fun n j => Thin.of_finite (grids n j))
  simpa only [close_finite (grids _ _)] using result

end Risk

end Rati.LogicalInduction.Compact

/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityParallelPivot
import Rati.Condensation.ParityTrialMove

/-!
# When one event first affects the separate budget region
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Parallel
open Real Set Priority Priority.Diagonal Local TwoReader

variable {n m : Noise} {q r : ℝ}

theorem spread (h : q ∈ Icc (0 : ℝ) (1 / 2)) (up : n.p < m.p) :
    binEntropy n.p - side n.p q < binEntropy m.p - side m.p q := by
  have a := (carry_trial up.le h h).2.2.1
  nlinarith only [h.2,flip_lt up,a]

theorem unique_exposure (h : q ∈ Ioc (0 : ℝ) (1 / 2)) :
    ∃! n : Noise, side n.p q = binEntropy n.p := by
  let f (p : ℝ) := binEntropy p - side p q
  have c : Continuous f := by unfold f side; fun_prop
  have a : f 0 < 0 := by
    have u := binEntropy_pos h.1 (show q < 1 by linarith only [h.2])
    simp only [f,side,binEntropy_zero,zero_mul,zero_add,sub_zero,one_mul]
    linarith only [u]
  have b : 0 < f (1/2) := by
    have t : binEntropy (1/2*q) < log 2 :=
      binEntropy_lt_log_two.mpr (by linarith only [h.2])
    have e : binEntropy (1/2) = log 2 := by rw [one_div,binEntropy_two_inv]
    simp only [f,side,show (1:ℝ)-1/2 = 1/2 by norm_num,e]
    linarith only [t]
  obtain ⟨p,hp,k⟩ := intermediate_value_Ioo (by norm_num : (0 : ℝ) ≤ 1/2)
    c.continuousOn (show (0 : ℝ) ∈ Ioo _ _ from ⟨a,b⟩)
  let z : Noise := ⟨p,hp.1,hp.2⟩
  have eq : side z.p q = binEntropy z.p := (sub_eq_zero.mp k).symm
  refine ⟨z,eq,fun m e => ?_⟩
  rcases lt_trichotomy m.p z.p with l|t|r
  · linarith only [spread (Ioc_subset_Icc_self h) l,e,eq]
  · have same {a b : Noise} (e : a.p = b.p) : a = b := by cases a; cases b; cases e; rfl
    exact same t
  linarith only [spread (Ioc_subset_Icc_self h) r,e,eq]

/-- Above this noise a mark of size q becomes cheaper than revealing
one complete bit. Here q is the smaller side of a nontrivial event. -/
def exposure (h : q ∈ Ioc (0 : ℝ) (1 / 2)) : Noise :=
  (unique_exposure h).exists.choose

theorem exposure_eq (h : q ∈ Ioc (0 : ℝ) (1 / 2)) :
    side (exposure h).p q = binEntropy (exposure h).p :=
  (unique_exposure h).exists.choose_spec

theorem exposure_lt (h : q ∈ Ioc (0 : ℝ) (1 / 2)) :
    (exposure h).p < n.p ↔ side n.p q < binEntropy n.p := by
  have e := exposure_eq h
  constructor
  · intro lt
    linarith only [e,spread (Ioc_subset_Icc_self h) lt]
  intro lt
  rcases lt_trichotomy (exposure h).p n.p with l|k|r
  · exact l
  · rw [k] at e
    exact (lt.ne e).elim
  linarith only [e,lt,spread (Ioc_subset_Icc_self h) r]

theorem exposure_strict (h : q ∈ Ioc (0 : ℝ) (1 / 2)) (k : r ∈ Ioc (0 : ℝ) (1 / 2))
    (lt : q < r) : (exposure h).p < (exposure k).p := by
  rw [exposure_lt,← exposure_eq k]
  exact side_rises _ (Ioc_subset_Icc_self h) (Ioc_subset_Icc_self k) lt

/-- The last event size to become detectable is a fair split. -/
def lastExposure : Noise := exposure (q := 1/2) ⟨by norm_num,le_rfl⟩

theorem last_test : lastExposure.p < n.p ↔ side n.p (1 / 2) < binEntropy n.p :=
  exposure_lt _

end Rati.Condensation.NoisyParity.Masks.Parallel

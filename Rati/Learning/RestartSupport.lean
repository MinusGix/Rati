/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.TubeTargets
import Rati.Learning.NarrowRuns

/-! # Continuous path support after recurrent events

Use countably many horizons and countably many Lipschitz tests.
This gives a single path property for arbitrary continuous targets.
Subtracting a slowly changing center and testing near countably
many starting values gives support at all starting values as well.
-/

noncomputable section
namespace Rati.Learning.Tube
open Real Filter Set
open scoped Topology

variable {S T D Y : ℕ → ℝ} {E : ℕ → Prop} {a b t u C K ε δ : ℝ} {f g : ℝ → ℝ}

def Trace (S T : ℕ → ℝ) (E : ℕ → Prop) (C : ℝ) (f : ℝ → ℝ) (ε : ℝ) :=
  ∃ᶠ i in atTop, E i ∧ ∀ n ≥ i, T n ≤ T i + C →
    |S n - S i - f (T n - T i)| < ε

def Tracks (S T : ℕ → ℝ) (E : ℕ → Prop) :=
  ∀ C > (0 : ℝ), ∀ f : ℝ → ℝ, ContinuousOn f (Icc 0 C) → f 0 = 0 →
    ∀ ε > (0 : ℝ), Trace S T E C f ε

theorem Curve.stretch (h : Curve K f) (m : ℕ) :
    Curve K (fun t => f (t / (m + 1 : ℝ))) := by
  refine ⟨h.nonneg, by rw [zero_div, h.zero], fun x y => ?_⟩
  refine (h.lip _ _).trans (mul_le_mul_of_nonneg_left ?_ h.nonneg)
  rw [← sub_div, abs_div, abs_of_pos (by positivity : (0 : ℝ) < m + 1)]
  exact div_le_self (abs_nonneg _) (le_add_of_nonneg_left (Nat.cast_nonneg _))

private theorem unit (hf : ContinuousOn f (Icc 0 C)) (hc : 0 < C) (m : ℕ) :
    ContinuousOn (fun x => f (min C (x * (m + 1 : ℝ)))) (Icc 0 1) := by
  apply hf.comp (f := fun x : ℝ => min C (x * (m + 1 : ℝ))) (by fun_prop)
  exact fun x hx => ⟨le_min hc.le (mul_nonneg hx.1 (by positivity)), min_le_left _ _⟩

theorem tracks_of_tests {A : ℕ → ℕ → ℝ → ℝ} (ht : Monotone T)
    (ha : ∀ f : ℝ → ℝ, ContinuousOn f (Icc 0 1) → f 0 = 0 →
      ∀ ε > (0 : ℝ), ∃ i j, ∀ x ∈ Icc (0 : ℝ) 1, |f x - A i j x| < ε)
    (hh : ∀ i j m k : ℕ, Trace S T E (m + 1 : ℝ)
      (fun x => A i j (x / (m + 1 : ℝ))) (1 / (k + 1 : ℝ))) : Tracks S T E := by
  intro C hc f hf h₀ ε he
  obtain ⟨m, hm⟩ := exists_nat_gt C
  have hl : C ≤ (m + 1 : ℝ) := hm.le.trans (le_add_of_nonneg_right zero_le_one)
  have hp : 0 < (m + 1 : ℝ) := hc.trans_le hl
  obtain ⟨i, j, ha'⟩ := ha _ (unit hf hc m)
    (by rw [zero_mul, min_eq_right hc.le, h₀]) _ (half_pos he)
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt (half_pos he)
  refine (hh i j m k).mono fun l h => ⟨h.1, fun n hn hu => ?_⟩
  have hv := (h.2 n hn (hu.trans (add_le_add_right hl _))).trans hk
  have h₁ := sub_le_iff_le_add'.mpr hu
  have h₂ := ha' ((T n - T l) / (m + 1 : ℝ))
    ⟨div_nonneg (sub_nonneg.mpr (ht hn)) hp.le, (div_le_one hp).mpr (h₁.trans hl)⟩
  rw [div_mul_cancel₀ _ hp.ne', min_eq_right h₁] at h₂
  rw [abs_lt] at h₂ hv ⊢
  constructor <;> linarith only [h₂.1, h₂.2, hv.1, hv.2]

def SlowDrift (D T : ℕ → ℝ) :=
  ∀ C > (0 : ℝ), ∀ ε > (0 : ℝ), ∀ᶠ i in atTop, ∀ n ≥ i,
    T n ≤ T i + C → |D n - D i| < ε

/-- The absolute path may start at any value. -/
def LocalSupport (Y T : ℕ → ℝ) :=
  ∀ C > (0 : ℝ), ∀ f : ℝ → ℝ, ContinuousOn f (Icc 0 C) → ∀ ε > (0 : ℝ),
    ∃ᶠ i in atTop, ∀ n ≥ i, T n ≤ T i + C → |Y n - f (T n - T i)| < ε

theorem support_of_tracks (hd : SlowDrift D T)
    (ht : ∀ q : ℚ, ∀ m : ℕ, Tracks S T
      (fun i => |S i - D i - q| < 1 / (m + 1 : ℝ))) :
    LocalSupport (fun n => S n - D n) T := by
  intro C hc f hf ε he
  have hp : 0 < ε / 4 := by positivity
  obtain ⟨q, hq, hq'⟩ := exists_rat_btwn (show f 0 < f 0 + ε / 4 from lt_add_of_pos_right _ hp)
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hp
  have hh := ht q m C hc (fun x => f x - f 0) (hf.sub continuousOn_const) (sub_self _) _ hp
  refine (hh.and_eventually (hd C hc _ hp)).mono fun i hi n hn hu => ?_
  have h₁ := (hi.1.1.trans hm)
  have h₂ := hi.1.2 n hn hu
  have h₃ := hi.2 n hn hu
  rw [abs_lt] at h₁ h₂ h₃ ⊢
  constructor <;> linarith only [hq, hq', h₁.1, h₁.2, h₂.1, h₂.2, h₃.1, h₃.2]

theorem LocalSupport.dwell (h : LocalSupport Y T) (a : ℝ) (he : 0 < ε) :
    Dwell T (fun n => |Y n - a| < ε) := by
  intro C
  refine (h (C + 1) (by positivity) (fun _ => a) continuousOn_const ε he).mono fun i hi n hn hu =>
    hi n hn (by linarith only [hu])

end Rati.Learning.Tube

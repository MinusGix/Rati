/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Learning.TwoStateInterval
import Rati.Learning.TwoStateBinaryTests

/-!
# Only two extra binary tests for a band of priors

Use the best affordable scale at each reference cut and at
the two band endpoints. These tests decide the exact maximum
for every rival with a finite output alphabet.
-/

noncomputable section
namespace Rati.Learning.Channel.TwoState
open Set Rati.Math

variable {l h m t ε : ℝ} {w : Bool → ℝ}

/-- Reciprocal of the largest scale allowed by the total mass
and the two individual caps. -/
def cost (l h m t : ℝ) := max (1 / m) (max (t / h) ((1 - t) / (m - l)))

theorem cost_pos (p : 0 < m) (l h t : ℝ) : 0 < cost l h m t :=
  lt_max_of_lt_left (one_div_pos.mpr p)

variable (a : 0 < l) (b : l ≤ h) (c : h < m)

include a c in
theorem positive (g : w ∈ Band.weights l h m) (i : Bool) : 0 < w i := by
  cases i
  · exact a.trans_le g.1.1
  linarith only [c,g.2,g.1.2]

include a b c in
theorem cost_middle (v : t ∈ Icc (l / m) (h / m)) : cost l h m t = 1 / m := by
  have p := (a.trans_le b).trans c
  have y := (le_div_iff₀ p).mp v.2
  have z := (div_le_iff₀ p).mp v.1
  exact max_eq_left (max_le ((div_le_div_iff₀ (a.trans_le b) p).mpr (by linarith only [y]))
    ((div_le_div_iff₀ (sub_pos.mpr (b.trans_lt c)) p).mpr (by linarith only [z])))

include a c in
theorem cost_le (g : w ∈ Band.weights l h m) (v : t ∈ Icc 0 1) :
    cost l h m t ≤ factor w t := by
  have p := positive a c g
  have d : 0 < m := by linarith only [p false,p true,g.2]
  have z : w true ≤ m - l := by linarith only [g.1.1,g.2]
  refine max_le ((div_le_iff₀ d).mpr ?_) (max_le
    ((div_le_div_of_nonneg_left v.1 (p false) g.1.2).trans (le_max_left _ _))
    ((div_le_div_of_nonneg_left (sub_nonneg.mpr v.2) (p true) z).trans (le_max_right _ _)))
  have x := (div_le_iff₀ (p false)).mp (show t / w false ≤ factor w t from le_max_left _ _)
  have y := (div_le_iff₀ (p true)).mp (show (1 - t) / w true ≤ factor w t from le_max_right _ _)
  rw [← g.2,mul_add]
  linarith only [x,y]

include a b c in
theorem cost_attained (v : t ∈ Icc 0 1) :
    ∃ w ∈ Band.weights l h m, factor w t = cost l h m t := by
  let d := cost l h m t
  have q := (a.trans_le b).trans c
  have p : 0 < d := cost_pos q _ _ _
  have x : t / d ≤ h := by
    rw [div_le_iff₀ p,mul_comm]
    exact (div_le_iff₀ (a.trans_le b)).mp ((le_max_left _ _).trans (le_max_right _ _))
  have y : (1 - t) / d ≤ m - l := by
    rw [div_le_iff₀ p,mul_comm]
    exact (div_le_iff₀ (sub_pos.mpr (b.trans_lt c))).mp
      ((le_max_right _ _).trans (le_max_right _ _))
  have z : t / d + (1 - t) / d ≤ m := by
    rw [← add_div,add_sub_cancel,div_le_iff₀ p,mul_comm]
    exact (div_le_iff₀ q).mp (le_max_left _ _)
  let r := max l (t / d)
  let w (i : Bool) := if i then m - r else r
  have g : w ∈ Band.weights l h m :=
    ⟨⟨le_max_left _ _,max_le b x⟩,show r + (m - r) = m by ring⟩
  have j : (1 - t) / d ≤ m - r := by
    rw [le_sub_comm]
    exact max_le (le_sub_comm.mp y) (by linarith only [z])
  have k := positive a c g
  refine ⟨w,g,le_antisymm (max_le ((div_le_iff₀ (k false)).mpr ?_)
    ((div_le_iff₀ (k true)).mpr ?_)) (cost_le a c g v)⟩
  · rw [mul_comm]
    exact (div_le_iff₀ p).mp (le_max_right _ _)
  rw [mul_comm]
  exact (div_le_iff₀ p).mp j

variable {Y Z : Type} [Fintype Y] [Fintype Z] (K : Channel Bool Y ℝ)
    (L : Channel Bool Z ℝ)

/-- One rescaled guess at each reference output plus two ordinary
guesses at the endpoints of the prior interval. -/
def binaryPrice (l h m : ℝ) :=
  max 0 (finMax fun i =>
    let t := checkPoint K (l / m) (h / m) i
    gap K L t / cost l h m t)

include a b c in
theorem binary_band_iff :
    (∀ w ∈ Band.weights l h m, Binary K L w ε) ↔ binaryPrice K L l h m ≤ ε := by
  have p := (a.trans_le b).trans c
  have x : 0 ≤ l / m := div_nonneg a.le p.le
  have y : l / m ≤ h / m := div_le_div_of_nonneg_right b p.le
  have z : h / m ≤ 1 := (div_le_one p).mpr c.le
  rw [binaryPrice,max_le_iff,finMax_le_iff]
  constructor
  · intro u
    have r (t : ℝ) (v : t ∈ Icc 0 1) : 0 ≤ ε ∧ gap K L t / cost l h m t ≤ ε := by
      obtain ⟨w,g,e⟩ := cost_attained a b c v
      obtain ⟨d,j⟩ := (binary_curve_iff K L (positive a c g)).mp (u w g)
      rw [div_le_iff₀ (cost_pos p _ _ _),mul_comm ε,← e]
      exact ⟨d,j t v⟩
    exact ⟨(r _ ⟨x,y.trans z⟩).1,fun i => (r _ (checkPoint_mem K x y z i)).2⟩
  rintro ⟨e,d⟩ w g
  have u (i) : gap K L (checkPoint K (l / m) (h / m) i) ≤
      cost l h m (checkPoint K (l / m) (h / m) i) * ε :=
    ((div_le_iff₀ (cost_pos p _ _ _)).mp (d i)).trans_eq (mul_comm _ _)
  have j (i) (k : checkPoint K (l / m) (h / m) i ∈ Icc (l / m) (h / m)) :
      gap K L (checkPoint K (l / m) (h / m) i) ≤ (1 / m) * ε := by
    simpa only [cost_middle a b c k] using u i
  let t := w false / m
  have f : t ∈ Icc (l / m) (h / m) :=
    ⟨div_le_div_of_nonneg_right g.1.1 p.le,div_le_div_of_nonneg_right g.1.2 p.le⟩
  have v : t ∈ Icc 0 1 := ⟨x.trans f.1,f.2.trans z⟩
  have o : t / w false = (1 - t) / w true := by
    have l := positive a c g false
    have r := positive a c g true
    unfold t
    field_simp
    linarith only [g.2]
  rw [binary_iff_tests K L (positive a c g) v o]
  refine ⟨e,?_,fun i =>
    (u (.inl i)).trans (mul_le_mul_of_nonneg_right (cost_le a c g (cut_mem K i)) e)⟩
  have k := interval K L x z (j (.inr false) ⟨le_rfl,y⟩) (j (.inr true) ⟨y,le_rfl⟩)
    (fun i => j (.inl i)) f
  exact k.trans (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (cost_le a c g v)) e)

end Rati.Learning.Channel.TwoState

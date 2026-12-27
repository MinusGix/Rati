/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityDialogueSecant
import Rati.Condensation.ParityDialogueNumbers

/-!
# A quantitative drop in the price of a reply
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Dialogue
open Real Set Priority Priority.Diagonal TwoReader

variable {n m : Noise} {q r x y : ℝ}

/-- Compare the two pins after transporting the old reply to keep
its label mass fixed. If the price does not fall enough, neither
width can shrink much. This leaves too little joint dependence. -/
theorem Pin.drop_from (u : Pin n q r) (v : Pin m x y) (up : n.p < m.p)
    (a : q ≤ 0.2) (b : r ≤ 0.272) :
    value m ≤ value n - (binEntropy m.p - binEntropy n.p)/200 := by
  let d := binEntropy m.p - binEntropy n.p
  have dp : 0 < d := sub_pos.mpr (Parallel.flip_lt up)
  let z := carried q ((1-(1-n.p)*q)*r) m.p
  have i : q ∈ Icc (0 : ℝ) (1/2) := ⟨u.first.1.le,by linarith only [a]⟩
  have j : r ∈ Icc (0 : ℝ) (1/2) := ⟨u.second.1.le,by linarith only [b]⟩
  have t := carry_trial up.le i j
  change z ∈ Icc 0 r ∧ Priority.left m.p q z - Priority.left n.p q r ≤ r*d ∧
    side m.p q - side n.p q ≤ q*d ∧
    joint m.p q z - joint n.p q r ≤ -(1-q-r)*d at t
  obtain ⟨hz,reply,first,last⟩ := t
  rw [u.equal,← u.value_eq] at reply
  rw [← u.value_eq] at first
  rw [u.residual,← u.value_eq] at last
  by_contra! slow
  change value n - d/200 < value m at slow
  have dx : q - x ≤ 0.30*d := by
    rcases le_total x q with l|l
    · have g := first_step m v.first.1.le l a
      rw [← v.value_eq] at g
      linarith only [g,first,slow,dp,mul_le_mul_of_nonneg_right a dp.le]
    linarith only [l,dp]
  have dy : z - y ≤ 0.96*d := by
    rcases le_total y z with l|l
    · have g := reply_step m (x := x) ⟨u.first.1.le,a⟩ v.second.1.le l
        (hz.2.trans b) (by positivity) dx
      rw [v.equal,← v.value_eq] at g
      linarith only [g,reply,slow,dp,mul_le_mul_of_nonneg_right b dp.le]
    linarith only [l,dp]
  have w := retain_both m v.first v.second u.first.2 (hz.2.trans_lt u.second.2)
    (show 0 ≤ 0.375*d by positivity) (show 0 ≤ 1.32*d by positivity)
    (by linarith only [dx,mul_le_mul_of_nonneg_right a dp.le])
    (by linarith only [dy,dp,mul_le_mul_of_nonneg_right (hz.2.trans b) dp.le])
  rw [v.residual,← v.value_eq] at w
  have cap : value m ≤ 0.301 := (value_cap m).le.trans (by norm_num [Parallel.costHi])
  linarith only [w,last,slow,dp,mul_le_mul_of_nonneg_right cap dp.le,
    mul_le_mul_of_nonneg_right a dp.le,mul_le_mul_of_nonneg_right b dp.le]

theorem switch_caps : fullRate switchNoise ≤ 0.2 ∧ short switchNoise ≤ 0.272 :=
  ⟨switch_first.2.le.trans (by norm_num [xHi]),switch_second.2.le.trans (by norm_num [yHi])⟩

theorem Pin.shrink (u : Pin n q r) (v : Pin m x y) (up : n.p < m.p)
    (k : value m < value n) : x < q ∧ y < r := by
  have i : q ∈ Icc (0 : ℝ) (1/2) := ⟨u.first.1.le,by linarith only [u.first_small]⟩
  have j : x ∈ Icc (0 : ℝ) (1/2) := ⟨v.first.1.le,by linarith only [v.first_small]⟩
  have l : x < q := by
    apply (side_rises n).lt_iff_lt j i |>.mp
    exact ((Parallel.side_mono up.le (Ioo_subset_Icc_self v.first)).trans_eq
      v.value_eq.symm).trans_lt (k.trans_eq u.value_eq)
  refine ⟨l,?_⟩
  have e := Ioo_subset_Icc_self v.second
  have f : Priority.left n.p q y < side n.p q :=
    ((left_anti n l.le e).trans (left_noise up.le (Ioo_subset_Icc_self v.first) e)).trans_lt
      ((v.equal.trans v.value_eq.symm).trans_lt (k.trans_eq u.value_eq))
  by_contra! wide
  rcases wide.eq_or_lt with a|a
  · exact f.ne (a ▸ u.equal)
  have b := left_between n u.first.2.le u.second.1.le a v.second.2
  rw [u.equal,min_eq_left u.full] at b
  exact b.not_ge f.le

/-- Compare first with the switch itself. This supplies the same
bounds at every point of the short branch without a continuity or
differentiability assumption about the optimal rates. -/
theorem Pin.caps (u : Pin n q r) : q ≤ 0.2 ∧ r ≤ 0.272 := by
  have h := (partial_iff n).mp ⟨q,r,u⟩
  rcases h.eq_or_lt with e|e
  · have k := Noise.p_injective e
    subst n
    obtain ⟨rfl,rfl⟩ := switch_pin.unique u
    exact switch_caps
  have k := switch_pin.drop_from u e switch_caps.1 switch_caps.2
  have t := switch_pin.shrink u e (k.trans_lt (sub_lt_self _
    (div_pos (sub_pos.mpr (Parallel.flip_lt e)) (by norm_num))))
  exact ⟨t.1.le.trans switch_caps.1,t.2.le.trans switch_caps.2⟩

end Rati.Condensation.NoisyParity.Masks.Dialogue

/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityImprovement
import Rati.Condensation.ParityThinning
import Rati.Condensation.ParityLowNoise

/-!
# Sharp threshold for all two-mark priority rules

Biases at least as large as the crossing biases pay too much in a singleton
block. Smaller biases reduce to four endpoint cases for the joint block.
No external table check is used for this class.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Priority
open Real Set TwoReader

variable (n : Noise)

/-- Beyond a crossing, interpolate the singleton cost with its value at one. -/
private theorem past {t x k : ℝ} (ht : 0 ≤ t) (hx : x ∈ Icc t 1) (hk : 0 ≤ k)
    (start : binEntropy n.p / 2 ≤
      (binEntropy (n.p * t) + k * binEntropy ((1 - n.p) * t)) / 2) :
    binEntropy n.p / 2 ≤ (binEntropy (n.p * x) + k * binEntropy ((1 - n.p) * x)) / 2 := by
  have area : x ∈ segment ℝ t 1 := by rw [segment_eq_Icc (hx.1.trans hx.2)]; exact hx
  obtain ⟨a,b,ha,hb,sum,eq⟩ := area
  simp only [smul_eq_mul, mul_one] at eq
  have move (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) :
      a * binEntropy (u*t) + b * binEntropy u ≤ binEntropy (u*x) := by
    have mem : u*t ∈ Icc (0 : ℝ) 1 := ⟨mul_nonneg hu.1 ht,
      (mul_le_of_le_one_right hu.1 (hx.1.trans hx.2)).trans hu.2⟩
    have h := strictConcave_binEntropy.concaveOn.2 mem hu ha hb sum
    simp only [smul_eq_mul] at h
    rwa [show a * (u*t) + b*u = u*x by rw [← eq]; ring] at h
  have p := move n.p ⟨n.pos.le, by linarith [n.small]⟩
  have d := move (1-n.p) ⟨by linarith [n.small], by linarith [n.pos]⟩
  rw [binEntropy_one_sub] at d
  have h := binEntropy_nonneg n.pos.le (by linarith [n.small])
  linarith only [p, mul_le_mul_of_nonneg_left d hk, mul_le_mul_of_nonneg_left start ha,
    mul_nonneg (mul_nonneg hb hk) h, congrArg (· * binEntropy n.p) sum]

private theorem one_side (q : ℝ) :
    joint n.p q 0 = log 2 - binEntropy n.p + side n.p q - binEntropy (q / 2) := by
  rw [binEntropy_eq_negMulLog_add_negMulLog_one_sub (q / 2)]
  simp [joint, left, entropy, second]

private theorem other_side (r : ℝ) : joint n.p 0 r = joint n.p r 0 := by
  rw [one_side]
  rw [binEntropy_eq_negMulLog_add_negMulLog_one_sub (r / 2)]
  simp [joint, left, side, entropy, second]

private theorem single (lo : 0.11 ≤ n.p) (hi : n.p ≤ star.p) {q : ℝ}
    (hq : q ∈ Icc (0 : ℝ) 0.15) : binEntropy n.p / 2 ≤ joint n.p q 0 := by
  have noise := binEntropy_strictMonoOn.monotoneOn
    ⟨n.pos.le, by linarith [n.small]⟩ (by norm_num)
    (show n.p ≤ 0.16 from hi.trans (star.noise.2.le.trans (by norm_num [pHi])))
  have inc : side 0.11 0.15 ≤ side n.p 0.15 := by
    have h := Converse.concentrate strictConcave_binEntropy.concaveOn
      (a := 0.11 * 0.15) (b := (1 - 0.11) * 0.15)
      (x := n.p * 0.15) (y := (1 - n.p) * 0.15)
      (by norm_num) (by norm_num) (by linarith) (by linarith [n.small]) (by ring)
    exact div_le_div_of_nonneg_right h (by norm_num)
  have le := thin_left n (uniform Bool) (fun _ => false) (by norm_num) hq
  rw [show (uniform Bool).mass (fun _ => false) true = 0 by simp [Law.mass]] at le
  apply le_trans _ le
  rw [le_min_iff, one_side, one_side]
  constructor
  · linarith only [single_bound, noise, inc]
  · have h := binEntropy_strictMonoOn.monotoneOn ⟨n.pos.le, by linarith [n.small]⟩
      (by norm_num) (hi.trans star.hp.2)
    simp only [side, mul_zero, binEntropy_zero, add_zero, zero_div, sub_zero]
    linarith only [and_branch,h]

private theorem corners (lo : 0.11 ≤ n.p) (hi : n.p ≤ star.p)
    {q r : ℝ} (hq : q ∈ Icc (0 : ℝ) star.q) (hr : r ∈ Icc (0 : ℝ) star.r)
    (main : binEntropy n.p / 2 ≤ joint n.p star.q star.r) :
    binEntropy n.p / 2 ≤ joint n.p q r := by
  have x : star.q ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [star.hq.1], by linarith [star.hq.2]⟩
  have y : star.r ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [star.hr.1], by linarith [star.hr.2]⟩
  have qr : star.q ≤ 0.15 := by linarith [star.hq.2]
  have rr : star.r ≤ 0.15 := by linarith [star.hr.2]
  rcases hq.1.eq_or_lt with eq | pos
  · rw [← eq, other_side]
    exact single n lo hi ⟨hr.1,hr.2.trans rr⟩
  let μ := coin q pos (hq.2.trans_lt x.2)
  let ν := coin star.r y.1 y.2
  have l := thin_left n ν id x hq
  have k := thin_right n μ id y hr
  rw [ν.push_id] at l
  rw [μ.push_id] at k
  have off : binEntropy n.p / 2 ≤ joint n.p 0 star.r := by
    rw [other_side]
    exact single n lo hi ⟨y.1.le,rr⟩
  exact (le_min ((le_min main off).trans l) (single n lo hi ⟨hq.1,hq.2.trans qr⟩)).trans k

/-- Below the intersection there is no improving pair of mark probabilities.
This direct argument covers the interval above the earlier low-noise theorem. -/
theorem cost_lower (lo : 0.11 ≤ n.p) (hi : n.p ≤ star.p)
    {q r : ℝ} (hq : q ∈ Icc (0 : ℝ) 1) (hr : r ∈ Icc (0 : ℝ) 1) :
    binEntropy n.p / 2 ≤ cost n.p q r := by
  have hp : n.p ∈ rates := ⟨lo, hi.trans star.hp.2⟩
  have a : binEntropy n.p / 2 ≤ left n.p star.q star.r :=
    sub_nonneg.mp (star.a.symm.trans_le ((left_falls star.hq star.hr).antitoneOn hp star.hp hi))
  have b : binEntropy n.p / 2 ≤ side n.p star.q :=
    sub_nonneg.mp (star.b.symm.trans_le ((right_falls star.hq).antitoneOn hp star.hp hi))
  rw [cost, le_max_iff, le_max_iff]
  rcases le_total star.q q with high | low
  · left
    right
    simpa only [one_mul, side] using
      past n (show 0 ≤ star.q by linarith [star.hq.1]) ⟨high,hq.2⟩
        (show (0 : ℝ) ≤ 1 by norm_num) (by simpa only [one_mul, side] using b)
  rcases le_total star.r r with high | small
  · left
    left
    have le := left_decreases hp star.hr low
    unfold leftGap at le
    exact past n (by linarith [star.hr.1]) ⟨high,hr.2⟩ (sub_nonneg.mpr hq.2)
      (a.trans (sub_le_sub_iff_right _ |>.mp le))
  right
  apply corners n lo hi ⟨hq.1,low⟩ ⟨hr.1,small⟩
  have e := entropy_mono hp star.hq star.hr star.hp star.hq star.hr hi le_rfl le_rfl
  have t := binEntropy_strictMonoOn.monotoneOn ⟨n.pos.le, by linarith [n.small]⟩
    ⟨by linarith [star.hp.1], by linarith [star.hp.2]⟩ hi
  unfold joint
  have z := star.e
  unfold total at z
  linarith only [a,b,e,t,z]

/-- Exact threshold within this class. The marked events and both mask
laws are arbitrary. The shared record always has the stated priority form. -/
theorem wins_iff_above :
    (∃ (U V : Type) (_ : Fintype U) (_ : Fintype V) (μ : Law U) (ν : Law V)
      (u : U → Bool) (v : V → Bool), Wins n μ ν u v) ↔ star.p < n.p := by
  constructor
  · rintro ⟨U,V,_,_,μ,ν,u,v,h⟩
    by_contra! hi
    rcases le_total n.p 0.11 with sm | lo
    · exact h.2.not_ge ((min_le_left _ _).trans
        (low_noise_lower (law n μ ν).push_id (raw_decodes obs (priority u v)) (low_of_le sm)))
    exact ((wins_iff _ _ _ _ _).mp h).not_ge
      ((min_le_left _ _).trans (cost_lower n lo hi (unit_mass μ u) (unit_mass ν v)))
  · intro above
    obtain ⟨μ,ν,v,h⟩ := binary n above
    exact ⟨Bool,Bool,inferInstance,inferInstance,μ,ν,id,v,h⟩

/-- Two ordered event probabilities can be realized by one law on
three points. The two marked sets are nested. -/
theorem ternary {q r : ℝ} (hq : 0 < q) (lt : q < r) (hr : r < 1) :
    ∃ (μ : Law (Option Bool)) (u v : Option Bool → Bool),
      μ.mass u true = q ∧ μ.mass v true = r := by
  let w : Option Bool → ℝ
    | none => q
    | some false => r - q
    | some true => 1 - r
  have pos : ∀ i, 0 < w i := by
    rintro (_ | (_ | _)) <;> simp only [w] <;>
      linarith only [hq,lt,hr]
  let μ : Law (Option Bool) := {
    p := {
      prob := w
      nonneg := fun i => (pos i).le
      sum_eq_one := by rw [Fintype.sum_option, Fintype.sum_bool]; simp [w] }
    pos := pos }
  let u := fun i : Option Bool => i.isNone
  let v := fun i : Option Bool => i != some true
  have a : μ.mass u true = q := by
    simp [Law.mass, u, μ, w]
  have b : μ.mass v true = r := by
    simp [Law.mass, Fintype.sum_option, v, μ, w]
  exact ⟨μ,u,v,a,b⟩

/-- The same ternary law for both readers, held fixed throughout the gap.
The left reader marks the first atom and the right reader marks the first two. -/
theorem fixed_ternary :
    ∃ (μ : Law (Option Bool)) (u v : Option Bool → Bool), ∀ n : Noise, n.p ≤ 0.17 →
      (Wins n μ μ u v ↔ star.p < n.p) := by
  obtain ⟨μ,u,v,a,b⟩ := ternary (q := star.q) (r := star.r)
    (by linarith [star.hq.1]) (by linarith [star.hq.2,star.hr.1]) (by linarith [star.hr.2])
  refine ⟨μ,u,v,fun n hi => ⟨fun h => (wins_iff_above n).mp
    ⟨_,_,inferInstance,inferInstance,μ,μ,u,v,h⟩,fun above => ?_⟩⟩
  rw [wins_iff, a, b, target_eq n hi]
  exact star.improves above hi

end Rati.Condensation.NoisyParity.Masks.Priority

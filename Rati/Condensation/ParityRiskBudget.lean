/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityRiskSolution
import Rati.Condensation.ParityLabelDrift
import Rati.Condensation.ParityPeakDrop

/-!
# The cost of keeping the gate just above the crossing

Two frozen encoders on one fixed pair of independent masks trade a
strict compression improvement for a large increase in Bayes error.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Risk
open Real Set Priority TwoReader

variable {n : Noise}

/-- Extra budget needed to use a gate instead of a compression optimum. -/
theorem gate_price (hi : star.p ≤ n.p) :
    binEntropy n.p / 2 - optimum n ∈
      Icc (5/6 * (binEntropy n.p - binEntropy star.p)) (2.58 * (n.p - star.p)) := by
  rw [optimum_eq_pinScore]
  constructor
  · linarith only [pinScore_drop hi]
  have rise := Drift.flip_growth (n := crossingNoise) (m := n)
    (by change 0.158 ≤ star.p; linarith only [Trial.peak_short.2.1]) hi
  have x : star.q ∈ Icc (0 : ℝ) 0.15 := by
    constructor <;> linarith only [star.hq.1,star.hq.2]
  have y : star.r ∈ Icc (0.12 : ℝ) 0.15 := by
    constructor <;> linarith only [star.hr.1,star.hr.2]
  have l : star.q < 1 := by linarith only [x.2]
  have r : star.r < 1 := by linarith only [y.2]
  have w : star.r ∈ Icc (0 : ℝ) 1 := ⟨by linarith only [y.1],r.le⟩
  have v : star.q ∈ Icc (0 : ℝ) 1 := ⟨x.1,l.le⟩
  have variation := (Drift.label_growth (n := crossingNoise) (m := n) hi x y).trans
    (mul_le_mul_of_nonneg_right (show 3 * star.q * star.r / 2 ≤ 0.03 by
      linarith only [mul_le_mul star.hq.2 star.hr.2 w.1 (by norm_num)]) (sub_nonneg.mpr hi))
  have a := left_noise (n := crossingNoise) (m := n) hi v w
  have b := left_noise (n := crossingNoise) (m := n) hi (q := 0) ⟨le_rfl,zero_le_one⟩ v
  rw [left_zero,left_zero] at b
  obtain ⟨q₀,r₀⟩ := marks_le_star hi
  have f : joint n.p star.q star.r ≤ pinScore n := by
    have root := pinScore_pinned n hi
    refine le_trans ?_ root.costs.2.2.le
    exact ((joint_strict_left n r).antitoneOn (q₀.trans l.le) l.le q₀).trans
      ((joint_strict_right n (q₀.trans_lt l)).antitoneOn (r₀.trans r.le) r.le r₀)
  have z := star.costs.2.2
  rw [joint] at z f
  dsimp only [crossingNoise] at a b rise variation
  linarith only [z,f,a,b,rise,variation]

/-- Using the original marks, instead of retuning, cannot improve
prediction as noise increases. -/
private theorem frozen_error (hi : star.p ≤ n.p) (i : Bool) :
    0.391 < rate n.p star.q star.r i := by
  have h := above_floor (n := crossingNoise) le_rfl i
  rw [pinned,first,second,crossing_marks.1,crossing_marks.2] at h
  change 0.391 < rate star.p star.q star.r i at h
  have l : 0 ≤ (n.p - star.p) * star.r * (2-star.q) :=
    mul_nonneg (mul_nonneg (sub_nonneg.mpr hi) (by linarith only [star.hr.1]))
      (by linarith only [star.hq.2])
  have r : 0 ≤ (n.p - star.p) * star.q * (2-star.r) :=
    mul_nonneg (mul_nonneg (sub_nonneg.mpr hi) (by linarith only [star.hq.1]))
      (by linarith only [star.hr.2])
  cases i
  · rw [(formula _ _ _).1] at h ⊢
    linarith only [h,l]
  rw [(formula _ _ _).2] at h ⊢
  linarith only [h,r]

private theorem signal {U : Type} [Fintype U] {μ : Law U} {u : U → Bool}
    {q : ℝ} (a : μ.mass u true = q) :
    Marks μ (fun w => w.1 && u w.2) true q := by
  rintro (_|_)
  · simp [Local.onBit,Law.mass]
  simpa [Local.onBit] using a

/-- The law and both encoders are chosen before p. A strict improvement
in excess costs more than 31 percentage points of accuracy even though
the gate is within 2.58 times the distance to the crossing of optimal. -/
theorem frozen :
    ∃ (α : Law (Option Bool)) (g : World (Option Bool) (Option Bool) → Bool)
      (s : World (Option Bool) (Option Bool) → Bool × Bool),
      ∀ n : Noise, n.p ∈ Ioc star.p 0.16 →
      let ρ := law n α α
      optimum n < worst ρ obs (raw obs s) ∧
      worst ρ obs (raw obs s) < worst ρ obs (raw obs g) ∧
      worst ρ obs (raw obs g) ≤ optimum n + 2.58 * (n.p - star.p) ∧
      ∃ d, ∀ i, ρ.error (parity i) g d ≤ 0.08 ∧
        ∀ f, 0.391 < ρ.error (parity i) s f := by
  have p : 0 < star.q := by linarith only [star.hq.1]
  have q : star.q < star.r := by linarith only [star.hq.2,star.hr.1]
  obtain ⟨α,u,v,a,b⟩ := ternary p q (by linarith only [star.hr.2])
  let g : World (Option Bool) (Option Bool) → Bool := gate true ∘ bits
  have G : GateShared id g := ⟨true,fun _ _ => Iff.rfl⟩
  refine ⟨α,g,priority u v,fun n hn => ?_⟩
  have push := (law n α α).push_id
  have e : worst (law n α α) obs (raw obs g) = binEntropy n.p / 2 :=
    (raw_worst _ _ _).trans (G.cost push)
  dsimp only
  rw [e,worst_eq,a,b]
  have ge : binEntropy star.p / 2 ≤ Priority.cost n.p star.q star.r := by
    have l := left_noise (n := crossingNoise) (m := n) hn.1.le (q := 0) (r := star.q)
      ⟨le_rfl,zero_le_one⟩ ⟨p.le,by linarith only [star.hq.2]⟩
    refine le_trans ?_ ((le_max_right _ _).trans (le_max_left _ _))
    rw [← star.costs.2.1]
    rw [left_zero,left_zero] at l
    exact l
  have lt : optimum n < binEntropy star.p / 2 := by
    rw [optimum_eq_pinScore,← crossing_score]
    exact pinScore_falls (n := crossingNoise) le_rfl hn.1
  obtain ⟨d,t⟩ := G.predict push
  have r := both n (signal a) (signal b) p.le (p.trans q).le
    (by linarith only [hn.2,star.hq.2,mul_pos n.pos p])
  have eq : Local.flags (fun w => w.1 && u w.2) (fun w => w.1 && v w.2) = priority u v := by
    funext w
    simp [Local.flags,Local.reply,priority,reply,flag,Bool.and_assoc]
  rw [eq] at r
  obtain ⟨_,dec⟩ := r
  refine ⟨lt.trans_le ge,star.improves hn.1 (by linarith only [hn.2]),?_,d,
    fun i => ⟨(t i).1.trans_le ?_,fun f => (frozen_error hn.1.le i).trans_le ((dec i).2 f)⟩⟩
  · linarith only [(gate_price hn.1.le).2]
  linarith only [hn.2]

end Rati.Condensation.NoisyParity.Masks.Risk

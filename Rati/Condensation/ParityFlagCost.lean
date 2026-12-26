/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityCorrelation
import Rati.Condensation.ParityPinningPrices

/-!
# Singleton costs in units of unconditional flag mass

The derivative of a singleton is a logarithm plus two small corrections.
Separating these out will also let the logarithms cancel in the price
of exchanging a collision between readers.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Weak
open Real Set

open Priority

/-- Cost of a flag conditional on the matching bit. -/
def markCost (n : Noise) (x : ℝ) := binEntropy ((1+corr n)*x)

/-- Slope of the same cost. -/
def markSlope (n : Noise) (x : ℝ) := (1+corr n)*binSlope ((1+corr n)*x)

/-- Derivative of x ↦ side p (2x). -/
def sideSlope (n : Noise) (x : ℝ) :=
  ((1-corr n)*binSlope ((1-corr n)*x) + markSlope n x) / 2

/-- Loss per hidden flag in an unflagged row. -/
def lossFactor (x : ℝ) := 1.52 - log x

/-- Log loss of the more probable atom, averaged over both bits. -/
def adjustment (n : Noise) (x : ℝ) :=
  -((1-corr n)*log (1-(1-corr n)*x) + (1+corr n)*log (1-(1+corr n)*x)) / 2

variable {n : Noise} {x y s : ℝ}

theorem markCost_eq (n : Noise) (x : ℝ) :
    markCost n x = binEntropy ((1-n.p)*(2*x)) := by
  rw [markCost,show (1+corr n)*x = (1-n.p)*(2*x) by unfold corr; ring]

theorem side_eq (n : Noise) (x : ℝ) :
    side n.p (2*x) = (binEntropy ((1-corr n)*x) + binEntropy ((1+corr n)*x)) / 2 := by
  rw [side,show n.p*(2*x) = (1-corr n)*x by unfold corr; ring,← markCost_eq]
  rfl

theorem left_eq (n : Noise) (x y : ℝ) :
    Priority.left n.p (2*x) (2*y) = side n.p (2*y) - x*markCost n y := by
  rw [markCost_eq,Priority.left,side]
  ring

theorem sideSlope_eq (n : Noise) (hx : 0 < x) :
    sideSlope n x = -log x - information n - adjustment n x := by
  have a := sub_pos.mpr (corr_lt n)
  have b := add_pos zero_lt_one (corr_pos n)
  rw [sideSlope,markSlope,adjustment,binSlope,binSlope,log_mul a.ne' hx.ne',
    log_mul b.ne' hx.ne',info_eq]
  ring

theorem log_miss {z : ℝ} (lo : 0 ≤ z) (le : z ≤ s) (hi : s < 1) :
    z ≤ -log (1-z) ∧ -log (1-z) * (1-s) ≤ z := by
  have pos := sub_pos.mpr (le.trans_lt hi)
  have a := log_le_sub_one_of_pos pos
  constructor
  · linarith
  linarith only [mul_log_lower pos,mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr le)
    (log_nonpos pos.le (sub_le_self _ lo))]

theorem High.adjust (h : High n) (hx : x ∈ Icc (0 : ℝ) s) (hs : s ≤ 1 / 4) :
    x ≤ adjustment n x ∧ adjustment n x * (1 - 1.4*s) ≤ 1.16*x := by
  have a := sub_pos.mpr (corr_lt n)
  have b := add_pos zero_lt_one (corr_pos n)
  have p := log_miss (mul_nonneg a.le hx.1)
    (show (1-corr n)*x ≤ 1.4*s by linarith only [hx.2,hx.1,mul_nonneg (corr_pos n).le hx.1])
    (by linarith)
  have q := log_miss (mul_nonneg b.le hx.1)
    (show (1+corr n)*x ≤ 1.4*s by
      linarith only [hx.2,mul_le_mul_of_nonneg_right h.bound hx.1]) (by linarith)
  have k : corr n ^ 2 ≤ 0.16 := by nlinarith [corr_pos n,h.bound]
  unfold adjustment
  constructor
  · linarith only [mul_le_mul_of_nonneg_left p.1 a.le,mul_le_mul_of_nonneg_left q.1 b.le,
      mul_nonneg (sq_nonneg (corr n)) hx.1]
  linarith only [mul_le_mul_of_nonneg_left p.2 a.le,mul_le_mul_of_nonneg_left q.2 b.le,
    mul_le_mul_of_nonneg_right k hx.1]

theorem High.slope_range (h : High n) (hx : x ∈ Ioc (0 : ℝ) s) (hs : s ≤ 1 / 4)
    {d : ℝ} (le : 1.16 * s ≤ (d - 1 / 12) * (1 - 1.4 * s)) :
    -log x - d ≤ sideSlope n x ∧ sideSlope n x ≤ -log x := by
  obtain ⟨a,b⟩ := h.adjust ⟨hx.1.le,hx.2⟩ hs
  rw [sideSlope_eq n hx.1]
  have c : adjustment n x ≤ d - 1/12 :=
    le_of_mul_le_mul_right (b.trans (by linarith only [hx.2,le])) (by linarith)
  constructor <;> linarith only [c,h.cap,hx.1,a,info_pos n]

private theorem entropy_secant {a b : ℝ} (p : 0 < a) (le : a ≤ b) (u : b < 1) :
    (b-a)*binSlope b ≤ binEntropy b - binEntropy a := by
  have m := p.trans_le le
  have q := sub_pos.mpr (le.trans_lt u)
  have t := sub_pos.mpr u
  have e := Rati.Learning.sub_le_mul_log_div p.le m.le (fun _ => m.ne')
  have f := Rati.Learning.sub_le_mul_log_div q.le t.le (fun _ => t.ne')
  rw [log_div p.ne' m.ne'] at e
  rw [log_div q.ne' t.ne'] at f
  simp only [binSlope,binEntropy_eq_negMulLog_add_negMulLog_one_sub,negMulLog]
  linarith only [e,f]

theorem side_secant (n : Noise) (hx : 0 < x) (le : x ≤ y) (hy : y ≤ 1 / 4) :
    (y-x)*sideSlope n y ≤ side n.p (2*y) - side n.p (2*x) := by
  have z := hx.trans_le le
  have q {a : ℝ} (p : 0 < a) (m : a ≤ 2) :=
    entropy_secant (mul_pos p hx) (mul_le_mul_of_nonneg_left le p.le)
      (show a*y < 1 by linarith only [hy,mul_le_mul_of_nonneg_right m z.le])
  rw [sideSlope,markSlope,side_eq,side_eq]
  linarith only [q (sub_pos.mpr (corr_lt n)) (by linarith [corr_pos n]),
    q (add_pos zero_lt_one (corr_pos n)) (by linarith [corr_lt n])]

theorem High.side_floor (h : High n) (hx : x ∈ Ioc (0 : ℝ) (1 / 4)) :
    x * (1 - log x - information n - 1.16*x) ≤ side n.p (2*x) := by
  have p := hx.1
  have q {a : ℝ} (l : 0 < a) (u : a ≤ 2) :
      a*x*(1-log a-log x) - (a*x)^2 ≤ binEntropy (a*x) := by
    have t := (entropy_bounds (x := a*x) ⟨(mul_pos l p).le,by
      linarith only [hx.2,mul_le_mul_of_nonneg_right u p.le]⟩).1
    rw [envelope_eq,log_mul l.ne' p.ne'] at t
    linarith only [t]
  have k : corr n ^ 2 ≤ 0.16 := by nlinarith [corr_pos n,h.bound]
  rw [side_eq,info_eq]
  linarith only [q (sub_pos.mpr (corr_lt n)) (by linarith [corr_pos n]),
    q (add_pos zero_lt_one (corr_pos n)) (by linarith [corr_lt n]),
    mul_le_mul_of_nonneg_right k (sq_nonneg x)]

end Rati.Condensation.NoisyParity.Masks.Weak

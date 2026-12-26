/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityFlagIdentity

/-!
# Setting the prices on a stationary rectangle

Price a quiet report by the secant through the more likely density
and the marking threshold. Concavity pays for the smaller density
automatically.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Weak.FlagBound.Contact
open Real Set Rati.Learning

variable {r z θ K p x y d g : ℝ} {A B : Side}

def secant (r θ z : ℝ) := (payment r θ - payment r z) / (θ - z)

def unit (r z : ℝ) := payment r z / z

def quote (K r x g : ℝ) := unit r (g * x) - K - log g

def prices (p θ K x y r s : ℝ) : Side :=
  let a := quote K s x (2*p)
  let b := quote K s x (2*(1-p))
  ⟨r,secant r θ (2*(1-p)*y),a,b,p*a+(1-p)*b⟩

theorem unit_anti (hr : 0 ≤ r) (hz : z ≤ 1) (hd : 0 < d) (le : d ≤ z) :
    unit r z ≤ unit r d := by
  have h := (payment_concave hr).slope_anti (left_mem_Icc.mpr zero_le_one)
    (show d ∈ Icc (0:ℝ) 1 \ {0} from ⟨⟨hd.le,le.trans hz⟩,hd.ne'⟩)
    (show z ∈ Icc (0:ℝ) 1 \ {0} from ⟨⟨hd.le.trans le,hz⟩,(hd.trans_le le).ne'⟩) le
  simpa [slope_def_field,show payment r 0 = 0 by simp [payment],unit] using h

theorem quote_eq (hp : 0 < g) (hx : 0 < x) :
    g * x * (K + log g + quote K r x g) = payment r (g*x) := by
  rw [quote,unit,show K + log g + (payment r (g*x)/(g*x)-K-log g) =
    payment r (g*x)/(g*x) by ring,mul_div_cancel₀ _ (mul_pos hp hx).ne']

theorem prices_touch {s : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) (hx : 0 < x) :
    Touch p K x s (prices p θ K x y r s) :=
  ⟨rfl,quote_eq (mul_pos two_pos hp.1) hx,quote_eq (mul_pos two_pos (sub_pos.mpr hp.2)) hx⟩

theorem prices_order {s : ℝ} (hp : p ∈ Ioo (0 : ℝ) (1 / 2)) (hx : 0 < x)
    (le : 2 * (1 - p) * x ≤ 1) (hs : 0 ≤ s) :
    (prices p θ K x y r s).on ≤ (prices p θ K x y r s).off := by
  have k : 2*p ≤ 2*(1-p) := by linarith only [hp.2]
  have pos := mul_pos two_pos hp.1
  simp only [prices,quote]
  linarith only [unit_anti hs le (mul_pos pos hx)
    (mul_le_mul_of_nonneg_right k hx.le),log_le_log pos k]

private theorem lower_secant (hr : 0 ≤ r) (hθ : θ ≤ 1) (hz : z < θ)
    (hd : 0 ≤ d) (h : d ≤ z) :
    residual r (secant r θ z) d ≤ residual r (secant r θ z) θ := by
  have eq : residual r (secant r θ z) z = residual r (secant r θ z) θ := by
    have e := div_mul_cancel₀ (payment r θ - payment r z) (sub_pos.mpr hz).ne'
    unfold residual secant
    linarith only [e]
  rcases h.eq_or_lt with l|l
  · exact l ▸ eq.le
  have b := (residual_concave hr (secant r θ z)).slope_anti_adjacent
    ⟨hd,h.trans (hz.le.trans hθ)⟩ ⟨hd.trans (h.trans hz.le),hθ⟩ l hz
  rw [eq,sub_self,zero_div] at b
  have g := (le_div_iff₀ (sub_pos.mpr l)).mp b
  linarith only [g]

theorem quiet (hp : p ∈ Ioo (0 : ℝ) (1 / 2)) (ht : θ ≤ 1) (hy : 0 < y)
    (bylt : 2 * (1 - p) * y < θ) (hr : 0 ≤ A.rate)
    (base : A.base = secant A.rate θ (2 * (1 - p) * y)) (touch : Touch p K y A.rate B) :
    QuietSide p θ K y A B := by
  have z := mul_pos (mul_pos two_pos (show 0 < 1-p by linarith only [hp.2])) hy
  have pay {u g : ℝ} (e : g*y*(K + log g + u) = payment A.rate (g*y))
      (a : 0 ≤ g*y) (b : g*y ≤ 2*(1-p)*y) :
      Quiet A.rate A.base θ (y * g) (y * g * (K + log g + u - A.base)) := by
    rw [mul_comm y g,mul_sub,e,mul_comm (g*y) A.base,← residual,base]
    exact ⟨lower_secant hr ht bylt a b,g*y,⟨a,b.trans bylt.le⟩,le_rfl,le_rfl⟩
  refine ⟨hr,?_,pay touch.off (mul_pos (mul_pos two_pos hp.1) hy).le
    (mul_le_mul_of_nonneg_right (by linarith only [hp.2]) hy.le),pay touch.on z.le le_rfl⟩
  rw [base]
  simpa only [residual_zero] using lower_secant hr ht bylt le_rfl z.le

end Rati.Condensation.NoisyParity.Masks.Weak.FlagBound.Contact

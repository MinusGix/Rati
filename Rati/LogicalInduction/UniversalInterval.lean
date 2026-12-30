/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.UniversalFixed

/-!
# The one-claim market on nested intervals

At each date the one claim may pay any field element between two endpoints.
Its midprice always has depth one. The price change from one date to the
next must be measured in units of today's interval length. These simple
markets suffice to detect incompleteness of the price field.
-/

namespace Rati.LogicalInduction.Universal.Interval

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

/-- One claim paying the world coordinate. -/
def payoff (w : R) (_ : Unit) : R := w

def band (c r : R) : Set R := {x | |x-c| ≤ r}

omit [LinearOrder R] [IsStrictOrderedRing R] in
theorem scalar_value (p : Unit → R) (q : Portfolio Unit R) : value p q = q () * p () := by
  have eq : q = Finsupp.single () (q ()) := by apply Finsupp.ext; rintro ⟨⟩; simp
  exact (congrArg (value p) eq).trans (value_single ..)

variable {c r K : R} {p : Unit → R}

theorem mid (c r : R) : Centered (band c r) payoff (payoff c) 1 := by
  intro q risk w hw
  have other : 2*c-w ∈ band c r := by
    change |2*c-w-c| ≤ r
    rw [show 2*c-w-c = -(w-c) by ring, abs_neg]
    exact hw
  have lower := risk _ other
  simp only [profit_value, scalar_value, payoff] at lower ⊢
  linarith

theorem left (c : R) (nn : 0 ≤ r) : c-r ∈ band c r := by
  change |c-r-c| ≤ r
  rw [sub_right_comm, sub_self, zero_sub, abs_neg, abs_of_nonneg nn]

theorem right (c : R) (nn : 0 ≤ r) : c+r ∈ band c r := by
  change |c+r-c| ≤ r
  rw [add_sub_cancel_left, abs_of_nonneg nn]

/-- Even an extremely asymmetric center is inside today's interval. -/
theorem mem (nn : 0 ≤ r) (h : Centered (band c r) payoff p K) : p () ∈ band c r := by
  have bound (w) (hw : w ∈ band c r) : -r ≤ w-c ∧ w-c ≤ r := abs_le.mp hw
  let q : Portfolio Unit R := Finsupp.single () 1
  have width : Spread (band c r) payoff q (2*r) := by
    intro w hw v hv
    simp only [q, value_single, one_mul, payoff]
    linarith [(bound w hw).2, (bound v hv).1]
  have h₁ := h.abs_le_spread width (by positivity) _ (left c nn)
  have h₂ := h.abs_le_spread width (by positivity) _ (right c nn)
  simp only [q, value_single, one_mul, payoff] at h₁ h₂
  exact abs_le.mpr ⟨by linarith [(abs_le.mp h₂).2], by linarith [(abs_le.mp h₁).1]⟩

/-- A nested sequence of closed intervals, possibly singletons. -/
structure Bands (R : Type*) [Field R] [LinearOrder R] [IsStrictOrderedRing R] where
  center : ℕ → R
  radius : ℕ → R
  nn : ∀ n, 0 ≤ radius n
  shrink : ∀ n, |center (n+1) - center n| + radius (n+1) ≤ radius n

namespace Bands

variable (a : Bands R)

def worlds : WorldStream R where
  atDay n := band (a.center n) (a.radius n)
  anti := by
    apply antitone_nat_of_succ_le
    intro n w hw
    change |w - a.center n| ≤ a.radius n
    exact (abs_sub_le w (a.center (n+1)) (a.center n)).trans
      ((add_le_add_left (show |w - a.center (n+1)| ≤ a.radius (n+1) from hw) _).trans
        ((add_comm ..).le.trans (a.shrink n)))

def market : Market Unit R := fun i => payoff (a.center i)

theorem bounded : ∀ x, ∃ b : R, ∀ w ∈ a.worlds.atDay 0, |payoff w x| ≤ b := by
  intro x
  refine ⟨a.radius 0 + |a.center 0|, fun w hw => ?_⟩
  have bound := abs_add_le (w - a.center 0) (a.center 0)
  rw [sub_add_cancel] at bound
  exact bound.trans (add_le_add_left hw _)

theorem limit_of_fixed [Archimedean R]
    (safe : IsLogicalInductorStream a.worlds payoff Set.univ (fun _ => p)) :
    p () ∈ a.worlds.limit := by
  obtain ⟨m, _, h⟩ := (fixed_iff a.bounded p).mp safe
  apply Set.mem_iInter.mpr
  intro n
  exact a.worlds.anti (le_max_right m n) (mem (a.nn _) (h _ (le_max_left ..)))

/-- The per-night cost of an overnight position of unit payoff range. -/
theorem tick_le {P : Market Unit R} {i : ℕ} {q : Portfolio Unit R} {e : R} (nn : 0 ≤ e)
    (movement : |P (i + 1) () - P i ()| ≤ 2 * a.radius i * e)
    (width : Spread (a.worlds.atDay i) payoff q 1) :
    |tick P i q| ≤ e := by
  have h := width _ (right _ (a.nn i)) _ (left _ (a.nn i))
  have g := width _ (left _ (a.nn i)) _ (right _ (a.nn i))
  simp only [scalar_value, payoff] at h g
  have cap : |q ()| * (2 * a.radius i) ≤ 1 := by
    have pos := a.nn i
    rw [← abs_of_nonneg (by positivity : 0 ≤ 2 * a.radius i), ← abs_mul]
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  simp only [tick, scalar_value, ← mul_sub, abs_mul]
  refine (mul_le_mul_of_nonneg_left movement (abs_nonneg _)).trans ?_
  rw [← mul_assoc]
  exact mul_le_of_le_one_left nn cap

theorem safe_of_geometric [Archimedean R]
    (movement : ∀ i, |a.center (i + 1) - a.center i| ≤ 2 * a.radius i * (1 / 2 : R) ^ (i + 1)) :
    IsLogicalInductorStream a.worlds payoff Set.univ a.market := by
  apply (all_traders_iff a.bounded).mpr
  refine ⟨⟨0, 1, le_rfl, fun i _ => mid (a.center i) (a.radius i)⟩, 0, 1, ?_⟩
  intro n _ _ H unit
  calc
    _ ≤ ∑ i ∈ Finset.Ico 0 n, (1 / 2 : R) ^ (i + 1) :=
      Finset.sum_le_sum fun i hi =>
        a.tick_le (P := a.market) (by positivity) (movement i) (unit i hi)
    _ ≤ ∑ i ∈ Finset.range (n+1), (1 / 2 : R) ^ (i + 1) :=
      Finset.sum_le_sum_of_subset_of_nonneg
        (fun i hi => Finset.mem_range.mpr ((Finset.mem_Ico.mp hi).2.trans (Nat.lt_succ_self n)))
        (fun _ _ _ => by positivity)
    _ ≤ 1 := by rw [Rati.Math.sum_half_pow_succ]; exact sub_le_self _ (by positivity)

end Bands
end Rati.LogicalInduction.Universal.Interval

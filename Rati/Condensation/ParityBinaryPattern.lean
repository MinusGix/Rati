/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityBinaryScreen

/-!
# A price certificate for an interval of common binary biases
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Binary
open Real Set Weak Weak.FlagBound Rati.Learning

/-- Twice the minority width when both bits are marked. -/
def factor (both : Bool) : ℚ := if both then 2 else 1

theorem factor_nn (b : Bool) : 0 ≤ (factor b : ℝ) := by
  cases b <;> norm_num [factor]

/-- One family of possible marked lines, with all widths tied to
the same minority atom. -/
structure Pattern where
  left : Line
  right : Line
  bothX : Bool
  bothY : Bool
  meet : Meeting
  crowded : Bool

namespace Channel

variable {n : Noise} {I J S : Type} [Fintype I] [Fintype J] [Fintype S]
    (T : Channel n I J S)

structure Matches (s : Pattern) (x a b : ℝ) : Prop where
  rows : T.width (1 / 2) = x * factor s.bothX
  cols : T.swap.width (1 / 2) = x * factor s.bothY
  rows_flat : T.Flat (1 / 2) s.bothY
  cols_flat : T.swap.Flat (1 / 2) s.bothX
  area : T.Fits s.meet
  left : T.Pays s.left a
  right : T.swap.Pays s.right b
  subsidy : T.width (1 / 2) * a + T.swap.width (1 / 2) * b ≤ T.room
  crowded : s.crowded = true → 0.155 ≤ T.mass

end Channel

/-- An exclusion at a specified noise and budget. -/
def RulesOut (n : Noise) (t : ℝ) (s : Pattern) (l r : ℚ) :=
  ∀ {I J S : Type} [Fintype I] [Fintype J] [Fintype S] (T : Channel n I J S)
    {x a b : ℝ}, T.Under t → x ∈ Icc (l : ℝ) r → T.Matches s x a b → False

/-- Exclude a marked-line pattern over a range of noise and bias. -/
def ExcludesAt (b : Check.Slice) (s : Pattern) (l r : ℚ) :=
  ∀ {n : Noise} {t : ℝ}, Bound.Covers b n t → RulesOut n t s l r

/-- Specialize to the gate budget in the small interval containing the tie. -/
def Excludes (s : Pattern) (l r : ℚ) :=
  ∀ {n : Noise}, Span n → RulesOut n n.target s l r

variable {d : Check.Slice} {v : ℝ}

theorem ExcludesAt.join {s : Pattern} {l m r : ℚ}
    (a : ExcludesAt d s l m) (b : ExcludesAt d s m r) :
    ExcludesAt d s l r := by
  intro n price h I J S _ _ _ T x u v c hx t
  rcases le_total x (m:ℝ) with p|p
  · exact a h T c ⟨hx.1,p⟩ t
  exact b h T c ⟨p,hx.2⟩ t

namespace Bound

structure Offer where
  M : ℚ
  μ : ℚ
  A : Prices
  B : Prices

def Offer.tangent (o : Offer) := 1 + (Fast.logs o.M).lo
def Offer.K (o : Offer) := o.tangent - o.μ
def Offer.D (o : Offer) (s : Pattern) :=
  o.tangent - o.M - o.μ * (if s.crowded then 0.155 else 0.31)

def Offer.ok (o : Offer) (d : Check.Slice) (s : Pattern) : Bool :=
  decide (0 < o.M) && (if s.crowded then decide (o.μ ≤ 0) else decide (0 ≤ o.μ)) &&
    decide (o.K + (Fast.logs (matchUp d)).hi ≤ o.A.base + o.B.base)

variable {n : Noise} {I J S : Type} [Fintype I] [Fintype J] [Fintype S]
  {T : Channel n I J S} {o : Offer} {s : Pattern} {x a b : ℝ}

theorem Offer.pay (h : Covers d n v) (w : T.Under v) (t : T.Matches s x a b)
    (ok : o.ok d s) :
    (o.D s : ℝ) ≤ (o.K : ℝ) * T.mass - negMulLog (1 - T.mass) ∧
    (o.K : ℝ) + log (2 * (1 - n.p)) ≤ o.A.real.base + o.B.real.base := by
  simp only [Offer.ok,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨pos,sgn⟩,base⟩ := ok
  have tg : (o.tangent:ℝ) ≤ 1 + log o.M := by
    unfold tangent
    push_cast
    exact add_le_add le_rfl (Fast.logs_spec pos).1
  have k := silent_bound (μ := 0) w.rare (by norm_num) (Rat.cast_pos.mpr pos) tg le_rfl
  constructor
  · have l : (o.μ:ℝ) * T.mass ≤ o.μ * (if s.crowded then (0.155:ℝ) else 0.31) := by
      by_cases eq : s.crowded = true
      · rw [ite_eq_left eq] at sgn ⊢
        exact mul_le_mul_of_nonpos_left (t.crowded eq) (Rat.cast_nonpos.mpr (of_decide_eq_true sgn))
      rw [ite_eq_right eq] at sgn ⊢
      exact mul_le_mul_of_nonneg_left w.rare (Rat.cast_nonneg.mpr (of_decide_eq_true sgn))
    unfold D Offer.K
    by_cases f : s.crowded = true <;> norm_num [f] at l ⊢ <;> linarith only [l,k]
  have r := (log_le_log (by linarith [n.small]) h.on).trans
    (Fast.logs_spec (Rat.cast_pos.mp ((by linarith [n.small] : 0 < 2*(1-n.p)).trans_le h.on))).2
  have e := (Rat.cast_le (K := ℝ)).mpr base
  push_cast at e
  exact (add_le_add le_rfl r).trans e

def bill (K r a b : ℚ) := max 0 (r * (K + (Fast.logs r).hi + a + b))

theorem bill_ge {g : ℝ} {K r c d : ℚ} (hg : g ∈ Ioc (0 : ℝ) r) :
    g * (K + log g + c + d) ≤ (bill K r c d : ℝ) := by
  have pos := hg.1.trans_le hg.2
  have m := (log_le_log hg.1 hg.2).trans (Fast.logs_spec (Rat.cast_pos.mp pos)).2
  unfold bill
  push_cast
  rcases le_total 0 ((K:ℝ) + log g + c + d) with nn|neg
  · exact le_max_of_le_right
      (mul_le_mul hg.2 (by linarith only [m]) nn pos.le)
  exact le_max_of_le_left (mul_nonpos_of_nonneg_of_nonpos hg.1.le neg)

def Offer.overlap (o : Offer) (d : Check.Slice) (s : Pattern) := s.meet.cap
  (bill o.K (mismatch d) o.A.off o.B.off) (bill o.K (matchUp d) o.A.on o.B.on)

theorem Offer.area (h : Covers d n v) (t : T.Matches s x a b) :
    T.P.expect (T.overlap (1 / 2) o.K o.A.real o.B.real) ≤
      T.width (1 / 2) * T.swap.width (1 / 2) * o.overlap d s := by
  have e {u v : ℚ} : ((s.meet.cap u v : ℚ) : ℝ) = s.meet.cap (u:ℝ) v := by
    cases s.meet <;> simp [Meeting.cap]
  rw [Offer.overlap,e]
  exact t.area (Rat.cast_nonneg.mpr (le_max_left _ _)) (Rat.cast_nonneg.mpr (le_max_left _ _))
    (bill_ge ⟨by linarith [n.pos],h.off⟩) (bill_ge ⟨by linarith [n.small],h.on⟩)

theorem Offer.nonneg (o : Offer) (d : Check.Slice) (s : Pattern) : 0 ≤ (o.overlap d s:ℝ) := by
  unfold overlap
  cases s.meet <;> simp only [Meeting.cap,bill] <;> push_cast <;> positivity

end Bound

end Rati.Condensation.NoisyParity.Masks.Binary

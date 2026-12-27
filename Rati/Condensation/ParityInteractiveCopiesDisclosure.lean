/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParitySymmetricMotion

/-!
# Monotone loss of optional replies as noise rises
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Interactive.Copies
open Real Set Priority Priority.Diagonal TwoReader

/-- Contracting two endpoints towards zero raises the secant
slope of any concave function. The two intervals can overlap. -/
theorem contracted {f : ℝ → ℝ} (h : ConcaveOn ℝ (Icc (0 : ℝ) 1) f)
    {t x y : ℝ} (a : t ∈ Ioo (0 : ℝ) 1) (p : 0 < x) (l : x < y) (q : y ≤ 1) :
    t * (f y - f x) ≤ f (t*y) - f (t*x) := by
  have r := mul_lt_of_lt_one_left p a.2
  have s := mul_lt_of_lt_one_left (p.trans l) a.2
  have u := mul_lt_mul_of_pos_left l a.1
  have b : t*x ∈ Icc (0 : ℝ) 1 := ⟨mul_nonneg a.1.le p.le,r.le.trans (l.le.trans q)⟩
  have c : y ∈ Icc (0 : ℝ) 1 := ⟨(p.trans l).le,q⟩
  have k := (div_le_div_iff₀ (sub_pos.mpr l) (sub_pos.mpr r)).mp
    (h.slope_anti_adjacent b c r l)
  have m := (div_le_div_iff₀ (sub_pos.mpr s) (sub_pos.mpr u)).mp
    (h.slope_anti_adjacent b c u s)
  apply le_of_mul_le_mul_left _ (sub_pos.mpr (r.trans l))
  linarith only [m,mul_le_mul_of_nonneg_left k a.1.le]

/-- The three optional ways of disclosing a disagreement that can
cease to be affordable. -/
inductive Disclosure
  | split
  | bit
  | heavy
  deriving DecidableEq

namespace Disclosure

/-- Positive means strictly affordable. For the two binary tests
we compare probabilities directly on the increasing entropy branch. -/
def margin (u : Disclosure) (p q : ℝ) :=
  match u with
  | .split => binEntropy ((1-p)*q) - (binEntropy p + p * binEntropy q)
  | .bit => (1-p)*q - p
  | .heavy => q - p

variable {n m : Noise} {x y : ℝ} (u : Disclosure)

theorem rises (n : Noise) (a : 0 < x) (l : x < y) (b : y < 1 / 2) :
    u.margin n.p x < u.margin n.p y := by
  have c : 0 < 1-n.p := by linarith only [n.small]
  cases u
  · have z := contracted strictConcave_binEntropy.concaveOn
      ⟨c,sub_lt_self _ n.pos⟩ a l (by linarith only [b])
    have t := binEntropy_strictMonoOn ⟨a.le,by linarith only [b,l]⟩
      ⟨(a.trans l).le,by linarith only [b]⟩ l
    simp only [margin]
    linarith only [z,mul_pos (show 0 < 1-2*n.p by linarith only [n.small]) (sub_pos.mpr t)]
  · simpa only [margin,sub_lt_sub_iff_right] using mul_lt_mul_of_pos_left l c
  simpa only [margin,sub_lt_sub_iff_right] using l

theorem falls (a : 0 < x) (b : x < 1 / 2) (up : n.p < m.p) :
    u.margin m.p x < u.margin n.p x := by
  have l : (1-m.p)*x < (1-n.p)*x := mul_lt_mul_of_pos_right (by linarith only [up]) a
  cases u
  · have c : 0 < 1-m.p := by linarith only [m.small]
    have d : (1-n.p)*x ≤ x := mul_le_of_le_one_left a.le (sub_le_self _ n.pos.le)
    exact sub_lt_sub (binEntropy_strictMonoOn
      ⟨(mul_pos c a).le,by linarith only [l,d,b]⟩
      ⟨(mul_pos c a).le.trans l.le,by linarith only [d,b]⟩ l)
      (add_lt_add (binEntropy_strictMonoOn ⟨n.pos.le,by linarith only [n.small]⟩
        ⟨m.pos.le,by linarith only [m.small]⟩ up)
        (mul_lt_mul_of_pos_right up (binEntropy_pos a (by linarith only [b]))))
  · exact sub_lt_sub l up
  simpa only [margin,sub_lt_sub_iff_left] using up

def slack (n : Noise) := u.margin n.p (balanced n)

theorem decreases (h : n.p < m.p) : u.slack m < u.slack n :=
  (u.falls (balanced_mem m).1 (balanced_mem m).2 h).trans
    (u.rises n (balanced_mem m).1 (balanced_strict n h) (balanced_mem n).2)

theorem continuous_slack {P : Type} [TopologicalSpace P] (f : P → Noise)
    (hf : Continuous fun x => (f x).p) : Continuous (fun x => u.slack (f x)) := by
  have h := continuous_balanced f hf
  cases u <;> simp only [slack,margin] <;> fun_prop

end Disclosure

end Rati.Condensation.NoisyParity.Masks.Interactive.Copies

/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityExact
import Rati.Condensation.LocalLikelihood

/-!
# Average and largest information at the exposed posteriors

Every optimal posterior is positive on all four cells. Its largest
information density strictly exceeds its relative entropy.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Words.Order
open Real Set TwoReader Masks Rati.Learning Law Law.Local

open Rati.Math

variable (p : Noise)

/-- Common information rate of the distinguished bit. -/
def common := info (square p) read + binaryRate p.p

theorem raised_mean (i : Bool) :
    mean (square p) (raised p i).p.prob = common p := by
  rw [mean_law,raised_information]
  have c := (raised_mixture p).constant_information (raised_information p)
  change (square p).H id - (triple p).given source label = _ at c
  have t : (triple p).H source = (square p).H id := (triple_push p).H id
  rw [← c,common,square_info,binaryRate]
  linarith only [t,(triple p).given_swap label source,label_entropy p,label_hidden p]

theorem raised_peak (i : Bool) :
    common p < Local.peak (square p) (raised p i).p.prob := by
  rw [← raised_mean p i,mean_law]
  let q := raised p i
  let μ := square p
  let y := max 1 (Local.ratio μ q.p.prob)
  have pos (x : Bool × Bool) : 0 < q.p x / μ.p x := div_pos (q.pos x) (μ.pos x)
  have l (x : Bool × Bool) : q.p x / μ.p x ≤ y :=
    (le_finMax (fun a => q.p a / μ.p a) x).trans (le_max_right _ _)
  have e : q.p (!i,!i) / μ.p (!i,!i) < 1 := by
    apply (div_lt_one (μ.pos _)).mpr
    cases i <;> simp [μ,q,raised,spike,square,cell] <;> linarith only [p.small]
  change (∑ x, q.p x * log (q.p x / μ.p x)) < log y
  refine lt_of_lt_of_eq (b := ∑ x, q.p x * log y) ?_ (q.p.expect_const _)
  refine Finset.sum_lt_sum (fun x _ => mul_le_mul_of_nonneg_left
    (log_le_log (pos x) (l x)) (q.p.nonneg _)) ?_
  exact ⟨(!i,!i),Finset.mem_univ _,mul_lt_mul_of_pos_left
    (log_lt_log (pos _) (e.trans_le (le_max_left _ _))) (q.pos _)⟩

def margin :=
  min (Local.peak (square p) (raised p false).p.prob - common p)
    (Local.peak (square p) (raised p true).p.prob - common p) / 2

theorem margin_pos : 0 < margin p :=
  half_pos (lt_min (sub_pos.mpr (raised_peak p false)) (sub_pos.mpr (raised_peak p true)))

theorem margin_lt (i : Bool) :
    common p + margin p < Local.peak (square p) (raised p i).p.prob := by
  have h : margin p * 2 ≤ Local.peak (square p) (raised p i).p.prob - common p := by
    rw [margin,div_mul_cancel₀ _ two_ne_zero]
    cases i
    · exact min_le_left _ _
    exact min_le_right _ _
  linarith only [h,margin_pos p]

end Rati.Condensation.NoisyParity.Words.Order

/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.SpectrumCoordinates

/-!
# Replacing the profile while preserving all required means

The profile can identify several different source embeddings. Use
one representative for each profile to change just the measured
coordinates, then take real parts.
-/

noncomputable section
namespace Rati.Condensation.Law.Marginal.Arithmetic
open Finset Function Rati.Learning

open Consensus
open scoped ComplexConjugate
variable {D K J X : Type} [Fintype D] {κ : Law D} {P : Spectrum κ K} [Fintype J]
    [Fintype X] [Fintype K] [DecidableEq K] {μ : Law X} {b : J → ℝ} {β : K → J → ℂ}

def replaceProfile (P : Spectrum κ K) (b : J → ℝ) (β : K → J → ℂ)
    (v : J → ℂ) (s : K → ℂ) (j : J) :=
  v j + ∑ k, (s k - decode β v k) * act (P.rep k) (b j)

namespace Decodes
variable (l : Decodes P b β)
include l

theorem replace_eq (v : J → ℂ) (s : K → ℂ) (k : K) :
    decode β (replaceProfile P b β v s) k = s k := by
  simp only [decode,replaceProfile,mul_add,mul_sum,sum_add_distrib]
  rw [sum_comm (s := (univ : Finset J)) (t := (univ : Finset K))]
  have r (a : K) : ∑ j, β k j * ((s a - decode β v a) * act (P.rep a) (b j)) =
      (s a - decode β v a) * hit a k := by
    simp only [mul_left_comm _ (s a - decode β v a),← mul_sum]
    exact congrArg ((s a - decode β v a) * ·) ((l (P.rep a) k).trans (by rw [P.node_rep]))
  change decode β v k + (∑ a, ∑ j, β k j *
    ((s a - decode β v a) * act (P.rep a) (b j))) = _
  simp only [r,hit,mul_ite,mul_one,mul_zero,sum_ite_eq',mem_univ,ite_true,add_sub_cancel]

theorem replace_mean {f : X → J → ℂ} (e : Calibrated μ b f) {s : X → K → ℂ}
    (t : ∀ i k, av μ i (fun x => s x k) = hit (P.node i) k) :
    Calibrated μ b (fun x => replaceProfile P b β (f x) (s x)) := by
  have y (i : Aut) (k : K) : av μ i (fun x => decode β (f x) k) = hit (P.node i) k := by
    rw [← l i k]
    simp only [decode,av_sum,av_scale,e _ _]
  intro j i
  simp only [replaceProfile,av_add,av_sum,av_mul,av_sub,t,y,sub_self,zero_mul,sum_const_zero,
    e j i,add_zero]

theorem replace_normed {c : J → ℤ} (h : LinearIndependent ℤ b)
    (u : ∑ j, (c j : ℝ) * b j = 1) (v : J → ℂ) {s : K → ℂ} (t : ∑ k, s k = 1) :
    normed c (fun j => ((replaceProfile P b β v s j).re : ℂ)) = 1 := by
  let w := replaceProfile P b β v s
  have r : normed c w = 1 := by rw [← l.total h u]; simp only [w,l.replace_eq,t]
  have z := congrArg (starRingEnd ℂ) r
  simp only [normed,map_sum,map_mul,map_intCast,map_one] at z
  change normed c (fun j => ((w j).re : ℂ)) = _
  unfold normed at r ⊢
  simp only [Complex.re_eq_add_conj,← mul_div_assoc,mul_add,← sum_div,sum_add_distrib,r,z]
  norm_num

theorem replace_near (h : LinearIndependent ℤ b) (v : J → ℂ) {s : K → ℂ} {ε : ℝ}
    {i : P.Physical} (t : ∀ k, ‖s k - hit i.val k‖ ≤ ε) (k : K) :
    ‖decode β (fun j => ((replaceProfile P b β v s j).re : ℂ)) k - hit i.val k‖ ≤ ε := by
  have a : i.val = P.bar k ↔ i.val = k := by
    rw [← P.fixed i]
    exact (show LeftInverse P.bar P.bar from P.bar_bar).injective.eq_iff.trans
      (by rw [P.fixed])
  have z : conj (s (P.bar k)) - hit i.val k = conj (s (P.bar k) - hit i.val (P.bar k)) := by
    simp only [map_sub,hit,a,apply_ite conj,map_one,map_zero]
  have d : ‖conj (s (P.bar k)) - hit i.val k‖ ≤ ε := by rw [z,Complex.norm_conj]; exact t _
  rw [l.read_re h,l.replace_eq,l.replace_eq,
    show (s k + conj (s (P.bar k)))/2 - hit i.val k =
      ((s k - hit i.val k) + (conj (s (P.bar k)) - hit i.val k))/2 by ring,
    norm_div,Complex.norm_two,div_le_iff₀ zero_lt_two,mul_two]
  exact (norm_add_le _ _).trans (add_le_add (t _) d)

end Decodes

end Rati.Condensation.Law.Marginal.Arithmetic

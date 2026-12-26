/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityPeakMasks
import Rati.Condensation.ParityPinCurve

/-!
# When can a single fixed mask attain the minimum?

As the second rate runs from its crossing value down to zero,
a mask gets a chance to supply it exactly when it has a sufficiently
small atom. Uniform masks first have such a chance at size seven.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks
open Real Set Priority TwoReader

open Weak Rati.Learning
variable {U : Type} [Fintype U] {μ : Law U} {n : Noise} {x : ℝ}

theorem HasEvent.atom (a : HasEvent μ x) (pos : 0 < x) : ∃ i, μ.p i ≤ x := by
  obtain ⟨u,rfl⟩ := a
  obtain ⟨i,hi⟩ := (μ.mass_pos_iff u true).mp pos
  refine ⟨i,?_⟩
  unfold Law.mass
  refine le_trans ?_ (Finset.single_le_sum (fun j _ => ?_) (Finset.mem_univ i))
  · simp [hi]
  split <;> simp [μ.p.nonneg]

theorem atom_hasEvent (μ : Law U) (i : U) : HasEvent μ (μ.p i) := by
  classical
  exact ⟨fun j => decide (j = i),by simp [Law.mass]⟩

private theorem partner_data (h : TiesOnFour n) (hi : star.p < n.p) (a : CanPartner n μ) :
    (firstMark n (pinScore n) ∈ smallEvents μ ∧ firstMark n (pinScore n) < star.q) ∨
      secondMark n (pinScore n) ∈ smallEvents μ := by
  obtain ⟨x,y⟩ := marks_fall (n := crossingNoise) le_rfl hi
  obtain ⟨lo,lt,_⟩ := (pinScore_pinned n hi.le).biases
  have cap := y.trans_eq crossing_marks.2
  rcases (h.partner_iff hi).mp a with q|r
  · exact Or.inl ⟨⟨q,lo,lt.trans cap⟩,x.trans_eq crossing_marks.1⟩
  exact Or.inr ⟨r,lo.trans lt,cap⟩

/-- A single atom below the second mark at the crossing is necessary
and sufficient to have an optimal partner at some higher noise. -/
theorem MiddleFlags.partner_exists (check : MiddleFlags) (μ : Law U) :
    (∃ n : Noise, star.p < n.p ∧ CanPartner n μ) ↔ ∃ i, μ.p i < star.r := by
  constructor
  · rintro ⟨n,hi,a⟩
    have b : ∃ t, t ∈ smallEvents μ := by
      rcases partner_data (check.all n) hi a with ⟨b,_⟩|b <;> exact ⟨_,b⟩
    obtain ⟨_,e,pos,lt⟩ := b
    obtain ⟨i,le⟩ := HasEvent.atom e pos
    exact ⟨i,le.trans_lt lt⟩
  rintro ⟨i,hi⟩
  obtain ⟨n,⟨lo,eq⟩,_⟩ := second_inverse ⟨μ.pos i,hi⟩
  refine ⟨n,lo,(TiesOnFour.partner_iff (check.all n) lo).mpr (Or.inr ?_)⟩
  rw [eq]
  exact atom_hasEvent μ i

theorem MiddleFlags.uniform_partner (check : MiddleFlags) (U : Type) [Fintype U] [Nonempty U] :
    (∃ n : Noise, star.p < n.p ∧ CanPartner n (uniform U)) ↔ 7 ≤ Fintype.card U := by
  rw [check.partner_exists]
  simp only [uniform,ProbDist.uniform_apply]
  have pos : 0 < (Fintype.card U : ℝ) := by exact_mod_cast Fintype.card_pos
  constructor
  · rintro ⟨_,h⟩
    by_contra! lt
    have cap : (Fintype.card U : ℝ) ≤ 6 := by exact_mod_cast (show Fintype.card U ≤ 6 by omega)
    have b := one_div_le_one_div_of_le pos cap
    simp only [one_div] at b h
    linarith only [b,h,star.hr.2]
  intro ge
  have low : (7 : ℝ) ≤ Fintype.card U := by exact_mod_cast ge
  have b := one_div_le_one_div_of_le (by norm_num) low
  refine ⟨Classical.arbitrary _,?_⟩
  simp only [one_div] at b ⊢
  linarith only [b,star.hr.1]

private theorem event_uniform (U : Type) [Fintype U] [Nonempty U]
    (h : HasEvent (uniform U) x) :
    ∃ k : ℕ, x = k / (Fintype.card U : ℝ) := by
  classical
  obtain ⟨u,rfl⟩ := h
  refine ⟨∑ i, if u i then 1 else 0,?_⟩
  rw [Law.mass,Nat.cast_sum,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  cases u i <;> simp [uniform]

/-- One uniform eight-point mask has only one usable event mass. -/
theorem uniform_eight_events : smallEvents (uniform (Fin 8)) = {1 / 8} := by
  ext x
  simp only [mem_singleton_iff]
  constructor
  · rintro ⟨e,pos,lt⟩
    obtain ⟨k,rfl⟩ := event_uniform _ e
    rw [Fintype.card_fin] at *
    norm_num at pos lt ⊢
    have b : (k : ℝ) < 2 := by linarith only [lt,star.hr.2]
    have d : k < 2 := by exact_mod_cast b
    rw [show k = 1 by omega]
  rintro rfl
  have e := atom_hasEvent (uniform (Fin 8)) 0
  refine ⟨?_,by norm_num,by linarith only [star.hr.1]⟩
  simpa [uniform] using e

/-- A fixed one-in-eight event can supply the first mark at one
noise level and the second at another. No other noise above the
crossing admits an exact partner for a uniform eight-point mask. -/
theorem MiddleFlags.uniform_eight_hits (check : MiddleFlags) :
    ∃ n m : Noise, star.p < n.p ∧ n.p < m.p ∧
      firstMark n (pinScore n) = 1 / 8 ∧ secondMark m (pinScore m) = 1 / 8 ∧
      {i : Noise | star.p < i.p ∧ CanPartner i (uniform (Fin 8))} = {n,m} := by
  obtain ⟨n,⟨a,b⟩,unique⟩ := first_inverse (x := 1 / 8)
    ⟨by norm_num,by linarith only [star.hq.1]⟩
  obtain ⟨m,⟨c,d⟩,only⟩ := second_inverse (x := 1 / 8)
    ⟨by norm_num,by linarith only [star.hr.1]⟩
  refine ⟨n,m,a,first_before_second a.le c.le (b.trans d.symm),b,d,?_⟩
  have e : HasEvent (uniform (Fin 8)) (1 / 8) :=
    (show 1 / 8 ∈ smallEvents (uniform (Fin 8)) by rw [uniform_eight_events]; simp).1
  ext i
  simp only [mem_ofPred_eq,mem_insert_iff,mem_singleton_iff]
  constructor
  · rintro ⟨hi,partner⟩
    have w := partner_data (check.all i) hi partner
    rw [uniform_eight_events] at w
    rcases w with ⟨x,_⟩|x
    · exact Or.inl (unique _ ⟨hi,x⟩)
    exact Or.inr (only _ ⟨hi,x⟩)
  rintro (rfl|rfl)
  · exact ⟨a,(TiesOnFour.partner_iff (check.all i) a).mpr (Or.inl (b.symm ▸ e))⟩
  exact ⟨c,(TiesOnFour.partner_iff (check.all i) c).mpr (Or.inr (d.symm ▸ e))⟩

end Rati.Condensation.NoisyParity.Masks

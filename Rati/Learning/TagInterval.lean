/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.TagLink
import Rati.Learning.TwoStateHull

/-!
# A shared interval where a finite list sees only the mean

At reliability one, choose an optimal action on the indicated
bit. Break ties by the payoff on the other bit. This same action
works throughout a left neighborhood of one.
-/

noncomputable section
namespace Rati.Learning.SampleConversion.BinarySource.Tags
open Set Real Filter Topology ProbDist Rati.Math

open Channel.TwoState

variable {A : Type*} [Fintype A] [Nonempty A]

theorem last_segment (x y : A → ℝ) :
    ∃ i, ∀ᶠ t : ℝ in 𝓝[≤] 1,
      (finMax fun j => ((1+t)/2)*x j + ((1-t)/2)*y j) =
        ((1+t)/2)*x i + ((1-t)/2)*y i := by
  obtain ⟨i,_,hi⟩ := last_exists x y Finset.univ_nonempty
  let z (j : A) (t : ℝ) := ((1+t)/2)*x j + ((1-t)/2)*y j
  have h (j) : ∀ᶠ t : ℝ in 𝓝[≤] 1, z j t ≤ z i t := by
    obtain ⟨le,ht⟩ := hi j (Finset.mem_univ _)
    rcases le.eq_or_lt with he|hl
    · filter_upwards [self_mem_nhdsWithin] with t h₁
      exact add_le_add (by rw [he]) (mul_le_mul_of_nonneg_left (ht he)
        (div_nonneg (sub_nonneg.mpr h₁) zero_le_two))
    have hc (a) : Continuous (z a) := by unfold z;fun_prop
    have hp : z j 1 < z i 1 := by simpa [z] using hl
    exact ((hc j).continuousAt.eventually_lt (hc i).continuousAt hp).filter_mono
      nhdsWithin_le_nhds |>.mono fun _ h' => h'.le
  refine ⟨i,?_⟩
  filter_upwards [eventually_all.mpr h] with t ht
  exact le_antisymm (finMax_le_iff.mpr ht) (le_finMax (fun j => z j t) i)

theorem linear_value (g : Bool → A → ℝ) :
    ∃ c d : ℝ, ∀ᶠ t : ℝ in 𝓝[≤] 1, value g t = c + d*t := by
  obtain ⟨i,hi⟩ := last_segment (g true) (g false)
  obtain ⟨j,hj⟩ := last_segment (g false) (g true)
  refine ⟨(g true i+g false i+g false j+g true j)/2,
    (g true i-g false i+g false j-g true j)/2,?_⟩
  filter_upwards [hi,hj] with t h₁ h₂
  simp only [value,Fintype.sum_bool,chance,Bool.false_eq_true,Bool.true_eq_false,↓reduceIte]
  rw [h₁]
  rw [show (fun k => (1-t)/2*g true k+(1+t)/2*g false k) =
      (fun k => (1+t)/2*g false k+(1-t)/2*g true k) by funext k;ring,h₂]
  ring

theorem common_segment {I : Type*} [Finite I] {B : I → Type*}
    [∀ i, Fintype (B i)] [∀ i, Nonempty (B i)]
    (g : ∀ i, Bool → B i → ℝ) {a : ℝ} (ha : a < 1) :
    ∃ b ∈ Ioo a 1, ∀ i, ∃ c d : ℝ, ∀ t ∈ Icc b 1, value (g i) t = c + d*t := by
  choose c d he using fun i => linear_value (g i)
  obtain ⟨u,hu,hh⟩ := mem_nhdsLE_iff_exists_Ioc_subset.mp (eventually_all.mpr he)
  have ht : max u a < 1 := max_lt hu ha
  obtain ⟨b,hb,hb'⟩ := exists_between ht
  exact ⟨b,⟨(le_max_right _ _).trans_lt hb,hb'⟩,fun i => ⟨c i,d i,fun t ht =>
    hh (show t ∈ Ioc u 1 from ⟨((le_max_left _ _).trans_lt hb).trans_le ht.1,ht.2⟩) i⟩⟩

end Rati.Learning.SampleConversion.BinarySource.Tags

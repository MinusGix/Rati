/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.BlockPinning
import Rati.Learning.ContinuousStatistic
import Rati.Learning.BaireLabels

/-!
# Classification from samples of a biased tag

The learner observes independent tags with unknown bias in a
promised set. On an interval a countable dense property cannot
be learned even pointwise. Under a countable promise every
function of the bias can be learned pointwise.
-/

noncomputable section
namespace Rati.Condensation.TwoReader.Experiment
open Set Filter Topology Rati.Learning Rati.Learning.Classification Law

variable {I S : Set ℝ} {A : Type*}

/-- A promise on the bias is the whole parameter space of this
experiment. Each observation is just the tag. -/
def biasChannel (h : I ⊆ Ioo (0 : ℝ) 1) : Channel I Bool ℝ :=
  ⟨fun x => (toss x (h x.property)).p⟩

def biasStatistic (h : I ⊆ Ioo (0 : ℝ) 1) :
    Statistic (biasChannel h) Subtype.val where
  read v := v true
  continuous_read := continuous_apply _
  recover _ := rfl
  family _ z b := if b then z else 1 - z
  continuous_family _ := by
    apply continuous_pi
    rintro (_|_)
    · exact continuous_const.sub continuous_id
    exact continuous_id
  through _ := rfl
  realize θ _ hz := by
    obtain ⟨u,rfl⟩ := hz
    refine ⟨u,rfl,rfl,fun e => ?_⟩
    exact iff_of_false ((toss _ (h θ.property)).pos e).ne'
      ((toss _ (h u.property)).pos e).ne'

theorem bias_countable (h : I ⊆ Ioo (0 : ℝ) 1) (hc : I.Countable) (f : I → A) :
    Learnable (biasChannel h) f := by
  let : Countable I := hc.to_subtype
  apply learnable_identifiable
  intro x y he
  exact Subtype.ext (congrArg (fun p : ProbDist Bool ℝ => p true) he)

open Classical in
def memberBit (S : Set ℝ) (x : ℝ) := decide (x ∈ S)

theorem memberBit_iff {x : ℝ} : memberBit S x = true ↔ x ∈ S := by
  classical
  rw [memberBit,decide_eq_true_eq]

/-- The impossibility holds after restricting to *any* open interval
on which affirmative answers form a countable dense set. -/
theorem dense_unlearnable (h : I ⊆ Ioo (0 : ℝ) 1) (ho : IsOpen I) (hi : I.Nonempty)
    (hc : S.Countable)
    (hd : ∀ V : Set ℝ, IsOpen V → V.Nonempty → V ⊆ I → (V ∩ S).Nonempty) :
    ¬ Learnable (biasChannel h) (memberBit S ∘ Subtype.val) := by
  intro hl
  obtain ⟨x,hx⟩ := hi
  have hf := ((biasStatistic h).learnable_iff ⟨x,hx⟩ _).mp hl
  rw [Subtype.range_coe] at hf
  obtain ⟨W,hw,hn,hs,a,ha⟩ := constant_region hf ho ⟨x,hx⟩ (Subset.refl I)
  obtain ⟨y,hy,hys⟩ := hd W hw hn hs
  obtain ⟨z,hz,hzs⟩ := (dense_off_countable hc).inter_open_nonempty W hw hn
  exact hzs (memberBit_iff.mp ((ha z hz).trans
    ((ha y hy).symm.trans (memberBit_iff.mpr hys))))

end Rati.Condensation.TwoReader.Experiment

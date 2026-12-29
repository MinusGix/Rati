/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.TagLink

/-!
# No fixed finite list of one-reading decisions determines sample cost

Choose any finite list of finite action problems and any desired
one-reading accuracy. Two finite instruments can agree on the
value of every problem on the list, the distribution at a fair
input and the survey strength, yet require different powers of
sample size to reproduce the unobserved data.
-/

noncomputable section
namespace Rati.Learning.SampleConversion.BinarySource.Tags
open Set Real Filter Topology ProbDist Rati.Math

open BinaryLink

variable {I : Type*} {A : I → Type*} [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
  {a w : ℝ}

/-- Exact agreement on the specified tests and different costs
for reproducing samples uniformly over the indicated bias range. -/
structure Separation (g : ∀ i, Bool → A i → ℝ) (a w : ℝ)
    {Y : Type*} [Fintype Y] (K L : Channel Bool Y ℝ) : Prop where
  fairLaw : reference K = reference L
  survey : strength K = strength L
  left : K.Simulates Channel.id ((1 - a) / 2)
  right : L.Simulates Channel.id ((1 - a) / 2)
  close : ∀ x, tvDist (K x) (L x) ≤ (1 - a) / 2
  values : ∀ i, K.optimum (g i) = L.optimum (g i)
  cert : certified K true = w
  none : certified L true = 0
  cost : ∀ (Θ : Type) (U : Channel Θ Bool ℝ), BiasRange U 0 (1 / 2) →
    ∀ M N, Tendsto N atTop atTop →
      (Vanishing (K.comp U) U M N ↔ AtLeast M N (1 / w)) ∧
      (Vanishing (L.comp U) U M N ↔ Superquadratic M N)

theorem of_averages {T : Type*} [Fintype T] (g : ∀ i, Bool → A i → ℝ)
    (ha : a ∈ Ico (0 : ℝ) 1) (hw : w ∈ Ioo (0 : ℝ) 1)
    (P : ProbDist T ℝ) (u v : T → ℝ) (h₁ : ∀ i, u i ∈ Icc a 1)
    (h₂ : ∀ i, v i ∈ Ico a 1) (he : endpoint P u = w)
    (sq : P.expect (fun j => u j ^ 2) = P.expect (fun j => v j ^ 2))
    (eq : ∀ i, P.expect (fun j => value (g i) (u j)) =
        P.expect (fun j => value (g i) (v j))) :
    ∃ K L : Channel Bool (T × Bool) ℝ, Separation g a w K L := by
  have hu (i) : u i ∈ Icc (0 : ℝ) 1 := ⟨ha.1.trans (h₁ i).1,(h₁ i).2⟩
  have hv (i) : v i ∈ Icc (0 : ℝ) 1 := ⟨ha.1.trans (h₂ i).1,(h₂ i).2.le⟩
  have hs : strength (report P hu) = strength (report P hv) := by
    rw [strength_eq,strength_eq]
    exact sq
  have hp : 0 < strength (report P hv) :=
    hw.1.trans_le (he.symm.le.trans ((strength_ge P hu).trans_eq hs))
  refine ⟨report P hu,report P hv,⟨?_,hs,
    accuracy P hu (fun i => (h₁ i).1),accuracy P hv (fun i => (h₂ i).1),
    fun x => ?_,fun i => ?_,(certified_eq_endpoint P hu).trans he,?_,fun _ _ h _ _ hn => ?_⟩⟩
  · ext z
    rw [fair,fair]
  · rw [distance]
    have ht : P.expect (fun i => |u i - v i|) ≤ 1-a := by
      refine (P.expect_mono (g:=fun _ => 1-a) fun i => abs_le.mpr ?_).trans_eq
        (P.expect_const _)
      constructor <;> linarith only [(h₁ i).1,(h₁ i).2,(h₂ i).1,(h₂ i).2]
    linarith only [ht]
  · rw [optimum,optimum]
    exact eq i
  · rw [certified_eq_endpoint, endpoint]
    exact (P.expect_congr (g:=fun _ => 0) (fun i => ite_eq_right (h₂ i).2.ne)).trans
      (P.expect_const 0)
  exact ⟨certify_cost P hu h hn hw.1 he,uncertain_cost P hv h hn hp fun i => (h₂ i).2⟩

/-- The decision problems may have different finite action sets.
Weights for different priors can be incorporated into the payoffs.
The instruments are chosen after the tests and before the sample
sizes or the unknown bias are specified. -/
theorem finite_list [Finite I] (g : ∀ i, Bool → A i → ℝ) (ha : a ∈ Ico (0 : ℝ) 1)
    (hw : w ∈ Ioo (0 : ℝ) 1) :
    ∃ (Y : Type) (_ : Fintype Y) (K L : Channel Bool Y ℝ), Separation g a w K L := by
  let f (r : ℝ) (i : Option I) : ℝ := i.elim (r^2) (fun j => value (g j) r)
  have hf : Continuous f := by
    apply continuous_pi_iff.mpr
    rintro (_|i)
    · exact continuous_id.pow 2
    exact continuous_value (g i)
  obtain ⟨T,hT,P,u,v,h₁,h₂,he,eq⟩ :=
    matched ha.2 hw (hf.continuousWithinAt (x:=1) (s:=Ico a 1))
  exact ⟨T × Bool,inferInstance,of_averages g ha hw P u v h₁ h₂ he (eq none) fun i =>
    eq (some i)⟩

end Rati.Learning.SampleConversion.BinarySource.Tags

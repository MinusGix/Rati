/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.LogitEstimator

/-! # When can a derivative be learned?

The class may be uncountable. At each member suppose that some
alternative agrees at all lower orders and changes the target
derivative. Then the squared strength test is also necessary,
including when the observed inputs shrink only on some paths.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.ProbePlan
open Rati.Learning ProbeResponse MeasureTheory Set Filter BinaryEvidence
open scoped ENNReal Topology

variable {Ω : Type*} {X : ℕ → Ω → Bool} {ω : Ω}
    {H J : ProbePlan} {f g : ℝ → ℝ} {k : ℕ} {s : Stream} {u v : ℝ}
variable {n : ℕ} {a : ℕ → ℝ}
variable {C : Set (ℝ → ℝ)} {e : ∀ n, Row n → ℝ}

/-- Require correctness on the part of the experiment with vanishing inputs. -/
def recoversDerivative (H : ProbePlan) (C : Set (ℝ → ℝ)) (k : ℕ) (e : ∀ n, Row n → ℝ) :=
  ∀ f ∈ C, ∀ᵐ s ∂(H.readout f).actionLaw 1, Tendsto (H.inputs coord s) atTop (𝓝 0) →
    Tendsto (fun n => e n (history coord n s)) atTop (𝓝 (iteratedDeriv k f 0))

def orderGrows (H : ProbePlan) (C : Set (ℝ → ℝ)) (k : ℕ) :=
  ∀ f ∈ C, ∀ᵐ s ∂(H.readout f).actionLaw 1,
    Tendsto (H.inputs coord s) atTop (𝓝 0) → visible (H.inputs coord s) k

def variesAt (C : Set (ℝ → ℝ)) (k : ℕ) :=
  ∀ f ∈ C, ∃ g ∈ C, (∀ j < k, iteratedDeriv j f 0 = iteratedDeriv j g 0) ∧
    iteratedDeriv k f 0 ≠ iteratedDeriv k g 0

theorem orderGrows.recovers (h : H.orderGrows C k) (ha : ∀ f ∈ C, AnalyticAt ℝ f 0) :
    H.recoversDerivative C k (H.logitEstimate k) := by
  intro f hf
  filter_upwards [((H.readout f).follows_actionLaw 1).logit_limit (ha f hf), h f hf]
    with s he hs hd
  exact he hd k (hs hd)

theorem recoversDerivative.necessary (h : H.recoversDerivative C k e)
    (ha : ∀ f ∈ C, AnalyticAt ℝ f 0) (hv : variesAt C k) : H.orderGrows C k := by
  intro f hf
  obtain ⟨g, hg, he, hn⟩ := hv f hf
  filter_upwards [h f hf, transfer_overlap (h g hg) (H.readout f) 1] with s hs ht hd
  by_contra hv'
  have ho : s ∈ (H.readout f).overlapSet 1 (H.readout g) 1 := by
    apply (readout_overlap hd (ha f hf) (ha g hg)).mpr
    exact fun j hj => he j (lt_of_not_ge fun hle => hv' (hj.lower hd hle))
  exact hn (tendsto_nhds_unique (hs hd) (ht ho hd))

theorem derivative_iff (ha : ∀ f ∈ C, AnalyticAt ℝ f 0) (hv : variesAt C k) :
    (∃ e, H.recoversDerivative C k e) ↔ H.orderGrows C k :=
  ⟨fun ⟨_, h⟩ => h.necessary ha hv, fun h => ⟨_, h.recovers ha⟩⟩

def vanishingResponses := {f : ℝ → ℝ | AnalyticAt ℝ f 0 ∧ f 0 = 0}

theorem vanishing_varies (hk : 0 < k) : variesAt vanishingResponses k := by
  rintro f ⟨hf, h₀⟩
  have hp : AnalyticAt ℝ (fun t : ℝ => t ^ k) 0 := by fun_prop
  refine ⟨fun t => f t + t ^ k, ⟨hf.fun_add hp, by simp [h₀, hk.ne']⟩, ?_, ?_⟩
  · intro j hj
    rw [iteratedDeriv_fun_add hf.contDiffAt hp.contDiffAt, iteratedDeriv_fun_pow_zero]
    simp [hj.ne]
  rw [iteratedDeriv_fun_add hf.contDiffAt hp.contDiffAt, iteratedDeriv_fun_pow_zero]
  simp [Nat.factorial_ne_zero]

theorem vanishing_derivative_iff (hk : 0 < k) :
    (∃ e, H.recoversDerivative vanishingResponses k e) ↔
      H.orderGrows vanishingResponses k :=
  derivative_iff (fun _ hf => hf.1) (vanishing_varies hk)

end Rati.SLT.DiscountProbe.ProbePlan

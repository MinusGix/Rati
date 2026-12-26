/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.StrictDecision
import Rati.Condensation.BlockGap

/-!
# A strict finite margin uniform over all private refinements
-/

noncomputable section
namespace Rati.Condensation.TwoReader
open Real Set Rati.Learning Law

open Filter Topology

variable {E F X A B : Type} [Fintype E] [Fintype F] (μ : Law E) (x : Bool → E → X)

/-- Mean private charge for a shared label, including randomness
that remains after both reports have been revealed. -/
def meanGiven (s : E → B) := (μ.given s (x false) + μ.given s (x true))/2

theorem meanGiven_eq (s : E → B) :
    meanGiven μ x s = meanHelp μ x s + hiddenEntropy μ x s := by
  unfold meanGiven meanHelp help
  ring

private theorem section_min {ν : Law F} {p : F → E} (push : ν.Push μ p) (g : F → ℝ) :
    ∃ r : E → F, (∀ e, p (r e) = e) ∧ μ.p.expect (g ∘ r) ≤ ν.p.expect g := by
  classical
  have best (e : E) : ∃ a, p a = e ∧ ∀ b, p b = e → g a ≤ g b := by
    let K := Finset.univ.filter fun a => p a = e
    obtain ⟨b,h⟩ := push.surjective e
    obtain ⟨a,m,h⟩ := K.exists_min_image g ⟨b,by simp [K,h]⟩
    exact ⟨a,(Finset.mem_filter.mp m).2,fun v k => h v (by simp [K,k])⟩
  choose r hr l using best
  refine ⟨r,hr,?_⟩
  refine (push.expect (g ∘ r)).symm.trans_le ?_
  exact ν.p.expect_mono (fun a => l _ a rfl)

/-- Determinize one shared decision on the original finite source.
Choose on each fibre by the sum of the loss and the two conditional
surprisals. Recomputing both conditional laws can only help. -/
theorem purify {ν : Law F} {p : F → E} (push : ν.Push μ p) (s : F → B)
    (d : B → A) (f : E → A → ℝ) :
    ∃ a : E → A, meanGiven μ x a + μ.p.expect (fun e => f e (a e)) ≤
      meanGiven ν (fun i => x i ∘ p) s + ν.p.expect (fun w => f (p w) (d (s w))) := by
  let g (i : Bool) := ν.charge s (x i ∘ p)
  let c (w : F) := (1/2 : ℝ) * (g false w + g true w) + f (p w) (d (s w))
  obtain ⟨r,same,small⟩ := section_min μ push c
  let a := d ∘ s ∘ r
  have b (i : Bool) : μ.given a (x i) ≤ μ.p.expect (g i ∘ r) := by
    have h := ν.given_le_charge μ r s (x i ∘ p)
    rw [show (x i ∘ p) ∘ r = x i from funext fun w => congrArg (x i) (same w)] at h
    refine le_trans ?_ h
    rw [Law.given,Law.given]
    refine sub_le_sub ?_ le_rfl
    apply μ.H_mono
    intro u v e
    exact congrArg (Prod.map d id) e
  refine ⟨a,?_⟩
  simp only [c,Function.comp_def,ProbDist.expect_add,ProbDist.expect_const_mul,same] at small
  have eq (i) : ν.p.expect (g i) = ν.given s (x i ∘ p) := ν.expect_charge _ _
  change (1/2 : ℝ) * (μ.p.expect (g false ∘ r) + μ.p.expect (g true ∘ r)) +
      μ.p.expect (fun e => f e (a e)) ≤ _ at small
  rw [eq,eq] at small
  unfold meanGiven
  linarith only [small,b false,b true]

/-- A lower bound on the first two tension coordinates, averaged
and augmented by a signed decision loss. -/
def MeanBound (f : E → A → ℝ) (v : ℝ) : Prop :=
  ∀ {F : Type} [Fintype F] {ν : Law F} {p : F → E}, ν.Push μ p →
    ∀ a : F → A, v ≤ meanHelp ν (fun i => x i ∘ p) a + ν.p.expect (fun e => f (p e) (a e))

variable {μ x} {v : ℝ} {f : E → A → ℝ}

theorem MeanBound.margin [Finite A] (h : MeanBound μ x f v) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ a : E → A, (1+δ)*v ≤
      meanGiven μ x a + (1+δ)*μ.p.expect (fun e => f e (a e)) := by
  have near : ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ a : E → A, (1+δ)*v ≤
      meanGiven μ x a + (1+δ)*μ.p.expect (fun e => f e (a e)) := by
    apply eventually_all.mpr
    intro a
    let w := μ.p.expect (fun e => f e (a e))
    rcases le_or_gt v w with cheap|pay
    · have zero : 0 ≤ meanGiven μ x a := div_nonneg
        (add_nonneg (μ.given_nonneg _ _) (μ.given_nonneg _ _)) (by norm_num)
      filter_upwards [self_mem_nhdsWithin] with δ hd
      exact (mul_le_mul_of_nonneg_left cheap (by linarith only [show 0 < δ from hd])).trans
        (le_add_of_nonneg_left zero)
    have strict : v-w < meanGiven μ x a := by
      refine strict_mean μ x a (fun e b => f e b - w) (sub_pos.mpr pay) ?_ ?_
      · intro F inst ν p push q
        rw [ProbDist.expect_sub,ProbDist.expect_const]
        linarith only [h push q]
      rw [ProbDist.expect_sub,ProbDist.expect_const]
      exact sub_nonpos.mpr le_rfl
    have pos : 0 < meanGiven μ x a / (v-w) - 1 :=
      sub_pos.mpr ((lt_div_iff₀ (sub_pos.mpr pay)).mpr (by simpa using strict))
    filter_upwards [Ioo_mem_nhdsGT pos] with δ hd
    have k := (lt_div_iff₀ (sub_pos.mpr pay)).mp (lt_sub_iff_add_lt.mp hd.2)
    change (1+δ)*v ≤ meanGiven μ x a + (1+δ)*w
    linarith only [k]
  have pos : ∀ᶠ δ : ℝ in 𝓝[>] 0, 0 < δ := self_mem_nhdsWithin
  exact (pos.and near).exists

/-- At least half the gap between the two coarse descriptions of
cost must remain, however the reports are refined. -/
theorem half_gap {Z : Type} (s : E → B) {y : Bool → E → Z}
    (finer : ∀ i, Function.FactorsThrough (x i) (y i))
    (same : info μ y ≤ info μ x) :
    meanGiven μ x s + meanHelp μ x s ≤ 2 * meanGiven μ y s := by
  unfold meanGiven meanHelp help
  linarith only [same,residual_mono μ s finer,joint_gap μ x s,joint_gap μ y s,
    hiddenEntropy_nonneg μ y s]

theorem post_mean {Z : Type} (y : Bool → E → Z) (s : E → B) (d : B → A) :
    meanGiven μ y (d ∘ s) ≤ objective μ y s := by
  have h (i) : μ.given (d ∘ s) (y i) ≤ μ.given s (y i) := by
    rw [given,given]
    exact sub_le_sub (μ.H_mono (fun _ _ e => congrArg (Prod.map d id) e)) le_rfl
  have l : μ.given s (y false) ≤ objective μ y s := (le_max_left _ _).trans (le_max_left _ _)
  have r : μ.given s (y true) ≤ objective μ y s := (le_max_right _ _).trans (le_max_left _ _)
  unfold meanGiven
  linarith only [h false,h true,l,r]

/-- One strict margin for every refinement, finite extension, common
alphabet and choice of decision rule. Only the action set must be finite. -/
theorem MeanBound.uniform [Finite A] (h : MeanBound μ x f v) (pos : 0 < v) :
    ∃ ε : ℝ, 0 < ε ∧
      ∀ {F Z B : Type} [Fintype F] {ν : Law F} {p : F → E}, ν.Push μ p →
        ∀ {y : Bool → F → Z}, (∀ i, Function.FactorsThrough (x i ∘ p) (y i)) →
          info ν y ≤ info μ x → ∀ (s : F → B) (d : B → A),
          ν.p.expect (fun w => f (p w) (d (s w))) ≤ 0 → v + ε ≤ objective ν y s := by
  obtain ⟨δ,pd,all⟩ := h.margin
  refine ⟨δ*v/2,half_pos (mul_pos pd pos),?_⟩
  intro F Z B inst ν p push y reads same s d budget
  let z := fun i => x i ∘ p
  let a := d ∘ s
  obtain ⟨b,m⟩ := purify μ x push a id (fun e action => (1+δ)*f e action)
  rw [ProbDist.expect_const_mul,ProbDist.expect_const_mul] at m
  have base : v ≤ meanHelp ν z a := by
    exact le_trans (h push a) (add_le_of_nonpos_right budget)
  have strict : (1+δ)*v ≤ meanGiven ν z a := (all b).trans (m.trans
    (add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos (by positivity) budget)))
  have le : info ν y ≤ info ν z := same.trans_eq (info_pull push x).symm
  have gap : meanGiven ν z a + meanHelp ν z a ≤ 2*meanGiven ν y a :=
    half_gap a reads le
  have cost : meanGiven ν y a ≤ objective ν y s := post_mean y s d
  linarith only [base,strict,gap,cost]

end Rati.Condensation.TwoReader

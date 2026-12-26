/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.BlockMasks

/-!
# Independent private draws preserve total correlation
-/

noncomputable section
namespace Rati.Condensation.Law
open Real Set Rati.Learning

variable {I : Type} [Fintype I] [DecidableEq I] {K : I → Type}
  [∀ i, Fintype (K i)] (κ : ∀ i, Law (K i))

/-- Independent draws, one from each of a finite family of positive laws. -/
def piLaw : Law ((i : I) → K i) where
  p := {
    prob := fun u => ∏ i, (κ i).p (u i)
    nonneg := fun u => Finset.prod_nonneg fun i _ => (κ i).p.nonneg (u i)
    sum_eq_one := by
      rw [← Fintype.prod_sum (fun i k => (κ i).p k)]
      simp [ProbDist.sum_eq_one] }
  pos := fun u => Finset.prod_pos fun i _ => (κ i).pos (u i)

theorem piLaw_apply (u) : (piLaw κ).p u = ∏ i, (κ i).p (u i) := rfl

theorem piLaw_factor (f : (i : I) → K i → ℝ) :
    (piLaw κ).p.expect (fun u => ∏ i, f i (u i)) = ∏ i, (κ i).p.expect (f i) := by
  simp only [ProbDist.expect,piLaw_apply,← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum (fun i k => (κ i).p k * f i k)).symm

theorem piLaw_mass {Y : I → Type} (f : (i : I) → K i → Y i) (b : (i : I) → Y i) :
    (piLaw κ).mass (fun u i => f i (u i)) b = ∏ i, (κ i).mass (f i) (b i) := by
  classical
  have r := piLaw_factor κ (fun i k => if f i k = b i then 1 else 0)
  simp only [Finset.prod_ite_zero,Finset.mem_univ,true_implies,Finset.prod_const_one] at r
  simpa [ProbDist.expect,mass,mul_ite,funext_iff] using r

theorem piLaw_at (i : I) : (piLaw κ).Push (κ i) (fun u => u i) := by
  classical
  intro a
  let f (j : I) (k : K j) : ℝ :=
    if e : j = i then (if e ▸ k = a then 1 else 0) else 1
  have r (u : ∀ i, K i) : (∏ j, f j (u j)) = if u i = a then 1 else 0 := by
    rw [Finset.prod_eq_single i]
    · simp [f]
    · exact fun j _ hj => by simp [f,hj]
    simp
  have s : (∏ j, (κ j).p.expect (f j)) = (κ i).p a := by
    rw [Finset.prod_eq_single i]
    · simp [ProbDist.expect,f]
    · exact fun j _ hj => by simp [f,hj]
    simp
  have h := (piLaw_factor κ f).trans s
  simp only [r,ProbDist.expect] at h
  simpa [mass,mul_ite] using h

variable {E : Type} [Fintype E] {X : I → Type} (μ : Law E) (x : (i : I) → E → X i)

/-- The tuple of all the reports, without a subtype for the full index set. -/
def readings (w : E) (i : I) := x i w

/-- Total correlation of a finite family of reports. For two readers
this is their mutual information. -/
def totalCorrelation := (∑ i, μ.H (x i)) - μ.H (readings x)

/-- The reader sees the original report and just its own draw. -/
def privateView (i : I) (v : E × ((j : I) → K j)) := (x i v.1,v.2 i)

theorem totalCorrelation_privateView :
    (μ.prod (piLaw κ)).totalCorrelation (privateView x) = μ.totalCorrelation x := by
  have localH (i : I) : (μ.prod (piLaw κ)).H (privateView x i) =
      μ.H (x i) + (κ i).H id := by
    have eq := (piLaw_at κ i).H id
    exact (prod_H μ (piLaw κ) (x i) (fun u => u i)).trans (congrArg (_ + ·) eq)
  have joint : (μ.prod (piLaw κ)).H (readings (privateView x)) =
      μ.H (readings x) + (piLaw κ).H id := by
    refine Eq.trans ?_ (prod_H μ (piLaw κ) (readings x) id)
    apply H_congr
    simp [readings,privateView,funext_iff,forall_and]
  have cost : (piLaw κ).H id = ∑ i, (κ i).H id := by
    have e (u) : -log ((piLaw κ).mass id u) = ∑ i, -log ((κ i).mass id (u i)) := by
      rw [(piLaw κ).push_id,piLaw_apply,log_prod (fun i _ => ((κ i).pos _).ne'),
        Finset.sum_neg_distrib]
      simp_rw [show ∀ i, (κ i).mass id (u i) = (κ i).p (u i) from fun i => (κ i).push_id _]
    simp only [H,id_eq,e,Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => (piLaw_at κ i).expect (fun a => -log ((κ i).mass id a))
  simp only [totalCorrelation,localH,joint,cost,Finset.sum_add_distrib]
  ring

end Rati.Condensation.Law

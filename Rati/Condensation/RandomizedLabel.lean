/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.BlockPinning

/-!
# Comparing a randomized label with its deterministic sections
-/

noncomputable section
namespace Rati.Condensation.Law
open Real Set Rati.Learning

variable {E K X Y S : Type} [Fintype E] [Fintype K] (μ : Law E)

theorem H_nonneg (x : E → X) : 0 ≤ μ.H x :=
  (μ.H_const ()).symm.trans_le (μ.H_mono fun _ _ _ => rfl)

theorem given_nonneg (s : E → S) (x : E → X) : 0 ≤ μ.given s x :=
  sub_nonneg.mpr (μ.H_mono fun _ _ h => congrArg Prod.snd h)

theorem prod_swap (ν : Law K) : (ν.prod μ).Push (μ.prod ν) Prod.swap := by
  intro z
  rcases z with ⟨a,b⟩
  rw [mass,Finset.sum_eq_single (b,a)]
  · simp [prod_apply,mul_comm]
  · rintro ⟨u,v⟩ _ ne
    exact ite_eq_right (fun h => ne (congrArg Prod.swap h))
  · simp

theorem prod_given_fst (ν : Law K) (s : E × K → S) :
    (μ.prod ν).given s Prod.fst = ∑ e, μ.p e * ν.H (fun k => s (e,k)) :=
  ((μ.prod_swap ν).given s Prod.fst).symm.trans (ν.prod_given_snd μ (s ∘ Prod.swap))

/-- The entropy of the tag is unchanged on conditioning by a
function of the independent source. -/
theorem tag_given (ν : Law K) (x : E → X) :
    (μ.prod ν).given Prod.snd (x ∘ Prod.fst) = (μ.prod ν).H Prod.snd := by
  have h : (μ.prod ν).given (x ∘ Prod.fst) Prod.snd = (μ.prod ν).H (x ∘ Prod.fst) := by
    rw [prod_given_snd,(μ.prod_fst ν).H]
    simp [← Finset.sum_mul,ν.p.sum_eq_one]
  linarith only [h,(μ.prod ν).given_swap Prod.snd (x ∘ Prod.fst)]

theorem given_chain_pair (x : E → X) (y : E → Y) (s : E → S) :
    μ.given x (fun w => (y w,s w)) + μ.given y s =
      μ.given y (fun w => (x w,s w)) + μ.given x s := by
  have p : μ.H (fun w => (x w,y w,s w)) = μ.H (fun w => (y w,x w,s w)) :=
    μ.H_congr (by simp [and_left_comm])
  unfold given
  rw [p]
  ring

/-- Mixing conditional laws cannot increase conditional mutual
information above its average. Each branch pays only its own increment. -/
theorem prod_help_gap (ν : Law K) (s : E × K → S) {x : E → X} {y : E → Y}
    (f : Function.FactorsThrough x y) :
    (μ.prod ν).given s (x ∘ Prod.fst) - (μ.prod ν).given s (y ∘ Prod.fst) ≤
      ∑ k, ν.p k * (μ.given (fun w => s (w,k)) x - μ.given (fun w => s (w,k)) y) := by
  let ρ := μ.prod ν
  let x' := x ∘ (Prod.fst : E × K → E)
  let y' := y ∘ (Prod.fst : E × K → E)
  have le : ρ.given Prod.snd (fun w => (s w,y' w)) ≤ ρ.given Prod.snd (fun w => (s w,x' w)) :=
    ρ.given_le _ fun _ _ h => Prod.ext (congrArg (@Prod.fst S Y) h)
      (f (congrArg (@Prod.snd S Y) h))
  have l := ρ.given_chain_pair s Prod.snd x'
  have r := ρ.given_chain_pair s Prod.snd y'
  rw [tag_given] at l r
  simp only [mul_sub,Finset.sum_sub_distrib]
  rw [← prod_given_pair,← prod_given_pair]
  have re : ρ.given s (fun w => (x w.1,w.2)) = ρ.given s (fun w => (w.2,x' w)) :=
    ρ.given_congr _ (by simp [x',and_comm])
  have re' : ρ.given s (fun w => (y w.1,w.2)) = ρ.given s (fun w => (w.2,y' w)) :=
    ρ.given_congr _ (by simp [y',and_comm])
  linarith only [l,r,le,re,re']

theorem prod_help_le (ν : Law K) (s : E × K → S) {x : E → X} {y : E → Y}
    (f : Function.FactorsThrough x y) :
    (μ.prod ν).given s (x ∘ Prod.fst) - (μ.prod ν).given s (y ∘ Prod.fst) ≤
      ∑ k, ν.p k * μ.given (fun w => s (w,k)) x := by
  exact (μ.prod_help_gap ν s f).trans (Finset.sum_le_sum fun k _ =>
    mul_le_mul_of_nonneg_left (sub_le_self _ (μ.given_nonneg _ _)) (ν.p.nonneg k))

open TwoReader

/-- The entropy of a coin dominates the contribution of its rare side. -/
theorem toss_lower {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) : -t * log t ≤ (toss t ht).H id := by
  rw [H,Fintype.sum_bool,(toss t ht).push_id,(toss t ht).push_id]
  change -t * log t ≤ t * -log t + (1-t) * -log (1-t)
  rw [neg_mul,mul_neg]
  exact le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr ht.2.le)
    (neg_nonneg.mpr (log_nonpos (by linarith [ht.2]) (by linarith [ht.1]))))

def mixLabel {F S : Type} (s : F → S) (g : F → F) (w : F × Bool) := if w.2 then s (g w.1) else s w.1

theorem keep_fibre {F S X : Type} [Fintype F] {ν : Law F} {s : F → S} {t : ℝ}
    {x : F → X} {g : F → F} (same : ∀ a, x (g a) = x a)
    (ht : t ∈ Ioo (0 : ℝ) 1) :
    (ν.prod (toss t ht)).given (mixLabel s g) (x ∘ Prod.fst) ≤
      (1-t) * ν.given s x + t * ν.p.expect (ν.charge s x ∘ g) := by
  let w := toss t ht
  let a : F × Bool → F := fun z => if z.2 then g z.1 else z.1
  have k : x ∘ a = x ∘ (Prod.fst : F × Bool → F) := by
    funext z
    rcases z with ⟨i,_|_⟩
    · rfl
    exact same _
  have q : mixLabel s g = s ∘ a := by
    funext z
    rcases z with ⟨i,_|_⟩ <;> rfl
  rw [q,← k]
  refine (ν.given_le_charge (ν.prod w) a s x).trans_eq ?_
  have wt : w.p true = t := rfl
  have wf : w.p false = 1-t := rfl
  rw [← ν.expect_charge,ProbDist.expect,Fintype.sum_prod_type,Finset.sum_comm,Fintype.sum_bool]
  simp only [prod_apply,wt,wf,Function.comp_apply,a,Bool.false_eq_true,ite_false,ite_true,
    ProbDist.expect,Finset.mul_sum]
  rw [add_comm]
  congr 1 <;> apply Finset.sum_congr rfl <;> intros <;> ring

/-- An occasional relabelling within one observation fibre costs
at most linearly in that observation's expected surprise. At an
atom that changes label it introduces at least the rare-side entropy. -/
theorem randomize_statistics (s : E → S) {x : E → X} {g : E → E}
    (same : ∀ a, x (g a) = x a) {a : E} (ne : s (g a) ≠ s a)
    {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    ∃ (ν : Law (E × Bool)) (q : E × Bool → S),
      ν.Push μ Prod.fst ∧
      ν.given q (x ∘ Prod.fst) ≤
        (1-t) * μ.given s x + t * μ.p.expect (μ.charge s x ∘ g) ∧
      (1-t) * μ.H s ≤ ν.H q ∧
      μ.p a * (-t * log t) ≤ ν.given q Prod.fst ∧
      (∀ f : E → S → ℝ, ν.p.expect (fun e => f e.1 (q e)) =
        (1-t) * μ.p.expect (fun a => f a (s a)) + t * μ.p.expect (fun a => f a (s (g a)))) ∧
      ∀ {Y Z : Type} (y : E → Y) (z : E → Z), Function.FactorsThrough y z →
        ν.given q (y ∘ Prod.fst) - ν.given q (z ∘ Prod.fst) ≤
          (1-t) * μ.given s y + t * μ.given (s ∘ g) y := by
  let w := toss t ht
  let ν := μ.prod w
  let r : E × Bool → E := fun z => if z.2 then g z.1 else z.1
  let q := s ∘ r
  have l : (fun a => q (a,false)) = s := rfl
  have h : (fun a => q (a,true)) = s ∘ g := rfl
  have wt : w.p true = t := rfl
  have wf : w.p false = 1-t := rfl
  refine ⟨ν,q,μ.prod_fst w,?_,?_,?_,?_,?_⟩
  · have e : q = mixLabel s g := by
      funext v
      rcases v with ⟨i,_|_⟩ <;> rfl
    rw [e]
    exact keep_fibre same ht
  · refine le_trans ?_ (ν.given_le_H q Prod.snd)
    rw [prod_given_snd,Fintype.sum_bool,wt,wf,l,h]
    exact le_add_of_nonneg_left (mul_nonneg ht.1.le (μ.H_nonneg _))
  · rw [prod_given_fst]
    have e : w.H (fun b => q (a,b)) = w.H id := by
      apply w.H_congr
      intro i j
      cases i <;> cases j <;> simp [q,r,ne,ne.symm]
    refine (mul_le_mul_of_nonneg_left (toss_lower ht) (μ.p.nonneg a)).trans ?_
    rw [← e]
    exact Finset.single_le_sum (f := fun u => μ.p u * w.H (fun b => q (u,b)))
      (fun u _ => mul_nonneg (μ.p.nonneg _) (w.H_nonneg _)) (Finset.mem_univ a)
  · intro f
    rw [ProbDist.expect,Fintype.sum_prod_type,Finset.sum_comm,Fintype.sum_bool]
    simp only [ν,prod_apply,wt,wf,Function.comp_apply,q,r,Bool.false_eq_true,ite_false,ite_true,
      ProbDist.expect,Finset.mul_sum]
    rw [add_comm]
    congr 1 <;> apply Finset.sum_congr rfl <;> intros <;> ring
  intro Y Z y z f
  refine (μ.prod_help_le w q f).trans_eq ?_
  rw [Fintype.sum_bool,wt,wf,l,h,add_comm]

theorem randomize (s : E → S) {x : E → X} {g : E → E}
    (same : ∀ a, x (g a) = x a) {a : E} (ne : s (g a) ≠ s a)
    {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    ∃ (ν : Law (E × Bool)) (q : E × Bool → S),
      ν.Push μ Prod.fst ∧
      ν.given q (x ∘ Prod.fst) ≤
        (1-t) * μ.given s x + t * μ.p.expect (μ.charge s x ∘ g) ∧
      (1-t) * μ.H s ≤ ν.H q ∧
      μ.p a * (-t * log t) ≤ ν.given q Prod.fst ∧
      ∀ {Y Z : Type} (y : E → Y) (z : E → Z), Function.FactorsThrough y z →
        ν.given q (y ∘ Prod.fst) - ν.given q (z ∘ Prod.fst) ≤
          (1-t) * μ.given s y + t * μ.given (s ∘ g) y := by
  obtain ⟨ν,q,p,b,c,d,_,e⟩ := μ.randomize_statistics s same ne ht
  exact ⟨ν,q,p,b,c,d,e⟩

end Rati.Condensation.Law

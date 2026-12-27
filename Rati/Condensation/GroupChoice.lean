/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.GroupExperiment
import Rati.Condensation.LocalSignal

/-!
# The cost of reusing one private choice across a group
-/

noncomputable section
namespace Rati.Condensation.Law.Group
open Real Set Rati.Learning

variable {F E B J D : Type} [Fintype F] [Fintype E] [Fintype J]
  (ρ : Law F) (τ : Law J) (v : F → J → E) (s : F → B) (l : ℕ)

/-- Use the same private choice for all l positions in a group. -/
def row (w : (Fin l → F) × J) : Fin l → E := fun i => v (w.1 i) w.2

/-- The hidden state for the outer covering theorem. The choice
itself will be excluded from the published signal. -/
def state (w : (Fin l → F) × J) := (row v l w,w.2)

/-- The published group of candidate signals. -/
def signals : (Fin l → F) × J → Fin l → B := word l s ∘ Prod.fst

def experiment (a : F × J) := v a.1 a.2

variable {ρ v l} {μ : Law E}


theorem selected_push (w : ∀ j, ρ.Push μ (fun a => v a j)) :
    (ρ.prod τ).Push μ (experiment v) := by
  have a : (ρ.prod τ).SameLaw (experiment v) μ id := by
    apply SameLaw.of_expect
    intro f
    rw [ProbDist.expect,Fintype.sum_prod_type,Finset.sum_comm]
    refine Eq.trans ?_ (τ.p.expect_const (μ.p.expect (f ∘ id)))
    apply Finset.sum_congr rfl
    intro j _
    rw [show μ.p.expect (f ∘ id) = ρ.p.expect (fun a => f (v a j)) from
      ((w j).expect f).symm]
    simp [experiment,prod_apply,ProbDist.expect,Finset.mul_sum,mul_left_comm,mul_assoc]
  exact fun x => (a x).trans (μ.push_id x)

theorem row_push (w : ∀ j, ρ.Push μ (fun a => v a j)) :
    ((ρ.iid l).prod τ).Push (μ.iid l) (row v l) :=
  selected_push τ (v := fun a j => word l (fun b => v b j) a) fun j => (w j).iid l

omit [Fintype E] in
theorem projects (ρ : Law F) (v : F → J → E) (l : ℕ) :
    ((ρ.iid l).prod τ).Projects (Prod.fst ∘ state v l) (signals (J := J) s l)
      (fun j w => w j) (ρ.prod τ) (experiment v) (s ∘ Prod.fst) := by
  constructor
  · intro i
    exact ((ρ.iid_at l i).prod_right τ).mass (fun a => (experiment v a,s a.1))
  exact fun i => ρ.iid_given_hidden s τ (experiment v) i

theorem with_tag (ρ : Law F) (y : F × J → D) :
    (ρ.prod τ).given (fun a => (y a,a.2)) (s ∘ Prod.fst) =
      τ.H id + ∑ j, τ.p j * ρ.given (fun a => y (a,j)) s := by
  let ν := ρ.prod τ
  have b : ν.H (fun a => ((y a,a.2),(s ∘ Prod.fst) a)) =
      ν.H (fun a => (y a,s a.1,a.2)) := ν.H_congr (by simp [and_assoc,and_comm])
  have g : ν.H (fun a => (s a.1,a.2)) = ν.H (s ∘ Prod.fst) + τ.H id := by
    have h := ρ.tag_given τ s
    have r : ν.H Prod.snd = τ.H id := (ρ.prod_snd τ).H id
    have t : ν.H (fun a => (s a.1,a.2)) = ν.H (fun a => (a.2,(s ∘ Prod.fst) a)) :=
      ν.H_congr (by simp [and_comm])
    rw [given,r] at h
    rw [t]
    linarith only [h]
  rw [← prod_given_pair,given,given,b,g]
  ring

theorem state_entropy (w : ∀ j, ρ.Push μ (fun a => v a j)) (l : ℕ) :
    ((ρ.iid l).prod τ).H (state v l) = τ.H id + l * μ.H id := by
  let σ := (ρ.iid l).prod τ
  have a : σ.H (state v l) - σ.H Prod.snd = σ.given (row v l) Prod.snd := rfl
  have b : σ.H Prod.snd = τ.H id := ((ρ.iid l).prod_snd τ).H id
  have g (j : J) : (ρ.iid l).H (fun f => row v l (f,j)) = l * μ.H id :=
    (((w j).iid l).H id).trans (μ.iid_H l id)
  rw [prod_given_snd,b] at a
  simp_rw [g,← Finset.sum_mul,τ.p.sum_eq_one,one_mul] at a
  exact (sub_eq_iff_eq_add'.mp a)

omit [Fintype E] in
theorem state_given (l : ℕ) {c : ℝ} (g : ∀ j, ρ.given (fun a => v a j) s = c) :
    ((ρ.iid l).prod τ).given (state v l) (signals s l) = τ.H id + l * c := by
  refine (with_tag τ (word l s) (ρ.iid l) (row v l)).trans ?_
  have b (j : J) : (ρ.iid l).given (fun w => row v l (w,j)) (word l s) = l * c :=
    (ρ.iid_given l (fun w => v w j) s).trans (congrArg ((l:ℝ) * ·) (g j))
  simp_rw [b,← Finset.sum_mul,τ.p.sum_eq_one,one_mul]

omit [Fintype E] in
theorem row_given (l : ℕ) {c : ℝ} (y : E → D)
    (g : ∀ j, ρ.given (fun a => y (v a j)) s = c) :
    ((ρ.iid l).prod τ).given (word l y ∘ row v l) (signals s l) ≤ τ.H id + l * c := by
  let v' := fun a j => y (v a j)
  rw [← state_given τ s (v := v') l g,given,given]
  exact sub_le_sub (H_mono _ fun _ _ e => congrArg (fun z => (z.1.1,z.2)) e) le_rfl

end Rati.Condensation.Law.Group

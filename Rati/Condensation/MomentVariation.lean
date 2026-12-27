/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.MomentCopies
import Rati.Learning.Minimax

/-!
# How far a supplement can move the one-letter posteriors

One additive test witnesses the sum of all total variation
distances, with signs allowed to depend on the entire message
and supplement. The cost of conditioning is their conditional entropy.
-/

noncomputable section
namespace Rati.Condensation.Law.Local
open Real Set Function Rati.Learning

open Marginal

variable {E F S T G : Type} [Fintype E] [Fintype F] [Fintype G] {n r k : ℕ}
    {ν : Law F} {z : F → Fin n → E} {s : F → S} {t : F → T}
    {ρ : Law G} {v : F} {u ε : ℝ}

private theorem test (p q : ProbDist E ℝ) :
    ∃ f : E → ℝ, (∀ x, |f x| ≤ 1) ∧ p.expect f = 0 ∧ q.expect f = tvDist p q := by
  let g := fun x => if p x ≤ q x then (1/2:ℝ) else -(1/2:ℝ)
  have a (x) : -(1/2:ℝ) ≤ g x ∧ g x ≤ 1/2 := by unfold g; split <;> norm_num
  have l := p.expect_mono (fun x => (a x).1)
  have h := p.expect_mono (fun x => (a x).2)
  rw [ProbDist.expect_const] at l h
  refine ⟨fun x => g x - p.expect g,fun x => ?_,?_,?_⟩
  · rw [abs_le]
    constructor <;> linarith only [(a x).1,(a x).2,l,h]
  · rw [ProbDist.expect_sub,ProbDist.expect_const,sub_self]
  rw [ProbDist.expect_sub,ProbDist.expect_const,ProbDist.expect,ProbDist.expect,tvDist,
    ← Finset.sum_sub_distrib,Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  unfold g
  split
  · next e => rw [abs_of_nonpos (sub_nonpos.mpr e)]; ring
  next e => rw [abs_of_nonneg (sub_nonneg.mpr (not_le.mp e).le)]; ring

theorem atMessage_score (ν : Law F) (z : F → Fin n → E) (s : F → S)
    (v : F) (f : Fin n → E → ℝ) :
    (atMessage ν z s v).expect (linearScore f) =
      ∑ i, (atMessage ν (fresh z i) s v).expect (f i) := by
  obtain ⟨G,j,ρ,y,_,m⟩ := ν.slice_at s v
  simp only [atMessage,ProbDist.expect,m]
  rw [ρ.group_on (z ∘ y) Finset.univ (fun _ => Finset.mem_univ _) (linearScore f)]
  simp only [linearScore,Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ =>
    (ρ.group_on (fresh z i ∘ y) Finset.univ (fun _ => Finset.mem_univ _) (f i)).symm

def movement (ν : Law F) (z : F → Fin n → E) (s : F → S) (t : F → T)
    (v : F) (i : Fin n) :=
  tvDist (atMessage ν (fresh z i) s v) (atMessage ν (fresh z i) (fun w => (t w,s w)) v)

theorem Independent.change_bound (a : Independent ν z s r) (t : F → T)
    (h : u ∈ Ioc (0 : ℝ) 1) (w : n * u = r) (l : 2 ≤ r)
    (e : ε ∈ Ioc (0 : ℝ) 1) (v : F) :
    modulus u * ∑ i, movement ν z s t v i ≤
      modulus u * (n * ε) + (4 * (-log (ν.posterior t s (s v) (t v))) + tiltFee ε * r) := by
  let b := fun w => (t w,s w)
  choose f d m q using fun i => test (atMessage ν (fresh z i) s v) (atMessage ν (fresh z i) b v)
  obtain ⟨G,j,ρ,y,g,k⟩ := a.copies v
  have z' (i) : ρ.p.expect (fun w => f i (y w i)) = 0 := by
    have l' := ρ.group_on (fresh y i) Finset.univ (fun _ => Finset.mem_univ _) (f i)
    rw [g] at l'
    exact l'.symm.trans (m i)
  have r' := tilt_mean (P := atMessage ν z s v) (Q := atMessage ν z b v) (f := f)
    h w l k (refine_cap ν z s t v)
    ⟨ν.posterior_pos t s v,ν.posterior_le_one t (t v) s (s v)⟩ z' d e
  rw [atMessage_score] at r'
  simp only [q] at r'
  exact r'

theorem Independent.variation (a : Independent ν z s r) (t : F → T)
    (h : u ∈ Ioc (0 : ℝ) 1) (w : n * u = r) (l : 2 ≤ r) (e : ε ∈ Ioc (0 : ℝ) 1) :
    modulus u * ν.p.expect (fun v => ∑ i, movement ν z s t v i) ≤
      modulus u * (n * ε) + (4 * ν.given t s + tiltFee ε * r) := by
  have d := ν.p.expect_mono (a.change_bound t h w l e)
  rw [ProbDist.expect_const_mul,ProbDist.expect_add,ProbDist.expect_const,
    ProbDist.expect_add,ProbDist.expect_const_mul,ProbDist.expect_const,← ν.given_log] at d
  exact d

end Rati.Condensation.Law.Local

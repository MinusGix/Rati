/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ExactDesign

/-!
# Exact designs from likelihood truncation and sampling
-/

noncomputable section
namespace Rati.Condensation.Law.Marginal
open Real Set Rati.Learning

variable {E F D : Type} [Fintype E] [Fintype F] {n r : ℕ}
    {w : Law F} {P : F → Law E} {μ : Law E} {t : F → D} {η R C : ℝ}
    {a : (Fin n → F) → (Fin n → E) → ℝ}

def precision (r n : ℕ) (C η : ℝ) := η / 2 / liftCost r n C

def tableCost (M N r n : ℕ) (C η R : ℝ) :=
  log 2 + η * log ((M : ℝ) ^ n + 1) + (log (R + 1) + Cover.sampleCost (N ^ n) (precision r n C η))

theorem design_of_trim [NeZero n] (t : F → D) (e : η ∈ Ioc (0 : ℝ) (1 / 2))
    (c : 1 ≤ C) (b : ∀ v y, μ.p y / (P v).p y ≤ C) (p : Mixture w P μ)
    (o : 0 ≤ R) (m : ∀ h, Trim μ r η R (P ∘ h) (a h)) :
    ∃ z : Draw (Layer F E n), Design w P μ t r z ∧
      z.cost ≤ tableCost (Fintype.card F) (Fintype.card E) r n C η R := by
  obtain ⟨v,y,d,g⟩ := tables (n := n) w t r
  have h : Full w v := g
  have l (x) : total v (accepted P a) x ≤ (μ.iid n).p x := by
    rw [← h.base p]
    apply ProbDist.expect_mono
    intro j
    apply ProbDist.expect_mono
    intro i
    let z := (flatten (v.get j)).get i
    exact mul_le_of_le_one_right ((tensor _).p.nonneg _)
      (((m z).mem x).2.trans (sub_le_self _ (half_pos e.1).le))
  have u : 1 ≤ liftCost r n C := lift_one c
  have a' : precision r n C η ∈ Ioc (0 : ℝ) 1 := by
    have k := zero_lt_one.trans_le u
    exact ⟨div_pos (half_pos e.1) k,(div_le_one k).mpr (by linarith only [u,e.2])⟩
  obtain ⟨k,i,f,r',s⟩ := empirical_sample v (μ.iid n)
    (fun j => combine (flatten j) (accepted P a)) o a'
    (fun j => accepted_bound _ m) l
  obtain ⟨q,b',m',x⟩ := reserve (u := empirical (v.get ∘ f)) e c b p m d h (fun j => d (f j)) s
  obtain ⟨z,L,H⟩ := design_of_split (u := empirical (v.get ∘ f)) e m d (fun j => d (f j)) b' m' x
  have m₁ : 0 < v.size := Fintype.card_pos_iff.mpr v.law.nonempty
  have y' := log_le_log (Nat.cast_pos.mpr m₁) (Nat.cast_le.mpr y)
  simp only [Nat.cast_add,Nat.cast_one,Nat.cast_pow] at y'
  rw [Fintype.card_fun,Fintype.card_fin] at r'
  refine ⟨z,L,H.trans (add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left y' e.1.le)) ?_)⟩
  change log (Fintype.card (Fin k)) ≤ _
  rw [Fintype.card_fin]
  exact r'

/-- Each posterior carries the same relative entropy from the
source. C and B bound the inverse masses and the centred scores. -/
structure Regular (w : Law F) (P : F → Law E) (μ : Law E) (I B C : ℝ) : Prop where
  mean : Mixture w P μ
  info : ∀ v, klDiv (P v).p μ.p = I
  size : 1 ≤ C
  lower : ∀ v x, 1 ≤ C * (P v).p x
  bound : ∀ v x, |log ((P v).p x / μ.p x) - I| ≤ B

variable {I B : ℝ}

theorem regular (p : Mixture w P μ) (k : ∀ v, klDiv (P v).p μ.p = I) :
    ∃ B C, Regular w P μ I B C := by
  have := w.nonempty
  have := μ.nonempty
  let b := fun a : F × E => |log ((P a.1).p a.2 / μ.p a.2) - I|
  let c := fun a : F × E => 1 / (P a.1).p a.2
  obtain ⟨i,_,u⟩ := Finset.exists_max_image Finset.univ b Finset.univ_nonempty
  obtain ⟨j,_,v⟩ := Finset.exists_max_image Finset.univ c Finset.univ_nonempty
  refine ⟨b i,max 1 (c j),p,k,le_max_left _ _,fun z x => ?_,fun z x =>
    u (z,x) (Finset.mem_univ _)⟩
  exact (div_le_iff₀ ((P z).pos x)).mp
    ((v (z,x) (Finset.mem_univ _)).trans (le_max_right _ _))

theorem Regular.design (p : Regular w P μ I B C) (t : F → D)
    (r n : ℕ) [NeZero n] (e : η ∈ Ioc (0 : ℝ) (1 / 2)) :
    ∃ z : Draw (Layer F E n), Design w P μ t r z ∧
      z.cost ≤ tableCost (Fintype.card F) (Fintype.card E) r n C η
        (exp (n * (I + deviation B (tilt r n C η)))) := by
  choose a m using fun h : Fin n → F => trim_likelihood (p := P ∘ h) r e
    (zero_le_one.trans p.size) (fun i => p.lower (h i)) (fun i => p.info (h i))
    (fun i => p.bound (h i))
  exact design_of_trim t e p.size (fun v x => (div_le_iff₀ ((P v).pos x)).mpr
    ((μ.p.le_one x).trans (p.lower v x))) p.mean (exp_pos _).le m

end Rati.Condensation.Law.Marginal

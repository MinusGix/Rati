/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.CoordinateTests

/-!
# Moving an error in the state law into the conditional laws

Write the state law as a mixture of positive laws. For a function
averaging to zero in many letters, changing measure in just those
letters suffices. The change preserves every smaller marginal.
-/

noncomputable section
namespace Rati.Condensation.Law.Marginal
open Real Set Rati.Learning

variable {E F : Type} [Fintype E] [Fintype F] {n r : ℕ}
    {w : Law F} {P : F → Law E} {μ : Law E} {s : Finset (Fin n)}
    {f g : (Fin n → E) → ℝ} {M B C : ℝ}

def Mixture (w : Law F) (P : F → Law E) (μ : Law E) :=
  ∀ x, w.p.expect (fun h => (P h).p x) = μ.p x

theorem Mixture.words (a : Mixture w P μ) (x : Fin n → E) :
    (w.iid n).p.expect (fun h => (tensor (P ∘ h)).p x) = (μ.iid n).p x := by
  exact (w.iid_factor n (fun i b => (P b).p (x i))).trans
    (Finset.prod_congr rfl fun i _ => a (x i))

def Lift (w : Law F) (P : F → Law E) (μ : Law E) (r : ℕ)
    (f : (Fin n → E) → ℝ) (B : ℝ) :=
  ∃ d : (Fin n → F) → (Fin n → E) → ℝ, (∀ h x, |d h x| ≤ B) ∧
    (∀ h, Centered (P ∘ h) r (d h)) ∧ ∀ x,
      (w.iid n).p.expect (fun h => (tensor (P ∘ h)).p x * d h x) = (μ.iid n).p x * f x

theorem Lift.mono (h : Lift w P μ r f M) (u : M ≤ B) : Lift w P μ r f B := by
  obtain ⟨d,b,e⟩ := h
  exact ⟨d,fun i x => (b i x).trans u,e⟩

theorem Lift.add (a : Lift w P μ r f M) (b : Lift w P μ r g B) :
    Lift w P μ r (fun x => f x + g x) (M + B) := by
  obtain ⟨d,u,v,t⟩ := a
  obtain ⟨e,p,q,s⟩ := b
  refine ⟨fun h x => d h x + e h x,fun h x => (abs_add_le _ _).trans
    (add_le_add (u h x) (p h x)),?_,?_⟩
  · intro h A l y z
    simp only [add_mul,ProbDist.expect_add,v h l y z,q h l y z,add_zero]
  intro x
  simp only [mul_add,ProbDist.expect_add,t x,s x]

def hybrid (μ : Law E) (p : Fin n → Law E) (s : Finset (Fin n)) (j : Fin n) :=
  if j ∈ s then μ else p j

theorem hybrid_mass (μ : Law E) (p : Fin n → Law E) (s : Finset (Fin n)) (x : Fin n → E) :
    (tensor (hybrid μ p s)).p x =
      (tensor p).p x * ∏ i ∈ s, (μ.p (x i) / (p i).p (x i)) := by
  rw [tensor_apply,tensor_apply,← Fintype.prod_ite_mem s (fun i => μ.p (x i) / (p i).p (x i)),
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  by_cases h : i ∈ s
  · simp only [hybrid,h,↓reduceIte,mul_div_cancel₀ _ ((p i).pos _).ne']
  simp [hybrid,h]

theorem hybrid_mean (a : Mixture w P μ) (s : Finset (Fin n)) (x : Fin n → E) :
    (w.iid n).p.expect (fun h => (tensor (hybrid μ (P ∘ h) s)).p x) = (μ.iid n).p x := by
  refine (w.iid_factor n (fun i b => (if i ∈ s then μ else P b).p (x i))).trans ?_
  refine Finset.prod_congr rfl fun i _ => ?_
  by_cases h : i ∈ s <;> simp [h,a (x i)]

def ZeroOn (μ : Law E) (s : Finset (Fin n)) (f : (Fin n → E) → ℝ) :=
  ∀ i ∈ s, ∀ x, avg (fun _ => μ) i f x = 0

theorem lift_interaction (a : Mixture w P μ)
    (b : ∀ v y, μ.p y / (P v).p y ≤ C)
    (e : ZeroOn μ s f) (y : r < s.card) (u : ∀ x, |f x| ≤ M) :
    Lift w P μ r f (M * C ^ s.card) := by
  let d (h : Fin n → F) (x : Fin n → E) :=
    (∏ i ∈ s, μ.p (x i) / (P (h i)).p (x i)) * f x
  have m (h : Fin n → F) (x : Fin n → E) :
      (tensor (P ∘ h)).p x * d h x = (tensor (hybrid μ (P ∘ h) s)).p x * f x := by
    rw [hybrid_mass,mul_assoc]
    rfl
  refine ⟨d,?_,?_,?_⟩
  · intro h x
    have t (i : Fin n) : 0 ≤ μ.p (x i) / (P (h i)).p (x i) :=
      div_nonneg (μ.p.nonneg _) ((P _).p.nonneg _)
    unfold d
    rw [abs_mul,abs_of_nonneg (Finset.prod_nonneg
      (s := s) fun i _ => t i),mul_comm]
    have c := Finset.prod_le_prod₀ (s := s) (fun i _ => t i) (fun i _ => b (h i) (x i))
    rw [Finset.prod_const] at c
    exact mul_le_mul (u x) c (Finset.prod_nonneg fun i _ => t i) ((abs_nonneg _).trans (u x))
  · intro h t z g j
    obtain ⟨i,v,o⟩ := Finset.exists_mem_notMem_of_card_lt_card (z.trans_lt y)
    have eq (x) : avg (hybrid μ (P ∘ h) s) i f x = 0 := by
      simpa only [avg,hybrid,v,↓reduceIte] using e i v x
    have k := j.zero_of_avg _ o eq
    simp only [ProbDist.expect,← mul_assoc,m] at k ⊢
    exact k
  intro x
  simp only [m,ProbDist.expect_mul_const,hybrid_mean a]

end Rati.Condensation.Law.Marginal

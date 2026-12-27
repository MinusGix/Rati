/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.LayerLevel

/-!
# Sampling a table layer with an adjustable likelihood ceiling
-/

noncomputable section
namespace Rati.Condensation.Law.Marginal
open Real Set Rati.Learning

theorem sample_scaled {I : Type} [Fintype I] {X : Type*} {A R ε : ℝ}
    (d : Draw X) (μ : Law I) (f : X → I → ℝ) (l : 0 < A)
    (a : 0 ≤ R) (e : ε ∈ Ioc (0 : ℝ) 1)
    (b : ∀ j i, f (d.get j) i ∈ Icc 0 (A * (R * μ.p i)))
    (g : ∀ i, combine d f i ≤ A * μ.p i) :
    ∃ (k : ℕ) (_ : NeZero k) (u : Fin k → d.Ω),
      log k ≤ log (R + 1) + Cover.sampleCost (Fintype.card I) ε ∧
      ∀ i, |(combine d f i - combine (empirical (d.get ∘ u)) f i) / μ.p i| ≤ A * ε := by
  let y := fun x i => f x i / A
  have t (v : Draw X) (i) : combine v y i = combine v f i / A := by
    simp only [y,combine,Draw.eval,Function.comp_def,div_eq_mul_inv,ProbDist.expect_mul_const]
  have c (j i) : y (d.get j) i ∈ Icc 0 (R * μ.p i) :=
    ⟨div_nonneg (b j i).1 l.le,(div_le_iff₀' l).mpr (b j i).2⟩
  obtain ⟨k,j,u,h,w⟩ := empirical_sample d μ y a e c fun i =>
    (t d i).trans_le ((div_le_iff₀' l).mpr (g i))
  refine ⟨k,j,u,h,fun i => ?_⟩
  have q := w i
  rw [t,t,← sub_div,div_right_comm,abs_div,abs_of_pos l] at q
  exact (div_le_iff₀' l).mp q

variable {E F D : Type} [Fintype E] [Fintype F] {n r : ℕ}
    {w : Law F} {P : F → Law E} {μ : Law E} {t : F → D} {U C I B x R : ℝ}
    {a b f : (Fin n → F) → (Fin n → E) → ℝ}
    {v u : Book F n}

def accuracy (r n : ℕ) (C U : ℝ) := tolerance U / liftCost r n C

def stageCost (N n r : ℕ) (C U R : ℝ) :=
  log (R + 1) + Cover.sampleCost (N ^ n) (accuracy r n C U)

theorem Portion.upper {ρ : Fin n → Law E} {a b : (Fin n → E) → ℝ}
    (g : Portion μ ρ r U R a b) (j : Remainder ρ r U a) (h : 1 ≤ U) (y : Fin n → E) :
    b y ≤ 2 * U := by linarith only [(g.mem y).2,(j.mem y).2,(allowance_spec h).2.1,h]

theorem sample_portion (h : 1 ≤ U) (c : 1 ≤ C) (o : 0 ≤ R) (p : Mixture w P μ)
    (w' : Full w v) (d : ∀ i, Valid w t r (v.get i))
    (j : ∀ i, Remainder (P ∘ i) r U (a i))
    (g : ∀ i, Portion μ (P ∘ i) r U R (a i) (b i)) :
    ∃ u : Book F n, (∀ i, Valid w t r (u.get i)) ∧
      log u.size ≤ stageCost (Fintype.card E) n r C U R ∧
      ∀ y, |(total v (accepted P b) y - total u (accepted P b) y) / (μ.iid n).p y| ≤
        allowance U / liftCost r n C := by
  have l : 0 < 2 * U := by linarith only [h]
  have e : accuracy r n C U ∈ Ioc (0:ℝ) 1 := by
    have m := zero_lt_one.trans_le (lift_one (r := r) (n := n) c)
    refine ⟨div_pos (tolerance_pos h) m,(div_le_one m).mpr ?_⟩
    exact le_trans ((div_le_one l).mpr (by linarith only [h,(allowance_spec h).2.1])) (lift_one c)
  let f := fun z : Table F n => combine (flatten z) (accepted P b)
  have k (z y) : f z y ∈ Icc 0 (2 * U * (R * (μ.iid n).p y)) := by
    refine ⟨expect_nonnegative _ (fun i => ?_),
      le_trans (b := (flatten z).law.p.expect (fun _ => 2 * U * (R * (μ.iid n).p y)))
        ?_ (le_of_eq (ProbDist.expect_const _ _))⟩
    · exact mul_nonneg ((tensor _).p.nonneg _) ((g _).mem _).1
    exact ProbDist.expect_mono _ fun i => (g _).cap y
  have m (y) : total v (accepted P b) y ≤ 2 * U * (μ.iid n).p y := by
    rw [← w'.base p]
    simp only [total,combine,Draw.eval,Function.comp_def,← ProbDist.expect_const_mul]
    refine ProbDist.expect_mono _ fun i => ProbDist.expect_mono _ fun z => ?_
    let s := (flatten (v.get i)).get z
    change block P s y * b s y ≤ 2 * U * block P s y
    rw [mul_comm (2 * U)]
    exact mul_le_mul_of_nonneg_left ((g s).upper (j s) h y) ((tensor _).p.nonneg _)
  obtain ⟨k',i,z,y,x'⟩ := sample_scaled v (μ.iid n) f l o e (fun i => k (v.get i)) m
  refine ⟨empirical (v.get ∘ z),fun i => d (z i),?_,?_⟩
  · change log (Fintype.card (Fin k')) ≤ _
    rw [Fintype.card_fin]
    rw [Fintype.card_fun,Fintype.card_fin] at y
    exact y
  rw [show allowance U / liftCost r n C = 2 * U * accuracy r n C U by
    rw [accuracy,tolerance,← mul_div_assoc,mul_div_cancel₀ _ l.ne']]
  exact x'

end Rati.Condensation.Law.Marginal

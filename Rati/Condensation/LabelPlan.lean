/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.LabelMix

/-!
# From a family of forecasts to a single exact message

Two likelihood bounds serve different purposes. The ceiling in
each row pays for sampling. Domination after averaging over the
rows pays for the correction inside each public label word.
-/

noncomputable section
namespace Rati.Condensation.Law.Marginal
open Real Set Rati.Learning

variable {E F : Type} [Fintype E] [Fintype F] {n r : ℕ}
    {w : Law F} {P : F → Law E} {μ : Law E}
    {d e : Draw (LabelRow F E n)} {η R C m : ℝ}
    {x : Bool → E → Bool} {H : ℝ} {y : Fin n → F} {v : Lot E n}

structure Forecasts (μ : Law E) (P : F → Law E) (x : Bool → E → Bool) (r : ℕ)
    (η R H : ℝ) (y : Fin n → F) (v : Lot E n) : Prop where
  moments : ∀ i, Same r (v.get i) (Draw.ofLaw (tensor (P ∘ y)))
  cap : ∀ i z, (v.get i).law.mass (v.get i).get z ≤ R * (μ.iid n).p z
  charge : ∀ i j, rowEntropy (x j) (y, v.get i) ≤ H
  floor : ∀ z, (1 - η) * lotMass v z ≤ block P y z

def Plan (μ : Law E) (w : Law F) (P : F → Law E) (x : Bool → E → Bool) (n r : ℕ)
    (η R H : ℝ) :=
  ∃ a : (Fin n → F) → ℝ, Share w r (1 - η) a ∧ (∀ y, a y ≤ 1 - η / 2) ∧
    ∀ y, 0 < a y → ∃ v, Forecasts μ P x r η R H y v

theorem Plan.build (h : Plan μ w P x n r η R H) (a : Mixture w P μ)
    (c : 1 ≤ C) (l : ∀ i z, μ.p z / (P i).p z ≤ C) (p : 0 ≤ R)
    (u : η ∈ Ioc (0 : ℝ) (1 / 2)) :
    ∃ d : Draw (LabelRow F E n), Matched w P r d ∧
      (∀ g, d.eval (fun v => v.2.eval g) = (μ.iid n).p.expect g) ∧
      d.cost ≤ tableCost (Fintype.card F) (Fintype.card E) r n C η R +
        η * log ((Fintype.card F : ℝ) ^ n + 1) + listCost (Fintype.card F) n r ∧
      ∀ i, d.eval (rowEntropy (x i)) ≤ H + 2 * η * (n * log 2) := by
  obtain ⟨b,s,t,k⟩ := h
  have loc (y : Fin n → F) : ∃ v, 0 < b y → Forecasts μ P x r η R H y v := by
    by_cases j : 0 < b y
    · obtain ⟨v,v'⟩ := k y j
      exact ⟨v,fun _ => v'⟩
    exact ⟨Draw.pure (Draw.ofLaw (tensor (P ∘ y))),fun z => (j z).elim⟩
  choose v g using loc
  let m := (1 - η)^2
  have m' : m ∈ Ioo (0 : ℝ) 1 := by
    have l : 1 - η ∈ Ioo (0 : ℝ) 1 := ⟨by linarith only [u.2],sub_lt_self _ u.1⟩
    exact ⟨pow_pos l.1 _,pow_lt_one₀ l.1.le l.2 (by decide)⟩
  let B := fun y => (1 - η) * b y
  let Q := fun y => lotMass (v y)
  have i (y) : B y < 1 := (mul_le_of_le_one_left (s.mem y).1 (sub_le_self _ u.1.le)).trans_lt
    ((t y).trans_lt (sub_lt_self _ (half_pos u.1)))
  have o (y) (j : 0 < B y) : 0 < b y := pos_of_mul_pos_right j (by linarith only [u.2])
  let good := fun z : LabelRow F E n =>
    (∀ u, rowMass z u ≤ R * (μ.iid n).p u) ∧ ∀ j, rowEntropy (x j) z ≤ H
  have h' : Share w r m B := s.shrink u
  obtain ⟨d,d',D,T⟩ := h'.main (P := P) m'.1 v (good := good) fun y j i =>
    ⟨(g y (o y j)).moments i,(g y (o y j)).cap i,(g y (o y j)).charge i⟩
  have dom (y z) : B y * Q y z ≤ (1 - η / 2) * block P y z := by
    have nn : 0 ≤ block P y z := (tensor _).p.nonneg _
    rcases (s.mem y).1.eq_or_lt with j|j
    · simp only [B,← j,mul_zero,zero_mul]
      exact mul_nonneg (by linarith only [u.2]) nn
    unfold B
    rw [mul_comm (1 - η),mul_assoc]
    exact (mul_le_mul_of_nonneg_left ((g y j).floor z) j.le).trans
      (mul_le_mul_of_nonneg_right (t y) nn)
  have G (z) : m * stateMass d z ≤ (μ.iid n).p z := by
    rw [T,← a.words]
    exact ProbDist.expect_mono _ fun i => (dom i z).trans
      (mul_le_of_le_one_left ((tensor _).p.nonneg _) (sub_le_self _ (half_pos u.1).le))
  obtain ⟨e,e',E',U,V⟩ := d'.sample p (Ioo_subset_Icc_self m') c u
    (good := good) D (fun j => (D j).1) G
  obtain ⟨f,f',W,L⟩ := h'.fill m'.2 i a u.1 c l d' e'
    (fun y j => lot_moments (g y (o y j)).moments) dom T V
  have small : 1 - m ≤ 2 * η := by unfold m; nlinarith only [sq_nonneg η]
  refine ⟨e.mix f m',e'.mix f' m',mix_source m' L,(mix_label_cost m' small W).trans ?_,
    fun i => mix_reader_cost m' small (fun j => (E' j).2 i)⟩
  unfold tableCost
  linarith only [U]

end Rati.Condensation.Law.Marginal

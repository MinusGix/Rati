/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.RowDivisibility

/-!
# A length-independent ceiling on literal zero cost

A nontrivial random split of even one common value bounds
how many positions can be tested at zero cost.
-/

noncomputable section
namespace Rati.Condensation.TwoReader.Experiment
open Real Set Rati.Learning Law

open Function Marginal
variable {G J D : Type} [Fintype G] [Fintype J]
    {ρ : Law G} {σ : Law J} {j : G → J} {t : G → D}
    {n r : ℕ} {d : (Fin n → J) → Fin n → D}
    {W : J → ℕ} {N b : ℕ} {a : J}

/-- One nonempty inspection forces a common integer denominator
for the output and the joint probabilities, including unused labels. -/
theorem LabelMap.counts (h : LabelMap σ ρ j t n r) (l : 0 < n) (i : 1 ≤ r)
    (m : ∀ y, (W y : ℝ) = N * σ.p y) :
    HasDenominator (N ^ n) (ρ.mass j) ∧
    HasDenominator (N ^ n) (ρ.mass (fun w => (j w, t w))) := by
  obtain ⟨d,w⟩ := h
  let k := (⟨0,l⟩ : Fin n)
  have e := w.letter i k
  constructor
  · intro y
    rw [← show (σ.iid n).mass (fun z => z k) y = ρ.mass j y from e.map Prod.fst y]
    exact word_denominator _ m _
  intro y
  rw [← e y]
  exact word_denominator _ m _

theorem LabelMap.order_bound (h : LabelMap σ ρ j t n r)
    (l : 0 < n) (m : ∀ y, (W y : ℝ) = N * σ.p y)
    (o : Nat.Coprime b (W a)) (v : ∀ y, y ≠ a → b ∣ W y)
    {x : J} {y : D} {k q : ℕ} (d : 0 < k) (e : k < q)
    (p : (q : ℝ) * ρ.mass (fun z => (j z, t z)) (x, y) = k * ρ.mass j x) :
    b^r < q := by
  rcases h.row_residue l m o v e.le p with a|a
  · exact (Nat.le_of_dvd d a).trans_lt e
  exact (Nat.le_of_dvd (by omega) a).trans_lt (by omega)

omit [Fintype J] in
private theorem strictly_smaller (ρ : Law G) (j : G → J) (t : G → D)
    {u w : G} (s : j u = j w) (l : t u ≠ t w) :
    ρ.mass (fun z => (j z,t z)) (j u,t u) < ρ.mass j (j u) := by
  classical
  apply Finset.sum_lt_sum
  · intro g _
    by_cases a : j g = j u <;> by_cases b : t g = t u <;> simp [a,b,ρ.p.nonneg]
  exact ⟨w,Finset.mem_univ _,by simp [← s,l.symm,ρ.pos]⟩

/-- A single nondeterministic row bounds all achievable orders,
uniformly in the length. No rationality assumption on the target. -/
theorem LabelMap.bounded (z : ¬ FactorsThrough t j)
    (m : ∀ y, (W y : ℝ) = N * σ.p y)
    (o : Nat.Coprime b (W a)) (v : ∀ y, y ≠ a → b ∣ W y) (c : 1 < b) :
    ∃ R : ℕ, ∀ {n r : ℕ}, 0 < n → LabelMap σ ρ j t n r → r ≤ R := by
  by_cases h : ∃ n r : ℕ, 0 < n ∧ 1 ≤ r ∧ LabelMap σ ρ j t n r
  · obtain ⟨n,r,l,i,h⟩ := h
    have p : 0 < N := by
      by_contra! y
      have k : W a = 0 := by simpa [Nat.eq_zero_of_le_zero y] using m a
      rw [k,Nat.coprime_zero_right] at o
      omega
    unfold FactorsThrough at z
    push Not at z
    obtain ⟨u,w,f,g⟩ := z
    obtain ⟨e,d⟩ := h.counts l i m
    obtain ⟨q,b₁⟩ := e (j u)
    obtain ⟨k,b₂⟩ := d (j u,t u)
    have k₀ : 0 < k := by
      rw [← Nat.cast_pos (α := ℝ),b₂]
      exact mul_pos (by positivity) (ρ.mass_pos (fun z => (j z,t z)) u)
    have kq : k < q := by
      rw [← Nat.cast_lt (α := ℝ),b₂,b₁]
      exact mul_lt_mul_of_pos_left (strictly_smaller ρ j t f g) (by positivity)
    refine ⟨q,fun {n r} l h => ?_⟩
    have k' := h.order_bound (x := j u) (y := t u) l m o v k₀ kq (by rw [b₁,b₂];ring)
    exact ((Nat.lt_two_pow_self).trans_le
      (Nat.pow_le_pow_left (show 2 ≤ b from c) r)).le.trans k'.le
  exact ⟨0,fun {n r} l w => le_of_not_gt fun c => h ⟨n,r,l,c,w⟩⟩

end Rati.Condensation.TwoReader.Experiment

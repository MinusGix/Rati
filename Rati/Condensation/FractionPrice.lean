/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.PeakSelection

/-!
# A uniform obstruction to inspecting a positive fraction

For any imperfect source, independence on all tuples through
any fixed positive fraction costs strictly more per position.
There is no requirement of a public decoder or a fixed target.
-/

noncomputable section
namespace Rati.Condensation.TwoReader.Experiment
open Real Set Rati.Learning Law

open Function Local Marginal

variable {E F X S : Type} [Fintype E] [Fintype F] {μ : Law E} {ν : Law F}
    {n r : ℕ} {z : F → Fin n → E} {x : Bool → E → X}
    {s : F → S} {ε v : ℝ}

theorem fraction_scale (l : 1 ≤ r) (k : r ≤ n) :
    let t := r / (n : ℝ)
    t ∈ Ioc (0 : ℝ) 1 ∧ t ≤ modulus t ∧ modulus t ≤ 1 := by
  have a : 0 < (r:ℝ) := Nat.cast_pos.mpr l
  have b : 0 < (n:ℝ) := Nat.cast_pos.mpr (l.trans k)
  have e : (r / (n : ℝ)) ∈ Ioc (0 : ℝ) 1 :=
    ⟨div_pos a b,(div_le_one b).mpr (by exact_mod_cast k)⟩
  have w := mul_nonpos_of_nonneg_of_nonpos e.1.le (log_nonpos e.1.le e.2)
  exact ⟨e,le_sub_iff_add_le.mpr (add_le_of_nonpos_right w),(modulus_mem e).2⟩

theorem word_floor (x : Bool → E → X) (h : ν.Push (μ.iid n) z) (s : F → S) :
    n * singleRate μ x ≤ price (words n x) h s :=
  (singleRate_words μ x n).symm.trans_le (price_floor _ h s)

theorem word_slack (x : Bool → E → X) (h : ν.Push (μ.iid n) z) (s : F → S) :
    ν.given s z ≤ objective ν (fun i => words n x i ∘ z) s - n * singleRate μ x :=
  le_sub_comm.mp (word_floor x h s)

theorem fraction_price (μ : Law E) (x : Bool → E → X) (p : 0 < singleRate μ x)
    {τ : ℝ} (u : 0 < τ) :
    ∃ c : ℝ, 0 < c ∧ ∀ {n r : ℕ}, 2 ≤ r → r ≤ n → n * τ ≤ r →
      ∀ {F S : Type} [Fintype F] {ν : Law F} {z : F → Fin n → E}
        (_h : ν.Push (μ.iid n) z) (s : F → S),
      Independent ν z s r → n * (singleRate μ x + c) ≤
        objective ν (fun i => words n x i ∘ z) s := by
  let _ : Nonempty E := μ.nonempty
  obtain ⟨δ,d,g⟩ := near_peak μ x p
  let ε := min (δ/4) (τ*δ/8)
  have e : 0 < ε := by unfold ε; positivity
  obtain ⟨b,m,f⟩ := dependence_low μ x p e
  let c := min ε (b*τ)
  refine ⟨c,lt_min e (mul_pos m u),fun {n r} l k y {F S} _ {ν z} h s j => ?_⟩
  have a : 0 < n := by omega
  let _ : NeZero n := ⟨a.ne'⟩
  have o : (0:ℝ) < n := Nat.cast_pos.mpr a
  let R := singleRate μ x
  let V := objective ν (fun i => words n x i ∘ z) s
  by_contra! bad
  let v := V / n
  have q : n * v = V := mul_div_cancel₀ _ o.ne'
  have t : v < R + c := by
    apply lt_of_mul_lt_mul_left _ o.le
    rwa [q]
  have h1 : v < R + ε := t.trans_le (add_le_add le_rfl (min_le_left _ _))
  have h2 : v < R + b * modulus (r/(n:ℝ)) := by
    have a1 := (le_div_iff₀' o).mpr y
    exact t.trans_le (add_le_add le_rfl ((min_le_right _ _).trans
      (mul_le_mul_of_nonneg_left (a1.trans (fraction_scale (by omega) k).2.1) m.le)))
  have l1 : price (words n x) h s ≤ n * v := (price_le _ h _).trans_eq q.symm
  have k1 := f l k h s j l1 h2
  have b1 : v + ε < R + δ := by
    linarith only [h1,d,show ε ≤ δ/4 from min_le_left _ _]
  have y1 : price x h.atPosition (index n s) < R + δ := by
    apply lt_of_mul_lt_mul_left _ o.le
    linarith only [dependence_price x h s,k1,l1,mul_lt_mul_of_pos_left b1 o]
  have y2 : n * δ ≤ ∑ i, exposure μ ν z s i :=
    (mul_le_mul_of_nonneg_left (g h.atPosition _ y1) o.le).trans_eq (indexed_peak μ ν z s)
  have y3 := peak_budget j h (by omega) k y2
  have y4 : n * τ * δ ≤ 2 * ((r:ℝ) - 1) * δ :=
    mul_le_mul_of_nonneg_right (by linarith only [y,show (2:ℝ) ≤ r by exact_mod_cast l]) d.le
  have H := word_slack x h s
  change ν.given s z ≤ V - n*R at H
  linarith only [y3,y4,H,k1,mul_lt_mul_of_pos_left h1 o,q,
    mul_le_mul_of_nonneg_left (show ε ≤ τ*δ/8 from min_le_right _ _) o.le,
    mul_pos (mul_pos o u) d]

end Rati.Condensation.TwoReader.Experiment

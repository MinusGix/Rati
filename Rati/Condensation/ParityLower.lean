/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityOptimum

/-! # Lower bound when the shared slot distinguishes the two agreeing blocks

The rule on disagreements can depend arbitrarily on masks and latent coins.
There is no assumption on the alphabet or the contents of the private slots.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity
open Real TwoReader Rati.Learning
variable {E S : Type} [Fintype E] {μ : Law E} {n : Noise} {proj : E → World}

/-- Entropy dominates the chord up to the conditional error cap. -/
private theorem capped {p r : ℝ} (hp : 0 < p) (hu : p < 1) (hr : 0 ≤ r) (he : r ≤ p) :
    r * binEntropy p ≤ p * binEntropy r := by
  have t := (div_le_one hp).mpr he
  have c := strictConcave_binEntropy.concaveOn.2
    (show (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 by simp) (show p ∈ Set.Icc (0:ℝ) 1 from ⟨hp.le, hu.le⟩)
    (sub_nonneg.mpr t) (div_nonneg hr hp.le) (by ring)
  simp only [smul_eq_mul, mul_zero, zero_add, binEntropy_zero, div_mul_cancel₀ _ hp.ne'] at c
  rw [div_mul_eq_mul_div, div_le_iff₀ hp] at c
  exact c.trans_eq (mul_comm _ _)

private theorem fibre (n : Noise) (i : Bool) (a : Report) :
    n.law.mass (fun w => (decide (left w ≠ right w), obs i w)) (true, a) = n.p / 4 := by
  rcases a with ⟨a,b⟩
  cases i <;> cases a <;> cases b <;>
    norm_num [Law.mass, Noise.law, Noise.weight, left, right, bit, obs,
      Fintype.sum_prod_type, Fintype.sum_bool] <;> ring

private theorem mistake_bound (push : μ.Push n.law proj) (i : Bool) (s : E → S)
    (d : S → Bool) (correct : ∀ w, left (proj w) = right (proj w) → d (s w) = left (proj w)) :
    μ.p.expect (fun w => if d (s w) = bit (obs i (proj w)) then 0 else 1) * binEntropy n.p ≤
      n.p * μ.given s (obs i ∘ proj) := by
  let x := obs i ∘ proj
  let e := fun w => decide (d (s w) ≠ bit (x w))
  let m := fun a => μ.mass (fun w => (e w, x w)) (true, a)
  have unif (a : Report) : μ.mass x a = 1 / 4 := by
    rw [show x = obs i ∘ proj from rfl, push.mass]
    cases i
    · exact n.left_mass _
    · exact n.right_mass _
  have cap (a : Report) : m a ≤ n.p / 4 := by
    rw [← fibre n i a, ← push.mass]
    apply Finset.sum_le_sum
    intro w _
    by_cases h : left (proj w) = right (proj w)
    · have eq : d (s w) = bit (x w) := by
        cases i
        · exact correct w h
        · exact (correct w h).trans h
      simp [e, eq, h]
    · by_cases eq : obs i (proj w) = a
      · simp [eq, h]
        split <;> simp [μ.p.nonneg]
      · simp [x, eq, h]
  have total : μ.p.expect (fun w => if d (s w) = bit (obs i (proj w)) then 0 else 1) =
      ∑ a, m a := by
    unfold m Law.mass
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro w _
    by_cases h : d (s w) = bit (x w)
    · simp [e, h, show obs i (proj w) = x w from rfl]
    · simp [e, h, show obs i (proj w) = x w from rfl]
  have le : μ.given e x ≤ μ.given s x := by
    refine sub_le_sub (μ.H_mono ?_) le_rfl
    intro u v eq
    obtain ⟨e₁,e₂⟩ := Prod.mk.inj eq
    simp [e, e₁, e₂]
  rw [total]
  apply le_trans _ (mul_le_mul_of_nonneg_left le n.pos.le)
  rw [μ.given_binary e x (fun a => 4 * m a) (fun a => by
    rw [unif]; change m a = _; ring), Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro a _
  have b := capped n.pos (by linarith [n.small]) (r := 4 * m a)
    (mul_nonneg (by norm_num) (μ.mass_nonneg _ _)) (by linarith [cap a])
  rw [unif]
  linarith only [b]

theorem separating_lower (push : μ.Push n.law proj) (s : E → S) (d : S → Bool)
    (correct : ∀ w, left (proj w) = right (proj w) → d (s w) = left (proj w)) :
    binEntropy n.p / 2 ≤ objective μ (fun i => obs i ∘ proj) s := by
  let cost := fun i w => if d (s w) = bit (obs i (proj w)) then (0:ℝ) else 1
  have sum : μ.p.expect (cost false) + μ.p.expect (cost true) = n.p := by
    rw [← ProbDist.expect_add]
    calc
      _ = μ.p.expect (fun w => if left (proj w) = right (proj w) then 0 else 1) := by
        apply ProbDist.expect_congr
        intro w
        change (if d (s w) = left (proj w) then (0:ℝ) else 1) +
          (if d (s w) = right (proj w) then 0 else 1) = _
        by_cases h : left (proj w) = right (proj w)
        · simp [correct w h, h]
        · rw [ite_eq_right h]
          revert h
          cases left (proj w) <;> cases right (proj w) <;> cases d (s w) <;> simp
      _ = n.law.p.expect (fun w => if left w = right w then 0 else 1) :=
        push.expect (fun w => if left w = right w then 0 else 1)
      _ = _ := by rw [n.expect_flip]; ring
  have le (i : Bool) : μ.p.expect (cost i) * binEntropy n.p ≤
      n.p * μ.given s (obs i ∘ proj) := mistake_bound push i s d correct
  apply le_max_of_le_left
  apply le_of_mul_le_mul_left _ n.pos
  have b := add_le_add (le false) (le true)
  rw [← add_mul, sum] at b
  have av (a b : ℝ) : a + b ≤ 2 * max a b := by
    linarith only [le_max_left a b, le_max_right a b]
  linarith only [b, mul_le_mul_of_nonneg_left
    (av (μ.given s (obs false ∘ proj)) (μ.given s (obs true ∘ proj))) n.pos.le]

/-- The optimum over models that either abandon parity or retain it
whenever both readers agree, on any finite probability extension. -/
theorem lower_on_agreements {Y : Finset Bool → Type}
    {a : (B : Finset Bool) → E → Y B}
    (push : μ.Push n.law proj) (dec : Decodes (fun i => obs i ∘ proj) a)
    (rule : (∀ u v, a Finset.univ u = a Finset.univ v) ∨
      ∃ d : Y Finset.univ → Bool, ∀ w, left (proj w) = right (proj w) →
        d (a Finset.univ w) = left (proj w)) :
    n.target ≤ worst μ (fun i => obs i ∘ proj) a := by
  apply le_trans _ (lower μ dec)
  rcases rule with fixed | ⟨d, h⟩
  · have zero : μ.H (a Finset.univ) = 0 := by
      rw [← μ.H_const ()]
      exact μ.H_congr fun u v => ⟨fun _ => rfl, fun _ => fixed u v⟩
    have single (i : Bool) : μ.given (a Finset.univ) (obs i ∘ proj) = 0 :=
      (μ.given_zero_iff _ _).mpr fun u v _ => fixed u v
    have same : info μ (fun i => obs i ∘ proj) = info n.law obs := by
      unfold info
      rw [push.H, push.H, push.joint]
    rw [objective, single, single, zero, same, n.info_eq, n.binary_eq,
      add_zero, add_zero, sub_zero]
    exact (min_le_right _ _).trans (le_max_right _ _)
  · exact (min_le_left _ _).trans (separating_lower push _ d h)

end Rati.Condensation.NoisyParity

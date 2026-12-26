/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityOptimum

/-! # Symmetric binary concepts for noisy parity

The first report component is the mask. Describe the kernel by its probability
of disagreeing with the left parity. Complement equivariance removes the
absolute parity. Exchange then gives a symmetric matrix on agreements and
a complementary pair of probabilities on disagreements.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity
open Real TwoReader Rati.Learning

structure SymmetricBit where
  agree : Bool → Bool → ℝ
  lose : Bool → Bool → ℝ
  valid : ∀ i j, agree i j ∈ Set.Icc (0 : ℝ) 1
  prob : ∀ i j, lose i j ∈ Set.Icc (0 : ℝ) 1
  exchange : ∀ i j, agree i j = agree j i
  balance : ∀ i j, lose i j + lose j i = 1

namespace SymmetricBit
variable (k : SymmetricBit) (n : Noise)

def rate (w : World) : ℝ :=
  let e := if left w = right w then k.agree w.1.1 w.2.1 else k.lose w.1.1 w.2.1
  if left w then 1 - e else e

def flip (a : Report) : Report := (a.1, !a.2)

theorem complement (w : World) : k.rate (flip w.1, flip w.2) = 1 - k.rate w := by
  have h (a : Report) : bit (flip a) = !bit a := by
    rcases a with ⟨i,j⟩
    cases i <;> cases j <;> rfl
  simp only [rate, left, right, h, show ∀ a, (flip a).1 = a.1 from fun _ => rfl]
  by_cases a : bit w.1 = true <;> simp [a]

theorem swap (w : World) : k.rate w.swap = k.rate w := by
  simp only [rate, left, right, Prod.fst_swap, Prod.snd_swap]
  have eq := k.exchange w.2.1 w.1.1
  have bal : k.lose w.2.1 w.1.1 = 1 - k.lose w.1.1 w.2.1 := by
    linarith only [k.balance w.1.1 w.2.1]
  by_cases a : bit w.1 = true <;> by_cases b : bit w.2 = true <;> simp [a, b, eq, bal]

theorem diagonal (i : Bool) : k.lose i i = 1 / 2 := by
  linarith only [k.balance i i]

/-- Conditional probability of dissent from either reader at mask i. -/
def err (i : Bool) :=
  ((1 - n.p) * (k.agree i false + k.agree i true) +
    n.p * (k.lose i false + k.lose i true)) / 2

def side := (binEntropy (k.err n false) + binEntropy (k.err n true)) / 2

structure Realizes {E : Type} [Fintype E] (μ : Law E) (proj : E → World) (s : E → Bool) : Prop where
  push : μ.Push n.law proj
  moment : ∀ f : World → ℝ,
    μ.p.expect (fun e => if s e then f (proj e) else 0) =
      n.law.p.expect (fun w => k.rate w * f w)

variable {k n} {E : Type} [Fintype E] {μ : Law E} {proj : E → World} {s : E → Bool}

theorem Realizes.fair (h : k.Realizes n μ proj s) : μ.H s = log 2 := by
  have c := h.moment (fun _ => 1)
  have eq : μ.mass s true = n.law.p.expect k.rate := by
    simp only [mul_one] at c
    rw [← c]
    apply Finset.sum_congr rfl
    intro w _
    by_cases e : s w = true <;> simp [e]
  rw [Law.H_binary, eq, ← binEntropy_two_inv]
  congr 1
  norm_num [ProbDist.expect, Noise.law, Noise.weight, rate, left, right, bit,
    Fintype.sum_prod_type, Fintype.sum_bool]
  ring

theorem Realizes.conditional (h : k.Realizes n μ proj s) (i : Bool) :
    μ.given s (obs i ∘ proj) = k.side n := by
  let r := fun a : Report => if bit a then 1 - k.err n a.1 else k.err n a.1
  have marginal (a : Report) : μ.mass (obs i ∘ proj) a = 1 / 4 := by
    rw [h.push.mass]
    cases i
    · exact n.left_mass _
    · exact n.right_mass _
  have joint (a : Report) : μ.mass (fun w => (s w, (obs i ∘ proj) w)) (true,a) =
      μ.mass (obs i ∘ proj) a * r a := by
    rw [marginal]
    have c := h.moment (fun w => if obs i w = a then 1 else 0)
    have eq : μ.mass (fun w => (s w, (obs i ∘ proj) w)) (true,a) =
        n.law.p.expect (fun w => k.rate w * (if obs i w = a then 1 else 0)) := by
      rw [← c]
      apply Finset.sum_congr rfl
      intro w _
      by_cases e : obs i (proj w) = a <;> by_cases he : s w = true <;> simp [e, he]
    rw [eq]
    have rev : k.lose true false = 1 - k.lose false true := by
      linarith only [k.balance false true]
    rcases a with ⟨a,b⟩
    cases i <;> cases a <;> cases b <;>
      norm_num [ProbDist.expect, Noise.law, Noise.weight, rate, left, right, bit,
        obs, r, err, k.diagonal, k.exchange true false, rev,
        Fintype.sum_prod_type, Fintype.sum_bool] <;> ring
  rw [μ.given_binary s _ _ joint]
  simp [marginal, Fintype.sum_prod_type, r, bit, side]
  ring

theorem Realizes.cost (h : k.Realizes n μ proj s) :
    worst μ (fun i => obs i ∘ proj) (raw (fun i => obs i ∘ proj) s) =
      max (k.side n) (2 * k.side n - binEntropy n.p) := by
  have same : info μ (fun i => obs i ∘ proj) = info n.law obs := by
    unfold info
    rw [h.push.H, h.push.H, h.push.joint]
  rw [raw_worst, objective, same, h.conditional, h.conditional, max_self,
    h.fair, n.info_eq, n.binary_eq]
  exact congrArg (max _) (by ring)

/-- The matrix description includes every kernel satisfying the two
pointwise symmetries, with no correctness assumption on agreements. -/
theorem represent (r : World → ℝ) (valid : ∀ w, r w ∈ Set.Icc (0 : ℝ) 1)
    (sym : ∀ w : World, r w.swap = r w)
    (comp : ∀ w : World, r (flip w.1, flip w.2) = 1 - r w) :
    ∃ k : SymmetricBit, k.rate = r := by
  let a := fun i j : Bool => ((i, i), (j, j))
  let b := fun i j : Bool => ((i, i), (j, !j))
  have bal (i j : Bool) : r (b i j) + r (b j i) = 1 := by
    have eq : (flip (b i j).1, flip (b i j).2) = (b j i).swap := by
      simp [flip, b]
    have h := comp (b i j)
    rw [eq, sym] at h
    linarith only [h]
  let k : SymmetricBit := ⟨fun i j => r (a i j), fun i j => r (b i j),
    fun _ _ => valid _, fun _ _ => valid _, fun i j => sym (a j i), bal⟩
  refine ⟨k, funext ?_⟩
  rintro ⟨⟨i,x⟩,j,y⟩
  have ha : k.rate (a i j) = r (a i j) := by
    simp [rate, a, left, right, bit, k]
  have hb : k.rate (b i j) = r (b i j) := by
    cases j <;> simp [rate, b, left, right, bit, k]
  have other (w : World) (h : k.rate w = r w) :
      k.rate (flip w.1, flip w.2) = r (flip w.1, flip w.2) := by
    rw [k.complement, comp, h]
  cases i <;> cases x <;> cases j <;> cases y <;>
    first | exact ha | exact hb | exact other _ ha | exact other _ hb

/-- Even a larger extension cannot simulate these symmetries by a
deterministic function of the raw reports. -/
theorem Realizes.random (h : k.Realizes n μ proj s) :
    ¬ Function.FactorsThrough s proj := by
  let w : World := ((false,false),(false,true))
  have half : k.rate w = 1 / 2 := by
    simpa [w, rate, left, right, bit] using k.diagonal false
  obtain ⟨x,hx⟩ := h.push.surjective w
  intro det
  let f := fun v : World => if v = w then (1:ℝ) else 0
  have eq : μ.p.expect (fun y => if s y then f (proj y) else 0) =
      if s x then μ.mass proj w else 0 := by
    cases e : s x
    · apply Finset.sum_eq_zero
      intro y _
      by_cases g : proj y = w
      · simp [show s y = false from (det (g.trans hx.symm)).trans e]
      · simp [f, g]
    · apply Finset.sum_congr rfl
      intro y _
      by_cases g : proj y = w
      · simp [f, g, show s y = true from (det (g.trans hx.symm)).trans e]
      · simp [f, g]
  rw [h.moment, h.push w] at eq
  have val : n.law.p.expect (fun v => k.rate v * f v) = n.law.p w * (1/2) := by
    simp [ProbDist.expect, f, half]
  rw [val] at eq
  split at eq <;> linarith only [eq, n.law.pos w]

end SymmetricBit
end Rati.Condensation.NoisyParity

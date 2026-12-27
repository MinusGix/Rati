/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.LiftDecomposition
import Rati.Condensation.RootMeanSquare

/-!
# Moving signed mass along the support of a finite experiment

A label and an independent random tape determine the state. Two
states that can occur at the same label can exchange mass without
changing the law of that label. On a connected component, chaining
such exchanges moves any centered perturbation. Zeros are allowed.
-/

noncomputable section
namespace Rati.Condensation.Law.Marginal.Tape
open Real Set Rati.Learning

variable {E F U J : Type} [Fintype E] [Fintype F] [Fintype U]
    {w : Law F} {κ : Law U} {μ : Law E} {z : J → F → U → E} {C M : ℝ}
    {n r : ℕ} {s : Finset (Fin n)} {f : (Fin n → E) → ℝ} {j : Fin n → J}

/-- The state and the label have no nonconstant common function. -/
def Connected (z : F → U → E) :=
  ∀ g : E → ℝ, (∀ y u v, g (z y u) = g (z y v)) → ∀ x x', g x = g x'

/-- The index can vary across the word. The unconditional law of the
state and the two independent sampling laws stay fixed. -/
def Source (w : Law F) (κ : Law U) (μ : Law E) (z : J → F → U → E) :=
  ∀ i (g : E → ℝ), w.p.expect (fun y => κ.p.expect (fun u => g (z i y u))) = μ.p.expect g

private def Move (w : Law F) (κ : Law U) (t : F → U → E) (x y : E) :=
  ∃ d : F → U → ℝ, (∀ a, κ.p.expect (d a) = 0) ∧
    ∀ g : E → ℝ, w.p.expect (fun a => κ.p.expect (fun b => d a b * g (t a b))) = g x - g y

section Path
omit [Fintype E]
variable (w : Law F) (κ : Law U) {t : F → U → E} {x y v : E}

private theorem self_move (x : E) : Move w κ t x x :=
  ⟨fun _ _ => 0,fun _ => κ.p.expect_const _,fun _ => by simp⟩

private theorem across (t : F → U → E) (a : F) (u v : U) : Move w κ t (t a u) (t a v) := by
  classical
  let k := fun (x : U) (b : U) => if b = x then (κ.p x)⁻¹ else 0
  have l (x : U) (g : U → ℝ) : κ.p.expect (fun b => k x b * g b) = g x := by
    simp only [ProbDist.expect,k,ite_mul,zero_mul,mul_ite,mul_zero,Finset.sum_ite_eq',
      Finset.mem_univ,↓reduceIte,← mul_assoc,mul_inv_cancel₀ (κ.pos x).ne',one_mul]
  have h (x) : κ.p.expect (k x) = 1 := by simpa using l x (fun _ => 1)
  refine ⟨fun y b => if y = a then (w.p a)⁻¹ * (k u b - k v b) else 0,fun y => ?_,fun g => ?_⟩
  · by_cases e : y = a <;> simp [e,ProbDist.expect_const_mul,ProbDist.expect_sub,h]
  have e (y : F) : κ.p.expect (fun b => (if y = a then (w.p a)⁻¹ * (k u b - k v b)
      else 0) * g (t y b)) = if y = a then (w.p a)⁻¹ * (g (t a u) - g (t a v)) else 0 := by
    by_cases eq : y = a
    · subst y
      simp only [↓reduceIte,mul_assoc,sub_mul,ProbDist.expect_const_mul,ProbDist.expect_sub]
      rw [l u (fun u => g (t a u)),l v (fun u => g (t a u))]
    simp [eq]
  simp_rw [e]
  simp [ProbDist.expect,mul_ite,← mul_assoc,(w.pos a).ne']

private theorem connected_move (h : Connected t) (x y : E) : Move w κ t x y := by
  classical
  have step (a : F) (u v : U) : Move w κ t x (t a u) → Move w κ t x (t a v) := by
    rintro ⟨d,m,b⟩
    obtain ⟨e,l,c⟩ := across w κ t a u v
    refine ⟨fun i j => d i j + e i j,fun i => ?_,fun g => ?_⟩
    · rw [ProbDist.expect_add,m,l,zero_add]
    simp only [add_mul,ProbDist.expect_add,b g,c g]
    ring
  have k := h (fun j => if Move w κ t x j then 1 else 0)
    (fun a u v => if_congr ⟨step a u v,step a v u⟩ rfl rfl) x y
  by_contra e
  simp [self_move w κ,e] at k

end Path

/-- Response to each centered indicator, uniformly over all indices. -/
structure Probes (w : Law F) (κ : Law U) (μ : Law E) (z : J → F → U → E)
    (d : J → F → U → E → ℝ) (C : ℝ) : Prop where
  size : ∀ i y u, ∑ e, |d i y u e| ≤ C
  mean : ∀ i y e, κ.p.expect (fun u => d i y u e) = 0
  change : ∀ i e (g : E → ℝ), w.p.expect (fun y => κ.p.expect
    (fun u => d i y u e * g (z i y u))) = μ.p e * (g e - μ.p.expect g)

theorem probes [Finite J] (w : Law F) (κ : Law U) (μ : Law E) (h : ∀ i, Connected (z i)) :
    ∃ C, 1 ≤ C ∧ ∃ d, Probes w κ μ z d C := by
  have a (i : J) (e x : E) := connected_move w κ (h i) e x
  unfold Move at a
  choose k m l using a
  let d := fun i y u e => μ.p e * μ.p.expect (fun x => k i e x y u)
  obtain ⟨C,b⟩ := (Set.finite_range (fun t : J × F × U =>
    ∑ e, |d t.1 t.2.1 t.2.2 e|)).bddAbove
  refine ⟨max 1 C,le_max_left _ _,d,fun i y u =>
    (b (mem_range_self (i,y,u))).trans (le_max_right _ _),fun i y e => ?_,fun i e g => ?_⟩
  · unfold d
    rw [ProbDist.expect_const_mul,swap_means κ.p μ.p (fun u x => k i e x y u)]
    simp only [m,ProbDist.expect_const,mul_zero]
  have row (y : F) : κ.p.expect (fun u => d i y u e * g (z i y u)) =
      μ.p e * μ.p.expect (fun x => κ.p.expect (fun u => k i e x y u * g (z i y u))) := by
    simp only [d,mul_assoc,← ProbDist.expect_mul_const,ProbDist.expect_const_mul]
    rw [swap_means κ.p μ.p]
  simp_rw [row]
  rw [ProbDist.expect_const_mul,swap_means w.p μ.p]
  simp only [l,ProbDist.expect_sub,ProbDist.expect_const]

end Rati.Condensation.Law.Marginal.Tape

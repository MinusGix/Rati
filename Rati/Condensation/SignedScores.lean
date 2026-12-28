/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.MixedIdeal
import Rati.Condensation.TestBlocks

/-!
# Integer scores with a prescribed mean

Every element of the source ring is the mean of a signed integer
score. For members of the mixed ideal the score can also be made
zero on every constant word.
-/

noncomputable section
namespace Rati.Condensation.Law.Marginal.Arithmetic
open Finset Function Rati.Learning

open BitPoly Filter
variable {E : Type} [Fintype E] {σ : Law E} {x y : ℝ} {b c : Prop}

def Score (σ : Law E) (b : Prop) (x : ℝ) :=
  ∃ (m : ℕ) (f : (Fin m → E) → ℤ), (σ.iid m).p.expect (fun w => (f w : ℝ)) = x ∧
    (b → ∀ a, f (fun _ => a) = 0)

theorem Score.add (p : Score σ b x) (q : Score σ b y) : Score σ b (x+y) := by
  obtain ⟨m,f,h,s⟩ := p
  obtain ⟨n,g,k,t⟩ := q
  refine ⟨m+n,fun w => f (w ∘ firstBlock m n) + g (w ∘ lastBlock m n),?_,
    fun l a => by simp [comp_def,s l a,t l a]⟩
  rw [← (σ.iid_append m n).mean,prod_expect]
  simp only [append_first,append_last,Int.cast_add,ProbDist.expect_add,ProbDist.expect_const,h,k]

theorem Score.mul (p : Score σ b x) (q : Score σ c y) : Score σ c (x*y) := by
  obtain ⟨m,f,h,_⟩ := p
  obtain ⟨n,g,k,t⟩ := q
  refine ⟨m+n,fun w => f (w ∘ firstBlock m n) * g (w ∘ lastBlock m n),?_,
    fun l a => by simp [comp_def,t l a]⟩
  rw [← (σ.iid_append m n).mean,prod_expect]
  simp only [append_first,append_last,Int.cast_mul,ProbDist.expect_const_mul,k,
    ProbDist.expect_mul_const,h]

theorem Score.const (z : ℤ) : Score σ False z :=
  ⟨0,fun _ => z,ProbDist.expect_const _ _,False.elim⟩

theorem Score.zero : Score σ b 0 :=
  ⟨0,fun _ => 0,by simp [ProbDist.expect_const],fun _ _ => rfl⟩

open Classical in
theorem letter (σ : Law E) (i : E) {m : ℕ} (j : Fin m) :
    (σ.iid m).p.expect (fun w => ((if w j = i then 1 else 0 : ℤ) : ℝ)) = σ.p i := by
  have e := (σ.iid_at m j) i
  simpa [mass,ProbDist.expect,mul_ite] using e

theorem score (h : x ∈ sourceRing σ) : Score σ False x := by
  classical
  unfold sourceRing at h
  induction h using Subring.closure_induction with
  | mem t p =>
    obtain ⟨i,rfl⟩ := p
    exact ⟨1,fun w => if w 0 = i then 1 else 0,letter σ i _,False.elim⟩
  | zero => exact .zero
  | one => simpa using Score.const (σ := σ) 1
  | add _ _ _ _ a b => exact a.add b
  | neg _ _ a => simpa using (Score.const (-1)).mul a
  | mul _ _ _ _ a b => exact a.mul b

theorem Score.pad (h : Score σ b x) :
    ∀ᶠ n : ℕ in atTop, ∃ f : (Fin n → E) → ℤ, (σ.iid n).p.expect (fun w => (f w : ℝ)) = x ∧
      (b → ∀ a, f (fun _ => a) = 0) := by
  obtain ⟨m,f,e,t⟩ := h
  refine (eventually_ge_atTop m).mono fun n l => ?_
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le l
  refine ⟨fun w => f (w ∘ firstBlock m k),?_,fun h a => t h a⟩
  rw [← (σ.iid_append m k).mean,prod_expect]
  simp only [append_first,ProbDist.expect_const,e]

theorem pair_score {i j : E} (a : i ≠ j) : Score σ True (σ.p i * σ.p j) := by
  classical
  let f (i : E) (w : Fin 1 → E) : ℤ := if w 0 = i then 1 else 0
  refine ⟨1+1,fun w => f i (w ∘ firstBlock 1 1) * f j (w ∘ lastBlock 1 1),?_,?_⟩
  · rw [← (σ.iid_append 1 1).mean,prod_expect]
    simp only [append_first,append_last,Int.cast_mul,ProbDist.expect_const_mul,
      ProbDist.expect_mul_const]
    exact congrArg₂ (· * ·) (letter σ i _) (letter σ j _)
  intro _ z
  by_cases c : z = i <;> simp [f,c,a]

theorem Mixed.score_one (h : Mixed σ) : Score σ True 1 := by
  have t := (Ideal.eq_top_iff_one _).mp h
  change Score σ True (1 : sourceRing σ).val
  refine Submodule.span_induction (p := fun z _ => Score σ True z.val) ?_ .zero
    (fun _ _ _ _ a b => a.add b) (fun z _ _ a => (score z.property).mul a) t
  rintro _ ⟨i,j,u,rfl⟩
  exact pair_score u

end Rati.Condensation.Law.Marginal.Arithmetic

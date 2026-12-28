/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.WordScores
import Rati.Condensation.RefreshLaw

/-!
# Signed integer scores at a fixed inspection order

Strip away nonnegativity and the upper bound of one. Keep exactly
the conditional mean equations. Independent products and arbitrary
integer linear combinations preserve these equations.
-/

noncomputable section
namespace Rati.Condensation.Law.Marginal.Arithmetic
open Finset Function Rati.Learning

open Sampling BitPoly Filter
variable {E I : Type} [Fintype E] {σ : Law E} {x y : ℝ} {m n r : ℕ}
    {f g : (Fin m → E) → ℤ}

def Realizes (σ : Law E) (r : ℕ) (x : ℝ) (f : (Fin m → E) → ℤ) :=
  OrthogonalBelow σ (r+1) (fun w => (f w : ℝ) - x)

def Signed (σ : Law E) (r : ℕ) (x : ℝ) :=
  ∃ (n : ℕ) (f : (Fin n → E) → ℤ), Realizes σ r x f

theorem Realizes.mean (h : Realizes σ r x f) : value σ.p f = x := by
  have a := h (s := ∅) (by simp) (fun _ => 1) (by intro _ _ _; rfl)
  simpa only [mul_one,ProbDist.expect_sub,ProbDist.expect_const,sub_eq_zero,value_source] using a

theorem realizes_zero (a : value σ.p f = x) : Realizes σ 0 x f := by
  intro A g v u
  have b : A = ∅ := Finset.card_eq_zero.mp (by omega)
  subst A
  obtain ⟨w⟩ := (σ.iid m).nonempty
  have h : v = fun _ => v w := funext fun _ => u (by simp)
  rw [h,ProbDist.expect_mul_const,ProbDist.expect_sub,ProbDist.expect_const,← value_source,a,
    sub_self,zero_mul]

theorem signed_zero (h : x ∈ sourceRing σ) : Signed σ 0 x := by
  obtain ⟨n,f,a,_⟩ := score h
  exact ⟨n,f,realizes_zero a⟩

theorem signed_of_event (h : σ.IsolatedEvent n r x) : Signed σ r x := by
  obtain ⟨g,e⟩ := h
  refine ⟨n,fun w => if g w then 1 else 0,below_succ.mpr ?_⟩
  simpa only [Int.cast_ite,Int.cast_one,Int.cast_zero] using e

theorem Realizes.const (σ : Law E) (m r : ℕ) (a : ℤ) :
    Realizes σ r a (fun _ : Fin m → E => a) := by
  simp only [Realizes,sub_self]
  exact .zero

theorem Realizes.sub (a : Realizes σ r x f) (b : Realizes σ r y g) :
    Realizes σ r (x-y) (fun w => f w - g w) := by
  unfold Realizes at *
  convert a.sub b using 1
  funext w
  rw [Int.cast_sub]
  ring

theorem Realizes.scale (a : Realizes σ r x f) (c : ℤ) :
    Realizes σ r (c * x) (fun w => c * f w) := by
  unfold Realizes at *
  simpa only [Int.cast_mul,mul_sub] using a.scale c

theorem Realizes.add (a : Realizes σ r x f) (b : Realizes σ r y g) :
    Realizes σ r (x+y) (fun w => f w + g w) := by
  simpa using a.sub (b.scale (-1))

theorem Realizes.sum {s : Finset I} {q : I → ℝ} {f : I → (Fin m → E) → ℤ}
    (h : ∀ i ∈ s, Realizes σ r (q i) (f i)) :
    Realizes σ r (∑ i ∈ s, q i) (fun w => ∑ i ∈ s, f i w) := by
  unfold Realizes at *
  simpa only [Int.cast_sum,sum_sub_distrib] using
    OrthogonalBelow.sum (s := s) (U := fun i w => (f i w : ℝ) - q i) h

theorem Realizes.view (a : Realizes σ r x f) (j : Fin m ↪ Fin n) :
    Realizes σ r x (fun w => f (w ∘ j)) :=
  Table.on_subword a j

theorem Signed.eventually (a : Signed σ r x) :
    ∀ᶠ n : ℕ in atTop, ∃ f : (Fin n → E) → ℤ, Realizes σ r x f := by
  obtain ⟨m,f,b⟩ := a
  exact (eventually_ge_atTop m).mono fun _ k => ⟨_,b.view (Fin.castLEEmb k)⟩

end Rati.Condensation.Law.Marginal.Arithmetic

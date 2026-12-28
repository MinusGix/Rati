/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.EmpiricalScores

/-!
# Nonnegative counts at all large denominators

Use the strictly positive table for the quotient. The signed
table of total one handles the bounded remainder. Both parts
preserve every inspected mean exactly.
-/

noncomputable section
namespace Rati.Condensation.Law.Marginal.Arithmetic.Sampling
open Finset Function Rati.Learning

open Filter
variable {E D : Type} [Fintype E] [Fintype D] {σ : Law E} {κ : Law D}
    {n m r N M : ℕ} {f : D → (Fin n → E) → ℤ} {g : D → (Fin n → E) → ℤ}

theorem Counts.extend (h : Counts σ κ r N f) (l : n ≤ m) :
    Counts σ κ r N (fun d w => f d (w ∘ Fin.castLE l)) :=
  ⟨fun _ => h.total _,fun d => (h.mean d).view (Fin.castLEEmb l)⟩

theorem Counts.linear (u : Counts σ κ r N f) (v : Counts σ κ r M g) (a b : ℕ) :
    Counts σ κ r (a*N + b*M) (fun d w => a * f d w + b * g d w) := by
  constructor
  · intro w
    rw [sum_add_distrib,← mul_sum,← mul_sum,u.total,v.total]
    push_cast
    rfl
  intro d
  have z := ((u.mean d).scale a).add ((v.mean d).scale b)
  simpa only [Nat.cast_add,Nat.cast_mul,Int.cast_natCast,add_mul,mul_assoc] using z

private theorem large_quotient {a b : ℕ} {x y : ℤ}
    (p : 0 < x) (u : -y ≤ (b : ℤ)) (l : 0 < a) (v : a * (a * b) ≤ N) :
    0 ≤ (N/a : ℕ) * x + (N%a : ℕ) * y := by
  have d : ((a:ℤ) * b) ≤ (N/a : ℕ) := by
    exact_mod_cast (Nat.le_div_iff_mul_le l).mpr (by rw [mul_comm]; exact v)
  have e : ((N%a : ℕ) : ℤ) ≤ a := by exact_mod_cast (Nat.mod_lt N l).le
  have t := mul_le_mul_of_nonneg_left u (Int.natCast_nonneg (N%a))
  have w := mul_le_mul_of_nonneg_right e (Int.natCast_nonneg b)
  have h := mul_le_mul_of_nonneg_left (show 1 ≤ x by omega) (Int.natCast_nonneg (N/a))
  linarith only [d,t,w,h]

theorem Counts.denominators (u : Counts σ κ r M f) (v : Counts σ κ r 1 g)
    (p : 0 < M) (h : ∀ d w, 0 < f d w) :
    ∀ᶠ N : ℕ in atTop, ∃ z : D → (Fin n → E) → ℤ, Counts σ κ r N z ∧ ∀ d w, 0 ≤ z d w := by
  obtain ⟨B,a⟩ := Finite.bddAbove_range (fun t : D × (Fin n → E) => (-g t.1 t.2).toNat)
  filter_upwards [eventually_ge_atTop (M*(M*B))] with N l
  have c := u.linear v (N/M) (N%M)
  rw [mul_one,mul_comm (N/M),Nat.div_add_mod] at c
  refine ⟨_,c,fun d w => large_quotient (h d w) ?_ p l⟩
  have e : (-g d w).toNat ≤ B := a (Set.mem_range_self (d,w))
  omega

theorem large_counts (s : ∀ d, Signed σ r (κ.p d)) (a : ∀ d, Positive σ (κ.p d)) :
    ∃ n : ℕ, ∀ᶠ N : ℕ in atTop, ∃ z : D → (Fin n → E) → ℤ,
      Counts σ κ r N z ∧ ∀ d w, 0 ≤ z d w := by
  obtain ⟨n,M,f,p,u,h⟩ := positive_counts s a
  obtain ⟨m,g,v⟩ := normalize s
  exact ⟨max n m,(u.extend (le_max_left n m)).denominators (v.extend (le_max_right n m)) p
    (fun d _ => h d _)⟩

end Rati.Condensation.Law.Marginal.Arithmetic.Sampling

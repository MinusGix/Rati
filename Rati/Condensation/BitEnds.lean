/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.BitContact
import Rati.Condensation.BitEvent

/-!
# Any nontrivial repeatable row forces the endpoint tests
-/

noncomputable section
namespace Rati.Condensation.TwoReader.Experiment
open Real Set Rati.Learning Law

open Function Polynomial BitPoly
variable {E X D : Type} [Fintype E] [Fintype D] {μ : Law E} {σ : Law Bool}
    {x : Bool → E → X} {j : E → Bool} {K : Channel E D ℝ}
    {Q R : ℤ[X]} {n r : ℕ} {q : ℝ}

theorem event_contact (h : σ.IsolatedEvent n r q) :
    ∃ F : ℤ[X], Contact (σ.p true) q (r + 1) F ∧
      (eval 0 F = 0 ∨ eval 0 F = 1) ∧ (eval 1 F = 0 ∨ eval 1 F = 1) := by
  obtain ⟨f,g⟩ := h
  have a := g.event_dvd (bit_line (algebraMap ℤ ℝ) σ true)
  rw [Bool.not_true,weight_eq] at a
  exact ⟨_,a,endpoints f⟩

theorem ExactCode.endpoint_bound (h : ExactCode μ x K n r 0) (l : 0 < n) (k : 1 ≤ r)
    (u : μ.Push σ j) (read : ∀ i, FactorsThrough j (x i)) (common : info μ x = μ.H j)
    (i : Irreducible Q) (z : aeval (σ.p true) Q = 0)
    {e : E} {d : D} (v : K e d ∈ Ioo (0 : ℝ) 1)
    (p : Irreducible R) (b : aeval (K e d) R = 0) :
    ends Q ^ r ≤ ends R := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero l.ne'
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show r ≠ 0 by omega)
  obtain ⟨_,a,s,t⟩ := event_contact (h.row_event u read common e d)
  exact a.ends_bound i z p b v s t

theorem FreeOrders.event (h : FreeOrders (ExactCode μ x K))
    (u : μ.Push σ j) (read : ∀ i, FactorsThrough j (x i)) (common : info μ x = μ.H j)
    (e : E) (d : D) (r : ℕ) : ∃ n, σ.IsolatedEvent n r (K e d) := by
  obtain ⟨n,k,l,b,a⟩ := h r
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero l.ne'
  exact ⟨m,(a.mono le_rfl (Nat.succ_le_of_lt b)).row_event u read common e d⟩

/-- Unless one full letter is free, any experiment working at arbitrarily
high orders forces algebraicity and both unit endpoint conditions. -/
theorem FreeOrders.endpoints (h : FreeOrders (ExactCode μ x K))
    (u : μ.Push σ j) (read : ∀ i, FactorsThrough j (x i)) (common : info μ x = μ.H j)
    (no : ¬ ExactCode μ x K 1 1 0) :
    ∃ Q : ℤ[X], Irreducible Q ∧ aeval (σ.p true) Q = 0 ∧
      IsUnit (eval 0 Q) ∧ IsUnit (eval 1 Q) := by
  obtain ⟨n,a⟩ := h.one
  obtain ⟨e,d,v⟩ := a.split (Nat.succ_pos _) le_rfl no
  obtain ⟨_,g⟩ := h.event u read common e d 1
  obtain ⟨F,_,c,_,y⟩ := g.nonconstant (bit_line (algebraMap ℤ ℝ) σ true) v
  have t := pow_sub_one_dvd_derivative_of_pow_dvd y
  rw [Nat.add_sub_cancel,pow_one,map_sub,derivative_C,sub_zero,derivative_map] at t
  have p : IsAlgebraic ℤ (σ.p true) := ⟨derivative F,derivative_ne_zero.mpr c,by
    rw [aeval_def,eval₂_eq_eval_map]
    exact dvd_iff_isRoot.mp t⟩
  obtain ⟨Q,i,z⟩ := irreducible_root p
  obtain ⟨_,w,_⟩ := event_contact g
  obtain ⟨R,b,l⟩ := irreducible_root (w.alg (by decide) p)
  obtain ⟨m,_,o,k,f⟩ := h (ends R)
  have x := (f.mono le_rfl (Nat.succ_le_of_lt k)).endpoint_bound o (Nat.succ_pos _)
    u read common i z v b l
  exact ⟨Q,i,z,units_of_bounds i z (bit_inside _ _) (x.trans (Nat.le_succ _))⟩

end Rati.Condensation.TwoReader.Experiment

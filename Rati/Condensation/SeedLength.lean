/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.RadicalRate

/-!
# Which tags have exact seeds of optimal order?

For a common bit with a rational power, arbitrarily high free orders
are equivalent to a short seed at every length and order.
-/

noncomputable section
namespace Rati.Condensation.TwoReader.Experiment
open Real Set Rati.Learning Law

open Function Marginal BitPoly
variable {D J : Type} [Fintype D] [Fintype J] {κ : Law D} {σ : Law Bool} {μ : Law J}
    {a b d : ℕ}

theorem short_of_subsingleton [Subsingleton D] : ShortSeeds μ κ := by
  obtain ⟨x⟩ := κ.nonempty
  refine ⟨1,one_pos,fun {n r} p l =>
    ⟨0,by simpa using (Nat.cast_nonneg r).trans (le_inspectionSize p l),fun _ _ => x,?_⟩⟩
  intro A e g v B b f w
  have t : (κ.iid n).p.expect g = g (fun _ => x) := by
    have z : g = fun _ => g (fun _ => x) := funext fun i => congrArg g (Subsingleton.elim _ _)
    exact (congrArg (κ.iid n).p.expect z).trans (ProbDist.expect_const _ _)
  simp only [t,sub_self,zero_mul,ProbDist.expect_const]

theorem short_of_full_tag (h : ExactCode μ (fun _ => id) (withTag μ id κ) 1 1 0) :
    ShortSeeds μ κ := by
  have a := (full_tag μ _ _ _ zero_lt_one).mp h
  rw [both_objective, zero_add] at a
  have u := (κ.H_eq_iff (f := fun _ => ()) (g := id) (fun _ _ _ => rfl)).mp
    ((κ.H_const ()).trans ((κ.H_nonneg id).antisymm a))
  have : Subsingleton D := ⟨fun x y => u (a := x) (b := y) rfl⟩
  exact short_of_subsingleton

theorem half_tag_values (o : Odd b) (h : σ.p true ^ (b * 2 ^ a) = 1 / 2)
    (u : FreeOrders (ExactCode σ (fun _ => id) (withTag σ id κ))) :
    ∀ d, Value (σ.p true ^ b) (κ.p d) := by
  intro d
  refine reduce_odd (Nat.mul_pos o.pos (by positivity)) h (dvd_mul_right _ _)
    (Nat.coprime_two_right.mpr o) (fun r => ?_)
  obtain ⟨n,k,l,v,g⟩ := u r
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero l.ne'
  obtain ⟨P,c,_⟩ := event_contact ((tag_iff.mp
    (g.mono le_rfl (Nat.succ_le_of_lt v))).isolated d)
  exact ⟨P,c⟩

theorem half_short_iff (o : Odd b) (h : σ.p true ^ (b * 2 ^ a) = 1 / 2) :
    ShortSeeds σ κ ↔ ∀ d, Value (σ.p true ^ b) (κ.p d) := by
  refine ⟨fun s => half_tag_values o h (short_fraction s).orders, fun w => ?_⟩
  obtain ⟨τ,f,g,e⟩ := power_draw σ o.pos
  rw [pow_mul,← e] at h
  rw [← e] at w
  exact radical_short h g o.pos w

/-- Even a sparse sequence of successes forces the short-seed bound
with both sets of positions inspected independently. -/
theorem rational_power_short_iff (l : 0 < d) {q : ℚ} (h : σ.p true ^ d = q) :
    ShortSeeds σ κ ↔ FreeOrders (ExactCode σ (fun _ => id) (withTag σ id κ)) := by
  refine ⟨fun v => (short_fraction v).orders, fun s => ?_⟩
  by_cases w : ExactCode σ (fun _ => id) (withTag σ id κ) 1 1 0
  · exact short_of_full_tag w
  have v := s.half σ.push_id (fun _ _ _ e => e) (both_info σ) w l h
  obtain ⟨a,b,o,v⟩ := half_exponent v
  exact (half_short_iff o v).mpr (half_tag_values o v s)

/-- Sharp up to constants depending on the two laws. The necessity
statement makes no demands on correlations with the input. -/
theorem sharp_seed_length [Nontrivial D] (l : 0 < d) {q : ℚ} (h : σ.p true ^ d = q)
    (v : FreeOrders (ExactCode σ (fun _ => id) (withTag σ id κ))) :
    ∃ c A : ℝ, 0 < c ∧ 0 < A ∧ ∀ {n r : ℕ}, 2 ≤ r → r ≤ n →
      (∀ {m : ℕ} {f : (Fin m → Bool) → Fin n → D}, Tuples (σ.iid m) f κ id r →
        c * inspectionSize n r ≤ m) ∧
      (∃ m : ℕ, (m : ℝ) ≤ A * inspectionSize n r ∧
        ∃ f : (Fin m → Bool) → Fin n → D, SeparateTuples σ κ r r f) := by
  obtain ⟨c,x,u⟩ := seed_lower κ σ
  obtain ⟨A,y,t⟩ := (rational_power_short_iff l h).mpr v
  exact ⟨c,A,x,y,fun {_ _} p a => ⟨fun {_ _} => u p a, t (by omega) a⟩⟩

end Rati.Condensation.TwoReader.Experiment

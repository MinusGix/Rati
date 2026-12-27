/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.TagDenominator

/-!
# Copying the bias of a shared bit

A second coordinate supplies a fresh sample when just one
position is inspected. With a rational nonuniform bit even
pair inspection rules out an exact zero-price code.
-/

noncomputable section
namespace Rati.Condensation.TwoReader.Experiment
open Real Set Rati.Learning Law

open Function Marginal
variable {E : Type} [Fintype E] {n r : ℕ}

private theorem two_draws {i j : Fin n} (μ : Law E) (e : j ≠ i) :
    (μ.iid n).Push (μ.prod μ) (fun w => (w i,w j)) := by
  let k : Fin 2 → Fin n := ![i,j]
  have t : Injective k := by
    intro x y
    fin_cases x <;> fin_cases y <;> simp [k,e,Ne.symm e]
  intro w
  let v : Fin 2 → E := ![w.1,w.2]
  have h (z : Fin n → E) : (z i,z j) = w ↔ view k z = v := by
    rw [Prod.ext_iff,funext_iff,Fin.forall_fin_two]
    simp [view,k,v]
  refine (mass_congr h).trans ((tensor_view (fun _ => μ) t v).trans ?_)
  change (μ.iid 2).p v = _
  simp [iid_apply,Fin.prod_univ_two,v,Law.prod_apply]

theorem Supplies.one (μ : Law E) (l : 2 ≤ n) : Supplies μ μ n 1 := by
  let _ := Fin.nontrivial_iff_two_le.mpr l
  choose j e using fun i : Fin n => exists_ne i
  refine ⟨fun w i => w (j i),fun {k} {p} _ a b => ?_⟩
  interval_cases k
  · have q {G : Type} [Fintype G] (ν : Law G) (f : G → Fin 0 → E × E) :
        ν.mass f b = 1 := by
      rw [mass,← ν.p.sum_eq_one]
      exact Finset.sum_congr rfl fun _ _ => ite_eq_left (Subsingleton.elim _ _)
    rw [q,q]
  have h : (μ.iid n).Push (μ.prod μ) (fun w => (w (p 0),w (j (p 0)))) :=
    two_draws μ (e _)
  refine (mass_congr (y := fun w => (w (p 0),w (j (p 0)))) (b := b 0)
    (fun w => ?_)).trans ((h _).trans ?_)
  · simp [view,funext_iff]
  rw [← (μ.prod μ).iid_at 1 0 (b 0)]
  exact mass_congr fun w => by simp [word,funext_iff]

theorem bit_weights {σ : Law Bool} {a b : ℕ} {u : Bool}
    (i : 1 < b) (o : Nat.Coprime b a) (p : σ.p u = b / (a + b : ℝ)) :
    ∃ W : Bool → ℕ, (∀ x, (W x : ℝ) = ↑(a+b) * σ.p x) ∧ Nat.Coprime b (W (!u)) ∧
      (∀ x, x ≠ !u → b ∣ W x) ∧ (b : ℝ) = ↑(a+b) * σ.p u := by
  let W := fun t => if t = u then b else a
  have j : (b:ℝ) = (↑(a+b) : ℝ) * σ.p u := by
    rw [p,Nat.cast_add,mul_div_cancel₀ _ (by positivity)]
  have t : σ.p u + σ.p (!u) = 1 := by
    have c := σ.p.sum_eq_one
    cases u <;> simpa [Fintype.sum_bool,add_comm] using c
  have m (x) : (W x : ℝ) = (↑(a+b) : ℝ) * σ.p x := by
    rcases eq_or_ne x u with e|e
    · simpa only [e,W,ite_true] using j
    have k : x = !u := by cases x <;> cases u <;> simp at e ⊢
    rw [show W x = a from ite_eq_right e,k,Nat.cast_add]
    have z := congrArg ((↑(a+b) : ℝ) * ·) t
    rw [mul_add,mul_one,← j,Nat.cast_add] at z
    linarith only [z]
  have c : Nat.Coprime b (W (!u)) := by simpa [W] using o
  have v (x) (e : x ≠ !u) : b ∣ W x := by
    have q : x = u := by cases u <;> cases x <;> simp at e ⊢
    simp [W,q]
  exact ⟨W,m,c,v,j⟩

theorem biased_copy_iff {σ : Law Bool} {a b : ℕ} {u : Bool}
    (i : 1 < b) (o : Nat.Coprime b a)
    (p : σ.p u = b / (a + b : ℝ)) (l : 2 ≤ n) :
    ExactCode σ (fun _ => id) (withTag σ id σ) n r 0 ↔ r ≤ 1 := by
  rw [tag_iff]
  refine ⟨fun h => ?_,fun k => ?_⟩
  · obtain ⟨W,m,c,v,j⟩ := bit_weights i o p
    rcases h.residue (by omega) m c v j with d|d
    · apply (Nat.pow_le_pow_iff_right i).mp
      rw [pow_one]
      exact Nat.le_of_dvd (by omega) d
    by_cases z : r = 0
    · omega
    rw [Nat.add_sub_cancel] at d
    exact ((o.eq_one_of_dvd ((dvd_pow_self b z).trans d)).symm.not_lt i).elim
  obtain ⟨w,c⟩ := Supplies.one σ l
  exact ⟨w,fun _ _ e a => c e (a.trans k)⟩

end Rati.Condensation.TwoReader.Experiment

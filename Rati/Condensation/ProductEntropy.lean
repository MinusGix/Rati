/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.IndependentSeed
import Rati.Condensation.Correspondence

/-!
# Conditioning a record on an independent coordinate

Reveal an independent seed to one reader. The other reader's conditional
entropy, compared with its average for fixed seeds, increases by at least
the information the seed carries about the record.
-/

noncomputable section
namespace Rati.Condensation.Law

variable {E K S X : Type} [Fintype E] [Fintype K] (μ : Law E) (ν : Law K)
  (s : E × K → S)

theorem prod_fst : (μ.prod ν).Push μ Prod.fst := by
  intro e
  rw [mass, Fintype.sum_prod_type, Finset.sum_eq_single e]
  · simp [prod_apply, ← Finset.mul_sum, ν.p.sum_eq_one]
  · exact fun v _ ne => by simp [ne]
  · simp

theorem prod_snd : (μ.prod ν).Push ν Prod.snd := by
  intro k
  rw [mass, Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single k]
  · simp [prod_apply, ← Finset.sum_mul, μ.p.sum_eq_one]
  · exact fun v _ ne => by simp [ne]
  · simp

private theorem pair_mass (a : S) (k : K) :
    (μ.prod ν).mass (fun w => (s w, w.2)) (a, k) =
      μ.mass (fun e => s (e, k)) a * ν.p k := by
  rw [mass, Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single k]
  · rw [mass, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro e _
    by_cases h : s (e, k) = a <;> simp [h, prod_apply]
  · exact fun v _ ne => by simp [ne]
  · simp

theorem prod_given_snd :
    (μ.prod ν).given s Prod.snd = ∑ k, ν.p k * μ.H (fun e => s (e, k)) := by
  rw [given, H, H, ← Finset.sum_sub_distrib, Fintype.sum_prod_type, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  rw [H, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e _
  rw [prod_apply, pair_mass, prod_snd μ ν]
  dsimp only
  rw [Real.log_mul (μ.mass_pos _ _).ne' (ν.pos _).ne']
  ring

theorem prod_given_pair (x : E → X) :
    (μ.prod ν).given s (fun w => (x w.1, w.2)) =
      ∑ k, ν.p k * μ.given (fun e => s (e, k)) x := by
  have re : (μ.prod ν).H (fun w => (s w, x w.1, w.2)) =
      (μ.prod ν).H (fun w => ((s w, x w.1), w.2)) := by
    apply H_congr
    simp [and_assoc]
  simp only [given, mul_sub, Finset.sum_sub_distrib]
  rw [re, ← prod_given_snd μ ν (fun w => (s w, x w.1)), ← prod_given_snd μ ν (fun w => x w.1)]
  unfold given
  ring

/-- Conditioning on the seed saves at least as much entropy for the
other reader as it saves for an observer who has no report. -/
theorem prod_given_le (x : E → X) :
    (μ.prod ν).H s - (μ.prod ν).given s Prod.snd +
      (μ.prod ν).given s (fun w => (x w.1, w.2)) ≤ (μ.prod ν).given s (x ∘ Prod.fst) := by
  let ρ := μ.prod ν
  let y := x ∘ (Prod.fst : E × K → E)
  have id : ρ.given y Prod.snd = ρ.H y := by
    rw [prod_given_snd, (prod_fst μ ν).H x]
    simp [y, ← Finset.sum_mul, ν.p.sum_eq_one]
  have sm := (ρ.submodular_iff (f := fun w => (s w, x w.1)) (g := fun w => (s w, w.2))
    (z := s) (fun _ _ h => congrArg Prod.fst h) (fun _ _ h => congrArg Prod.fst h)).1
  have read := ρ.H_mono (f := fun w => (s w, x w.1, w.2))
    (g := fun w => ((s w, x w.1), s w, w.2))
    (fun _ _ h => congrArg (fun a => (a.1.1, a.1.2, a.2.2)) h)
  unfold given at id ⊢
  simp only [ρ, y, Function.comp_apply] at id sm read ⊢
  linarith only [id, sm, read]

/-- In the equality case each section has the same law of the record. -/
theorem prod_H_of_given_eq (eq : (μ.prod ν).given s Prod.snd = (μ.prod ν).H s) (k : K) :
    μ.H (fun e => s (e, k)) = (μ.prod ν).H s := by
  let ρ := μ.prod ν
  have independent : ρ.Independent s Prod.snd (fun _ => ()) := by
    apply (ρ.submodular_iff (fun _ _ _ => rfl) (fun _ _ _ => rfl)).2.mp
    rw [H_const, add_zero, ← sub_eq_iff_eq_add]
    exact eq
  classical
  let letters := Finset.univ.image s
  have mass_one : ρ.mass (fun _ => ()) () = 1 := by simp [mass, ρ.p.sum_eq_one]
  rw [H, ← μ.group_on _ letters (fun e => Finset.mem_image_of_mem s (Finset.mem_univ (e, k)))
    (fun a => -Real.log (μ.mass (fun e => s (e, k)) a)),
    H, ← ρ.group s (fun a => -Real.log (ρ.mass s a))]
  apply Finset.sum_congr rfl
  intro a ha
  obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp ha
  have h := independent w (w.1, k) rfl
  rw [pair_mass, prod_snd μ ν, mass_one, mul_one] at h
  rw [mul_right_cancel₀ (ν.pos k).ne' h]

end Rati.Condensation.Law

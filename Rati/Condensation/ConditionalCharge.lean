/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.Correspondence

/-!
# Linear upper bounds on conditional entropy

Charge each observation its conditional surprise under a reference law.
The expected charge bounds conditional entropy under any reweighting of
the support, with equality at the reference law.
-/

noncomputable section
namespace Rati.Condensation.Law
open Real Rati.Learning

variable {E F S X : Type} [Fintype E] [Fintype F] (μ : Law E)

/-- Conditional surprise under the reference law. -/
def charge (s : E → S) (x : E → X) (e : E) :=
  log (μ.mass x (x e)) - log (μ.mass (fun w => (s w, x w)) (s e, x e))

theorem expect_charge (s : E → S) (x : E → X) : μ.p.expect (μ.charge s x) = μ.given s x := by
  rw [given, H, H, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro e _
  unfold charge
  ring

/-- Swap the order in the chain rule. -/
theorem given_swap (s : E → S) (x : E → X) :
    μ.given s x - μ.H s = μ.given x s - μ.H x := by
  have h : μ.H (fun w => (s w,x w)) = μ.H (fun w => (x w,s w)) :=
    μ.H_congr (by simp [and_comm])
  rw [given, given, h]
  ring

private theorem log_estimate {a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : 0 < c) (hd : 0 < d) (support : 0 < a → 0 < b) :
    a * (log b - log a) ≤ a * (log d - log c) + (b*c/d - a) := by
  rcases ha.eq_or_lt with h | h
  · rw [← h]
    simpa using div_nonneg (mul_nonneg hb hc.le) hd.le
  have bpos := support h
  have le := sub_le_mul_log_div h.le (div_pos (mul_pos bpos hc) hd).le
    (fun _ => (div_pos (mul_pos bpos hc) hd).ne')
  rw [log_div h.ne' (div_pos (mul_pos bpos hc) hd).ne', log_div (mul_pos bpos hc).ne' hd.ne',
    log_mul bpos.ne' hc.ne'] at le
  linarith only [le]

theorem given_le_charge (ρ : Law F) (e : F → E) (s : E → S) (x : E → X) :
    ρ.given (s ∘ e) (x ∘ e) ≤ ρ.p.expect (μ.charge s x ∘ e) := by
  classical
  let : DecidableEq (S × X) := Classical.typeDecidableEq _
  let pair := fun w => (s w, x w)
  let A := Finset.univ.image pair
  let B := Finset.univ.image x
  have covers (w : F) : (pair ∘ e) w ∈ A := Finset.mem_image_of_mem pair (Finset.mem_univ _)
  have incl (w : F) : (x ∘ e) w ∈ B := Finset.mem_image_of_mem x (Finset.mem_univ _)
  have total : ∑ z ∈ A, ρ.mass (pair ∘ e) z = 1 := by
    simpa [ρ.p.sum_eq_one] using ρ.group_on _ _ covers (fun _ => 1)
  have weighted : ∑ z ∈ A, ρ.mass (x ∘ e) z.2 * μ.mass pair z / μ.mass x z.2 = 1 := by
    let ratio := fun a => ρ.mass (x ∘ e) a / μ.mass x a
    calc
      _ = ∑ z ∈ A, μ.mass pair z * ratio z.2 := by
        apply Finset.sum_congr rfl
        intro z _
        unfold ratio
        ring
      _ = ∑ w, μ.p w * ratio (x w) := μ.group pair (fun z => ratio z.2)
      _ = ∑ a ∈ B, μ.mass x a * ratio a := (μ.group x ratio).symm
      _ = ∑ a ∈ B, ρ.mass (x ∘ e) a := by
        apply Finset.sum_congr rfl
        intro a ha
        obtain ⟨w,_,rfl⟩ := Finset.mem_image.mp ha
        exact mul_div_cancel₀ _ (μ.mass_pos x w).ne'
      _ = 1 := by simpa [ρ.p.sum_eq_one] using ρ.group_on _ _ incl (fun _ => 1)
  rw [← ρ.expect_charge, ProbDist.expect, ProbDist.expect]
  let cost := fun (z : S × X) => log (μ.mass x z.2) - log (μ.mass pair z)
  let own := fun (z : S × X) => log (ρ.mass (x ∘ e) z.2) - log (ρ.mass (pair ∘ e) z)
  change (∑ w, ρ.p w * own ((pair ∘ e) w)) ≤ ∑ w, ρ.p w * cost ((pair ∘ e) w)
  rw [← ρ.group_on _ _ covers own, ← ρ.group_on _ _ covers cost]
  calc
    _ ≤ ∑ z ∈ A, (ρ.mass (pair ∘ e) z * cost z +
        (ρ.mass (x ∘ e) z.2 * μ.mass pair z / μ.mass x z.2 - ρ.mass (pair ∘ e) z)) := by
      apply Finset.sum_le_sum
      intro z hz
      obtain ⟨w,_,rfl⟩ := Finset.mem_image.mp hz
      apply log_estimate (ρ.mass_nonneg _ _) (ρ.mass_nonneg _ _) (μ.mass_pos pair w)
        (μ.mass_pos x w)
      intro h
      obtain ⟨t,eq⟩ := (ρ.mass_pos_iff _ _).mp h
      exact (ρ.mass_pos_iff _ _).mpr ⟨t, congrArg Prod.snd eq⟩
    _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, weighted, total,
      sub_self, add_zero]

section Mixture

variable {K : Type} [Fintype K] {A : K → Type} [∀ k, Fintype (A k)]
  {w : ProbDist K ℝ} {ν : ∀ k, Law (A k)} {e : ∀ k, A k → E}

/-- Components may have smaller positive supports than the mixture.
Each map e k brings its component back to the common space. -/
def Mixture (w : ProbDist K ℝ) (ν : ∀ k, Law (A k)) (e : ∀ k, A k → E) :=
  ∀ f : E → ℝ, w.expect (fun k => (ν k).p.expect (f ∘ e k)) = μ.p.expect f

variable {μ}

theorem Mixture.given (mix : μ.Mixture w ν e) (s : E → S) (x : E → X) :
    w.expect (fun k => (ν k).given (s ∘ e k) (x ∘ e k)) ≤ μ.given s x := by
  rw [← μ.expect_charge, ← mix]
  exact w.expect_mono fun k => μ.given_le_charge (ν k) (e k) s x

theorem Mixture.mass (mix : μ.Mixture w ν e) (s : E → S) (z : S) :
    w.expect (fun k => (ν k).mass (s ∘ e k) z) = μ.mass s z := by
  classical
  simpa [ProbDist.expect, Function.comp_def, Law.mass, mul_ite] using
    mix (fun i => if s i = z then 1 else 0)

theorem Mixture.difference (mix : μ.Mixture w ν e) (s : E → S) (x : E → X)
    (fixed : ∀ k, (ν k).H (x ∘ e k) = μ.H x) :
    w.expect (fun k => (ν k).given (s ∘ e k) (x ∘ e k) - (ν k).H (s ∘ e k)) ≤
      μ.given s x - μ.H s := by
  simp_rw [given_swap _ (s ∘ _) (x ∘ _), fixed]
  rw [ProbDist.expect_sub, ProbDist.expect_const, μ.given_swap s x]
  exact sub_le_sub (mix.given x s) le_rfl

end Mixture

end Rati.Condensation.Law

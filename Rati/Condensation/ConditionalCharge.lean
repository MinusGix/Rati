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
    a * (log b - log a) ≤ a * (log d - log c) + (b*c/d - a) ∧
    (a * (log b - log a) = a * (log d - log c) + (b*c/d - a) → a = b*c/d) := by
  rcases ha.eq_or_lt with h | h
  · rw [← h]
    simpa using And.intro (div_nonneg (mul_nonneg hb hc.le) hd.le)
      (id : 0 = b*c/d → 0 = b*c/d)
  have bpos := support h
  have q := div_pos (mul_pos bpos hc) hd
  have eq : log (a / (b*c/d)) = log a - (log b + log c - log d) := by
    rw [log_div h.ne' q.ne',log_div (mul_pos bpos hc).ne' hd.ne',log_mul bpos.ne' hc.ne']
  constructor
  · have le := sub_le_mul_log_div h.le q.le (fun _ => q.ne')
    rw [eq] at le
    linarith only [le]
  intro tight
  by_contra ne
  have lt := sub_lt_mul_log_div h.le q.le (fun _ => q.ne') ne
  rw [eq] at lt
  linarith only [lt,tight]

/-- Equality in the conditional surprise bound preserves every conditional
probability at an observation still present. The identity is also valid at
discarded observations, where both sides vanish. -/
theorem given_charge (ρ : Law F) (e : F → E) (s : E → S) (x : E → X) :
    ρ.given (s ∘ e) (x ∘ e) ≤ ρ.p.expect (μ.charge s x ∘ e) ∧
    (ρ.given (s ∘ e) (x ∘ e) = ρ.p.expect (μ.charge s x ∘ e) →
      ∀ w, ρ.mass (fun t => (s (e t),x (e t))) (s w,x w) =
        ρ.mass (x ∘ e) (x w) * μ.mass (fun t => (s t,x t)) (s w,x w) / μ.mass x (x w)) := by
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
  let cost := fun (z : S × X) => log (μ.mass x z.2) - log (μ.mass pair z)
  let own := fun (z : S × X) => log (ρ.mass (x ∘ e) z.2) - log (ρ.mass (pair ∘ e) z)
  let adj := fun z : S × X => ρ.mass (x ∘ e) z.2 * μ.mass pair z / μ.mass x z.2
  let left := fun z => ρ.mass (pair ∘ e) z * own z
  let right := fun z => ρ.mass (pair ∘ e) z * cost z + (adj z - ρ.mass (pair ∘ e) z)
  have terms : ∀ z ∈ A, left z ≤ right z ∧
      (left z = right z → ρ.mass (pair ∘ e) z = adj z) := by
    intro z hz
    obtain ⟨w,_,rfl⟩ := Finset.mem_image.mp hz
    apply log_estimate (ρ.mass_nonneg _ _) (ρ.mass_nonneg _ _) (μ.mass_pos pair w)
      (μ.mass_pos x w)
    intro h
    obtain ⟨t,eq⟩ := (ρ.mass_pos_iff _ _).mp h
    exact (ρ.mass_pos_iff _ _).mpr ⟨t, congrArg Prod.snd eq⟩
  have sum : ρ.p.expect (μ.charge s x ∘ e) = ∑ z ∈ A, right z := by
    change (∑ w, ρ.p w * cost ((pair ∘ e) w)) = _
    rw [← ρ.group_on _ _ covers cost]
    unfold right adj
    rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,weighted,total,sub_self,add_zero]
  have base : ρ.given (s ∘ e) (x ∘ e) = ∑ z ∈ A, left z := by
    rw [← ρ.expect_charge]
    exact (ρ.group_on _ _ covers own).symm
  rw [base,sum]
  have le : ∀ z ∈ A, left z ≤ right z := fun z hz => (terms z hz).1
  refine ⟨Finset.sum_le_sum le,fun eq w => ?_⟩
  have mem : pair w ∈ A := Finset.mem_image_of_mem pair (Finset.mem_univ _)
  exact (terms _ mem).2 ((Finset.sum_eq_sum_iff_of_le le).mp eq _ mem)

theorem given_le_charge (ρ : Law F) (e : F → E) (s : E → S) (x : E → X) :
    ρ.given (s ∘ e) (x ∘ e) ≤ ρ.p.expect (μ.charge s x ∘ e) :=
  (μ.given_charge ρ e s x).1

/-- Equality of distributions on a common alphabet, with possibly
different source spaces and no finiteness requirement on the alphabet. -/
def SameLaw (f : E → X) (ρ : Law F) (g : F → X) : Prop :=
  ∀ x, μ.mass f x = ρ.mass g x

namespace SameLaw

variable {μ} {ρ : Law F} {f : E → X} {g : F → X}

theorem symm (h : μ.SameLaw f ρ g) : ρ.SameLaw g μ f := fun x => (h x).symm

theorem realize (h : μ.SameLaw f ρ g) (w : E) : ∃ v, g v = f w :=
  (ρ.mass_pos_iff _ _).mp ((μ.mass_pos f w).trans_eq (h (f w)))

theorem expect (h : μ.SameLaw f ρ g) (u : X → ℝ) :
    μ.p.expect (u ∘ f) = ρ.p.expect (u ∘ g) := by
  classical
  let A := Finset.univ.image f
  have a (w : E) : f w ∈ A := Finset.mem_image_of_mem f (Finset.mem_univ w)
  have b (v : F) : g v ∈ A := by
    obtain ⟨w,hw⟩ := h.symm.realize v
    rw [← hw]
    exact a w
  rw [ProbDist.expect,ProbDist.expect,Function.comp_def,Function.comp_def,
    ← μ.group_on _ A a u,← ρ.group_on _ A b u]
  exact Finset.sum_congr rfl fun x _ => congrArg (· * u x) (h x)

theorem map {Y : Type} (h : μ.SameLaw f ρ g) (u : X → Y) :
    μ.SameLaw (u ∘ f) ρ (u ∘ g) := by
  classical
  intro y
  simpa [Law.mass,ProbDist.expect,mul_ite] using h.expect (fun x => if u x = y then 1 else 0)

theorem entropy (h : μ.SameLaw f ρ g) : μ.H f = ρ.H g := by
  simp only [H,show ∀ x, μ.mass f x = ρ.mass g x from h]
  exact h.expect (fun x => -log (ρ.mass g x))

end SameLaw

/-- When the conditioning marginal stays fixed, equality of the costs
forces the full joint distribution to stay fixed. -/
theorem sameLaw_of_charge (ρ : Law F) (e : F → E) (s : E → S) (x : E → X)
    (fixed : μ.SameLaw x ρ (x ∘ e))
    (tight : ρ.given (s ∘ e) (x ∘ e) = ρ.p.expect (μ.charge s x ∘ e)) :
    μ.SameLaw (fun w => (s w,x w)) ρ (fun v => (s (e v),x (e v))) := by
  intro z
  let pair := fun w => (s w,x w)
  by_cases hit : ∃ w, pair w = z
  · obtain ⟨w,rfl⟩ := hit
    have eq := (μ.given_charge ρ e s x).2 tight w
    rw [← fixed (x w),mul_comm,mul_div_cancel_right₀ _ (μ.mass_pos x w).ne'] at eq
    exact eq.symm
  have none := not_exists.mp hit
  change μ.mass pair z = ρ.mass (pair ∘ e) z
  simp [mass,none]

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

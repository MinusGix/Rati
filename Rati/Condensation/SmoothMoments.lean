/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.MomentPosterior

/-!
# Passing a posterior through independent copies of a channel

A channel that preserves the prior leaves the likelihood cap
unchanged. Strictly positive transition probabilities remove zeros
in the posterior without reducing the order of independence.
-/

noncomputable section
namespace Rati.Condensation.Law.Local
open Real Set Function Marginal Rati.Learning

variable {E F S : Type} [Fintype E] [Fintype F] {n r : ℕ}
    {μ : Law E} {ν : Law F} {z : F → Fin n → E} {s : F → S} {v : F}
    {p : Fin n → Law E} {P : E → Law E}

def redraw (P : E → Law E) (q : (Fin n → E) → ℝ) (y : Fin n → E) :=
  ∑ x, q x * (tensor (P ∘ x)).p y

theorem redraw_nonneg {q : (Fin n → E) → ℝ} (w : ∀ x, 0 ≤ q x) (y : Fin n → E) :
    0 ≤ redraw P q y :=
  Finset.sum_nonneg fun x _ => mul_nonneg (w _) ((tensor (P ∘ x)).p.nonneg _)

theorem redraw_cap {q : (Fin n → E) → ℝ} {α : ℝ}
    (a : ∀ x, α * q x ≤ (μ.iid n).p x) (h : ∀ y, μ.p.expect (fun x => (P x).p y) = μ.p y)
    (y : Fin n → E) :
    α * redraw P q y ≤ (μ.iid n).p y := by
  rw [redraw,Finset.mul_sum]
  simp_rw [← mul_assoc]
  refine (Finset.sum_le_sum (s := Finset.univ) fun x _ => mul_le_mul_of_nonneg_right
    (a x) ((tensor (P ∘ x)).p.nonneg y)).trans_eq ?_
  exact (μ.iid_factor n (fun i x => (P x).p (y i))).trans
    (Finset.prod_congr rfl fun i _ => h _)

theorem Independent.redraw_tuple (a : Independent ν z s r)
    (d : ∀ i y, ∑ x, post ν z s v i x * (P x).p y = (p i).p y)
    {k : ℕ} {j : Fin k → Fin n} (l : Injective j) (b : k ≤ r) (y : Fin k → E) :
    (∑ x, ν.posterior z s (s v) x * (tensor (P ∘ view j x)).p y) =
      (tensor (p ∘ j)).p y := by
  obtain ⟨G,i,ρ,u,e,t⟩ := ν.slice_at s v
  let g := fun x => (tensor (P ∘ x)).p y
  have m := a.product_tuple l b v
  rw [t] at m
  rw [t]
  refine (ρ.group_on (z ∘ u) Finset.univ (fun _ => Finset.mem_univ _) (g ∘ view j)).trans ?_
  refine (ρ.group_on (view j ∘ z ∘ u) Finset.univ (fun _ => Finset.mem_univ _) g).symm.trans ?_
  have o : ρ.mass (view j ∘ z ∘ u) = ρ.mass ((view j ∘ z) ∘ u) := rfl
  rw [o,m]
  simp only [g,tensor_apply,comp_apply,← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum (fun i x => post ν z s v (j i) x * (P x).p (y i))).symm.trans
    (Finset.prod_congr rfl fun i _ => d _ _)

theorem Independent.redraw_moments (a : Independent ν z s r)
    (d : ∀ i y, ∑ x, post ν z s v i x * (P x).p y = (p i).p y) :
    Agree r (redraw P (ν.posterior z s (s v))) (tensor p).p.prob := by
  intro A l f m
  obtain ⟨j,b,_,g,rfl⟩ := m.enumerate
  let q := ν.posterior z s (s v)
  have h (x : Fin n → E) : (tensor (P ∘ x)).p.expect (g ∘ view j) =
      (tensor (P ∘ view j x)).p.expect g := (tensor_view (P ∘ x) b).expect g
  simp only [redraw,Finset.sum_mul,mul_assoc]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum]
  change (∑ x, q x * (tensor (P ∘ x)).p.expect (g ∘ view j)) = _
  simp_rw [h]
  refine Eq.trans ?_ ((tensor_view p b).expect g).symm
  simp only [ProbDist.expect,Finset.mul_sum,← mul_assoc]
  rw [Finset.sum_comm]
  unfold q
  simp_rw [← Finset.sum_mul,a.redraw_tuple d b l]

open Filter Topology

/-- Replace a letter by an independent sample from the prior
with probability t. -/
def soften (μ : Law E) (t : ℝ) (q : E → ℝ) := fun x => (1-t)*q x + t*μ.p x

def softened (μ : Law E) {t : ℝ} (l : t ∈ Ioo (0 : ℝ) 1) (q : ProbDist E ℝ) : Law E where
  p := {
    prob := soften μ t q.prob
    nonneg := fun x => add_nonneg (mul_nonneg (sub_nonneg.mpr l.2.le) (q.nonneg x))
      (mul_nonneg l.1.le (μ.p.nonneg x))
    sum_eq_one := by
      simp only [soften,Finset.sum_add_distrib,← Finset.mul_sum,q.sum_eq_one,μ.p.sum_eq_one]
      ring }
  pos x := add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr l.2.le) (q.nonneg x))
    (mul_pos l.1 (μ.pos x))

open Classical in
def refresh (μ : Law E) {t : ℝ} (l : t ∈ Ioo (0 : ℝ) 1) (x : E) :=
  softened μ l ⟨fun z => if x = z then 1 else 0,fun _ => by split <;> simp,by simp⟩

theorem refresh_mean (μ : Law E) {t : ℝ} (l : t ∈ Ioo (0 : ℝ) 1) (q : ProbDist E ℝ) (y : E) :
    q.expect (fun x => (refresh μ l x).p y) = (softened μ l q).p y := by
  classical
  simp only [refresh,softened,soften,ProbDist.expect,mul_add,Finset.sum_add_distrib]
  simp [← Finset.sum_mul,q.sum_eq_one,mul_comm]

theorem Independent.closed_moments (a : Independent ν z s r) (h : ν.Push (μ.iid n) z)
    (v : F) {f : (Fin n → E → ℝ) → ℝ} (c : Continuous f)
    (u : ∀ (p : Fin n → Law E) (q : (Fin n → E) → ℝ),
      Agree r q (tensor p).p.prob → (∀ x, 0 ≤ q x) →
      (∀ x, ν.mass s (s v) * q x ≤ (μ.iid n).p x) →
      f (fun i => (p i).p.prob) ≤ -log (ν.mass s (s v))) :
    f (post ν z s v) ≤ -log (ν.mass s (s v)) := by
  let g := fun (t : ℝ) i => soften μ t (post ν z s v i)
  have b : Continuous g := by unfold g soften; fun_prop
  have e : g 0 = post ν z s v := by ext; simp [g,soften]
  rw [← e]
  apply le_of_tendsto ((c.comp b).continuousWithinAt.tendsto
    (s := Ioi (0 : ℝ)) (x := 0))
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with t l
  let p := fun i => softened μ l (atMessage ν (fresh z i) s v)
  have d (i : Fin n) (y : E) : ∑ x, post ν z s v i x * (refresh μ l x).p y = (p i).p y :=
    refresh_mean μ l (atMessage ν (fresh z i) s v) y
  have m (y : E) : μ.p.expect (fun x => (refresh μ l x).p y) = μ.p y := by
    rw [refresh_mean]
    change (1-t)*μ.p y + t*μ.p y = μ.p y
    ring
  exact u p _ (a.redraw_moments d)
    (redraw_nonneg (fun x => ν.posterior_nonneg z x s (s v)))
    (redraw_cap (posterior_cap h s v) m)

end Rati.Condensation.Law.Local

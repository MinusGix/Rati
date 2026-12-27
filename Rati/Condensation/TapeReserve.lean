/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.TapeProjected

/-!
# Correcting the state law at fixed conditional tape marginals

The labels can leave a different reserve at every word. The
projection need not be injective and the state law given a label
may have arbitrary zeros inside a connected component.
-/

noncomputable section
namespace Rati.Condensation.Law.Marginal.Tape
open Real Set Rati.Learning

variable {E F U J : Type} [Fintype E] [Fintype F] [Fintype U]
    {w : Law F} {κ : Law U} {μ : Law E} {z : J → F → U → E} {C M : ℝ}
    {n r : ℕ} {s : Finset (Fin n)} {f : (Fin n → E) → ℝ} {j : Fin n → J}
    {d : J → F → U → E → ℝ}
    {v e : Draw (LabelRow F U n)} {η m R : ℝ} {b : (Fin n → F) → ℝ}

theorem lot_eval (v : Lot U n) (f : (Fin n → U) → ℝ) :
    v.eval (fun q => q.eval f) = ∑ u, lotMass v u * f u := by
  rw [lotMass,combine_test]
  exact v.law.p.expect_congr fun i => ((v.get i).law.group_on (v.get i).get Finset.univ
    (fun _ => Finset.mem_univ _) f).symm

theorem Probes.correction (p : Probes w κ μ z d C) (a : Source w κ μ z)
    (h : Matched w (fun _ => κ) r v) (k : Matched w (fun _ => κ) r e)
    (c : 1 ≤ C) (t : 0 < η)
    (g : ∀ x, |(m * total z j v x - m * total z j e x) / (μ.iid n).p x| ≤
      precision r n C η) :
    ∃ f : (Fin n → F) → (Fin n → U) → ℝ, (∀ y u, |f y u| ≤ η / 2) ∧
      (∀ y, Centered (fun _ => κ) r (f y)) ∧ ∀ x, (w.iid n).p.expect (fun y =>
        (κ.iid n).p.expect (fun u => f y u * pointWeight (μ.iid n) x (project z j y u))) =
          (m * total z j v x - m * total z j e x) / (μ.iid n).p x := by
  have q : Agree r (fun x => m * total z j v x) (fun x => m * total z j e x) := by
    intro s l f u
    simp only [mul_assoc,← Finset.mul_sum,moments h a j l f u,moments k a j l f u]
  have b := zero_lt_one.trans_le (lift_one (r := r) (n := n) c)
  obtain ⟨f,l,u,w⟩ := p.repair a c j (q.sub_centered (μ := μ))
    (div_nonneg (half_pos t).le b.le) g
  rw [div_mul_cancel₀ _ b.ne'] at l
  exact ⟨f,l,u,w⟩

open Classical in
def observes (z : J → F → U → E) (j : Fin n → J) (x : Fin n → E)
    (y : Fin n → F) (u : Fin n → U) : ℝ := if project z j y u = x then 1 else 0

omit [Fintype E] [Fintype F] [Fintype U] in
theorem eval_observes [Finite E] (z : J → F → U → E) (j : Fin n → J) (x : Fin n → E)
    (a : LabelRow F U n) : a.2.eval (observes z j x a.1) = atom z j a x := by
  classical
  exact eval z j x a

def mix (w : Law F) (z : J → F → U → E) (j : Fin n → J)
    (p : (Fin n → F) → (Fin n → U) → ℝ) (x : Fin n → E) :=
  (w.iid n).p.expect (fun y => ∑ u, p y u * observes z j x y u)

theorem base (a : Source w κ μ z) (j : Fin n → J) (x : Fin n → E) :
    mix w z j (fun _ => (κ.iid n).p.prob) x = (μ.iid n).p x := by
  classical
  exact a.mass j x

theorem split {Q : (Fin n → F) → (Fin n → U) → ℝ}
    (h : Share w r m b) (p : m < 1) (o : ∀ y, b y < 1)
    (a : Source w κ μ z) (w' : Probes w κ μ z d C) (c : 1 ≤ C) (t : 0 < η)
    (k : Matched w (fun _ => κ) r v) (l : Matched w (fun _ => κ) r e)
    (q : ∀ y, 0 < b y → Agree r (Q y) (κ.iid n).p.prob)
    (u : ∀ y x, b y * Q y x ≤ (1 - η / 2) * (κ.iid n).p x)
    (i : ∀ x, m * total z j v x = mix w z j (fun y x => b y * Q y x) x)
    (g : ∀ x, |(m * total z j v x - m * total z j e x) / (μ.iid n).p x| ≤
      precision r n C η) :
    ∃ d : Draw (LabelRow F U n), Matched w (fun _ => κ) r d ∧
      d.cost ≤ log ((Fintype.card F : ℝ) ^ n + 1) ∧
      ∀ x, m * total z j e x + (1 - m) * total z j d x = (μ.iid n).p x := by
  classical
  obtain ⟨f,B,H,L⟩ := w'.correction a k l c t g
  let A := fun y x => (κ.iid n).p x - b y * Q y x + (κ.iid n).p x * f y x
  have nn (y x) : 0 ≤ A y x := by
    have r := mul_le_mul_of_nonneg_left (abs_le.mp (B y x)).1 ((κ.iid n).p.nonneg x)
    unfold A
    linarith only [r,u y x]
  obtain ⟨d,w',d',m'⟩ := h.compl.reserve_by (P := fun _ => κ) (sub_pos.mpr p)
    (fun y => sub_pos.mpr (o y)) A nn
    (fun y => reserve_moments (P := fun _ => κ) (H y) (q y) (h.mem y).1)
  refine ⟨d,w',d',fun x => ?_⟩
  have y := m' (observes z j x)
  have m₁ : (1-m) * total z j d x = mix w z j A x := by
    simpa only [total,combine,mix,eval_observes] using y
  have m₂ : mix w z j (fun y u => (κ.iid n).p u * f y u) x =
      m * total z j v x - m * total z j e x := by
    have r := congrArg (· * (μ.iid n).p x) (L x)
    rw [div_mul_cancel₀ _ ((μ.iid n).pos x).ne'] at r
    simp only [← ProbDist.expect_mul_const,mul_assoc,unweight] at r
    simpa only [mix,ProbDist.expect,mul_assoc,observes] using r
  have M : mix w z j A x = mix w z j (fun _ => (κ.iid n).p.prob) x -
      mix w z j (fun y u => b y * Q y u) x +
      mix w z j (fun y u => (κ.iid n).p u * f y u) x := by
    simp only [mix,A,add_mul,sub_mul,Finset.sum_add_distrib,Finset.sum_sub_distrib,
      ProbDist.expect_add,ProbDist.expect_sub]
  rw [m₁,M,base a,← i,m₂]
  ring

end Rati.Condensation.Law.Marginal.Tape

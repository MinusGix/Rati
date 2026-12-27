/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.TapeInteraction
import Rati.Condensation.LabelMix

/-!
# Sampling exact conditional tape laws

The tape and the public label together specify a state. We sample
small lists while matching all tested tape and label marginals.
Only the induced state law is approximated.
-/

noncomputable section
namespace Rati.Condensation.Law.Marginal.Tape
open Real Set Rati.Learning

variable {E F U J : Type} [Fintype E] [Fintype F] [Fintype U]
    {w : Law F} {κ : Law U} {μ : Law E} {z : J → F → U → E} {C M : ℝ}
    {n r : ℕ} {s : Finset (Fin n)} {f : (Fin n → E) → ℝ} {j : Fin n → J}
    {d : J → F → U → E → ℝ}
    {v e : Draw (LabelRow F U n)} {η m R : ℝ} {b : (Fin n → F) → ℝ}

def atom (z : J → F → U → E) (j : Fin n → J) (a : LabelRow F U n) :=
  a.2.law.mass (project z j a.1 ∘ a.2.get)

def total (z : J → F → U → E) (j : Fin n → J) (v : Draw (LabelRow F U n)) :=
  combine v (atom z j)

omit [Fintype E] [Fintype U] [Fintype F] in
theorem eval [Finite E] [DecidableEq E] (z : J → F → U → E)
    (j : Fin n → J) (x : Fin n → E) (a : LabelRow F U n) :
    a.2.eval (fun u => if project z j a.1 u = x then 1 else 0) = atom z j a x :=
  atom_eval (a.2.map (project z j a.1)) x

omit [Fintype U] [Fintype F] in
theorem test (z : J → F → U → E) (j : Fin n → J) (v : Draw (LabelRow F U n))
    (g : (Fin n → E) → ℝ) :
    ∑ x, total z j v x * g x = v.eval (fun a => a.2.eval (g ∘ project z j a.1)) := by
  rw [total,combine_test]
  exact v.law.p.expect_congr fun i =>
    (v.get i).2.law.group_on _ _ (fun _ => Finset.mem_univ _) _

omit [Fintype F] [Fintype U] in
theorem unweight [DecidableEq E] (μ : Law E) (x v : E) :
    pointWeight μ x v * μ.p x = if v = x then 1 else 0 := by
  by_cases e : v = x <;> simp [pointWeight,e,(μ.pos x).ne']

theorem Source.mass [DecidableEq E] (a : Source w κ μ z) (j : Fin n → J) (x : Fin n → E) :
    (w.iid n).p.expect (fun y => (κ.iid n).p.expect (fun u =>
      if project z j y u = x then 1 else 0)) = (μ.iid n).p x := by
  simp only [← unweight (μ.iid n) x,ProbDist.expect_mul_const,a.point j x,one_mul]

theorem Source.word (a : Source w κ μ z) (j : Fin n → J) (g : (Fin n → E) → ℝ) :
    (w.iid n).p.expect (fun y => (κ.iid n).p.expect (fun u =>
      g (project z j y u))) = (μ.iid n).p.expect g := by
  classical
  have l (v : Fin n → E) :
      (μ.iid n).p.expect (fun x => g x * pointWeight (μ.iid n) x v) = g v := by
    simp [ProbDist.expect,mul_left_comm ((μ.iid n).p _),mul_comm ((μ.iid n).p _),
      unweight,mul_ite]
  have k (y : Fin n → F) : (κ.iid n).p.expect (fun u => g (project z j y u)) =
      (μ.iid n).p.expect (fun x => g x * (κ.iid n).p.expect (fun u =>
        pointWeight (μ.iid n) x (project z j y u))) := by
    simp_rw [← ProbDist.expect_const_mul]
    rw [swap_means (μ.iid n).p (κ.iid n).p]
    exact (κ.iid n).p.expect_congr fun u => (l _).symm
  simp_rw [k]
  rw [swap_means]
  simp only [ProbDist.expect_const_mul,a.point,mul_one]

theorem moments (h : Matched w (fun _ => κ) r v) (a : Source w κ μ z) (j : Fin n → J) :
    Agree r (total z j v) (μ.iid n).p.prob := by
  intro t l g k
  rw [test]
  let G := fun y => (κ.iid n).p.expect (g ∘ project z j y)
  have u : Uses t G := fun _ _ b => (κ.iid n).p.expect_congr fun u =>
    k fun i m => by simp only [project,b i m]
  refine Eq.trans ?_ ((h.labels l _ u).trans (a.word j g))
  exact v.law.p.expect_congr fun i => h.row i l _ (fun _ _ b =>
    k fun i m => by simp only [project,b i m])

theorem sample (h : Matched w (fun _ => κ) r v) (a : 0 ≤ R) (p : m ∈ Icc (0 : ℝ) 1)
    (c : 1 ≤ C) (u : η ∈ Ioc (0 : ℝ) (1 / 2)) {good : LabelRow F U n → Prop}
    (b : ∀ i, good (v.get i)) (l : ∀ i x, atom z j (v.get i) x ≤ R * (μ.iid n).p x)
    (g : ∀ x, m * total z j v x ≤ (μ.iid n).p x) :
    ∃ e : Draw (LabelRow F U n), Matched w (fun _ => κ) r e ∧ (∀ i, good (e.get i)) ∧
      e.cost ≤ log (R + 1) + Cover.sampleCost (Fintype.card E ^ n) (precision r n C η) +
        listCost (Fintype.card F) n r ∧
      ∀ x, |(m * total z j v x - m * total z j e x) / (μ.iid n).p x| ≤ precision r n C η := by
  have t := h.sample_by (μ.iid n) (atom z j) (fun v x => v.2.law.mass_nonneg _ x)
    a p c u b l g
  rw [Fintype.card_fun,Fintype.card_fin] at t
  exact t

end Rati.Condensation.Law.Marginal.Tape

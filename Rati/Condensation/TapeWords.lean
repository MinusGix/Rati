/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.TapePlan
import Rati.Condensation.TrimMean

/-!
# Private forecasts with different tests at different letters

The score is conditional information about the source relative
to its original law. Both the state and the forecast may depend
on the public label, which is fixed throughout this argument.
-/

noncomputable section
namespace Rati.Condensation.Law.Marginal.Tape
open Real Set Rati.Learning

variable {E U Q X : Type} [Fintype E] [Fintype U] {κ : Law U} {μ : Law E}
    {n r : ℕ} {x : Fin n → U → E} {q : Fin n → U → Q} {η R A : ℝ}
    {a : (Fin n → U) → ℝ}

def applyWord (f : Fin n → U → X) (u : Fin n → U) := fun i => f i (u i)

variable (κ) in
theorem mass (f : Fin n → U → X) (v : Fin n → X) :
    (κ.iid n).mass (applyWord f) v = ∏ i, κ.mass (f i) (v i) := by
  classical
  have b := κ.iid_factor n (fun i u => if f i u = v i then 1 else 0)
  simpa [Law.mass,ProbDist.expect,applyWord,funext_iff,Fintype.prod_boole,mul_ite] using b

variable (κ) in
theorem joint (f : Fin n → U → X) (q : Fin n → U → Q) (v : Fin n → X) (w : Fin n → Q) :
    (κ.iid n).mass (fun u => (applyWord f u, applyWord q u)) (v,w) =
      ∏ i, κ.mass (fun u => (f i u,q i u)) (v i,w i) := by
  rw [← mass κ (fun i u => (f i u,q i u)) (fun i => (v i,w i))]
  exact mass_congr fun _ => by simp [applyWord,funext_iff,forall_and]

variable (κ) in
theorem charge (f : Fin n → U → X) (q : Fin n → U → Q) (u : Fin n → U) :
    (κ.iid n).charge (applyWord f) (applyWord q) u = ∑ i, κ.charge (f i) (q i) (u i) := by
  rw [Law.charge,mass,joint]
  unfold applyWord
  rw [log_prod (fun i _ => (κ.mass_pos (q i) (u i)).ne'),
    log_prod (fun i _ => (κ.mass_pos (fun b => (f i b,q i b)) (u i)).ne'),
    ← Finset.sum_sub_distrib]
  rfl

def score (κ : Law U) (μ : Law E) (x : U → E) (q : U → Q) (u : U) :=
  -log (μ.p (x u)) - κ.charge x q u

theorem exp_score (κ : Law U) (μ : Law E) (x : Fin n → U → E) (q : Fin n → U → Q)
    (u : Fin n → U) :
    exp (∑ i, score κ μ (x i) (q i) (u i)) * (μ.iid n).p (applyWord x u) =
      (κ.iid n).posterior (applyWord x) (applyWord q) (applyWord q u) (applyWord x u) := by
  rw [posterior]
  have b := (κ.iid n).mass_pos (fun v => (applyWord x v,applyWord q v)) u
  have h := (κ.iid n).mass_pos (applyWord q) u
  let T := ∑ i, score κ μ (x i) (q i) (u i)
  refine log_injOn_pos (mul_pos (exp_pos T) ((μ.iid n).pos (applyWord x u))) (div_pos b h) ?_
  change log (exp T * (μ.iid n).p (applyWord x u)) = _
  rw [log_mul (exp_pos _).ne' ((μ.iid n).pos _).ne',log_div b.ne' h.ne',log_exp]
  unfold T
  have l := charge κ x q u
  rw [Law.charge] at l
  rw [iid_apply,log_prod (fun i _ => (μ.pos _).ne')]
  simp only [score,applyWord,Finset.sum_sub_distrib,Finset.sum_neg_distrib] at l ⊢
  linarith only [l]

/-- A list of at most L private forecasts, on a row whose one-letter
marginals are exactly right, suffices for the private entropy bound. -/
def Short (q : Fin n → U → Q) (r : ℕ) (v : Draw (Fin n → U)) :=
  v.law.H (applyWord q ∘ v.get) ≤ listCost (Fintype.card U) n r

theorem Short.given {v : Draw (Fin n → U)} (t : Short q r v) (l : 1 ≤ r)
    (m : Same r v (Draw.ofLaw (κ.iid n))) (f : Fin n → U → X) :
    v.law.H (applyWord f ∘ v.get) ≤ listCost (Fintype.card U) n r +
      ∑ i, κ.given (f i) (q i) := by
  let H := applyWord f ∘ v.get
  let A := applyWord q ∘ v.get
  have k : v.law.H H ≤ v.law.given H A + v.law.H A := by
    rw [Law.given,sub_add_cancel]
    exact v.law.H_mono fun _ _ e => congrArg Prod.fst e
  have w (i : Fin n) : v.law.p.expect (fun a => κ.charge (f i) (q i) (v.get a i)) =
      κ.given (f i) (q i) := by
    let g := κ.charge (f i) (q i)
    have b := m (s := {i}) (by simpa using l) (fun u => g (u i))
      (fun _ _ e => congrArg _ (e i (by simp)))
    exact b.trans (((κ.iid_at n i).expect g).trans (κ.expect_charge _ _))
  have a := (κ.iid n).given_le_charge v.law v.get (applyWord f) (applyWord q)
  simp only [Function.comp_def,charge] at a
  rw [← v.law.sum_expect (fun i a => κ.charge (f i) (q i) (v.get a i))] at a
  simp only [w] at a
  rw [add_comm]
  exact k.trans (add_le_add a t)

end Rati.Condensation.Law.Marginal.Tape

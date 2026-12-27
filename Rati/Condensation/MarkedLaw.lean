/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ForecastList
import Rati.Condensation.TrimMean
import Rati.Condensation.MomentAlgebra

/-!
# Lifting a law through private marks

Each public letter carries a private mark from a fixed finite
alphabet. First change the joint law by a moment-preserving
weight. A further random choice can change the predictions as
long as its density averages to one at every retained word.
-/

noncomputable section
namespace Rati.Condensation.Law.Marginal.Marked
open Real Set Rati.Learning

variable {E F U H : Type} [Fintype E] [Fintype U] [Fintype H] {n r : ℕ}
    {κ : Law U} {ν : Law H} {R : F → U → Law E} {P : F → Law E}
    {y : Fin n → F} {η : ℝ}

abbrev Letter (U E : Type) := Σ _ : U, E

def joint (κ : Law U) (R : F → U → Law E) (j : F) : Law (Letter U E) :=
  κ.compound (R j)

def merge (u : Fin n → U) (z : Fin n → E) (i : Fin n) : Letter U E := ⟨u i,z i⟩

def states (w : Fin n → Letter U E) (i : Fin n) : E := (w i).2

def marks (w : Fin n → Letter U E) (i : Fin n) : U := (w i).1

def zip : ((Fin n → U) × (Fin n → E)) ≃ (Fin n → Letter U E) where
  toFun j := merge j.1 j.2
  invFun w := (marks w,states w)
  left_inv _ := rfl
  right_inv _ := rfl

def raw (R : F → U → Law E) (y : Fin n → F) (u : Fin n → U) (z : Fin n → E) :=
  (tensor fun i => R (y i) (u i)).p z

theorem average (κ : Law U) (R : F → U → Law E) (y : Fin n → F)
    (g : (Fin n → Letter U E) → ℝ) :
    (tensor (joint κ R ∘ y)).p.expect g =
      (κ.iid n).p.expect (fun u => ∑ z, raw R y u z * g (merge u z)) := by
  rw [ProbDist.expect,← zip.sum_comp,Fintype.sum_prod_type]
  simp only [raw,ProbDist.expect,tensor_apply,iid_apply,
    Function.comp_apply,joint,compound,Finset.prod_mul_distrib,Finset.mul_sum,mul_assoc]
  rfl

theorem raw_mean (j : ∀ i, Mixture κ (R i) (P i)) (y : Fin n → F) (z : Fin n → E) :
    (κ.iid n).p.expect (fun u => raw R y u z) = block P y z :=
  (κ.iid_factor n (fun i v => (R (y i) v).p (z i))).trans
    (Finset.prod_congr rfl fun i _ => j (y i) (z i))

theorem state_mean (j : ∀ i, Mixture κ (R i) (P i)) (y : Fin n → F)
    (g : (Fin n → E) → ℝ) :
    (tensor (joint κ R ∘ y)).p.expect (fun w => g (states w)) =
      (tensor (P ∘ y)).p.expect g := by
  rw [average]
  have h := combine_test (Draw.ofLaw (κ.iid n)) (raw R y) g
  refine h.symm.trans (Finset.sum_congr rfl fun z _ => ?_)
  exact congrArg (· * g z) (raw_mean j y z)

def draws (κ : Law U) (ν : Law H) (n : ℕ) : Draw ((Fin n → U) × H) :=
  (Draw.ofLaw (κ.iid n)).bind (fun u => (Draw.ofLaw ν).map (Prod.mk u))

def weights (R : F → U → Law E) (y : Fin n → F)
    (a : (Fin n → Letter U E) → ℝ) (d : (Fin n → Letter U E) → H → ℝ)
    (j : (Fin n → U) × H) (z : Fin n → E) :=
  raw R y j.1 z * a (merge j.1 z) * d (merge j.1 z) j.2

variable {a : (Fin n → Letter U E) → ℝ} {d : (Fin n → Letter U E) → H → ℝ}

theorem evaluate (κ : Law U) (ν : Law H) (R : F → U → Law E) (y : Fin n → F)
    (a : (Fin n → Letter U E) → ℝ) (d g : (Fin n → Letter U E) → H → ℝ) :
    (draws κ ν n).eval (fun j => ∑ z, weights R y a d j z * g (merge j.1 z) j.2) =
      (tensor (joint κ R ∘ y)).p.expect (fun w => a w * ν.p.expect (fun h => d w h * g w h)) := by
  rw [draws,Draw.bind_eval,average]
  apply (κ.iid n).p.expect_congr
  intro u
  change ν.p.expect (fun h => ∑ z, weights R y a d (u,h) z * g (merge u z) h) = _
  simp only [weights,ProbDist.expect,Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun h _ => by ring

theorem projection (κ : Law U) (R : F → U → Law E) (y : Fin n → F)
    (k : ∀ w, 0 < a w → ν.p.expect (d w) = 1) (l : ∀ w, 0 ≤ a w)
    (f : (Fin n → E) → ℝ) :
    ∑ z, combine (draws κ ν n) (weights R y a d) z * f z =
      (tensor (joint κ R ∘ y)).p.expect (fun w => a w * f (states w)) := by
  rw [combine_test]
  refine (evaluate κ ν R y a d (fun w _ => f (states w))).trans ?_
  apply ProbDist.expect_congr
  intro w
  rcases (l w).eq_or_lt with e|e
  · rw [← e,zero_mul,zero_mul]
  rw [ProbDist.expect_mul_const,k w e,one_mul]

theorem projected (j : ∀ i, Mixture κ (R i) (P i))
    (m : Normalized (joint κ R ∘ y) r η a)
    (k : ∀ w, 0 < a w → ν.p.expect (d w) = 1) :
    Agree r (combine (draws κ ν n) (weights R y a d)) (block P y) ∧
    ∀ z, (1 - η) * combine (draws κ ν n) (weights R y a d) z ≤ block P y z := by
  have t := projection κ R y k (fun w => (m.1 w).1.1)
  constructor
  · intro s l f u
    have o : Uses s (fun w : Fin n → Letter U E => f (states w)) := by
      intro w v b
      exact u fun i h => congrArg (fun x : Letter U E => x.2) (b i h)
    refine (t f).trans (Eq.trans ?_ (state_mean j y f))
    simpa only [ProbDist.expect,mul_assoc] using m.2 l _ o
  intro z
  classical
  let f := fun x : Fin n → E => if x = z then (1 : ℝ) else 0
  have v : (1 - η) * (tensor (joint κ R ∘ y)).p.expect (fun w => a w * f (states w)) ≤
      (tensor (joint κ R ∘ y)).p.expect (fun w => f (states w)) := by
    rw [← ProbDist.expect_const_mul]
    apply ProbDist.expect_mono
    intro w
    rw [← mul_assoc]
    exact mul_le_of_le_one_left (by unfold f; split <;> simp) (m.1 w).2
  rw [← t,state_mean j y] at v
  simpa [ProbDist.expect,f,mul_ite,block] using v

end Rati.Condensation.Law.Marginal.Marked

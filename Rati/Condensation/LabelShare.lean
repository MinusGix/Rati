/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.LabelSample

/-!
# Allocating the sample and its reserve by label word

The fraction sent to each component may depend on the entire public
word, subject to a constant mean on each tested marginal.
-/

noncomputable section
namespace Rati.Condensation.Law.Marginal
open Real Set Rati.Learning

variable {E F : Type} [Fintype E] [Fintype F] {n r : ℕ}
    {w : Law F} {P : F → Law E} {μ : Law E}
    {d e : Draw (LabelRow F E n)} {η R C m : ℝ}
    {b : (Fin n → F) → ℝ}

theorem atom_eval {A : Type} [Finite A] [DecidableEq A] (d : Draw A) (x : A) :
    d.eval (fun y => if y = x then 1 else 0) = d.law.mass d.get x := by
  let _ := Fintype.ofFinite A
  have j := d.law.group_on d.get Finset.univ (fun _ => Finset.mem_univ _)
    (fun y => if y = x then 1 else 0)
  exact j.symm.trans (by simp [mul_ite])

structure Share (w : Law F) (r : ℕ) (m : ℝ) (b : (Fin n → F) → ℝ) : Prop where
  mem : ∀ y, b y ∈ Icc (0 : ℝ) 1
  local_mean : Agree r (fun y => (w.iid n).p y * b y) (fun y => m * (w.iid n).p y)

theorem Share.compl (h : Share w r m b) : Share w r (1 - m) (fun y => 1 - b y) := by
  refine ⟨fun y => ⟨sub_nonneg.mpr (h.mem y).2,sub_le_self _ (h.mem y).1⟩,fun s l f u => ?_⟩
  simp only [mul_sub,sub_mul,mul_one,one_mul,Finset.sum_sub_distrib,h.local_mean l f u]

theorem Share.select (h : Share w r m b) (o : 0 < m) :
    ∃ y : Draw (Fin n → F), Same r y (Draw.ofLaw (w.iid n)) ∧
      (∀ i, 0 < b (y.get i)) ∧ y.cost ≤ log ((Fintype.card F : ℝ) ^ n + 1) ∧
      ∀ f, m * y.eval f = (w.iid n).p.expect (fun i => b i * f i) := by
  have t := h.local_mean.total
  rw [← Finset.mul_sum,ProbDist.sum_eq_one,mul_one] at t
  let q : ProbDist (Fin n → F) ℝ :=
    ⟨fun i => (w.iid n).p i * b i / m,
      fun i => div_nonneg (mul_nonneg ((w.iid n).p.nonneg _) (h.mem i).1) o.le,by
      rw [← Finset.sum_div,t,div_self o.ne']⟩
  obtain ⟨y,s,k⟩ := Draw.of_prob q
  have a (f) : m * y.eval f = ∑ i, (w.iid n).p i * b i * f i := by
    rw [k,ProbDist.expect,Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by simp only [q,← mul_assoc,mul_div_cancel₀ _ o.ne']
  refine ⟨y,fun s l f u => mul_left_cancel₀ o.ne' ?_,fun i => ?_,y.cost_bound.trans ?_,
    fun f => (a f).trans (by simp only [ProbDist.expect,mul_assoc])⟩
  · rw [a,h.local_mean l f u]
    change _ = m * (w.iid n).p.expect f
    simp only [ProbDist.expect,Finset.mul_sum,mul_assoc]
  · have v := y.law.mass_pos y.get i
    classical
    have l : y.law.mass y.get (y.get i) = q (y.get i) := by
      rw [← atom_eval,k]
      simp [ProbDist.expect,mul_ite]
    rw [l] at v
    exact pos_of_mul_pos_right ((div_pos_iff_of_pos_right o).mp v) ((w.iid n).p.nonneg _)
  apply log_le_log (Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr y.law.nonempty))
  change (y.size : ℝ) ≤ _
  rw [s]
  have u := Fintype.card_subtype_le (fun i => 0 < q i)
  rw [Fintype.card_fun,Fintype.card_fin] at u
  exact (Nat.cast_le.mpr u).trans (by push_cast; linarith)

abbrev Lot (E : Type) (n : ℕ) := Draw (Draw (Fin n → E))

def lotMass (v : Lot E n) := combine v (fun q => q.law.mass q.get)

theorem Share.main_by (h : Share w r m b) (o : 0 < m) (v : (Fin n → F) → Lot E n)
    {good : LabelRow F E n → Prop}
    (a : ∀ y, 0 < b y → ∀ j, Same r ((v y).get j) (Draw.ofLaw (tensor (P ∘ y))) ∧
      good (y, (v y).get j)) :
    ∃ d : Draw (LabelRow F E n), Matched w P r d ∧ (∀ i, good (d.get i)) ∧
      ∀ f : (Fin n → F) → (Fin n → E) → ℝ, m * d.eval (fun a => a.2.eval (f a.1)) =
        (w.iid n).p.expect (fun y => b y * (v y).eval (fun q => q.eval (f y))) := by
  obtain ⟨y,z,k,_,e⟩ := h.select o
  let d := y.bind (fun j => (v j).map (Prod.mk j))
  refine ⟨d,⟨fun i => (a _ (k i.1) i.2).1,?_⟩,fun i => (a _ (k i.1) i.2).2,fun x => ?_⟩
  · intro s l g u
    unfold d
    rw [Draw.map_eval,Draw.bind_eval,← z l g u]
    exact y.law.p.expect_congr fun i => (v (y.get i)).law.p.expect_const (g (y.get i))
  unfold d
  rw [Draw.bind_eval]
  exact e (fun i => (v i).eval (fun q => q.eval (x i)))

theorem Share.main (h : Share w r m b) (o : 0 < m) (v : (Fin n → F) → Lot E n)
    {good : LabelRow F E n → Prop}
    (a : ∀ y, 0 < b y → ∀ j, Same r ((v y).get j) (Draw.ofLaw (tensor (P ∘ y))) ∧
      good (y, (v y).get j)) :
    ∃ d : Draw (LabelRow F E n), Matched w P r d ∧ (∀ i, good (d.get i)) ∧
      ∀ x, m * stateMass d x = (w.iid n).p.expect (fun y => b y * lotMass (v y) x) := by
  classical
  obtain ⟨d,u,j,t⟩ := h.main_by o v a
  refine ⟨d,u,j,fun x => ?_⟩
  simpa only [atom_eval,stateMass,lotMass,combine,rowMass]
    using t (fun _ y => if y = x then 1 else 0)

theorem Share.reserve_by (h : Share w r m b) (o : 0 < m) (l : ∀ y, 0 < b y)
    (f : (Fin n → F) → (Fin n → E) → ℝ) (j : ∀ y x, 0 ≤ f y x)
    (a : ∀ y, Agree r (f y) (fun x => b y * block P y x)) :
    ∃ d : Draw (LabelRow F E n), Matched w P r d ∧
      d.cost ≤ log ((Fintype.card F : ℝ) ^ n + 1) ∧
      ∀ g : (Fin n → F) → (Fin n → E) → ℝ, m * d.eval (fun a => a.2.eval (g a.1)) =
        (w.iid n).p.expect (fun y => ∑ x, f y x * g y x) := by
  have t (y) : ∑ x, f y x = b y := (a y).total.trans (by
    rw [← Finset.mul_sum]; simp [block,ProbDist.sum_eq_one])
  choose q e using fun y => Draw.normalize (f y) (l y) (j y) (t y)
  obtain ⟨y,z,_,c,s⟩ := h.select o
  let d := y.map fun i => (i,q i)
  refine ⟨d,⟨fun i u g k w => mul_left_cancel₀ (l (y.get i)).ne' ?_,z⟩,c,fun x => ?_⟩
  · change b _ * (q (y.get i)).eval k = b _ * (tensor (P ∘ y.get i)).p.expect k
    rw [e,a _ g k w]
    simp only [block,ProbDist.expect,Finset.mul_sum,mul_assoc]
  refine (s (fun i => (q i).eval (x i))).trans ?_
  exact (w.iid n).p.expect_congr fun i => e i (x i)

theorem Share.reserve (h : Share w r m b) (o : 0 < m) (l : ∀ y, 0 < b y)
    (f : (Fin n → F) → (Fin n → E) → ℝ) (j : ∀ y x, 0 ≤ f y x)
    (a : ∀ y, Agree r (f y) (fun x => b y * block P y x)) :
    ∃ d : Draw (LabelRow F E n), Matched w P r d ∧
      d.cost ≤ log ((Fintype.card F : ℝ) ^ n + 1) ∧
      ∀ x, m * stateMass d x = (w.iid n).p.expect (fun y => f y x) := by
  classical
  obtain ⟨d,u,t,k⟩ := h.reserve_by o l f j a
  refine ⟨d,u,t,fun x => ?_⟩
  simpa only [atom_eval,stateMass,combine,rowMass,
    mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,↓reduceIte]
    using k (fun _ y => if y = x then 1 else 0)

end Rati.Condensation.Law.Marginal

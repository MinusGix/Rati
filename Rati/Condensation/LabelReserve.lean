/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.LabelShare

/-!
# Restoring the full source law

The discrepancy between two samples matching the same moments
has no low-order component. A centred lift puts it back inside
each label word, using a floor retained in the reserve.
-/

noncomputable section
namespace Rati.Condensation.Law.Marginal
open Real Set Rati.Learning

variable {E F : Type} [Fintype E] [Fintype F] {n r : ℕ}
    {w : Law F} {P : F → Law E} {μ : Law E}
    {d e : Draw (LabelRow F E n)} {η R C m : ℝ}
    {b : (Fin n → F) → ℝ}
    {Q : (Fin n → F) → (Fin n → E) → ℝ}

theorem Matched.correction (a : Mixture w P μ) (h : Matched w P r d) (j : Matched w P r e)
    (c : 1 ≤ C) (l : ∀ v y, μ.p y / (P v).p y ≤ C) (t : 0 < η)
    (u : ∀ x, |(m * stateMass d x - m * stateMass e x) / (μ.iid n).p x| ≤
      precision r n C η) :
    ∃ f : (Fin n → F) → (Fin n → E) → ℝ, (∀ i x, |f i x| ≤ η / 2) ∧
      (∀ i, Centered (P ∘ i) r (f i)) ∧ ∀ x,
      (w.iid n).p.expect (fun i => block P i x * f i x) =
        m * stateMass d x - m * stateMass e x := by
  have q : Agree r (fun x => m * stateMass d x) (fun x => m * stateMass e x) := by
    intro s k f z
    simp only [mul_assoc,← Finset.mul_sum,h.moments a k f z,j.moments a k f z]
  have v := zero_lt_one.trans_le (lift_one (r := r) (n := n) c)
  obtain ⟨f,b,h',e'⟩ := (q.sub_centered (μ := μ)).lift a c l
    (div_nonneg (half_pos t).le v.le) u
  rw [div_mul_cancel₀ _ v.ne'] at b
  exact ⟨f,b,h',fun x => (e' x).trans (mul_div_cancel₀ _ ((μ.iid n).pos x).ne')⟩

omit [Fintype F] in
theorem lot_moments {v : Lot E n} {y : Fin n → F}
    (h : ∀ i, Same r (v.get i) (Draw.ofLaw (tensor (P ∘ y)))) :
    Agree r (lotMass v) (block P y) := by
  intro s k f u
  rw [lotMass,combine_test]
  refine (v.law.p.expect_congr (g := fun _ => (tensor (P ∘ y)).p.expect f) ?_).trans
    (v.law.p.expect_const _)
  exact fun i => ((v.get i).law.group_on (v.get i).get Finset.univ
    (fun _ => Finset.mem_univ _) f).trans (h i k f u)

omit [Fintype F] in
theorem reserve_moments {f : (Fin n → E) → ℝ} {i : Fin n → F}
    (k : Centered (P ∘ i) r f)
    (q : 0 < b i → Agree r (Q i) (block P i)) (p : 0 ≤ b i) :
    Agree r (fun x => block P i x - b i * Q i x + block P i x * f x)
      (fun x => (1 - b i) * block P i x) := by
  intro s h g u
  have z := k h g u
  change ∑ x, block P i x * (f x * g x) = 0 at z
  simp only [add_mul,sub_mul,one_mul,mul_assoc,Finset.sum_add_distrib,Finset.sum_sub_distrib,
    ← Finset.mul_sum,z,add_zero]
  rcases p.eq_or_lt with j|j
  · simp [← j]
  rw [q j h g u]

theorem Share.fill (h : Share w r m b) (p : m < 1) (o : ∀ y, b y < 1)
    (a : Mixture w P μ) (t : 0 < η) (c : 1 ≤ C) (l : ∀ v y, μ.p y / (P v).p y ≤ C)
    (k : Matched w P r d) (j : Matched w P r e)
    (q : ∀ y, 0 < b y → Agree r (Q y) (block P y))
    (z : ∀ y x, b y * Q y x ≤ (1 - η / 2) * block P y x)
    (g : ∀ x, m * stateMass d x = (w.iid n).p.expect (fun y => b y * Q y x))
    (u : ∀ x, |(m * stateMass d x - m * stateMass e x) / (μ.iid n).p x| ≤
      precision r n C η) :
    ∃ v : Draw (LabelRow F E n), Matched w P r v ∧
      v.cost ≤ log ((Fintype.card F : ℝ) ^ n + 1) ∧
      ∀ x, m * stateMass e x + (1 - m) * stateMass v x = (μ.iid n).p x := by
  obtain ⟨f,B,H,u'⟩ := k.correction a j c l t u
  let T := fun i x => block P i x - b i * Q i x + block P i x * f i x
  have nn (i x) : 0 ≤ T i x := by
    have s : 0 ≤ block P i x := (tensor _).p.nonneg _
    have e := mul_le_mul_of_nonneg_left (abs_le.mp (B i x)).1 s
    unfold T
    linarith only [z i x,e]
  obtain ⟨v,w',p',g'⟩ := h.compl.reserve (sub_pos.mpr p) (fun y => sub_pos.mpr (o y))
    T nn (fun y => reserve_moments (H y) (q y) (h.mem y).1)
  refine ⟨v,w',p',fun x => ?_⟩
  have base : (w.iid n).p.expect (fun i => block P i x) = (μ.iid n).p x := a.words x
  rw [g']
  unfold T
  rw [ProbDist.expect_add,ProbDist.expect_sub,base,← g,u']
  ring

end Rati.Condensation.Law.Marginal

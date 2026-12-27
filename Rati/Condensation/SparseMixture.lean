/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.FiniteDraw
import Rati.Condensation.Sparsify

/-!
# A mixture of sparse laws with the original moments

The average of the sparse laws reproduces the input exactly,
including the expectations that were not specified.
-/

noncomputable section
namespace Rati.Condensation.Law.Draw
open Real Set Rati.Learning

variable {A : Type} [Fintype A] {X : Type*}

private theorem residual (p : Law A) (q : Draw A) :
    (∀ u, p.p.expect u = q.eval u) ∨
    ∃ (a : ℝ) (_ : a ∈ Ioo (0 : ℝ) 1) (r : Draw A),
      r.size < Fintype.card A ∧
      ∀ u, p.p.expect u = a * q.eval u + (1 - a) * r.eval u := by
  classical
  let b := q.law.mass q.get
  have m (u : A → ℝ) : ∑ i, b i * u i = q.eval u :=
    q.law.group_on q.get Finset.univ (fun _ => Finset.mem_univ _) u
  let T := Finset.univ.filter fun i => 0 < b i
  obtain ⟨j⟩ := q.law.nonempty
  have g : T.Nonempty := ⟨q.get j,Finset.mem_filter.mpr
    ⟨Finset.mem_univ _,q.law.mass_pos q.get j⟩⟩
  obtain ⟨i,hi,k⟩ := T.exists_min_image (fun x => p.p x / b x) g
  let a := p.p i / b i
  let e := fun x => p.p x - a * b x
  have z := (Finset.mem_filter.mp hi).2
  have c : 0 < a := div_pos (p.pos _) z
  have n (x) : 0 ≤ e x := by
    apply sub_nonneg.mpr
    rcases (q.law.mass_nonneg q.get x).eq_or_lt with l|l
    · exact (mul_nonpos_of_nonneg_of_nonpos c.le l.ge).trans (p.p.nonneg x)
    exact (le_div_iff₀ l).mp (k x (Finset.mem_filter.mpr ⟨Finset.mem_univ _,l⟩))
  have t : ∑ x, e x = 1 - a := by
    simp only [e,b,Finset.sum_sub_distrib,← Finset.mul_sum,p.p.sum_eq_one,q.law.mass_sum,
      mul_one]
  have w (u : A → ℝ) : ∑ x, e x * u x = p.p.expect u - a * q.eval u := by
    simp only [e,sub_mul,Finset.sum_sub_distrib,mul_assoc,← Finset.mul_sum,m u]
    rfl
  rcases (show 0 ≤ 1 - a by rw [← t]; exact Finset.sum_nonneg fun _ _ => n _).eq_or_lt with y|y
  · left
    intro u
    have v := (Finset.sum_eq_zero_iff_of_nonneg (fun x _ => n x)).mp (t.trans y.symm)
    have h := w u
    rw [show a = 1 by linarith only [y],one_mul] at h
    exact sub_eq_zero.mp (h.symm.trans (Finset.sum_eq_zero fun x s => by rw [v x s,zero_mul]))
  right
  let r : ProbDist A ℝ := ⟨fun x => e x / (1 - a),fun x => div_nonneg (n x) y.le,by
    rw [← Finset.sum_div,t,div_self y.ne']⟩
  obtain ⟨d,m',u'⟩ := of_prob r
  refine ⟨a,⟨c,sub_pos.mp y⟩,d,m'.trans_lt (Fintype.card_subtype_lt (x := i) ?_),?_⟩
  · simp [r,e,a,div_mul_cancel₀ _ z.ne']
  intro u
  rw [u',ProbDist.expect,ProbDist.expect,Finset.mul_sum]
  have l (x) : (1 - a) * (r x * u x) = e x * u x := by
    change (1 - a) * (e x / (1 - a) * u x) = _
    rw [← mul_assoc,mul_div_cancel₀ _ y.ne']
  simp_rw [l,w]
  exact (add_sub_cancel _ _).symm

private theorem one_sparse {X : Type} (p : Law A) (f : X → A → ℝ) [Fintype X] :
    ∃ q : Draw A, q.size ≤ Fintype.card X + 1 ∧ ∀ i, q.eval (f i) = p.p.expect (f i) := by
  let g (x : A) (i : Option X) := i.elim 1 (fun k => f k x)
  obtain ⟨J,j,r,u,l,h,m,_⟩ := sparsify g (fun _ => 0) none (fun _ => rfl) p.p p.pos
  let w : Law J := ⟨⟨u,fun a => (h a).le,by simpa [g,p.p.sum_eq_one] using m none⟩,h⟩
  exact ⟨⟨_,w,r⟩,by simpa only [size,Fintype.card_option] using l,fun i => m (some i)⟩

theorem sparse {K : Type} [Fintype K] (d : Draw X) (f : K → X → ℝ) :
    ∃ v : Draw (Draw X), (∀ i, (v.get i).size ≤ Fintype.card K + 1 ∧
      ∀ k, (v.get i).eval (f k) = d.eval (f k)) ∧
      ∀ u, v.eval (fun q => q.eval u) = d.eval u := by
  obtain ⟨q,b,m⟩ := one_sparse d.law (fun k => f k ∘ d.get)
  have a : (q.map d.get).size ≤ Fintype.card K + 1 ∧
      ∀ k, (q.map d.get).eval (f k) = d.eval (f k) := ⟨b,m⟩
  rcases residual d.law q with h | ⟨x,p,r,c,s⟩
  · exact ⟨pure (q.map d.get),fun _ => a,fun u =>
      (pure_eval _ _).trans (h (u ∘ d.get)).symm⟩
  have e (k) : (r.map d.get).eval (f k) = d.eval (f k) := by
    have j := s (f k ∘ d.get)
    rw [m k] at j
    apply mul_left_cancel₀ (sub_pos.mpr p.2).ne'
    change (1 - x) * r.eval (f k ∘ d.get) = (1 - x) * d.law.p.expect (f k ∘ d.get)
    linarith only [j]
  obtain ⟨v,l,t⟩ := sparse (r.map d.get) f
  refine ⟨(pure (q.map d.get)).mix v p,?_,fun u => ?_⟩
  · exact mix_all (pure (q.map d.get)) v p (p := fun w =>
      w.size ≤ Fintype.card K + 1 ∧ ∀ k, w.eval (f k) = d.eval (f k)) (fun _ => a)
      fun i => ⟨(l i).1,fun k => ((l i).2 k).trans (e k)⟩
  rw [mix_eval,pure_eval,t]
  exact (s (u ∘ d.get)).symm
termination_by d.size
decreasing_by exact c

/-- Keep a predicate on the atoms as well as moment equations. -/
theorem split {K : Type} [Fintype K] (d : Draw X) (f : K → X → ℝ)
    {good : X → Prop} (h : ∀ i, good (d.get i)) :
    ∃ v : Draw (Draw X), (∀ i, (v.get i).size ≤ Fintype.card K + 1 ∧
      (∀ j, good ((v.get i).get j)) ∧ ∀ k, (v.get i).eval (f k) = d.eval (f k)) ∧
      ∀ u, v.eval (fun q => q.eval u) = d.eval u := by
  obtain ⟨v,b,e⟩ := (ofLaw d.law).sparse (fun i => f i ∘ d.get)
  exact ⟨v.map (fun z => z.map d.get),fun i =>
    ⟨(b i).1,fun j => h _,(b i).2⟩,fun u => e (u ∘ d.get)⟩

/-- One sparse law suffices when only the listed moments are needed. -/
theorem thin {K : Type} [Fintype K] (d : Draw X) (f : K → X → ℝ)
    {good : X → Prop} (h : ∀ i, good (d.get i)) :
    ∃ v : Draw X, v.size ≤ Fintype.card K + 1 ∧
      (∀ j, good (v.get j)) ∧ ∀ k, v.eval (f k) = d.eval (f k) := by
  obtain ⟨q,b,m⟩ := one_sparse d.law (fun k => f k ∘ d.get)
  exact ⟨q.map d.get,b,fun j => h _,m⟩

theorem test_ext (d : Draw X) {Y : Type} [Fintype Y] {g : X → Y} (p : Law Y)
    (e : ∀ f, d.eval (f ∘ g) = p.p.expect f) : d.law.Push p (g ∘ d.get) := by
  classical
  intro y
  simpa [eval,ProbDist.expect,mass,mul_ite] using e (fun v => if v = y then 1 else 0)

end Rati.Condensation.Law.Draw

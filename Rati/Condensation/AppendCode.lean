/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.AppendPrice
import Rati.Condensation.ExperimentCode

/-!
# Closing the gap between consecutive multiples
-/

noncomputable section
namespace Rati.Condensation.TwoReader.Experiment
open Real Set Rati.Learning Law

variable {E X D : Type} [Fintype E] [Fintype D]
    {μ : Law E} {x : Bool → E → X} {K : Channel E D ℝ}
    {k l : ℕ} [NeZero k] [NeZero l]

omit [NeZero k] [NeZero l] in
private theorem weighted_le {a b c A B C e : ℝ} (he : 0 ≤ e)
    (price : k * a + l * b ≤ (k + l : ℕ) * c)
    (left : A ≤ C + a * e) (right : B ≤ C + b * e) :
    k * A + l * B ≤ (k + l : ℕ) * (C + c * e) := by
  rw [Nat.cast_add] at price ⊢
  linarith only [mul_le_mul_of_nonneg_left left (Nat.cast_nonneg k),
    mul_le_mul_of_nonneg_left right (Nat.cast_nonneg l),mul_le_mul_of_nonneg_right price he]

/-- Both simulation tolerances average by length, including
when one direction must be exact. -/
theorem Code.append [Nonempty D] [NeZero (k + l)] {a b c u v w d f g : ℝ}
    (r : Code μ x K k u a d) (s : Code μ x K l v b f)
    (cost : k * u + l * v ≤ (k + l : ℕ) * w)
    (front : k * a + l * b ≤ (k + l : ℕ) * c)
    (back : k * d + l * f ≤ (k + l : ℕ) * g) (hc : 0 ≤ c) (hg : 0 ≤ g) :
    Code μ x K (k + l) w c g := by
  obtain ⟨F,S,i,j,ν,z,p,h,fee,hi,hr⟩ := r
  obtain ⟨G,T,m,n,ρ,y,q,t,bill,ti,tr⟩ := s
  have : Nonempty S := ν.nonempty.map p
  have : Nonempty T := ρ.nonempty.map q
  have pos : (0:ℝ) < (k + l : ℕ) := Nat.cast_pos.mpr (NeZero.pos _)
  refine ⟨_,_,inferInstance,inferInstance,_,_,_,h.append_words t,
    (append_price x h t p q).trans ((add_le_add fee bill).trans cost),
    (Channel.optimum_iff hc).mpr ?_,(Channel.optimum_iff hg).mpr ?_⟩
  · intro U
    apply le_of_mul_le_mul_left _ pos
    rw [mul_add,h.append_optimum t,Nat.cast_add,add_mul]
    have m₁ := mul_le_mul_of_nonneg_left (hi.optimum_le U) (Nat.cast_nonneg k)
    have m₂ := mul_le_mul_of_nonneg_left (ti.optimum_le U) (Nat.cast_nonneg l)
    have m₃ := mul_le_mul_of_nonneg_right front (Channel.spread_nonneg U)
    rw [Nat.cast_add] at m₃
    linarith only [m₁,m₂,m₃]
  intro U
  apply le_of_mul_le_mul_left _ pos
  rw [h.append_optimum t]
  exact weighted_le (Channel.spread_nonneg U) back (hr.optimum_le U) (tr.optimum_le U)

open Classical in
theorem observe_state {F : Type} [Fintype F] {ν : Law F} {p : F → E}
    (h : ν.Push μ p) : h.observe p = Channel.id := by
  ext a b
  rw [h.observe_apply,Channel.id,Channel.ofDet_apply,id_eq]
  by_cases e : b = a
  · subst b
    have m : ν.mass (fun i => (p i,p i)) (a,a) = ν.mass p a := by simp [mass]
    rw [m,h,div_self (μ.pos _).ne',ite_eq_left rfl]
  rw [ite_eq_right e,div_eq_zero_iff]
  left
  apply Finset.sum_eq_zero
  intro t _
  exact ite_eq_right fun f => e ((congrArg Prod.snd f).symm.trans (congrArg Prod.fst f))

/-- On the bounded remainder it suffices to release everything. -/
theorem Code.full (μ : Law E) (x : Bool → E → X) (K : Channel E D ℝ) (l : ℕ) [NeZero l] :
    Code μ x K l (μ.H id) 0 1 := by
  classical
  have : Nonempty E := μ.nonempty
  let h := (μ.iid l).push_id
  refine ⟨_,_,inferInstance,inferInstance,_,_,id,h,?_,Channel.simulates_zero.mpr ?_,
    ⟨⟨fun _ => ProbDist.uniform⟩,fun _ => tvDist_le_one _ _⟩⟩
  · have p (i) : (μ.iid l).given (words l x i ∘ id) id = 0 :=
      ((μ.iid l).given_zero_iff _ _).mpr (fun _ _ e => congrArg (words l x i) e)
    refine (objective_le_of_rates _ _ _ (p false).le (p true).le
      (show (μ.iid l).H id = _ from μ.iid_H l id).le).trans ?_
    simp only [zero_add,max_le_iff,sub_le_self _ ((μ.iid l).H_nonneg _),and_self]
  have a : (h.withIndex id).BlackwellDominates (Channel.id : Channel E E ℝ) :=
    ⟨_,(h.atPosition.observe_map (fun w => (w.1,w.2)) (fun z => z.1 z.2)).trans
      (observe_state h.atPosition)⟩
  exact a.trans ⟨K,K.comp_id⟩

theorem Code.cast {a b c : ℝ} (e : k = l) (r : Code μ x K k a b c) :
    Code μ x K l a b c := by
  subst l
  exact r

open Filter

variable [Nonempty D] {ε v : ℝ}

/-- A full remainder costs at most its length times the state entropy
and incurs at most its fraction of the block in the reverse direction. -/
private theorem extend (hv : 0 ≤ v) (e : 0 < ε) (k j : ℕ) [NeZero k] [NeZero (k + j)]
    (c : Code μ x K k (v + ε / 2) 0 (ε / 2))
    (bound : j * (μ.H id + 1) ≤ (k + j : ℕ) * (ε / 2)) :
    Code μ x K (k + j) (v + ε) 0 ε := by
  by_cases u : j = 0
  · subst j
    exact c.mono (by linarith) le_rfl (by linarith)
  have : NeZero j := ⟨u⟩
  have nv := mul_nonneg (Nat.cast_nonneg j) hv
  have nh := mul_nonneg (Nat.cast_nonneg j) (μ.H_nonneg id)
  have ne := mul_nonneg (Nat.cast_nonneg j) e.le
  refine c.append (Code.full μ x K j) ?_ (by simp) ?_ le_rfl e.le <;>
    rw [Nat.cast_add] at bound ⊢ <;> linarith only [bound,nv,nh,ne,Nat.cast_nonneg (α := ℝ) j]

/-- The target can be read out exactly. Only the cost and the
simulation of the complete public observation need slack. -/
theorem Dominated.exact (r : Dominated μ x K v) (e : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, ∀ [NeZero k], Code μ x K k (v + ε) 0 ε := by
  obtain ⟨l,hl,h⟩ := r.multiples (half_pos e)
  obtain ⟨N,hN⟩ := eventually_atTop.mp ((eventually_gt_atTop 0).and h)
  have : NeZero l := ⟨hl.ne'⟩
  filter_upwards [eventually_ge_atTop (N * l),
    tendsto_natCast_atTop_atTop.eventually
      (eventually_ge_atTop (l * (μ.H id + 1) / (ε / 2)))] with k a b hk
  obtain ⟨pos,c⟩ := hN (k / l) ((Nat.le_div_iff_mul_le hl).mpr a)
  have : NeZero (k / l) := ⟨pos.ne'⟩
  have d := Nat.div_add_mod' k l
  have : NeZero (k / l * l + k % l) := ⟨by rw [d]; exact NeZero.ne k⟩
  have t : (k % l : ℕ) * (μ.H id + 1) ≤ (k / l * l + k % l : ℕ) * (ε / 2) := by
    rw [d]
    exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.mod_lt k hl).le)
      (add_nonneg (μ.H_nonneg _) zero_le_one)).trans ((div_le_iff₀ (half_pos e)).mp b)
  exact Code.cast d (extend r.nonneg e (k / l * l) (k % l) c t)

theorem Dominated.attainable (r : Dominated μ x K v) : Attainable μ x K v := by
  intro ε e
  filter_upwards [r.exact e] with k h hk
  exact Code.mono h le_rfl e.le le_rfl

end Rati.Condensation.TwoReader.Experiment

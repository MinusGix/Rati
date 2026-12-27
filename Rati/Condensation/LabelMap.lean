/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.PositiveOrder

/-!
# Deterministic labels on a common word

At literally zero cost, if a shared fact accounts for all mutual
information, the decoded labels must be deterministic functions
of that word. For a signal equivalent to the shared fact, matching
the joint tuple laws suffices.
-/

noncomputable section
namespace Rati.Condensation.TwoReader.Experiment
open Real Set Rati.Learning Law

open Function Marginal
variable {E F G J X S D Y : Type} [Fintype E] [Fintype F] [Fintype G] [Fintype J] [Fintype D]
    {μ : Law E} {ν : Law F} {ρ : Law G} {σ : Law J} {p : G → E} {t : G → D}
    {n r : ℕ} {z : F → Fin n → E} {x : Bool → E → X}
    {j : E → J} {K : Channel E D ℝ} {y : Bool → F → Y}

/-- A deterministic word of labels reproduces the requested
joint law of common values and labels through the given order. -/
def LabelMap (σ : Law J) (ρ : Law G) (b : G → J) (t : G → D) (n r : ℕ) :=
  ∃ f : (Fin n → J) → Fin n → D,
    Tuples (σ.iid n) (fun w i => (w i,f w i)) ρ (fun g => (b g,t g)) r

private theorem error_mass {A S B : Type} (ν : Law F) (s : F → S) (x : F → A)
    (d : A → S) (f : F → S → B) (u : B) :
    |ν.mass (fun w => f w (d (x w))) u - ν.mass (fun w => f w (s w)) u| ≤ ν.error s x d := by
  classical
  rw [mass,mass,← Finset.sum_sub_distrib,error,ProbDist.expect]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun z _ => ?_)
  by_cases p : s z = d (x z)
  · simp [p]
  rw [ite_eq_right p,mul_one]
  split <;> split <;> simp [(ν.pos z).le,abs_of_pos (ν.pos z)]

/-- The same deterministic map works for every tuple. The error
in any one atom is at most twice the total cost. -/
theorem ExactCodeOn.near_labelMap {h : ν.Push (μ.iid n) z} (g : ρ.Push μ p) {P : ℝ}
    (a : ExactCodeOn h y (g.observe t) r P) (u : μ.Push σ j)
    (f : ∀ i, FactorsThrough (word n j ∘ z) (y i))
    (same : info ν y ≤ n * μ.H j) :
    ∃ q : (Fin n → J) → Fin n → D,
      ∀ {m : ℕ} {i : Fin m → Fin n}, Injective i → m ≤ r → ∀ b,
        |(σ.iid n).mass (view i ∘ (fun w a => (w a, q w a))) b -
          (ρ.iid m).mass (word m (fun z => (j (p z), t z))) b| ≤ 2 * (n * P) := by
  obtain ⟨A,Q,_,_,δ,v,s,d,w,c,l⟩ := a
  let b := word n j ∘ (z ∘ v)
  have k := ((w.comp h).comp (u.iid n))
  have read (i) : FactorsThrough b (y i ∘ v) := fun _ _ e => f i e
  have m := (common_bounds (ν := δ) (s := s) read).2.1
  have o : info δ (fun i => y i ∘ v) ≤ n * μ.H j := (info_pull w y).trans_le same
  have e : δ.H b = n * μ.H j := ((w.comp h).H _).trans (μ.iid_H n j)
  have r' : δ.given s b ≤ 2 * (n * P) := by linarith only [m,e,o,c]
  obtain ⟨u',a'⟩ := δ.exists_decoder s b
  have h' := a'.trans ((δ.disagreement_le s b).trans
    (show 1 - exp (-δ.given s b) ≤ 2 * (n*P) by
      linarith only [add_one_le_exp (-δ.given s b),r']))
  have := δ.nonempty.map d
  obtain ⟨q,dq⟩ := (factorsThrough_iff d (f := s)).mp l.read
  subst d
  refine ⟨q ∘ u',fun {m} {i} a b' y' => ?_⟩
  have l' := l.law a b'
  rw [← g.observe_word] at l'
  have t' := (Push.joint_of_observe l').map
    (fun w : (Fin m → E) × (Fin m → D) => fun a => (j (w.1 a),w.2 a))
  have matchLaw : δ.mass (fun w a => (b w (i a),q (s w) (i a))) y' =
      (ρ.iid m).mass (word m (fun z => (j (p z),t z))) y' := t' y'
  rw [← k.mass,← matchLaw]
  exact (error_mass δ s b u' (fun w s a => (b w (i a),q s (i a))) y').trans h'

theorem ExactCodeOn.labelMap {h : ν.Push (μ.iid n) z} (g : ρ.Push μ p)
    (a : ExactCodeOn h y (g.observe t) r 0) (u : μ.Push σ j)
    (f : ∀ i, FactorsThrough (word n j ∘ z) (y i))
    (same : info ν y ≤ n * μ.H j) :
    LabelMap σ ρ (j ∘ p) t n r := by
  obtain ⟨q,k⟩ := a.near_labelMap g u f same
  refine ⟨q,fun _ _ a b t => ?_⟩
  exact sub_eq_zero.mp (abs_nonpos_iff.mp (by simpa using k a b t))

theorem LabelMap.code (x : Bool → E → X) (g : ρ.Push μ p) (u : μ.Push σ j)
    (e : (μ.push_id.observe j).decisions = (g.observe t).decisions)
    (a : LabelMap σ ρ (j ∘ p) t n r) :
    ExactCode μ x (g.observe t) n r (objective μ x j) := by
  obtain ⟨q,b⟩ := a
  have read := (ρ.given_zero_iff _ _).mp ((fact_decisions j g).mp e).1
  have o : g.observe (j ∘ p) = μ.push_id.observe j :=
    SameLaw.observe (fun b => g.mass (fun w => (w,j w)) b) _ _
  have z := ((g.read_iff_posterior μ.push_id read).mp ⟨o,(Channel.decisions_eq.mp e).1⟩).2
  let h := μ.push_id.iid n
  let w := word n j
  refine ⟨_,_,inferInstance,inferInstance,μ.iid n,word n id,w,q ∘ w,h,
    (objective_product μ (fun i => x i ∘ id) j n).le,?_⟩
  apply (h.exact_iff_posterior g (fun _ _ l => congrArg q l)).mpr
  have c := μ.push_id.iid_exact j n r
  intro m i l v
  have y := (h.exact_iff_posterior μ.push_id c.read).mp c l v
  have d := b l v
  refine ⟨fun a => ((u.iid n).mass (view i ∘ q) a).trans
    (d.map (word m Prod.snd) a),fun w' x' => ?_⟩
  obtain ⟨w'',l'⟩ := d.realize (w w')
  refine (y.2 w' x').trans (Finset.prod_congr rfl fun i' _ => ?_)
  have k : (j (p (w'' i')),t (w'' i')) = (w w' (i i'),q (w w') (i i')) := congrFun l' i'
  change μ.posterior id j (w w' (i i')) _ = ρ.posterior p t (q (w w') (i i')) _
  rw [← (Prod.mk.inj k).1,← (Prod.mk.inj k).2,z,comp_apply]

/-- Arbitrary refinements preserving the mutual information of the
two reports give exactly the same test for literal zero cost. -/
theorem labelMap_iff {h : ν.Push (μ.iid n) z}
    (g : ρ.Push μ p) (u : μ.Push σ j)
    (e : (μ.push_id.observe j).decisions = (g.observe t).decisions)
    (read : ∀ i, FactorsThrough j (x i)) (common : info μ x = μ.H j)
    (f : ∀ i, FactorsThrough (words n x i ∘ z) (y i))
    (same : info ν y ≤ info (μ.iid n) (words n x)) :
    ExactCodeOn h y (g.observe t) r 0 ↔ LabelMap σ ρ (j ∘ p) t n r := by
  constructor
  · intro a
    refine a.labelMap g u (fun i _ _ l => funext fun k => read i (congrFun (f i l) k)) ?_
    rwa [info_words,common] at same
  intro a
  have c (i) : μ.given j (x i) = 0 := (μ.given_zero_iff _ _).mpr (read i)
  have k := a.code x g u e
  rw [objective,common,c,c] at k
  simp only [add_zero,sub_self,max_self] at k
  exact k.refine h f same

end Rati.Condensation.TwoReader.Experiment

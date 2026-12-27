/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.PerfectCommon
import Rati.Condensation.ExactRelabel

/-!
# What a positive fraction of exact observations must cost

A public message nearly determines every common fact whenever the
price is small. If the common part accounts for all the readers'
mutual information, the reverse uncertainty is small as well.
-/

noncomputable section
namespace Rati.Condensation.TwoReader.Experiment
open Real Set Rati.Learning Law

open Function Marginal
variable {E F G X S D Y : Type} [Fintype E] [Fintype F] [Fintype G] [Fintype D]
    {μ : Law E} {ν : Law F} {ρ : Law G} {p : G → E} {t : G → D}
    {n r : ℕ} {z : F → Fin n → E} {x : Bool → E → X}
    {s : F → S} {K : Channel E D ℝ} {y : Bool → F → Y} {v : ℝ}

theorem common_bounds {A : Type} {j : F → A}
    (f : ∀ i, FactorsThrough j (y i)) :
    ν.given j s ≤ objective ν y s ∧
    ν.given s j ≤ 2 * objective ν y s + (info ν y - ν.H j) ∧
    ν.H s ≤ 2 * objective ν y s + info ν y := by
  have q : ν.given s (y false) + ν.given s (y true) ≤ 2 * objective ν y s := by
    rw [two_mul]
    exact add_le_add ((le_max_left _ _).trans (le_max_left _ _))
      ((le_max_right _ _).trans (le_max_left _ _))
  have b := ν.given_merge s (f false) (f true)
  rw [info,joint_reports]
  unfold reports
  have g := ν.given_swap s j
  exact ⟨(common_stability (x := y) ν.push_id s j f).1.trans (price_le y ν.push_id s),
    b.trans (add_le_add q le_rfl),by linarith only [g,b,q,ν.given_nonneg j s]⟩

private theorem gap {A B : Type} (ν : Law F) (a : F → A) (b : F → B) (s : F → S) :
    ν.given a b - ν.given a s ≤ ν.given s b := by
  have k := ν.given_le a (f := s) (g := fun w => (s w,b w)) (fun _ _ e => congrArg Prod.fst e)
  have j := ν.H_mono (f := fun w => (a w,b w)) (g := fun w => (a w,s w,b w))
    (fun _ _ e => congrArg (fun t => (t.1,t.2.2)) e)
  unfold given at k ⊢
  linarith only [k,j]

/-- The two conditional costs and the entropy cost of the
decoded symbols. The refinements may reveal additional state
information as long as their mutual information does not rise. -/
theorem ExactCodeOn.common {h : ν.Push (μ.iid n) z} (g : ρ.Push μ p)
    (a : ExactCodeOn h y (g.observe t) r v) (k : r ≤ n)
    (f : ∀ i, FactorsThrough (words n x i ∘ z) (y i))
    (same : info ν y ≤ info (μ.iid n) (words n x)) :
    let j := part x Finset.univ
    r * ρ.given (j ∘ p) t ≤ n * v ∧
    r * (μ.given id j - ρ.given p t) ≤ 2 * (n * v) + n * (info μ x - μ.H j) ∧
    r * ρ.H t ≤ 2 * (n * v) + n * info μ x := by
  intro j
  obtain ⟨A,Q,_,_,δ,u,s,d,w,c,l⟩ := a
  let i := Fin.castLEEmb k
  have e := l.decisions i.injective le_rfl
  rw [← g.observe_word] at e
  let b := word n j ∘ (z ∘ u)
  let a' := fun i => y i ∘ u
  have read (i) : FactorsThrough b (a' i) := fun _ _ e => funext fun q =>
    visible x _ (Finset.mem_univ i) (congrFun (f i e) q)
  obtain ⟨h₁,h₂,h₃⟩ := common_bounds (ν := δ) (s := s) read
  have h₄ : info δ a' ≤ n * info μ x := (info_pull w y).trans_le
    (same.trans_eq (info_words μ x n))
  have h₅ : δ.H b = n * μ.H j := ((w.comp h).H _).trans (μ.iid_H n j)
  change objective δ a' s ≤ _ at c
  refine ⟨?_,?_,?_⟩
  · have u' := Push.entropy_eq e (word r j)
    have v : δ.given (word r j ∘ (view i ∘ (z ∘ u))) s ≤ δ.given b s := by
      rw [δ.given_split_of_factor (f := word r j ∘ (view i ∘ (z ∘ u))) (g := b)
        (fun _ _ d => congrArg (view i) d)]
      exact le_add_of_nonneg_right (δ.given_nonneg _ _)
    exact (ρ.iid_given r (j ∘ p) t).symm.trans_le
      (u'.symm.trans_le (v.trans (h₁.trans c)))
  · have d₁ := gap δ (view i ∘ (z ∘ u)) b s
    have d₂ : δ.given (view i ∘ (z ∘ u)) b = r * μ.given id j :=
      ((w.comp h).given (view i) (word n j)).trans (Push.given_view μ id j i.injective)
    rw [d₂,Push.state_entropy_eq e,iid_given] at d₁
    linarith only [d₁,h₂,h₄,h₅,c]
  have l' := l.law i.injective le_rfl
  rw [← g.observe_word] at l'
  have v' : δ.SameLaw (view i ∘ d) (ρ.iid r) (word r t) :=
    (Push.joint_of_observe l').map Prod.snd
  have d := ((ρ.iid_H r t).symm.trans v'.entropy.symm).trans_le
    (δ.H_mono (g := s) fun _ _ e => congrArg (view i) (l.read e))
  linarith only [d,h₃,h₄,c]

end Rati.Condensation.TwoReader.Experiment

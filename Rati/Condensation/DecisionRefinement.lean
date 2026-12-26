/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.DecisionStability

/-!
# Carrying a common record to finer observations
-/

noncomputable section
namespace Rati.Condensation.TwoReader
open Set Rati.Learning Law

variable {E D X Z : Type} [Fintype E] [Fintype D]
    {μ : Law E} {ν : Law D} {π : D → E} {x : Bool → E → X}

/-- Transplant a *particular* common message to any refinement
at fixed information, retaining the joint law of source and message.
The private slots can now carry both enlarged observations. -/
theorem lift_shared {F S : Type} [Fintype F] {ρ : Law F} {z : F → E}
    {y : Bool → D → Z} (push : ν.Push μ π)
    (reads : ∀ i, Function.FactorsThrough (x i ∘ π) (y i))
    (le : info ν y ≤ info μ x) (base : ρ.Push μ z) (s : F → S) :
    ∃ (T : Type) (_ : Fintype T) (ξ : Law T) (u : T → D) (v : T → F),
      Law.Coupling ν ρ π z ξ u v ∧
      objective ξ (fun i => y i ∘ u) (s ∘ v) ≤ objective ρ (fun i => x i ∘ z) s := by
  obtain ⟨T,inst,ξ,u,v,c⟩ := Law.couple push base
  refine ⟨T,inst,ξ,u,v,c,?_⟩
  have r (i) : Function.FactorsThrough ((x i ∘ z) ∘ v) (y i ∘ u) := by
    intro a b e
    change x i (z (v a)) = x i (z (v b))
    rw [← c.agree,← c.agree]
    exact reads i e
  have same : info ξ (fun i => y i ∘ u) ≤ info ρ (fun i => x i ∘ z) := by
    rw [info_pull c.fst,info_pull base]
    exact le
  exact (objective_refinement c.snd r same _).trans_eq (objective_pull c.snd _ _)

open Filter
variable {A J : Type} {loss : J → X × X → A → ℝ} {k : ℕ}
    {v : ℝ} {t : J → ℝ} {z : D → Fin k → E} {y : Bool → D → Z}

/-- Exact recovery of the refined reports with tasks still evaluated
on the original source. As usual the private slots may be raw. -/
def PlaysOn (ν : Law D) (y : Bool → D → Z) (z : D → Fin k → E)
    (x : Bool → E → X) (loss : J → X × X → A → ℝ) (v : ℝ) (t : J → ℝ) :=
  ∃ (F B : Type) (_ : Fintype F) (ρ : Law F) (r : F → D) (s : F → B) (d : B → Fin k → A),
    ρ.Push ν r ∧ objective ρ (fun i => y i ∘ r) s ≤ k * v ∧
    ∀ j, testLoss x ρ (z ∘ r) s d (loss j) = k * t j

theorem Plays.refine (h : Plays μ x loss k v t) (push : ν.Push (μ.iid k) z)
    (reads : ∀ i, Function.FactorsThrough (words k x i ∘ z) (y i))
    (le : info ν y ≤ info (μ.iid k) (words k x)) :
    PlaysOn ν y z x loss v t := by
  obtain ⟨F,_,ρ,p,C,s,d,hp,dec,b,c⟩ := h
  obtain ⟨T,inst,ξ,u,w,a,r⟩ := lift_shared push reads le hp (s Finset.univ)
  refine ⟨T,_,inst,ξ,u,_,d,a.fst,r.trans ((lower ρ dec).trans b),fun j => ?_⟩
  have eq : z ∘ u = p ∘ w := funext a.agree
  rw [eq]
  exact (a.snd.expect (fun e =>
    ∑ i, loss j (reports x (p e i)) (d (s Finset.univ e) i))).trans (c j)

theorem PlaysOn.feasible (h : PlaysOn ν y z x loss v t) (hk : 0 < k)
    (push : ν.Push (μ.iid k) z)
    (reads : ∀ i, Function.FactorsThrough (words k x i ∘ z) (y i))
    (le : info ν y ≤ info (μ.iid k) (words k x)) :
    Feasible μ x loss v t := by
  obtain ⟨F,B,_,ρ,r,s,d,p,c,b⟩ := h
  have base := p.comp push
  have fine (i) : Function.FactorsThrough (words k x i ∘ (z ∘ r)) (y i ∘ r) :=
    fun _ _ e => reads i e
  have same := (info_pull p y).trans_le (le.trans_eq (info_pull base _).symm)
  exact feasible_of_word hk base d ((tension_refinement ρ s fine same).trans
    ((tension_le _ _ _).trans c)) b

/-- Even with different refinements at each length, the entire
limiting decision region is unchanged. -/
theorem playable_refinement_iff [Finite A] [Finite J]
    {W R : ℕ → Type} [∀ k, Fintype (W k)] (ρ : ∀ k, Law (W k))
    (p : ∀ k, W k → Fin k → E) (u : ∀ k, Bool → W k → R k)
    (push : ∀ k, (ρ k).Push (μ.iid k) (p k))
    (reads : ∀ k i, Function.FactorsThrough (words k x i ∘ p k) (u k i))
    (le : ∀ k, info (ρ k) (u k) ≤ info (μ.iid k) (words k x)) :
    (∀ ε : ℝ, 0 < ε → ∀ᶠ k : ℕ in atTop,
      ∃ b, PlaysOn (ρ k) (u k) (p k) x loss (v+ε) b ∧ ∀ j, |b j - t j| ≤ ε) ↔
      Playable μ x loss v t := by
  constructor
  · intro ok
    apply playable_iff.mpr
    apply feasible_closed
    intro ε he
    obtain ⟨k,hk,b,h,c⟩ := ((eventually_gt_atTop (0:ℕ)).and (ok ε he)).exists
    exact ⟨b,h.feasible hk (push k) (reads k) (le k),c⟩
  intro ok ε he
  filter_upwards [ok ε he] with k h
  obtain ⟨b,r,c⟩ := h
  exact ⟨b,r.refine (push k) (reads k) (le k),c⟩

end Rati.Condensation.TwoReader

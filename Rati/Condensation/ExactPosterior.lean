/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ExactEntropy
import Rati.Condensation.ExactMessage

/-!
# Testing exact views with the public posterior

Two conditions suffice after decoding. The named labels have the
correct distribution, and given the *entire* message the corresponding
state posterior is a product of the original one-letter posteriors.
These conditions are also necessary.
-/

noncomputable section
namespace Rati.Condensation.Law
open Real Set Rati.Learning

open Marginal Function

variable {E F G S D : Type} [Fintype E] [Fintype F] [Fintype G]
    {μ : Law E} {ν : Law F} {ρ : Law G} {k n r : ℕ}
    {s : F → S} {y : F → D} {z : F → E} {x : G → E} {t : G → D}

omit [Fintype E] in
theorem joint_iff_posterior :
    ν.SameLaw (fun a => (z a,y a)) ρ (fun a => (x a,t a)) ↔
      ν.SameLaw y ρ t ∧ ∀ w, ν.posterior z y (y w) = ρ.posterior x t (y w) := by
  constructor
  · intro e
    have a : ν.SameLaw y ρ t := e.map Prod.snd
    refine ⟨a,fun w => ?_⟩
    funext u
    rw [posterior,posterior,e,a]
  rintro ⟨b,g⟩ ⟨u,v⟩
  rw [← ν.posterior_weight,← ρ.posterior_weight,← b]
  rcases (ν.mass_nonneg y v).eq_or_lt with h|h
  · rw [← h,zero_mul,zero_mul]
  obtain ⟨w,rfl⟩ := (ν.mass_pos_iff y v).mp h
  rw [g]

variable [Fintype S] [Fintype D]

theorem Push.read_iff_posterior (a : ν.Push μ z) (p : ρ.Push μ x) (h : FactorsThrough y s) :
    (a.observe y = p.observe t ∧ (p.observe t).BlackwellDominates (a.observe s)) ↔
      ν.SameLaw y ρ t ∧ ∀ w, ν.posterior z s (s w) = ρ.posterior x t (y w) := by
  have f : (a.observe s).BlackwellDominates (a.observe y) := by
    have := ν.nonempty.map y
    obtain ⟨d,e⟩ := (factorsThrough_iff y).mp h
    rw [e]
    exact ⟨_,a.observe_map s d⟩
  constructor
  · rintro ⟨o,g⟩
    obtain ⟨b,k⟩ := joint_iff_posterior.mp (joint_of_observe o)
    rw [← o] at g
    exact ⟨b,fun w => (funext ((ν.given_eq_iff_posterior z h).mp
      ((recover_iff f).mp g) w)).trans (k w)⟩
  rintro ⟨b,k⟩
  have m : ν.given z s = ν.given z y := by
    apply ν.given_eq_of_read _ h
    intro u i j e
    dsimp only
    rw [k,k,e]
  have g := (ν.given_eq_iff_posterior z h).mp m
  have o := (joint_iff_posterior.mpr ⟨b,fun w => (funext (g w)).symm.trans (k w)⟩).observe a p
  exact ⟨o,o ▸ (recover_iff f).mpr m⟩

omit [Fintype E] [Fintype D] in
theorem iid_posterior (ρ : Law G) (x : G → E) (t : G → D) (a : Fin k → D) (u : Fin k → E) :
    (ρ.iid k).posterior (word k x) (word k t) a u =
      ∏ i, ρ.posterior x t (a i) (u i) := by
  simp only [posterior,pair_word_mass,iid_mass,Finset.prod_div_distrib]

theorem Push.exact_iff_posterior {z : F → Fin n → E} {y : F → Fin n → D}
    (a : ν.Push (μ.iid n) z) (p : ρ.Push μ x) (h : FactorsThrough y s) :
    a.ExactViews s y (p.observe t) r ↔
      ∀ ⦃k : ℕ⦄ ⦃j : Fin k → Fin n⦄, Injective j → k ≤ r →
        ν.SameLaw (view j ∘ y) (ρ.iid k) (word k t) ∧
        ∀ w u, ν.posterior (view j ∘ z) s (s w) u =
          ∏ i, ρ.posterior x t (y w (j i)) (u i) := by
  have e {k : ℕ} {j : Fin k → Fin n} (l : Injective j) :=
    (a.select l).read_iff_posterior (s := s) (y := view j ∘ y) (t := word k t) (p.iid k)
      (fun _ _ b => congrArg (view j) (h b))
  constructor
  · intro c k j l b
    have m := e l
    rw [p.observe_word t] at m
    obtain ⟨o,g⟩ := m.mp ⟨c.law l b,c.recover l b⟩
    exact ⟨o,fun w u => (congrFun (g w) u).trans (iid_posterior ρ x t _ _)⟩
  intro c
  have d {k : ℕ} {j : Fin k → Fin n} (l : Injective j) (b : k ≤ r) :
      (a.select l).observe (view j ∘ y) = (p.observe t).power k ∧
        ((p.observe t).power k).BlackwellDominates ((a.select l).observe s) := by
    rw [← p.observe_word,e l]
    exact ⟨(c l b).1,fun w => funext fun u =>
      ((c l b).2 w u).trans (iid_posterior ρ x t _ _).symm⟩
  exact ⟨h,fun _ _ l b => (d l b).1,fun _ _ l b => (d l b).2⟩

end Rati.Condensation.Law

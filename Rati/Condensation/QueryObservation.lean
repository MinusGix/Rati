/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Condensation.DeterministicFile
import Rati.Condensation.ObservationSeed
import Rati.Condensation.DecisionPosterior
import Rati.Condensation.ResampleCharge

/-!
# A public query after storage

The input is X, and I is an independent query revealed to the
reader after the file is written. The state of interest can be any
function of the input and the query. A random coordinate of a word
is one instance.
-/

noncomputable section
namespace Rati.Condensation.Law
open Real Set Rati.Learning Function

variable {E F X I S D : Type} [Fintype E] [Fintype F] [Fintype X]
    [Fintype I] [Fintype S] [Fintype D] {μ : Law X} {ν : Law F}
    {θ : Law E} {τ : Law I} {x : F → X} {z : X × I → E}

theorem Push.dominates_cells {u : F → E} (a : ν.Push θ u) {f : F → S} {g : F → D}
    (split : ∀ w, (∀ v, f v = f w → g v = g w) ∨ (∀ v, f v = f w → u v = u w)) :
    (a.observe f).BlackwellDominates (a.observe g) := by
  classical
  let q w := (f w,g w)
  have k : (a.observe q).BlackwellDominates (a.observe f) := ⟨_,a.observe_map q Prod.fst⟩
  have e : ν.given u q = ν.given u f := by
    apply TwoReader.Rectangular.given_of_cells _ _ (fun _ _ h => congrArg Prod.fst h)
    intro w
    exact (split w).imp_left fun j v h => Prod.ext h (j v h)
  exact ((Push.recover_iff k).mpr e).trans ⟨_,a.observe_map q Prod.snd⟩

def Push.queried (p : ν.Push μ x) (a : (μ.prod τ).Push θ z) (s : F → S) :
    Channel E (S × I) ℝ :=
  ((p.prod_right τ).comp a).observe (fun w => (s w.1,w.2))

theorem Push.queried_pull (p : ν.Push μ x) (a : (μ.prod τ).Push θ z) (f : X → S) :
    p.queried a (f ∘ x) = μ.push_id.queried a f := by
  ext e b
  rw [queried,queried,observe_apply,observe_apply]
  exact congrArg (· / θ.p e) ((p.prod_right τ).mass (fun w => (z w,(f w.1,w.2))) (e,b))

theorem Push.announcement (p : ν.Push μ x) (a : (μ.prod τ).Push θ z)
    (s : F → S) (f : X → S ⊕ X) (ok : ∀ i, f (x i) = .inl (s i) ∨ f (x i) = .inr (x i)) :
    (μ.push_id.queried a f).BlackwellDominates (p.queried a s) := by
  rw [← p.queried_pull a f]
  apply Push.dominates_cells
  intro w
  rcases ok w.1 with l|r
  · left
    intro u e
    obtain ⟨e₁,e₂⟩ := Prod.mk.inj e
    refine Prod.ext ?_ e₂
    rcases ok u.1 with k|k
    · exact Sum.inl.inj (k.symm.trans (e₁.trans l))
    exact (Sum.inr_ne_inl (k.symm.trans (e₁.trans l))).elim
  right
  intro u e
  obtain ⟨e₁,e₂⟩ := Prod.mk.inj e
  apply congrArg z
  refine Prod.ext ?_ e₂
  rcases ok u.1 with k|k
  · exact (Sum.inl_ne_inr (k.symm.trans (e₁.trans r))).elim
  exact Sum.inr.inj (k.symm.trans (e₁.trans r))

open Classical in
def cellScore (τ : Law I) (z : X × I → E) (x : F → X) (s : F → S)
    (d : Channel (S × I) D ℝ) (k : E × D) (w : F) :=
  τ.p.expect (fun i => if z (x w,i) = k.1 then d (s w,i) k.2 else 0)

theorem Push.queried_cell (p : ν.Push μ x) (a : (μ.prod τ).Push θ z) (s : F → S)
    (d : Channel (S × I) D ℝ) (e : E) (b : D) :
    θ.p e * d.comp (p.queried a s) e b = ν.p.expect (cellScore τ z x s d (e,b)) := by
  classical
  let k : (ν.prod τ).Push θ (z ∘ Prod.map x id) := (p.prod_right τ).comp a
  let f (w : F × I) := (s w.1,w.2)
  have h : θ.p e * d.comp (p.queried a s) e b =
      (ν.prod τ).p.expect (fun w => if z (x w.1,w.2) = e then d (f w) b else 0) := by
    change θ.p e * d.comp (k.observe f) e b = _
    simp only [Channel.comp_apply,Finset.mul_sum,← mul_assoc,k.observe_mass,
      Law.mass,Finset.sum_mul,ProbDist.expect]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    rintro ⟨w,i⟩ _
    by_cases h : z (x w,i) = e <;> simp [h,ite_mul]
  exact h.trans (prod_expect _ _ _)

end Rati.Condensation.Law

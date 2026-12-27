/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ExactLabels
import Rati.Condensation.TapeArray

/-!
# Transport of exact views between equivalent experiments

Use the common posterior as the intermediate observation. A finite
seed per position realizes the new labels on an extension. Those
seeds are used to construct the coupling and need not be published.
-/

noncomputable section
namespace Rati.Condensation.Law
open Real Set Rati.Learning

open Marginal Function
variable {E F G A U S X D C : Type} [Fintype E] [Fintype F] [Fintype G] [Fintype A]
    [Fintype U] [Fintype C] [Fintype S] [Fintype D]
    {μ : Law E} {ν : Law F} {ρ : Law G} {κ : Law U} {δ : Law A}
    {n k r : ℕ} {z : F → Fin n → E} {s : F → S} {y : F → Fin n → C}
    {p : G → E} {t : G → D} {x : Bool → F → X} {v : ℝ}
    {b : A → C} {a : A → E} {K : Channel E C ℝ} {L : Channel E D ℝ}

omit [Fintype C] in
/-- Apply a fresh independent seed at each inspected position.
The original tuple may have been produced by an arbitrary code. -/
theorem SameLaw.with_seed {j : Fin k → Fin n} (u : Injective j)
    (l : ν.SameLaw (view j ∘ y) (δ.iid k) (word k b)) (κ : Law U) (f : C × U → G)
    (e : (δ.prod κ).Push ρ (f ∘ Prod.map b id)) :
    (ν.prod (κ.iid n)).Push (ρ.iid k)
      (fun w i => f (y w.1 (j i),w.2 (j i))) := by
  have m : (ν.prod (κ.iid n)).SameLaw (Prod.map (view j ∘ y) (view j))
      ((δ.iid k).prod (κ.iid k)) (Prod.map (word k b) id) := by
    intro v
    rw [prod_mass,prod_mass,l,(κ.iid k).push_id]
    exact congrArg (_ * ·) (tensor_view (fun _ => κ) u v.2)
  have c := (Tape.paired δ κ k).comp (e.iid k)
  exact fun v => (m.map (word k f ∘ Tape.join) v).trans (c v)

theorem Push.ExactViews.coupling {h : ν.Push (μ.iid n) z}
    (w : h.ExactViews s y K r) (g : ρ.Push μ p) (eq : K.decisions = (g.observe t).decisions) :
    ∃ (U : Type) (_ : Fintype U) (κ : Law U) (d : F × (Fin n → U) → Fin n → D),
      LabelCoupling (ν.prod (κ.iid n)) (z ∘ Prod.fst) (s ∘ Prod.fst) d ρ p t r := by
  obtain ⟨A,_,δ,a,b,o,rfl⟩ := μ.realize_channel K
  obtain ⟨U,_,κ,f,e,bk,dep⟩ := (Push.posterior_law eq).independent_seed
  have := ρ.nonempty
  obtain ⟨d,hd⟩ := (factorsThrough_iff f (f := Prod.map b id)).mp (fun _ _ l =>
    dep (Prod.ext (congrArg (δ.posterior a b) (congrArg Prod.fst l)) (congrArg (@Prod.snd C U) l)))
  subst f
  refine ⟨U,inferInstance,κ,fun w i => t (d (y w.1 i,w.2 i)),?_⟩
  intro k j u r'
  obtain ⟨l,q⟩ := (h.exact_iff_posterior o w.read).mp w u r'
  have m := l.with_seed u κ d e
  refine ⟨m.mass (word k t),fun w v => ?_⟩
  refine (congrFun ((ν.prod_fst (κ.iid n)).posterior_pull (view j ∘ z) s _) v).trans
    ((q w.1 v).trans ?_)
  obtain ⟨a',ea⟩ := l.realize w.1
  refine Finset.prod_congr rfl fun i _ => ?_
  have r : b (a' i) = y w.1 (j i) := congrFun ea i
  dsimp only
  rw [← r]
  exact congrFun (bk (a' i,w.2 (j i))).symm (v i)

open TwoReader TwoReader.Experiment

/-- Charge for changing the names and multiplicities of labels,
in terms of the actual surprise of the old message. -/
theorem Push.ExactViews.relabel {h : ν.Push (μ.iid n) z}
    (w : h.ExactViews s y K r) (eq : K.decisions = L.decisions) (B : ℝ)
    (c : objective ν x s +
      (listSize (Fintype.card D) n r * exp (-B) + ν.shortfall s B) ≤ n * v) :
    ExactCodeOn h x L r v := by
  obtain ⟨G,_,ρ,p,t,g,rfl⟩ := μ.realize_channel L
  obtain ⟨U,_,κ,d,j⟩ := w.coupling g eq
  have k := ν.prod_fst (κ.iid n)
  have l : (ν.prod (κ.iid n)).SameLaw (s ∘ Prod.fst) ν s := k.mass s
  rw [← objective_pull k x s,← l.shortfall] at c
  exact ExactCodeOn.comp k (j.code (k.comp h) g B c)

end Rati.Condensation.Law

/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ExactCode
import Rati.Condensation.RefinedCode

/-!
# Exact views survive information-preserving refinements

Refine the reports or add independent private masks. The same source
word and the same public message have a coupling on the refinement,
so all selected experiments and their decoders survive together.
-/

noncomputable section
namespace Rati.Condensation.TwoReader.Experiment
open Real Set Rati.Learning Law

open Marginal Filter

variable {E X F Y D : Type} [Fintype E] [Fintype F] [Fintype D]
    {μ : Law E} {ν : Law F} {n r : ℕ} {p : F → Fin n → E}
    {x : Bool → E → X} {y : Bool → F → Y} {K : Channel E D ℝ} {v : ℝ}

def ExactCodeOn (h : ν.Push (μ.iid n) p) (y : Bool → F → Y) (K : Channel E D ℝ)
    (r : ℕ) (v : ℝ) : Prop :=
  ∃ (G S : Type) (_ : Fintype G) (_ : Fintype S) (ρ : Law G)
      (u : G → F) (s : G → S) (d : G → Fin n → D) (w : ρ.Push ν u),
    objective ρ (fun i => y i ∘ u) s ≤ n * v ∧ (w.comp h).ExactViews s d K r

theorem ExactCodeOn.mono {h : ν.Push (μ.iid n) p} (a : ExactCodeOn h y K r v)
    {m : ℕ} {u : ℝ} (b : v ≤ u) (k : m ≤ r) : ExactCodeOn h y K m u := by
  obtain ⟨G,S,_,_,ρ,f,s,d,w,c,t⟩ := a
  exact ⟨G,S,inferInstance,inferInstance,ρ,f,s,d,w,c.trans
    (mul_le_mul_of_nonneg_left b (Nat.cast_nonneg _)),t.read,fun _ _ i l => t.law i (l.trans k),
    fun _ _ i l => t.recover i (l.trans k)⟩

/-- Absorb an intermediate extension of the source into the code. -/
theorem ExactCodeOn.comp {G : Type} [Fintype G] {ρ : Law G} {f : G → F}
    {h : ν.Push (μ.iid n) p} (w : ρ.Push ν f)
    (a : ExactCodeOn (w.comp h) (fun i => y i ∘ f) K r v) : ExactCodeOn h y K r v := by
  obtain ⟨A,S,_,_,σ,g,s,d,l,b,e⟩ := a
  exact ⟨A,S,inferInstance,inferInstance,σ,f ∘ g,s,d,l.comp w,b,e⟩

theorem exact_on_id :
    ExactCodeOn (μ.iid n).push_id (words n x) K r v ↔ ExactCode μ x K n r v := Iff.rfl

theorem ExactCodeOn.best_bound {h : ν.Push (μ.iid n) p}
    (a : ExactCodeOn h y K r v) : ν.bestExcess y ≤ n * v := by
  obtain ⟨G,S,i,j,ρ,u,s,d,w,f,_⟩ := a
  exact ((best_le (x := y) w (raw_decodes _ s)).trans_eq (raw_worst _ _ _)).trans f

theorem ExactCode.refine (c : ExactCode μ x K n r v) (h : ν.Push (μ.iid n) p)
    (reads : ∀ i, Function.FactorsThrough (words n x i ∘ p) (y i))
    (same : info ν y ≤ info (μ.iid n) (words n x)) :
    ExactCodeOn h y K r v := by
  obtain ⟨G,S,i,j,ρ,u,s,d,w,f,a⟩ := c
  obtain ⟨T,t,ξ,b,z,g,l⟩ := lift_shared h reads same w s
  have e {A : Type} [Fintype A] (q : G → A) {k : ℕ} {j : Fin k → Fin n}
      (inj : Function.Injective j) :
      ((g.fst.comp h).select inj).observe (q ∘ z) = (w.select inj).observe q := by
    ext x v
    rw [Push.observe_apply,Push.observe_apply,← g.snd.mass]
    simp only [Function.comp_apply,g.agree]
    rfl
  refine ⟨T,S,t,j,ξ,b,s ∘ z,d ∘ z,g.fst,l.trans f,fun _ _ m => a.read m,?_,?_⟩
  · intro k j inj m
    exact (e (view j ∘ d) inj).trans (a.law inj m)
  intro k j inj m
  rw [e s inj]
  exact a.recover inj m

theorem ExactCodeOn.sampled [NeZero n] {h : ν.Push (μ.iid n) p}
    (a : ExactCodeOn h y K r v) (b : 1 ≤ r) : CodeOn h y K v 0 0 := by
  obtain ⟨G,S,i,j,ρ,u,s,d,w,f,g⟩ := a
  obtain ⟨l,m⟩ := g.sampled b
  exact ⟨G,S,i,j,ρ,u,s,w,f,Channel.simulates_zero.mpr l,Channel.simulates_zero.mpr m⟩

theorem ExactCode.masked {U V : Type} [Fintype U] [Fintype V] (a : ExactCode μ x K n r v)
    (α : Law U) (β : Law V) :
    ExactCodeOn ((μ.iid n).prod_fst (α.prod β)) (TwoReader.masked (words n x)) K r v :=
  a.refine _ (fun _ _ _ e => congrArg Prod.fst e) (info_masked _ _ _ _).le

variable {A B : ℕ → Type} [∀ k, Fintype (A k)]
    {ρ : ∀ k, Law (A k)} {z : ∀ k, A k → Fin k → E} {u : ∀ k, Bool → A k → B k}
    {w : ∀ k, (ρ k).Push (μ.iid k) (z k)}

def ExactOn (w : ∀ k, (ρ k).Push (μ.iid k) (z k)) (u : ∀ k, Bool → A k → B k)
    (K : Channel E D ℝ) (v : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ k r : ℕ, 1 ≤ r → (r:ℝ) ≤ δ * k →
    ExactCodeOn (w k) (u k) K r (v+ε)

theorem ExactAt.refine (a : ExactAt μ x K v)
    (reads : ∀ k i, Function.FactorsThrough (words k x i ∘ z k) (u k i))
    (same : ∀ k, info (ρ k) (u k) ≤ info (μ.iid k) (words k x)) : ExactOn w u K v := by
  intro ε e
  obtain ⟨δ,d,t⟩ := a ε e
  exact ⟨δ,d,fun k r l m => (t k r l m).refine (w k) (reads k) (same k)⟩

theorem ExactOn.dominated [Nonempty D] (a : ExactOn w u K v)
    (reads : ∀ k i, Function.FactorsThrough (words k x i ∘ z k) (u k i))
    (same : ∀ k, info (ρ k) (u k) ≤ info (μ.iid k) (words k x))
    (safe : ∀ k, stateGain (words k x) (w k) (u k) = 0) : Dominated μ x K v := by
  rw [← region_zero]
  apply of_approx
  intro ε e
  obtain ⟨δ,d,t⟩ := a ε e
  obtain ⟨k,b,g⟩ := ((eventually_gt_atTop 0).and
    (tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (1/δ)))).exists
  have : NeZero k := ⟨b.ne'⟩
  have c := t k 1 le_rfl (by rw [Nat.cast_one]; exact (div_le_iff₀' d).mp g)
  exact ((c.sampled le_rfl).region (reads k) (same k) (safe k)).mono le_rfl
    (le_add_of_nonneg_right e.le)

end Rati.Condensation.TwoReader.Experiment

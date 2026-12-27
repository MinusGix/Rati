/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ExactSample
import Rati.Condensation.ExperimentCode

/-!
# Exact public experiments on simultaneous subwords

The price is per letter. A fixed positive price allowance buys a
positive fraction of the block. The same message works for every
choice of positions up to that size.
-/

noncomputable section
namespace Rati.Condensation.TwoReader.Experiment
open Real Set Rati.Learning Law

open Filter Topology

variable {E X D : Type} [Fintype E] [Fintype D]
    (μ : Law E) (x : Bool → E → X) (K : Channel E D ℝ)

def ExactCode (n r : ℕ) (v : ℝ) : Prop :=
  ∃ (F S : Type) (_ : Fintype F) (_ : Fintype S) (ν : Law F)
      (z : F → Fin n → E) (s : F → S) (y : F → Fin n → D) (h : ν.Push (μ.iid n) z),
    objective ν (fun i => words n x i ∘ z) s ≤ n * v ∧ h.ExactViews s y K r

def ExactAt (v : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
    ∀ n r : ℕ, 1 ≤ r → (r:ℝ) ≤ δ * n → ExactCode μ x K n r (v+ε)

variable {μ x K} {n r : ℕ} {v ε : ℝ}

theorem ExactCode.mono {u : ℝ} {k : ℕ} (a : ExactCode μ x K n r v) (p : v ≤ u) (b : k ≤ r) :
    ExactCode μ x K n k u := by
  obtain ⟨F,S,f,g,ν,z,s,y,h,c,w⟩ := a
  exact ⟨F,S,f,g,ν,z,s,y,h,c.trans (mul_le_mul_of_nonneg_left p (Nat.cast_nonneg _)),
    w.read,fun _ _ q l => w.law q (l.trans b),fun _ _ q l => w.recover q (l.trans b)⟩

theorem ExactCode.sampled [NeZero n] (a : ExactCode μ x K n r v) (b : 1 ≤ r) :
    Code μ x K n v 0 0 := by
  obtain ⟨F,S,f,g,ν,z,s,y,h,c,w⟩ := a
  obtain ⟨u,t⟩ := w.sampled b
  exact ⟨F,S,f,g,ν,z,s,h,c,Channel.simulates_zero.mpr u,Channel.simulates_zero.mpr t⟩

theorem ExactAt.vanishing (a : ExactAt μ x K v) (e : 0 < ε) (r : ℕ → ℕ)
    (p : ∀ᶠ n in atTop, 1 ≤ r n)
    (q : Tendsto (fun n => (r n : ℝ) / (n : ℝ)) atTop (𝓝 0)) :
    ∀ᶠ n in atTop, ExactCode μ x K n (r n) (v+ε) := by
  obtain ⟨δ,u,c⟩ := a ε e
  filter_upwards [eventually_gt_atTop 0,p,q.eventually (gt_mem_nhds u)] with n l b d
  exact c _ _ b ((div_lt_iff₀ (Nat.cast_pos.mpr l)).mp d).le

theorem ExactAt.fixed (a : ExactAt μ x K v) (e : 0 < ε) (b : 1 ≤ r) :
    ∀ᶠ n in atTop, ExactCode μ x K n r (v+ε) :=
  a.vanishing e (fun _ => r) (Eventually.of_forall fun _ => b)
    (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)

theorem ExactAt.attainable (a : ExactAt μ x K v) : Attainable μ x K v := by
  intro ε e
  filter_upwards [a.fixed e (le_refl 1)] with n c
  intro h
  exact (c.sampled le_rfl).mono le_rfl e.le e.le

end Rati.Condensation.TwoReader.Experiment

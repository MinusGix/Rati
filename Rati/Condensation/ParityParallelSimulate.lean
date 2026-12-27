/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityParallelBlackwell
import Rati.Condensation.ParityParallelDivisibility

/-!
# Simultaneous replacement with lower costs and more informative messages
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Parallel
open Real Set Priority Local TwoReader Rati.Learning

variable {U V W Z : Type} [Fintype U] [Fintype V] [Fintype W] [Fintype Z]
  {μ : Law U} {ν : Law V} {σ : Law W} {τ : Law Z} {n : Noise} {S : Set Noise}

/-- If each visible event can be transferred at each noise under
consideration, one replacement suffices simultaneously. Either
the original reduction ever beats the bit price and its events
transfer, or sending the bit is always affordable. -/
theorem transfer_local {A : Type} [Fintype A] (f : Bool × U → A)
    (h : ∀ n ∈ S, ∀ q, Visible n μ q → Weak.HasEvent σ q) :
    ∃ (u v : W → Bool), Reduction μ f (σ.mass u true) (σ.mass v true) S := by
  obtain ⟨q,r,a,k,b⟩ := reduce_local μ f
  by_cases cheap : ∃ n ∈ S, revealPrice n.p q r < binEntropy n.p
  · obtain ⟨n,hn,low⟩ := cheap
    obtain ⟨⟨u,rfl⟩,⟨v,rfl⟩,_⟩ := visible_reveal (h n hn) a low
    exact ⟨u,v,a,fun m _ => k m (mem_univ m),b⟩
  obtain ⟨u,hu⟩ := Weak.HasEvent.full σ
  obtain ⟨v,hv⟩ := Weak.HasEvent.empty σ
  refine ⟨u,v,?_⟩
  rw [hu,hv]
  exact reduce_to_bit μ f fun m hm =>
    (le_of_not_gt fun lt => cheap ⟨m,hm,lt⟩).trans (k m (mem_univ m))

/-- A single translation of local messages, entirely independent of
the noise and the downstream decision. Each output has at most
three labels. The simulation concerns information about the two
bits. The discarded masks may be impossible to recover. -/
def Simulates (S : Set Noise) (μ : Law U) (ν : Law V) (σ : Law W) (τ : Law Z) : Prop :=
  ∀ {A B : Type} [Fintype A] [Fintype B] (f : Bool × U → A) (g : Bool × V → B),
    ∃ (u v : W → Bool) (w z : Z → Bool),
      ((experiment σ (reveal u v)).parallel (experiment τ (reveal w z))).BlackwellDominates
        ((experiment μ f).parallel (experiment ν g)) ∧
      ∀ n ∈ S, tableCosts n (Axis.ofMask σ) (Axis.ofMask τ)
          (send (reveal u v) (reveal w z)) ≤
        tableCosts n (Axis.ofMask μ) (Axis.ofMask ν) (send f g)

/-- Cost comparison alone is equivalent to simultaneous, informative
replacement of every encoder. -/
theorem simulates_iff : Simulates S μ ν σ τ ↔ ∀ n ∈ S, Reproduces n μ ν σ τ := by
  classical
  constructor
  · intro h n hn z ok
    obtain ⟨c,k⟩ := code_le ok
    obtain ⟨u,v,w,t,_,le⟩ := h c.1 c.2
    exact ⟨_,sent n σ τ (reveal u v) (reveal w t),(le n hn).trans k⟩
  intro h A B _ _ f g
  obtain ⟨u,v,a⟩ := transfer_local f (fun n hn => (visible_iff.mp (h n hn)).1)
  obtain ⟨w,z,b⟩ := transfer_local g (fun n hn => (visible_iff.mp (h n hn)).2)
  refine ⟨u,v,w,z,(a.dominates σ u v).parallel (b.dominates τ w z),fun n hn => ?_⟩
  rw [realize_reveals]
  exact a.costs_le hn b

theorem simulates_all_iff :
    Simulates univ μ ν σ τ ↔ Supplies μ σ ∧ Supplies ν τ := by
  simp only [simulates_iff,mem_univ,forall_const,all_iff]

theorem simulates_quarter :
    Simulates univ μ ν σ τ ↔ Reproduces quarter μ ν σ τ := by
  rw [simulates_all_iff,reproduce_iff quarter_test]

theorem simulates_grid {d e k l : ℕ} (a : EventGrid μ d) (b : EventGrid ν e)
    (c : EventGrid σ k) (f : EventGrid τ l) :
    Simulates univ μ ν σ τ ↔ d ∣ k ∧ e ∣ l := by
  rw [simulates_all_iff,grid_supplies a c,grid_supplies b f]

/-- One replacement works at every noise and for every subsequent
decision about the two bits. It uses the original masks. -/
theorem informative {A B : Type} [Fintype A] [Fintype B]
    (μ : Law U) (ν : Law V) (f : Bool × U → A) (g : Bool × V → B) :
    ∃ (u v : U → Bool) (w z : V → Bool),
      ((experiment μ (reveal u v)).parallel (experiment ν (reveal w z))).BlackwellDominates
        ((experiment μ f).parallel (experiment ν g)) ∧
      ∀ n : Noise, tableCosts n (Axis.ofMask μ) (Axis.ofMask ν)
          (send (reveal u v) (reveal w z)) ≤
        tableCosts n (Axis.ofMask μ) (Axis.ofMask ν) (send f g) := by
  have same : Simulates univ μ ν μ ν :=
    simulates_all_iff.mpr ⟨fun _ h => h,fun _ h => h⟩
  obtain ⟨u,v,w,z,a,k⟩ := same f g
  exact ⟨u,v,w,z,a,fun m => k m (mem_univ _)⟩

end Rati.Condensation.NoisyParity.Masks.Parallel

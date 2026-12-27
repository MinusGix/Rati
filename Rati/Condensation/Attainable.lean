/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.AppendCode
import Rati.Condensation.ExperimentRegion

/-!
# Exactly which experiments can a shared message present?

Even a single finite code gives a lower bound on the asymptotic
price. Conversely one can preserve what a code can simulate and
make the rest of the public observation redundant to any precision.
-/

noncomputable section
namespace Rati.Condensation.TwoReader.Experiment
open Real Set Rati.Learning Law

open Filter Topology

variable {E X D : Type} [Fintype E] [Fintype D]
    {μ : Law E} {x : Bool → E → X} {K : Channel E D ℝ} {v a b ε : ℝ}

/-- Only the direction from the message to the target matters
in the finite converse. -/
theorem of_price {F S : Type} [Fintype F] [Fintype S] {ν : Law F}
    {k : ℕ} [NeZero k] {z : F → Fin k → E} (h : ν.Push (μ.iid k) z) (s : F → S)
    (p : price (words k x) h s ≤ k * v)
    (f : (h.withIndex s).Simulates K a) :
    Region μ x K v a := by
  let q := sampledHistory (fun i w => z w i) s
  have d : (h.atPosition.observe q).BlackwellDominates (h.withIndex s) :=
    ⟨_,h.atPosition.observe_map q (fun t => (t.1.1,t.2))⟩
  refine ⟨_,_,inferInstance,inferInstance,_,_,q,h.atPosition,
    le_of_mul_le_mul_left ((sampled x h s).trans p) (Nat.cast_pos.mpr (NeZero.pos k)),?_⟩
  simpa only [zero_add] using (Channel.simulates_zero.mpr d).trans f

theorem of_message {F S : Type} [Fintype F] [Fintype S] {ν : Law F}
    {k : ℕ} [NeZero k] {z : F → Fin k → E} (h : ν.Push (μ.iid k) z) (s : F → S)
    (p : objective ν (fun i => words k x i ∘ z) s ≤ k * v)
    (f : (h.withIndex s).Simulates K a) :
    Region μ x K v a :=
  of_price h s ((price_le (words k x) h s).trans p) f

theorem Code.region {k : ℕ} [NeZero k] (c : Code μ x K k v a b) :
    Region μ x K v a := by
  obtain ⟨_,_,_,_,_,_,s,h,p,f,_⟩ := c
  exact of_message h s p f

variable [Nonempty D]

theorem of_approx (u : ∀ δ, 0 < δ → Region μ x K (v + δ) (a + δ)) :
    Region μ x K v a := by
  have t : Tendsto (fun δ => (v + δ,a + δ)) (𝓝[>] (0 : ℝ)) (𝓝 (v,a)) := by
    have d : Tendsto (fun δ : ℝ => δ) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
    simpa only [add_zero] using ((tendsto_const_nhds (x := v)).add d).prodMk_nhds
      ((tendsto_const_nhds (x := a)).add d)
  apply (region_closed μ x K).mem_of_tendsto t
  filter_upwards [self_mem_nhdsWithin] with δ e
  exact u δ e

/-- The forward tolerance holds with no increase. The reverse
tolerance can be taken arbitrarily close to the same number. -/
theorem Region.codes (r : Region μ x K v a) (e : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, ∀ [NeZero k], Code μ x K k (v + ε) a (a + ε) := by
  obtain ⟨F,B,i,j,ν,p,q,h,t,G,g⟩ := r
  let L := G.comp (h.observe q)
  have u : Dominated μ x L v := ⟨F,B,i,j,ν,p,q,h,t,G,rfl⟩
  have w : K.Simulates L a := by
    classical
    refine ⟨Channel.id,fun y => ?_⟩
    rw [Channel.id_comp,tvDist_symm]
    exact g y
  have z : L.Simulates K a := by
    classical
    exact ⟨Channel.id,by rw [Channel.id_comp]; exact g⟩
  filter_upwards [u.exact e] with k c hk
  obtain ⟨A,S,l,m,ρ,y,s,d,cost,f,b⟩ := c
  exact ⟨A,S,l,m,ρ,y,s,d,cost,by simpa only [zero_add] using f.trans z,w.trans b⟩

theorem region_iff :
    Region μ x K v a ↔ ∀ ε : ℝ, 0 < ε → ∀ᶠ k : ℕ in atTop, ∀ [NeZero k],
      Code μ x K k (v + ε) (a + ε) (a + ε) := by
  constructor
  · intro r ε e
    filter_upwards [r.codes e] with k c hk
    exact Code.mono c le_rfl (le_add_of_nonneg_right e.le) le_rfl
  intro u
  apply of_approx
  intro δ d
  obtain ⟨k,p,c⟩ := ((eventually_gt_atTop 0).and (u δ d)).exists
  have : NeZero k := ⟨p.ne'⟩
  exact Code.region c

/-- A finite target is attainable as the whole message and index
precisely when a single auxiliary at the budget can generate it. -/
theorem attainable_iff : Attainable μ x K v ↔ Dominated μ x K v := by
  rw [← region_zero,region_iff]
  simp only [Attainable,zero_add]

end Rati.Condensation.TwoReader.Experiment

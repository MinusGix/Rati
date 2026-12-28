/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityEventReduction
import Rati.Condensation.ParitySearchRange

/-!
# A uniform stability theorem for the two event probabilities

At a fixed noise strictly above the crossing, sufficiently cheap
records require both pinned events to arbitrary accuracy, in one
order or the other. The price tolerance works for all finite laws,
even as their alphabet sizes diverge.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Stability
open Real Set Rati.Learning TwoReader

open Priority Search

variable {U V : Type} [Fintype U] [Fintype V] {μ : Law U} {ν : Law V}
    {n : Noise} {δ : ℝ}

/-- Either reader can take the earlier position. -/
def Close (n : Noise) (μ : Law U) (ν : Law V) (δ : ℝ) :=
  matchesAt (Search.first n) (other n) δ μ.p ν.p

theorem Close.of_fits (h : Weak.Fits n μ ν) (d : 0 < δ) : Close n μ ν δ := by
  rw [Close,Search.first,other,optimum_eq_pinScore]
  have exact_hit {A : Type} [Fintype A] {α : Law A} {t : ℝ}
      (e : Weak.HasEvent α t) : near α.p t δ := near_iff.mpr ⟨_,e,by simpa using d⟩
  rcases h with ⟨a,b⟩|⟨a,b⟩
  · exact Or.inl ⟨exact_hit a,exact_hit b⟩
  exact Or.inr ⟨exact_hit a,exact_hit b⟩

private theorem compact_gap {Z : Type} [TopologicalSpace Z] {K : Set Z}
    {g : Z → ℝ} {P : Z → Prop} {v : ℝ} (hc : IsCompact K) (hg : Continuous g)
    (op : IsOpen {z | P z}) (strict : ∀ z ∈ K, ¬ P z → v < g z) :
    ∃ η > (0:ℝ), ∀ z ∈ K, g z < v + η → P z := by
  let bad := K \ {z | P z}
  rcases bad.eq_empty_or_nonempty with empty|ne
  · refine ⟨1,one_pos,fun z hz _ => ?_⟩
    by_contra out
    have a : z ∈ bad := ⟨hz,out⟩
    rwa [empty,mem_empty_iff_false] at a
  obtain ⟨z,hz,m⟩ := (hc.diff op).exists_isMinOn ne hg.continuousOn
  refine ⟨_,sub_pos.mpr (strict z hz.1 hz.2),fun w hw lt => ?_⟩
  rw [add_sub_cancel] at lt
  by_contra miss
  exact lt.not_ge (m (show w ∈ bad from ⟨hw,miss⟩))

private theorem strict_table (high : star.p < n.p) (d : 0 < δ)
    {w : U → ℝ} {v : V → ℝ} (a : w ∈ Seed.weights U) (b : v ∈ Seed.weights V)
    (miss : ¬ matchesAt (Search.first n) (other n) δ w v) : optimum n < Table.value n.p w v := by
  obtain ⟨A,_,α,e,rfl⟩ := Seed.support a
  obtain ⟨B,_,β,f,rfl⟩ := Seed.support b
  rw [Table.value_eq]
  rw [matches_embedding] at miss
  refine (fixed_bounds n α β).1.lt_of_ne fun eq => ?_
  exact miss (Close.of_fits ((fixed_eq_iff.mp eq.symm).resolve_left high.not_ge) d)

/-- Work first on a compact product of two closed simplices. -/
theorem finite_gap (high : star.p < n.p) (d : 0 < δ) (k : ℕ) :
    ∃ η > (0:ℝ), ∀ w ∈ Seed.weights (Fin k), ∀ v ∈ Seed.weights (Fin k),
      Table.value n.p w v < optimum n + η → matchesAt (Search.first n) (other n) δ w v := by
  let g (z : (Fin k → ℝ) × (Fin k → ℝ)) := Table.value n.p z.1 z.2
  have pair : Continuous (fun z : (Fin k → ℝ) × (Fin k → ℝ) => (n.p,z)) :=
    continuous_const.prodMk continuous_id
  have cont := Table.continuous_value.comp pair
  change Continuous g at cont
  have hc := (Seed.weights_compact (Fin k)).prod (Seed.weights_compact (Fin k))
  obtain ⟨η,h,le⟩ := compact_gap hc cont (open_matches (Search.first n) (other n) δ)
    (fun _ a => strict_table high d a.1 a.2)
  exact ⟨η,h,fun w hw v hv => le (w,v) ⟨hw,hv⟩⟩

/-- The cost gap at fixed noise is uniform over arbitrary masks.
Preserve atoms of size at least half the requested tolerance. -/
theorem necessary (high : star.p < n.p) (d : 0 < δ) :
    ∃ η > (0:ℝ), ∀ {U V : Type} [Fintype U] [Fintype V] (μ : Law U) (ν : Law V),
      fixedValue n μ ν < optimum n + η → Close n μ ν δ := by
  obtain ⟨η,h,pos⟩ := finite_gap high (half_pos d) (size (δ/2))
  refine ⟨η,h,?_⟩
  intro U V _ _ μ ν low
  obtain ⟨A,B,_,_,α,β,ca,cb,a,b,le⟩ := bounded n μ ν (half_pos d)
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card A ≤ Fintype.card (Fin (size (δ/2))) by simpa using ca)
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card B ≤ Fintype.card (Fin (size (δ/2))) by simpa using cb)
  have l := pos _ (Seed.in_weights α e) _ (Seed.in_weights β f)
    ((Table.value_eq n α β e f).trans_lt (le.trans_lt low))
  rw [matches_embedding] at l
  have t := a.pair b l
  rwa [add_halves] at t

theorem necessary_records (high : star.p < n.p) (d : 0 < δ) :
    ∃ η > (0:ℝ), ∀ {U V E : Type} [Fintype U] [Fintype V] [Fintype E]
      {μ : Law U} {ν : Law V} {ρ : Law E} {proj : E → World U V}
      {Y : Finset Bool → Type} {a : (B : Finset Bool) → E → Y B},
      ρ.Push (law n μ ν) proj → Decodes (fun i => obs i ∘ proj) a →
        worst ρ (fun i => obs i ∘ proj) a < optimum n + η → Close n μ ν δ := by
  obtain ⟨η,h,g⟩ := necessary high d
  exact ⟨η,h,fun push dec low =>
    g _ _ ((fixed_le push dec).trans_lt low)⟩

end Rati.Condensation.NoisyParity.Masks.Stability

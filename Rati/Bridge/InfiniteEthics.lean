/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Bridge.HistoryOrder
import Rati.Irrationality.SoftEdges
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic.Linarith

/-!
# Comparing actions without assigning totals to infinite worlds

A profile records a score at each probe. The filter specifies which probes
count as sufficiently comprehensive. Only the score *gap* has to stabilize
for a finite comparison. See `docs/INFINITE_ETHICS.md`.
-/

namespace Rati.Bridge.InfiniteEthics

open Filter Topology
open Rati.Irrationality (concaveUtil)

section Profiles

variable {I J : Type*} {l : Filter I} {x y z : I → ℝ}

/-- At each positive tolerance, eventually the gap is at least minus that tolerance.
Use a nontrivial filter to avoid vacuous comparisons. -/
def AtLeast (l : Filter I) (x y : I → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ i in l, -ε ≤ x i - y i

/-- The real-valued tolerance rule preserves exact eventual weak comparisons.
The converse can fail when a nonzero disadvantage vanishes in the limit. -/
theorem AtLeast.of_germ (h : (y : Germ l ℝ) ≤ (x : Germ l ℝ)) : AtLeast l x y := by
  intro ε hε
  exact (Germ.coe_le.mp h).mono fun _ hi => (neg_nonpos.mpr hε.le).trans (sub_nonneg.mpr hi)

theorem AtLeast.refl (l : Filter I) (x : I → ℝ) : AtLeast l x x := by
  intro ε hε
  exact Eventually.of_forall fun i => by simpa using hε.le

theorem AtLeast.trans (hxy : AtLeast l x y) (hyz : AtLeast l y z) : AtLeast l x z := by
  intro ε hε
  filter_upwards [hxy _ (half_pos hε), hyz _ (half_pos hε)] with i h k
  linarith

/-- An admissible path preserves every weak comparison. -/
theorem AtLeast.along {k : Filter J} {f : J → I} (h : AtLeast l x y)
    (hf : Tendsto f k l) : AtLeast k (x ∘ f) (y ∘ f) :=
  fun ε hε => hf.eventually (h ε hε)

/-- Smoothing the gap preserves a weak comparison if the operation is
monotone and recovers the limit of every eventually constant profile.
For instance, take expectations over finite random horizons escaping to infinity. -/
theorem AtLeast.smooth {k : Filter J} (h : AtLeast l x y)
    (A : (I → ℝ) → J → ℝ) (mono : Monotone A)
    (recover : ∀ f c, (∀ᶠ i in l, f i = c) → Tendsto (A f) k (𝓝 c)) :
    AtLeast k (A (x - y)) 0 := by
  intro ε hε
  let f := fun i => min (x i - y i) (-(ε / 2))
  have lower : A f ≤ A (x - y) := mono (show f ≤ x - y from fun i => min_le_left _ _)
  have hf : ∀ᶠ i in l, f i = -(ε / 2) :=
    (h _ (half_pos hε)).mono fun _ hi => min_eq_right hi
  filter_upwards [(recover f _ hf).eventually_const_le (show -ε < -(ε / 2) by linarith)]
    with j hj
  simpa using hj.trans (lower j)

theorem offset_iff (l : Filter I) (x y b : I → ℝ) :
    AtLeast l (fun i => x i + b i) (fun i => y i + b i) ↔ AtLeast l x y := by
  simp only [AtLeast, add_sub_add_right_eq_sub]

theorem limit_iff [l.NeBot] {d : ℝ} (h : Tendsto (fun i => x i - y i) l (𝓝 d)) :
    AtLeast l x y ↔ 0 ≤ d := by
  constructor
  · intro hx
    apply le_of_forall_pos_le_add
    intro ε hε
    have : -ε ≤ d := ge_of_tendsto h (hx ε hε)
    linarith
  · intro hd ε hε
    exact h.eventually_const_le (by linarith)

end Profiles

section Unordered

variable {A : Type*}

/-- One finite set of gains must cover every finite collection of losses.
The two sets may overlap. Positive terms in the second can only help. -/
theorem finite_cover_iff (d : A → ℝ) (c : ℝ) :
    (∀ᶠ s : Finset A in atTop, c ≤ ∑ i ∈ s, d i) ↔
      ∃ p : Finset A, ∀ t : Finset A, c ≤ (∑ i ∈ p, d i) + ∑ i ∈ t, d i := by
  classical
  rw [eventually_atTop]
  constructor
  · rintro ⟨s, hs⟩
    refine ⟨s.filter (fun i => 0 ≤ d i), fun t => ?_⟩
    have h := hs (s ∪ t) Finset.subset_union_left
    rw [← Finset.sum_sdiff (Finset.subset_union_right : t ⊆ s ∪ t)] at h
    refine h.trans (add_le_add ?_ le_rfl)
    rw [Finset.sum_filter]
    refine le_trans (Finset.sum_le_sum (g := fun i => if 0 ≤ d i then d i else 0)
      fun i _ => by split <;> linarith) ?_
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro i hi
      simp only [Finset.mem_sdiff, Finset.mem_union] at hi
      exact hi.1.resolve_right hi.2
    · intro i _ _
      split <;> linarith
  · rintro ⟨p, hp⟩
    refine ⟨p, fun s hs => ?_⟩
    rw [← Finset.sum_sdiff hs, add_comm]
    exact hp _

/-- The approximate comparison agrees with unconditional summation whenever
the difference has a sum, with no summability assumptions on either world. -/
theorem compare_sum_iff {x y : A → ℝ} {d : ℝ} (h : HasSum (fun i => x i - y i) d) :
    AtLeast atTop (fun s : Finset A => ∑ i ∈ s, x i) (fun s => ∑ i ∈ s, y i) ↔ 0 ≤ d := by
  apply limit_iff
  simp_rw [← Finset.sum_sub_distrib]
  exact h

end Unordered

/-- Binary welfare on the integers. Simultaneously reflecting both worlds
preserves the ranking. Even these symmetries rule out completeness if
turning one zero into a one is strictly good. -/
theorem no_complete_ranking (r : Set ℤ → Set ℤ → Prop)
    (trans : ∀ a b c, r a b → r b c → r a c)
    (reflect : ∀ (k : ℤ) a b, r a b → r ((fun i => k - i) ⁻¹' a) ((fun i => k - i) ⁻¹' b))
    (improve : ∀ (s : Set ℤ) i, i ∉ s → ¬ r s (insert i s)) :
    ¬ ∀ a b, r a b ∨ r b a := by
  intro total
  have swap (a b : Set ℤ) (k : ℤ) (ha : (fun i => k - i) ⁻¹' a = b)
      (hb : (fun i => k - i) ⁻¹' b = a) : r a b := by
    rcases total a b with h | h
    · exact h
    · simpa only [ha, hb] using reflect k b a h
  let s : Set ℤ := {i | 0 < i}
  let t : Set ℤ := {i | i < 0}
  apply improve s 0 (by simp [s])
  apply trans s t (insert 0 s)
  · apply swap s t 0 <;> ext i <;> simp [s, t]
  · apply swap t (insert 0 s) (-1) <;> ext i <;> simp [s, t] <;> omega

section Copies

/-- A bounded value for realizing a type plus an independent weight per token. -/
noncomputable def copies (n : ℕ) (w : ℝ) : ℝ := concaveUtil 1 (n : ℝ) + w * n

theorem fixed_weight {w : ℝ} (hw : 0 < w) :
    Tendsto (fun n => copies n w) atTop atTop := by
  apply tendsto_atTop_mono _ (tendsto_natCast_atTop_atTop.const_mul_atTop hw)
  intro n
  unfold copies concaveUtil
  exact le_add_of_nonneg_left (by positivity)

/-- The scaling variable is the total token weight. Along w = c/(n+1)
the score tends to 1 + c, including the case of pure type value at c = 0. -/
theorem scaled_weight (c : ℝ) :
    Tendsto (fun n : ℕ => copies n (c / (n + 1 : ℝ))) atTop (𝓝 (1 + c)) := by
  have h : Tendsto (fun n : ℕ => 1 - 1 / (n + 1 : ℝ)) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  rw [← mul_one (1 + c)]
  refine (h.const_mul (1 + c)).congr fun n => ?_
  unfold copies concaveUtil
  field_simp
  ring

private theorem scaled_path {c : ℝ} (hc : 0 < c) :
    Tendsto (fun n : ℕ => (n, c / (n + 1 : ℝ))) atTop (atTop ×ˢ 𝓝[>] (0 : ℝ)) := by
  refine tendsto_id.prodMk (tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩)
  · simpa [div_eq_mul_inv] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul c
  · exact Eventually.of_forall fun n => show 0 < c / (n + 1 : ℝ) by positivity

/-- More copies and vanishing positive token weight, with no restriction on
their relative rates. Neither option is weakly better under all such probes. -/
theorem copies_incomparable :
    let l := (atTop : Filter ℕ) ×ˢ 𝓝[>] (0 : ℝ)
    let x := fun p : ℕ × ℝ => copies p.1 p.2
    let y := fun _ : ℕ × ℝ => (2 : ℝ)
    ¬ AtLeast l x y ∧ ¬ AtLeast l y x := by
  intro l x y
  constructor
  · intro h
    have hp := h.along (scaled_path (c := 1 / 2) (by norm_num))
    have := (limit_iff ((scaled_weight (1 / 2)).sub
      (tendsto_const_nhds (x := (2 : ℝ))))).mp hp
    norm_num at this
  · intro h
    have hp := h.along (scaled_path (c := 2) (by norm_num))
    have := (limit_iff ((tendsto_const_nhds (x := (2 : ℝ))).sub
      (scaled_weight 2))).mp hp
    norm_num at this

end Copies

end Rati.Bridge.InfiniteEthics

/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.MetricSpace.Sequences
import Rati.Math.Sperner

/-!
# Fixed Points over the Reals from Sperner's Lemma

`Sperner` proves approximate fixed-point theorems over the rationals. Here a limit is taken, which
gives exact statements over the reals. The points are not computed.

* **`exists_mem_all`**: if closed sets cover the simplex, such that every point lies in the set of
  one of its positive coordinates, then some point lies in all of them (the lemma of Knaster,
  Kuratowski and Mazurkiewicz).
* **`exists_fixed_point`**: every continuous map of the simplex to itself has a fixed point
  (Brouwer's theorem).
* **`exists_unbeatable`**: for prices from a compact convex set and a demand that varies
  continuously with them, there are prices in the set at which the demand gains nothing, whatever
  prices from the same set come next. The space may have infinitely many dimensions.
* **`exists_unbeatable_quotes`**: the same for quotes that are more than prices, and that are
  defined as limits where they do not follow from the prices.
-/

namespace Rati.Math

open scoped BigOperators
open Set Filter Topology Sperner Sperner.KuhnSimplex

/-! ## §1. Covering a simplex -/

section Covering

variable {d : ℕ}

/-- The lists of `d + 1` weights that are not negative and add up to one. -/
def Weights (d : ℕ) : Set (Fin (d + 1) → ℝ) := {y | (∀ j, 0 ≤ y j) ∧ ∑ j, y j = 1}

theorem isClosed_weights : IsClosed (Weights d) := by
  have h : Weights d = (⋂ j, {y | 0 ≤ y j}) ∩ {y | ∑ j, y j = 1} := by
    ext y
    simp [Weights]
  rw [h]
  exact (isClosed_iInter fun j => isClosed_le continuous_const (continuous_apply j)).inter
    (isClosed_eq (by fun_prop) continuous_const)

theorem isCompact_weights : IsCompact (Weights d) :=
  (isCompact_univ_pi fun _ => isCompact_Icc).of_isClosed_subset isClosed_weights
    fun y hy j _ => (⟨hy.1 j, hy.2 ▸ Finset.single_le_sum (fun i _ => hy.1 i)
      (Finset.mem_univ j)⟩ : y j ∈ Icc (0 : ℝ) 1)

/-- Some coordinate of a point of the grid is positive. -/
private theorem exists_bary_pos (N : ℕ) (v : Fin d → ℕ) : ∃ j : Fin (d + 1), 0 < bary N v j := by
  by_contra hno
  have hall : ∀ j : Fin (d + 1), bary N v j = 0 := fun j => by
    by_contra hne
    exact hno ⟨j, Nat.pos_of_ne_zero hne⟩
  have hle : ∀ m ≤ d + 1, extCoord N v m = 0 := fun m => by
    induction m with
    | zero => exact fun _ => rfl
    | succ m ih =>
      intro hm
      have h0 := ih (by omega)
      have hstep := hall ⟨m, by omega⟩
      unfold bary at hstep
      rw [h0] at hstep
      omega
  have htop := hle (d + 1) le_rfl
  simp [extCoord] at htop

/-- On each grid there is a small cell that touches all of the sets. -/
private theorem exists_cell {A : Fin (d + 1) → Set (Fin (d + 1) → ℝ)}
    (hcover : ∀ y ∈ Weights d, ∃ j, 0 < y j ∧ y ∈ A j) (N : ℕ) :
    ∃ y ∈ Weights d, ∀ j, ∃ z ∈ A j, ∀ i, |z i - y i| ≤ 1 / ((N : ℝ) + 1) := by
  let point : (Fin d → ℕ) → Fin (d + 1) → ℝ := fun v j => ((gridPoint N v j : ℚ) : ℝ)
  have hpick : ∀ v, ∃ j, 0 < bary N v j ∧ ((∃ j, 0 < bary N v j ∧ point v ∈ A j) →
      point v ∈ A j) := fun v => by
    by_cases h : ∃ j, 0 < bary N v j ∧ point v ∈ A j
    · obtain ⟨j, hj, hjA⟩ := h
      exact ⟨j, hj, fun _ => hjA⟩
    · obtain ⟨j, hj⟩ := exists_bary_pos N v
      exact ⟨j, hj, fun h' => absurd h' h⟩
  choose c hcpos hcA using hpick
  obtain ⟨σ, hσ⟩ := sperner_exists d N c fun v j hj heq => by
    have := hcpos v
    rw [heq] at this
    omega
  have hmem : ∀ k, point (σ.vertex k) ∈ Weights d := fun k => by
    have h := gridPoint_inSimplex (σ.vertex_le k) (σ.vertex_mono k)
    refine ⟨fun j => Rat.cast_nonneg.mpr (h.1 j), ?_⟩
    have h2 : ((∑ j, gridPoint N (σ.vertex k) j : ℚ) : ℝ) = 1 := by rw [h.2]; norm_num
    simpa only [point, Rat.cast_sum] using h2
  refine ⟨point (σ.vertex 0), hmem 0, fun j => ?_⟩
  obtain ⟨k, hk⟩ := hσ j
  replace hk : c (σ.vertex k) = j := hk
  refine ⟨point (σ.vertex k), ?_, fun i => ?_⟩
  · rw [← hk]
    obtain ⟨i, hi, hiA⟩ := hcover _ (hmem k)
    refine hcA _ ⟨i, Nat.pos_of_ne_zero fun h0 => ?_, hiA⟩
    simp [point, gridPoint, h0] at hi
  · have h2 : ((|gridPoint N (σ.vertex k) i - gridPoint N (σ.vertex 0) i| : ℚ) : ℝ) ≤
        ((1 / (N + 1 : ℚ) : ℚ) : ℝ) := Rat.cast_le.mpr (gridPoint_vertex_diff_le σ k 0 i)
    push_cast at h2
    exact h2

/-- If closed sets come ever closer to points of a compact set, they have a common point there. -/
private theorem exists_mem_of_close {ι J : Type*} [Finite ι] {S : Set (ι → ℝ)} (hS : IsCompact S)
    {A : J → Set (ι → ℝ)} (hA : ∀ j, IsClosed (A j)) {y : ℕ → ι → ℝ} (hy : ∀ n, y n ∈ S)
    {z : ℕ → J → ι → ℝ} (hz : ∀ n j, z n j ∈ A j)
    (hclose : ∀ n j i, |z n j i - y n i| ≤ 1 / ((n : ℝ) + 1)) : ∃ p ∈ S, ∀ j, p ∈ A j := by
  obtain ⟨p, hp, φ, hφ, hlim⟩ := hS.tendsto_subseq hy
  refine ⟨p, hp, fun j => ?_⟩
  have hto : Tendsto (fun n => z (φ n) j) atTop (𝓝 p) := by
    refine tendsto_pi_nhds.mpr fun i => ?_
    have h0 : Tendsto (fun n => 1 / ((φ n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop
    have hyi : Tendsto (fun n => y (φ n) i) atTop (𝓝 (p i)) := tendsto_pi_nhds.mp hlim i
    have hlow : Tendsto (fun n => y (φ n) i - 1 / ((φ n : ℝ) + 1)) atTop (𝓝 (p i)) := by
      simpa only [sub_zero] using hyi.sub h0
    have hup : Tendsto (fun n => y (φ n) i + 1 / ((φ n : ℝ) + 1)) atTop (𝓝 (p i)) := by
      simpa only [add_zero] using hyi.add h0
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlow hup (fun n => ?_) fun n => ?_
    · have h := (abs_le.mp (hclose (φ n) j i)).1
      exact neg_le_sub_iff_le_add.mp h |> sub_le_iff_le_add.mpr
    · have h := (abs_le.mp (hclose (φ n) j i)).2
      exact sub_le_iff_le_add'.mp h
  exact (hA j).mem_of_tendsto hto (.of_forall fun n => hz (φ n) j)

/-- **Closed Sets That Cover the Simplex Meet**: let each point `y` of the simplex lie in `A j` for
some `j` with `0 < y j`. Then some point lies in every `A j`. -/
theorem exists_mem_all {A : Fin (d + 1) → Set (Fin (d + 1) → ℝ)} (hA : ∀ j, IsClosed (A j))
    (hcover : ∀ y ∈ Weights d, ∃ j, 0 < y j ∧ y ∈ A j) :
    ∃ y ∈ Weights d, ∀ j, y ∈ A j := by
  have hcell := exists_cell hcover
  choose y hy hz using hcell
  choose z hzA hclose using hz
  exact exists_mem_of_close isCompact_weights hA hy hzA hclose

/-- **Brouwer's Theorem for the Simplex**. -/
theorem exists_fixed_point {G : (Fin (d + 1) → ℝ) → Fin (d + 1) → ℝ}
    (hmaps : MapsTo G (Weights d) (Weights d))
    (hG : ContinuousOn G (Weights d)) :
    ∃ y ∈ Weights d, G y = y := by
  have hclosed := isClosed_weights (d := d)
  obtain ⟨y, hy, hle⟩ := exists_mem_all
    (A := fun j => Weights d ∩ {y | G y j - y j ≤ 0})
    (fun j => (((continuous_apply j).comp_continuousOn hG).sub
      (continuous_apply j).continuousOn).preimage_isClosed_of_isClosed hclosed isClosed_Iic)
    fun y hy => by
      by_contra hno
      have hlt : ∀ j, 0 < y j → y j < G y j := fun j hj => by
        by_contra hle
        exact hno ⟨j, hj, hy, sub_nonpos.mpr (not_lt.mp hle)⟩
      have hle : ∀ j, y j ≤ G y j := fun j => by
        rcases (hy.1 j).eq_or_lt with h | h
        · rw [← h]
          exact (hmaps hy).1 j
        · exact (hlt j h).le
      obtain ⟨j, -, hj⟩ : ∃ j ∈ Finset.univ, 0 < y j := by
        by_contra hall
        push Not at hall
        have := Finset.sum_nonpos hall
        rw [hy.2] at this
        linarith
      have := Finset.sum_lt_sum (fun j _ => hle j) ⟨j, Finset.mem_univ j, hlt j hj⟩
      rw [hy.2, (hmaps hy).2] at this
      exact lt_irrefl _ this
  have hle' : ∀ j ∈ Finset.univ, G y j ≤ y j := fun j _ => sub_nonpos.mp (hle j).2
  refine ⟨y, hy, funext fun j => ?_⟩
  exact (Finset.sum_eq_sum_iff_of_le hle').mp (by rw [hy.2, (hmaps hy).2]) j (Finset.mem_univ j)

end Covering

/-! ## §2. Prices that cannot be beaten -/

section Prices

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [T2Space E]
  [ContinuousAdd E] [ContinuousSMul ℝ E]

/-- **Unbeatable Prices Exist**: let `K` be a compact convex set of possible prices, and let `D p v`
be what the demand at the prices `p` is worth at the prices `v`. If the gain `D p (v - p)` varies
continuously with `p`, there are prices `p` in `K` at which the demand gains nothing, whatever
prices from `K` come next. -/
theorem exists_unbeatable {K : Set E} (hK : IsCompact K) (hconv : Convex ℝ K) (hne : K.Nonempty)
    {D : E → E →ₗ[ℝ] ℝ} (hD : ∀ v ∈ K, ContinuousOn (fun p => D p (v - p)) K) :
    ∃ p ∈ K, ∀ v ∈ K, D p (v - p) ≤ 0 := by
  have hclosed : ∀ v : K, IsClosed (K ∩ {p | D p (v - p) ≤ 0}) := fun v =>
    (hD v v.2).preimage_isClosed_of_isClosed hK.isClosed isClosed_Iic
  obtain ⟨p, hp, hall⟩ := hK.inter_iInter_nonempty _ hclosed fun u => by
    rcases u.eq_empty_or_nonempty with rfl | hu
    · simpa using hne
    obtain ⟨d, hd⟩ : ∃ d, u.card = d + 1 := Nat.exists_eq_succ_of_ne_zero hu.card_ne_zero
    let e : Fin (d + 1) ≃ u := (finCongr hd.symm).trans u.equivFin.symm
    let w : Fin (d + 1) → E := fun j => ((e j : K) : E)
    let P : (Fin (d + 1) → ℝ) → E := fun y => ∑ j, y j • w j
    have hP : Continuous P := by fun_prop
    have hPK : ∀ y ∈ Weights d, P y ∈ K := fun y hy =>
      hconv.sum_mem (fun j _ => hy.1 j) hy.2 fun j _ => (e j : K).2
    obtain ⟨y, hy, hyA⟩ := exists_mem_all
      (A := fun j => Weights d ∩ {y | D (P y) (w j - P y) ≤ 0})
      (fun j => ((hD (w j) (e j : K).2).comp hP.continuousOn hPK).preimage_isClosed_of_isClosed
        (isClosed_weights (d := d)) isClosed_Iic)
      fun y hy => by
        -- The weighted average of the gains is zero, so one of them is not positive.
        by_contra hno
        have hlt : ∀ j, 0 < y j → 0 < D (P y) (w j - P y) := fun j hj => by
          by_contra hle
          exact hno ⟨j, hj, hy, not_lt.mp hle⟩
        have hzero : ∑ j, y j * D (P y) (w j - P y) = 0 := by
          simp only [map_sub, mul_sub, Finset.sum_sub_distrib]
          rw [← Finset.sum_mul, hy.2, one_mul, sub_eq_zero]
          simp only [P, map_sum, map_smul, smul_eq_mul]
        obtain ⟨j, -, hj⟩ : ∃ j ∈ Finset.univ, 0 < y j := by
          by_contra hall
          push Not at hall
          have := Finset.sum_nonpos hall
          rw [hy.2] at this
          linarith
        have hnn : ∀ j ∈ Finset.univ, 0 ≤ y j * D (P y) (w j - P y) := fun j _ => by
          rcases (hy.1 j).eq_or_lt with h | h
          · rw [← h, zero_mul]
          · exact (mul_pos h (hlt j h)).le
        have hpos := Finset.sum_pos' hnn ⟨j, Finset.mem_univ j, mul_pos hj (hlt j hj)⟩
        exact hpos.ne' hzero
    refine ⟨P y, hPK y hy, mem_iInter₂.mpr fun v hv => ⟨hPK y hy, ?_⟩⟩
    have h : D (P y) (w (e.symm ⟨v, hv⟩) - P y) ≤ 0 := (hyA (e.symm ⟨v, hv⟩)).2
    simpa only [w, Equiv.apply_symm_apply, mem_ofPred_eq] using h
  exact ⟨p, hp, fun v hv => (mem_iInter.mp hall ⟨v, hv⟩).2⟩

/-- **Unbeatable Quotes Exist**: a market may quote more than prices, for instance conditional
prices. Let `q p` be the quotes that go with the prices `p`, which are defined and continuous for
prices in `R` only. At the quotes `x` the demand gains `ℓ x v` if the next prices are `v`. Suppose
it gains nothing if the quotes are `q p` and the next prices are `p`, and that a point `u` of `K`
leads from everywhere in `K` into `R`. Then there are quotes `x`, which are a limit of quotes
`q p`, at which the demand gains nothing, whatever prices from `K` come next. -/
theorem exists_unbeatable_quotes {X : Type*} [TopologicalSpace X] {K R : Set E} {Q : Set X}
    (hK : IsCompact K) (hconv : Convex ℝ K) (hQ : IsCompact Q) {u : E} (hu : u ∈ K)
    (hR : ∀ p ∈ K, ∀ ε : ℝ, 0 < ε → ε ≤ 1 → (1 - ε) • p + ε • u ∈ R) {q : E → X}
    (hq : MapsTo q (K ∩ R) Q) (hcont : ContinuousOn q (K ∩ R)) {ℓ : X → E →ₗ[ℝ] ℝ}
    (hℓ : ∀ v ∈ K, ContinuousOn (fun x => ℓ x v) Q) (hfair : ∀ p ∈ K ∩ R, ℓ (q p) p = 0) :
    ∃ x ∈ Q, x ∈ closure (q '' (K ∩ R)) ∧ ∀ v ∈ K, ℓ x v ≤ 0 := by
  let ε : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have hε : ∀ n, 0 < ε n ∧ ε n ≤ 1 := fun n =>
    ⟨by positivity, (div_le_one (by positivity)).mpr (by linarith [n.cast_nonneg (α := ℝ)])⟩
  -- Mix a small part of `u` into all prices.
  have hstep : ∀ n, ∃ p ∈ K ∩ R, ∀ v ∈ K,
      ℓ (q p) ((1 - ε n) • v + ε n • u) ≤ 0 := fun n => by
    let m : E → E := fun p => (1 - ε n) • p + ε n • u
    have hm : Continuous m := by fun_prop
    have hmaps : ∀ p ∈ K, m p ∈ K ∩ R := fun p hp =>
      ⟨hconv hp hu (sub_nonneg.mpr (hε n).2) (hε n).1.le (sub_add_cancel _ _),
        hR p hp _ (hε n).1 (hε n).2⟩
    have hsub : m '' K ⊆ K ∩ R := image_subset_iff.mpr hmaps
    have hconv' : Convex ℝ (m '' K) := by
      rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ s t hs ht hst
      refine ⟨s • a + t • b, hconv ha hb hs ht hst, ?_⟩
      have h1 : s • m a + t • m b = (1 - ε n) • (s • a + t • b) + (s + t) • ε n • u := by
        simp only [m]
        module
      rw [h1, hst, one_smul]
    obtain ⟨p, hp, hle⟩ := exists_unbeatable (hK.image hm) hconv' ⟨m u, mem_image_of_mem m hu⟩
      (D := fun p => ℓ (q p)) fun v hv => by
        refine ((hℓ v (hsub hv).1).comp (hcont.mono hsub) (hq.mono_left hsub)).congr fun p hp => ?_
        rw [map_sub, hfair p (hsub hp), sub_zero]
        rfl
    refine ⟨p, hsub hp, fun v hv => ?_⟩
    have h1 := hle _ (mem_image_of_mem m hv)
    rwa [map_sub, hfair p (hsub hp), sub_zero] at h1
  choose p hp hle using hstep
  obtain ⟨x, hxQ, hx⟩ := hQ.ultrafilter_le_nhds' ((hyperfilter ℕ).map fun n => q (p n))
    (Ultrafilter.mem_map.mpr (Filter.univ_mem' fun n => hq (hp n)))
  have hlim : Tendsto (fun n => q (p n)) (hyperfilter ℕ) (𝓝 x) := hx
  have hlimQ : Tendsto (fun n => q (p n)) (hyperfilter ℕ) (𝓝[Q] x) :=
    tendsto_nhdsWithin_iff.mpr ⟨hlim, .of_forall fun n => hq (hp n)⟩
  have hε0 : Tendsto ε (hyperfilter ℕ) (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.mono_left Nat.hyperfilter_le_atTop
  refine ⟨x, hxQ, mem_closure_of_tendsto hlim (.of_forall fun n => mem_image_of_mem q (hp n)),
    fun v hv => ?_⟩
  have h1 : Tendsto (fun n => ℓ (q (p n)) v) (hyperfilter ℕ) (𝓝 (ℓ x v)) :=
    (hℓ v hv x hxQ).tendsto.comp hlimQ
  have h2 : Tendsto (fun n => ℓ (q (p n)) u) (hyperfilter ℕ) (𝓝 (ℓ x u)) :=
    (hℓ u hu x hxQ).tendsto.comp hlimQ
  have h3 := ((hε0.const_sub 1).mul h1).add (hε0.mul h2)
  rw [sub_zero, one_mul, zero_mul, add_zero] at h3
  refine le_of_tendsto' h3 fun n => ?_
  have h4 := hle n v hv
  rwa [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at h4

end Prices

end Rati.Math

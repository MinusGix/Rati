/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sigma
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Rati.Math.FinExtrema

/-!
# Constructive `ℝ`-Free Sperner's Lemma & Approximate Brouwer Fixed-Point Theorem over `ℚ`

This module provides a 100% constructive, `ℝ`-free combinatorial proof of **`d`-dimensional
Sperner's Lemma** on the Kuhn/Freudenthal triangulation of the `(N + 1)`-grid simplex `Δ^d`,
together with its quantitative fixed-point corollaries over `ℚ`:

## Main Results

1. **§1 Parity & Involution Helpers**:
   * `even_card_of_fixedPointFree_involution`: Any finite set carrying a fixed-point-free
     involution has even cardinality.
   * `card_doorways_mod_two`: On any function `f : Fin (d + 1) → Fin (d + 1)`, the number of
     indices `j` whose complement hits all `d` colors `0..d-1` is `1 (mod 2)` iff `f` is
     surjective (panchromatic), and `0 (mod 2)` otherwise.
2. **§2 Kuhn Triangulation of the `(N + 1)`-Grid Simplex `Δ^d` (`KuhnSimplex d N`)**:
   * Cumulative-coordinate encoding `(a : Fin d → Fin (N + 1), π : Equiv.Perm (Fin d))` with
     `a_0 ≤ ... ≤ a_{d-1}` and tie-breaking `a_i = a_{i+1} → π⁻¹(i+1) < π⁻¹(i)`.
   * Exact barycentric coordinates `bary N v j` summing to `N + 1` (`bary_sum_eq`) with
     vertex-to-vertex variation `≤ 1` on every simplex (`bary_vertex_diff_le_one`).
   * Exact 3-case interior facet-pairing involution (`pivot`) and bijection between the
     `k_{d+1} = 0` boundary face of `Δ^{d+1}` and `KuhnSimplex d N`.
3. **§3 `d`-Dimensional Sperner's Lemma (`sperner_odd`, `sperner_exists`)**:
   * Proves `Odd (Finset.univ.filter fun σ : KuhnSimplex d N => IsPanchromatic σ c).card`
     by elementary induction on `d`, yielding constructive existence of a panchromatic simplex.
4. **§4 `ℝ`-Free Approximate Brouwer Fixed-Point Theorems over `ℚ`**:
   * **`approx_brouwer_simplex_rat`**: Any `L`-Lipschitz self-map `G : Δ^d → Δ^d` over `ℚ` admits
     a rational `η`-approximate fixed point `y* ∈ Δ^d` (`∀ j, |G y* j - y* j| ≤ η`).
   * **`approx_brouwer_cube_rat`**: Via the piecewise-linear retraction `Δ^d ↔ [0, 1]^d`, any
     `L`-Lipschitz self-map `H : [0, 1]^d → [0, 1]^d` over `ℚ` admits a rational `γ`-approximate
     fixed point `x* ∈ ([0, 1] ∩ ℚ)^d` (`∀ i, |H x* i - x* i| ≤ γ`).
-/

namespace Rati.Math.Sperner

open scoped BigOperators

/-! ## §1 Finite Parity & Involution Helpers -/

section ParityHelpers

/-- Any finite set carrying a fixed-point-free involution has even cardinality. -/
theorem even_card_of_fixedPointFree_involution {α : Type*}
    (s : Finset α) (f : α → α)
    (hmem : ∀ x ∈ s, f x ∈ s)
    (hinv : ∀ x ∈ s, f (f x) = x)
    (hne : ∀ x ∈ s, f x ≠ x) :
    Even s.card := by
  classical
  induction hn : s.card using Nat.strong_induction_on generalizing s with
  | ind k ih =>
    by_cases hemp : s = ∅
    · subst hemp; rw [← hn]; exact ⟨0, rfl⟩
    · obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr hemp
      have hfx : f x ∈ s := hmem x hx
      have hne_x : f x ≠ x := hne x hx
      let s' := (s.erase x).erase (f x)
      have hfx_mem : f x ∈ s.erase x := Finset.mem_erase.mpr ⟨hne_x, hfx⟩
      have hcard : s.card = s'.card + 2 := by
        have h1 : (s.erase x).card + 1 = s.card := Finset.card_erase_add_one hx
        have h2 : s'.card + 1 = (s.erase x).card := Finset.card_erase_add_one hfx_mem
        omega
      have hlt : s'.card < k := by omega
      have hmem' : ∀ y ∈ s', f y ∈ s' := by
        intro y hy
        have hy1 : y ≠ f x := (Finset.mem_erase.mp hy).1
        have hy_er : y ∈ s.erase x := (Finset.mem_erase.mp hy).2
        have hy2 : y ≠ x := (Finset.mem_erase.mp hy_er).1
        have hys : y ∈ s := (Finset.mem_erase.mp hy_er).2
        refine Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨?_, hmem y hys⟩⟩
        · intro hfy
          have := congrArg f hfy
          rw [hinv y hys, hinv x hx] at this
          exact hy2 this
        · intro hfy
          have := congrArg f hfy
          rw [hinv y hys] at this
          exact hy1 this
      have hinv' : ∀ y ∈ s', f (f y) = y := fun y hy =>
        hinv y (Finset.erase_subset _ _ (Finset.erase_subset _ _ hy))
      have hne' : ∀ y ∈ s', f y ≠ y := fun y hy =>
        hne y (Finset.erase_subset _ _ (Finset.erase_subset _ _ hy))
      have heven' : Even s'.card := ih s'.card hlt s' hmem' hinv' hne' rfl
      rw [← hn, hcard]
      rcases heven' with ⟨m, hm⟩
      exact ⟨m + 1, by omega⟩

/-- If `f` is an involution on `s`, then `s.card % 2 = (s.filter (fun x => f x = x)).card % 2`. -/
theorem card_mod_two_eq_fixed_of_involution {α : Type*} [DecidableEq α]
    (s : Finset α) (f : α → α)
    (hmem : ∀ x ∈ s, f x ∈ s)
    (hinv : ∀ x ∈ s, f (f x) = x) :
    s.card % 2 = (s.filter (fun x => f x = x)).card % 2 := by
  have hsplit := Finset.card_filter_add_card_filter_not (s := s) (p := fun x => f x = x)
  have heven : Even (s.filter (fun x => ¬ f x = x)).card := by
    refine even_card_of_fixedPointFree_involution (s.filter (fun x => ¬ f x = x)) f ?_ ?_ ?_
    · intro x hx
      rcases Finset.mem_filter.mp hx with ⟨hxs, hne⟩
      refine Finset.mem_filter.mpr ⟨hmem x hxs, ?_⟩
      intro hff
      rw [hinv x hxs] at hff
      exact hne hff.symm
    · intro x hx
      exact hinv x (Finset.mem_filter.mp hx).1
    · intro x hx
      exact (Finset.mem_filter.mp hx).2
  rcases heven with ⟨m, hm⟩
  omega

/-- A facet index `j : Fin (d + 1)` is a **doorway** of `f : Fin (d + 1) → Fin (d + 1)` iff the
remaining `d` vertices cover every color `0, ..., d - 1` (`c.castSucc`). -/
def IsDoorway {d : ℕ} (f : Fin (d + 1) → Fin (d + 1)) (j : Fin (d + 1)) : Prop :=
  ∀ c : Fin d, ∃ k : Fin (d + 1), k ≠ j ∧ f k = c.castSucc

instance {d : ℕ} (f : Fin (d + 1) → Fin (d + 1)) : DecidablePred (IsDoorway f) := by
  intro j
  unfold IsDoorway
  infer_instance

/-- **Simplex Doorway Parity Lemma**:
For any coloring `f : Fin (d + 1) → Fin (d + 1)` of a `d`-simplex:
* If `f` is panchromatic (`Function.Surjective f`), it has **1** doorway (opposite color `d`).
* Otherwise, it has **0** or **2** doorways (always even!).
Hence `#{j | IsDoorway f j} % 2 = if Function.Surjective f then 1 else 0`. -/
theorem card_doorways_mod_two {d : ℕ} (f : Fin (d + 1) → Fin (d + 1)) :
    (Finset.univ.filter (IsDoorway f)).card % 2 = if Function.Surjective f then 1 else 0 := by
  classical
  by_cases hsurj : Function.Surjective f
  · simp only [hsurj, ↓reduceIte]
    have hinj : Function.Injective f := Finite.injective_iff_surjective.mpr hsurj
    obtain ⟨j₀, hj₀⟩ := hsurj (Fin.last d)
    have hset : Finset.univ.filter (IsDoorway f) = {j₀} := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · intro hdoor
        by_contra hne
        have hne_val : f j ≠ Fin.last d := fun heq => hne (hinj (heq.trans hj₀.symm))
        let c : Fin d := (f j).castPred hne_val
        obtain ⟨k, hkj, hfk⟩ := hdoor c
        have hcast : c.castSucc = f j := Fin.castSucc_castPred (f j) hne_val
        exact hkj (hinj (hfk.trans hcast))
      · rintro rfl c
        obtain ⟨k, hk⟩ := hsurj c.castSucc
        refine ⟨k, ?_, hk⟩
        intro hkj
        rw [hkj, hj₀] at hk
        exact Fin.castSucc_ne_last c hk.symm
    rw [hset]
    simp
  · simp only [hsurj, ↓reduceIte]
    by_cases hlow : ∀ c : Fin d, ∃ k : Fin (d + 1), f k = c.castSucc
    · -- Every color `0..d-1` appears, and `f` is not surjective, so `Fin.last d` does NOT appear!
      have hno_last : ∀ k : Fin (d + 1), f k ≠ Fin.last d := by
        intro k hk
        apply hsurj
        intro y
        by_cases hy : y = Fin.last d
        · exact ⟨k, hk.trans hy.symm⟩
        · obtain ⟨k', hk'⟩ := hlow (y.castPred hy)
          exact ⟨k', by simpa [Fin.castSucc_castPred] using hk'⟩
      -- Every `k` maps into `Fin d`, so `f` is not injective; let `a ≠ b` have `f a = f b`.
      have hnot_inj : ¬ Function.Injective f := fun hinj =>
        hsurj (Finite.injective_iff_surjective.mp hinj)
      unfold Function.Injective at hnot_inj
      push Not at hnot_inj
      obtain ⟨a, b, hab_eq, hab_ne⟩ := hnot_inj
      -- Every color in `Fin d` appears at least once, and `f a = f b` appears at least twice,
      -- so by counting `d + 1` elements, `f a` appears EXACTLY twice (`{a, b}`), and every
      -- other color appears EXACTLY once!
      have hfib_ge : ∀ c : Fin d, 1 ≤ (Finset.univ.filter (fun k => f k = c.castSucc)).card := by
        intro c
        obtain ⟨k, hk⟩ := hlow c
        exact Finset.card_pos.mpr ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩⟩
      let ca : Fin d := (f a).castPred (hno_last a)
      have hca_eq : ca.castSucc = f a := Fin.castSucc_castPred (f a) (hno_last a)
      have hab_sub : ({a, b} : Finset (Fin (d + 1))) ⊆
          Finset.univ.filter (fun k => f k = ca.castSucc) := by
        intro k hk
        simp only [Finset.mem_insert, Finset.mem_singleton] at hk
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ k, ?_⟩
        rcases hk with rfl | rfl
        · exact hca_eq.symm
        · exact hab_eq.symm.trans hca_eq.symm
      have hca_ge2 : 2 ≤ (Finset.univ.filter (fun k => f k = ca.castSucc)).card := by
        calc 2 = ({a, b} : Finset (Fin (d + 1))).card := (Finset.card_pair hab_ne).symm
          _ ≤ (Finset.univ.filter (fun k => f k = ca.castSucc)).card := Finset.card_le_card hab_sub
      -- Sum of fiber cardinalities over `c : Fin d` equals `d + 1`.
      have hsum_fib :
          ∑ c : Fin d, (Finset.univ.filter (fun k => f k = c.castSucc)).card = d + 1 := by
        have hpart :
            ∑ c : Fin d, (Finset.univ.filter (fun k => f k = c.castSucc)).card =
              (Finset.univ : Finset (Fin (d + 1))).card := by
          rw [← Finset.card_biUnion]
          · congr 1
            ext k
            simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_filter, true_and, iff_true]
            exact ⟨(f k).castPred (hno_last k), (Fin.castSucc_castPred (f k) (hno_last k)).symm⟩
          · intro c₁ _ c₂ _ hne
            rw [Function.onFun, Finset.disjoint_left]
            intro k hk₁ hk₂
            have h1 := (Finset.mem_filter.mp hk₁).2
            have h2 := (Finset.mem_filter.mp hk₂).2
            exact hne (Fin.castSucc_inj.mp (h1.symm.trans h2))
        simpa using hpart
      -- Since `∑_{c ≠ ca} |fib c| ≥ d - 1` and `|fib ca| ≥ 2` and total is `d + 1`,
      -- we must have `|fib ca| = 2` and `|fib c| = 1` for all `c ≠ ca`!
      have hsum_split :
          (Finset.univ.filter (fun k => f k = ca.castSucc)).card +
            ∑ c ∈ Finset.univ.erase ca, (Finset.univ.filter (fun k => f k = c.castSucc)).card =
          d + 1 := by
        rw [Finset.add_sum_erase Finset.univ
          (fun c : Fin d => (Finset.univ.filter (fun k => f k = c.castSucc)).card)
          (Finset.mem_univ ca), hsum_fib]
      have hrest_ge : d - 1 ≤
          ∑ c ∈ Finset.univ.erase ca, (Finset.univ.filter (fun k => f k = c.castSucc)).card := by
        calc d - 1 = (Finset.univ.erase ca).card := by simp
          _ = ∑ _c ∈ Finset.univ.erase ca, 1 := by simp
          _ ≤ ∑ c ∈ Finset.univ.erase ca, (Finset.univ.filter (fun k => f k = c.castSucc)).card :=
              Finset.sum_le_sum fun c _ => hfib_ge c
      have hd_pos : 1 ≤ d := by
        have := ca.isLt; omega
      have hca_eq2 : (Finset.univ.filter (fun k => f k = ca.castSucc)).card = 2 := by omega
      have hrest_eq :
          ∑ c ∈ Finset.univ.erase ca, (Finset.univ.filter (fun k => f k = c.castSucc)).card =
            (Finset.univ.erase ca).card := by
        have hcard_er : (Finset.univ.erase ca).card = d - 1 := by simp
        omega
      have hfib_one : ∀ c : Fin d, c ≠ ca →
          (Finset.univ.filter (fun k => f k = c.castSucc)).card = 1 := by
        intro c hc
        by_contra hne1
        have hge2 : 2 ≤ (Finset.univ.filter (fun k => f k = c.castSucc)).card := by
          have := hfib_ge c; omega
        have hmem_er : c ∈ Finset.univ.erase ca := Finset.mem_erase.mpr ⟨hc, Finset.mem_univ c⟩
        have hge_big :
            (Finset.univ.erase ca).card + 1 ≤
              ∑ c' ∈ Finset.univ.erase ca,
                (Finset.univ.filter (fun k => f k = c'.castSucc)).card := by
          rw [← Finset.add_sum_erase _ _ hmem_er]
          have hrem : ((Finset.univ.erase ca).erase c).card ≤
              ∑ c' ∈ (Finset.univ.erase ca).erase c,
                (Finset.univ.filter (fun k => f k = c'.castSucc)).card := by
            calc ((Finset.univ.erase ca).erase c).card
                = ∑ _c' ∈ (Finset.univ.erase ca).erase c, 1 := by simp
              _ ≤ _ := Finset.sum_le_sum fun c' _ => hfib_ge c'
          have hcard2 : ((Finset.univ.erase ca).erase c).card + 1 = (Finset.univ.erase ca).card :=
            Finset.card_erase_add_one hmem_er
          omega
        omega
      have hfib_ca_eq : Finset.univ.filter (fun k => f k = ca.castSucc) = {a, b} := by
        symm
        apply Finset.eq_of_subset_of_card_le hab_sub
        rw [hca_eq2, Finset.card_pair hab_ne]
      -- Now `IsDoorway f j ↔ j ∈ {a, b}`!
      have hdoor_set : Finset.univ.filter (IsDoorway f) = {a, b} := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton]
        constructor
        · intro hdoor
          let cj : Fin d := (f j).castPred (hno_last j)
          have hcj_eq : cj.castSucc = f j := Fin.castSucc_castPred (f j) (hno_last j)
          by_cases hcj : cj = ca
          · have hmem : j ∈ Finset.univ.filter (fun k => f k = ca.castSucc) :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ j, by rw [← hcj, hcj_eq]⟩
            rw [hfib_ca_eq] at hmem
            simpa using hmem
          · exfalso
            obtain ⟨k, hkj, hfk⟩ := hdoor cj
            have h1 := hfib_one cj hcj
            have hsub2 : ({j, k} : Finset (Fin (d + 1))) ⊆
                Finset.univ.filter (fun m => f m = cj.castSucc) := by
              intro m hm
              simp only [Finset.mem_insert, Finset.mem_singleton] at hm
              refine Finset.mem_filter.mpr ⟨Finset.mem_univ m, ?_⟩
              rcases hm with rfl | rfl
              · exact hcj_eq.symm
              · exact hfk
            have hge2 : 2 ≤ (Finset.univ.filter (fun m => f m = cj.castSucc)).card := by
              calc 2 = ({j, k} : Finset (Fin (d + 1))).card := (Finset.card_pair hkj.symm).symm
                _ ≤ _ := Finset.card_le_card hsub2
            omega
        · intro hjb c
          by_cases hc : c = ca
          · subst hc
            rcases hjb with rfl | rfl
            · exact ⟨b, hab_ne.symm, hab_eq.symm.trans hca_eq.symm⟩
            · exact ⟨a, hab_ne, hca_eq.symm⟩
          · obtain ⟨k, hk⟩ := hlow c
            refine ⟨k, ?_, hk⟩
            intro hkj
            rw [hkj] at hk
            have hfa : f j = ca.castSucc := by
              rcases hjb with rfl | rfl
              · exact hca_eq.symm
              · exact hab_eq.symm.trans hca_eq.symm
            exact hc (Fin.castSucc_inj.mp (hk.symm.trans hfa))
      rw [hdoor_set, Finset.card_pair hab_ne]
    · push Not at hlow
      rcases hlow with ⟨c, hc⟩
      have hemp : Finset.univ.filter (IsDoorway f) = ∅ := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        intro hdoor
        obtain ⟨k, _, hk⟩ := hdoor c
        exact hc k hk
      rw [hemp]
      simp

end ParityHelpers

/-! ## §2 Kuhn Triangulation of the `(N + 1)`-Grid Simplex `Δ^d` -/

section KuhnTriangulation

/-- Validity predicate for a Kuhn `d`-simplex `(a, π)` inside the `(N + 1)`-grid simplex `Δ^d`:
* `a` is nondecreasing: `(a i).val ≤ (a (i + 1)).val`,
* Tie-breaking: if `(a i).val = (a (i + 1)).val`, then `i + 1` precedes `i` in `π`
  (`(π.symm (i + 1)).val < (π.symm i).val`), keeping all `d + 1` vertices nondecreasing! -/
def IsValidKuhn {d N : ℕ} (a : Fin d → Fin (N + 1)) (π : Equiv.Perm (Fin d)) : Prop :=
  (∀ (i : Fin d) (hi : i.val + 1 < d), (a i).val ≤ (a ⟨i.val + 1, hi⟩).val) ∧
  (∀ (i : Fin d) (hi : i.val + 1 < d),
    (a i).val = (a ⟨i.val + 1, hi⟩).val →
    (π.symm ⟨i.val + 1, hi⟩).val < (π.symm i).val)

instance {d N : ℕ} (a : Fin d → Fin (N + 1)) (π : Equiv.Perm (Fin d)) :
    Decidable (IsValidKuhn a π) := by
  unfold IsValidKuhn
  infer_instance

/-- A valid Kuhn `d`-simplex in the `(N + 1)`-grid simplex `Δ^d`. -/
@[ext]
structure KuhnSimplex (d N : ℕ) where
  base : Fin d → Fin (N + 1)
  perm : Equiv.Perm (Fin d)
  mono : ∀ (i : Fin d) (hi : i.val + 1 < d), (base i).val ≤ (base ⟨i.val + 1, hi⟩).val
  tie : ∀ (i : Fin d) (hi : i.val + 1 < d),
    (base i).val = (base ⟨i.val + 1, hi⟩).val →
    (perm.symm ⟨i.val + 1, hi⟩).val < (perm.symm i).val

def kuhnEquiv (d N : ℕ) :
    KuhnSimplex d N ≃
      { p : (Fin d → Fin (N + 1)) × Equiv.Perm (Fin d) // IsValidKuhn p.1 p.2 } where
  toFun σ := ⟨(σ.base, σ.perm), σ.mono, σ.tie⟩
  invFun p := ⟨p.1.1, p.1.2, p.2.1, p.2.2⟩
  left_inv σ := by cases σ; rfl
  right_inv p := by rcases p with ⟨⟨a, π⟩, h1, h2⟩; rfl

instance {d N : ℕ} : DecidableEq (KuhnSimplex d N) :=
  (kuhnEquiv d N).decidableEq

instance {d N : ℕ} : Fintype (KuhnSimplex d N) :=
  Fintype.ofEquiv _ (kuhnEquiv d N).symm

namespace KuhnSimplex

/-- The `k`-th vertex (`k : Fin (d + 1)`) of `σ = (a, π)` in cumulative coordinates `Fin d → ℕ`:
coordinate `i` is incremented by `1` iff `i` appears strictly before position `k` in `π`. -/
def vertex {d N : ℕ} (σ : KuhnSimplex d N) (k : Fin (d + 1)) (i : Fin d) : ℕ :=
  (σ.base i).val + if (σ.perm.symm i).val < k.val then 1 else 0

/-- Every vertex of a Kuhn simplex lies in `[0, N + 1]^d`. -/
theorem vertex_le {d N : ℕ} (σ : KuhnSimplex d N) (k : Fin (d + 1)) (i : Fin d) :
    σ.vertex k i ≤ N + 1 := by
  unfold vertex
  have h1 : (σ.base i).val ≤ N := Nat.lt_succ_iff.mp (σ.base i).isLt
  split_ifs <;> omega

/-- Every vertex of a Kuhn simplex is nondecreasing in `i`. -/
theorem vertex_mono {d N : ℕ} (σ : KuhnSimplex d N) (k : Fin (d + 1))
    (i : Fin d) (hi : i.val + 1 < d) :
    σ.vertex k i ≤ σ.vertex k ⟨i.val + 1, hi⟩ := by
  unfold vertex
  have hle := σ.mono i hi
  by_cases heq : (σ.base i).val = (σ.base ⟨i.val + 1, hi⟩).val
  · have hlt := σ.tie i hi heq
    split_ifs <;> omega
  · split_ifs <;> omega

/-- Extended cumulative coordinates on `ℕ`: `0 ↦ 0`, `i + 1 ↦ v i` (`i < d`), `m > d ↦ N + 1`. -/
def extCoord {d : ℕ} (N : ℕ) (v : Fin d → ℕ) (m : ℕ) : ℕ :=
  match m with
  | 0 => 0
  | i + 1 => if h : i < d then v ⟨i, h⟩ else N + 1

/-- Barycentric integer coordinates `k_j(v) : ℕ` (`j : Fin (d + 1)`) of a cumulative vertex `v`:
`k_0 = v_0`, `k_{i+1} = v_{i+1} - v_i`, `k_d = (N + 1) - v_{d-1}`. -/
def bary {d : ℕ} (N : ℕ) (v : Fin d → ℕ) (j : Fin (d + 1)) : ℕ :=
  extCoord N v (j.val + 1) - extCoord N v j.val

theorem extCoord_mono {d N : ℕ} {v : Fin d → ℕ}
    (hle : ∀ i, v i ≤ N + 1)
    (hmono : ∀ (i : Fin d) (hi : i.val + 1 < d), v i ≤ v ⟨i.val + 1, hi⟩)
    (j : Fin (d + 1)) :
    extCoord N v j.val ≤ extCoord N v (j.val + 1) := by
  rcases j with ⟨m, hm⟩
  cases m with
  | zero => simp [extCoord]
  | succ i =>
    simp only [extCoord]
    have hi : i < d := by omega
    simp only [hi, ↓reduceDIte]
    by_cases hi1 : i + 1 < d
    · simp only [hi1, ↓reduceDIte]
      exact hmono ⟨i, hi⟩ hi1
    · simp only [hi1, ↓reduceDIte]
      exact hle ⟨i, hi⟩

/-- The `d + 1` barycentric integer coordinates of any valid vertex sum identically to `N + 1`! -/
theorem bary_sum_eq {d N : ℕ} {v : Fin d → ℕ}
    (hle : ∀ i, v i ≤ N + 1)
    (hmono : ∀ (i : Fin d) (hi : i.val + 1 < d), v i ≤ v ⟨i.val + 1, hi⟩) :
    ∑ j : Fin (d + 1), bary N v j = N + 1 := by
  have htel : ∀ m ≤ d + 1,
      (∑ j ∈ Finset.range m, (extCoord N v (j + 1) - extCoord N v j)) = extCoord N v m := by
    intro m hm
    induction m with
    | zero => simp [extCoord]
    | succ m ih =>
      rw [Finset.sum_range_succ, ih (by omega)]
      have hstep : extCoord N v m ≤ extCoord N v (m + 1) :=
        extCoord_mono hle hmono ⟨m, by omega⟩
      omega
  have hfin : (∑ j : Fin (d + 1), bary N v j) =
      ∑ j ∈ Finset.range (d + 1), (extCoord N v (j + 1) - extCoord N v j) := by
    unfold bary
    exact Fin.sum_univ_eq_sum_range (fun j => extCoord N v (j + 1) - extCoord N v j) (d + 1)
  rw [hfin, htel (d + 1) le_rfl]
  simp [extCoord]

/-- On any Kuhn simplex `σ`, any two vertices `r, s : Fin (d + 1)` have barycentric coordinates
differing by at most `1` in every coordinate `j : Fin (d + 1)`! -/
theorem bary_vertex_diff_le_one {d N : ℕ} (σ : KuhnSimplex d N)
    (r s j : Fin (d + 1)) :
    bary N (σ.vertex r) j ≤ bary N (σ.vertex s) j + 1 ∧
    bary N (σ.vertex s) j ≤ bary N (σ.vertex r) j + 1 := by
  have hcmp : ∀ a b : Fin (d + 1), a.val ≤ b.val →
      ∀ m : ℕ, extCoord N (σ.vertex a) m ≤ extCoord N (σ.vertex b) m ∧
        extCoord N (σ.vertex b) m ≤ extCoord N (σ.vertex a) m + 1 := by
    intro a b hab m
    cases m with
    | zero => simp [extCoord]
    | succ i =>
      simp only [extCoord]
      split_ifs with hi
      · unfold vertex
        split_ifs <;> omega
      · omega
  have hmono_r := extCoord_mono (σ.vertex_le r) (σ.vertex_mono r) j
  have hmono_s := extCoord_mono (σ.vertex_le s) (σ.vertex_mono s) j
  unfold bary
  rcases le_total r.val s.val with hrs | hsr
  · have h0 := hcmp r s hrs j.val
    have h1 := hcmp r s hrs (j.val + 1)
    omega
  · have h0 := hcmp s r hsr j.val
    have h1 := hcmp s r hsr (j.val + 1)
    omega

/-- A coloring `c : (Fin d → ℕ) → Fin (d + 1)` is a **Sperner coloring** on `Δ^d_{N+1}` iff
no vertex with barycentric coordinate `bary N v j = 0` receives color `j`. -/
def IsSpernerColoring (d N : ℕ) (c : (Fin d → ℕ) → Fin (d + 1)) : Prop :=
  ∀ (v : Fin d → ℕ) (j : Fin (d + 1)), bary N v j = 0 → c v ≠ j

/-- A Kuhn simplex `σ` is **panchromatic** under `c` iff its `d + 1` vertices cover all `d + 1`
colors `Fin (d + 1)`. -/
def IsPanchromatic {d N : ℕ} (σ : KuhnSimplex d N) (c : (Fin d → ℕ) → Fin (d + 1)) : Prop :=
  Function.Surjective (fun k : Fin (d + 1) => c (σ.vertex k))

instance {d N : ℕ} (c : (Fin d → ℕ) → Fin (d + 1)) :
    DecidablePred (fun σ : KuhnSimplex d N => IsPanchromatic σ c) := by
  intro σ
  unfold IsPanchromatic Function.Surjective
  infer_instance

/-! ### Exact 3-Case Facet-Pairing Involution (`pivot`) in Dimension `d + 1 ≥ 1` -/

/-- Cyclic shift left on `Fin (d + 1)`: `k ↦ (k + 1) mod (d + 1)`. -/
def cycleLeft (d : ℕ) : Equiv.Perm (Fin (d + 1)) where
  toFun k := if h : k.val + 1 < d + 1 then ⟨k.val + 1, h⟩ else 0
  invFun k := if h : k.val = 0 then Fin.last d else ⟨k.val - 1, by omega⟩
  left_inv k := by
    ext
    by_cases h : k.val + 1 < d + 1
    · simp [h]
    · have hk : k.val = d := by omega
      simp [hk]
  right_inv k := by
    ext
    by_cases h : k.val = 0
    · simp [h]
    · have hk : k.val - 1 + 1 < d + 1 := by omega
      simp only [h, ↓reduceDIte, hk]
      omega

theorem cycleLeft_apply_lt {d : ℕ} (k : Fin (d + 1)) (hk : k.val < d) :
    (cycleLeft d k).val = k.val + 1 := by
  simp [cycleLeft, hk]

theorem cycleLeft_apply_last (d : ℕ) :
    cycleLeft d (Fin.last d) = 0 := by
  ext; simp [cycleLeft]

theorem cycleLeft_symm_apply_zero (d : ℕ) :
    (cycleLeft d).symm 0 = Fin.last d := by
  ext; simp [cycleLeft]

theorem cycleLeft_symm_apply_pos {d : ℕ} (k : Fin (d + 1)) (hk : 0 < k.val) :
    ((cycleLeft d).symm k).val = k.val - 1 := by
  have hne : k ≠ 0 := fun h => by subst h; simp at hk
  simp [cycleLeft, hne]

/-- Predicate characterizing when a facet `(σ, j)` of `KuhnSimplex (d + 1) N` lies on the
boundary of `Δ^{d+1}`:
* `j = 0`: boundary face `k_{d+1} = 0` iff `π 0 = last d ∧ a (last d) = N`,
* `j = last (d + 1)`: boundary face `k_0 = 0` iff `π (last d) = 0 ∧ a 0 = 0`,
* `0 < j < last (d + 1)` (`j = m + 1`): boundary face `k_{s+1} = 0` iff
  `π(m) = s + 1`, `π(m + 1) = s`, and `a s = a (s + 1)`. -/
def IsBoundaryFacet {d N : ℕ} (p : KuhnSimplex (d + 1) N × Fin (d + 2)) : Prop :=
  let σ := p.1
  let j := p.2
  if j.val = 0 then
    σ.perm 0 = Fin.last d ∧ (σ.base (Fin.last d)).val = N
  else if j.val = d + 1 then
    σ.perm (Fin.last d) = 0 ∧ (σ.base 0).val = 0
  else
    ∃ (hm : j.val - 1 < d) (hm1 : j.val < d + 1),
      let r := σ.perm ⟨j.val - 1, by omega⟩
      let s := σ.perm ⟨j.val, hm1⟩
      r.val = s.val + 1 ∧ (σ.base s).val = (σ.base r).val

instance {d N : ℕ} : DecidablePred (IsBoundaryFacet (d := d) (N := N)) := by
  intro ⟨σ, j⟩
  unfold IsBoundaryFacet
  infer_instance

/-- Interior Case A (`j = 0`, not on boundary `k_{d+1} = 0`): increment `a (π 0)` and shift `π`
left, returning the adjacent simplex with `j' = Fin.last (d + 1)`. -/
def pivotZero {d N : ℕ} (σ : KuhnSimplex (d + 1) N)
    (hnb : ¬ (σ.perm 0 = Fin.last d ∧ (σ.base (Fin.last d)).val = N)) :
    KuhnSimplex (d + 1) N := by
  let i₀ := σ.perm 0
  have hi₀_lt : (σ.base i₀).val < N := by
    by_cases hlast : i₀ = Fin.last d
    · have hne : (σ.base (Fin.last d)).val ≠ N := fun heq => hnb ⟨hlast, heq⟩
      rw [hlast]
      have := (σ.base (Fin.last d)).isLt; omega
    · have hi1 : i₀.val + 1 < d + 1 := by
        have := i₀.isLt
        have : i₀.val ≠ d := fun h => hlast (Fin.ext h)
        omega
      have hle := σ.mono i₀ hi1
      have hne : (σ.base i₀).val ≠ (σ.base ⟨i₀.val + 1, hi1⟩).val := by
        intro heq
        have hlt := σ.tie i₀ hi1 heq
        have h0 : (σ.perm.symm i₀).val = 0 := by simp [i₀]
        omega
      have hmax := (σ.base ⟨i₀.val + 1, hi1⟩).isLt
      omega
  let a' : Fin (d + 1) → Fin (N + 1) :=
    Function.update σ.base i₀ ⟨(σ.base i₀).val + 1, by omega⟩
  let π' : Equiv.Perm (Fin (d + 1)) := (cycleLeft d).trans σ.perm
  refine ⟨a', π', ?_, ?_⟩
  · intro i hi
    by_cases h1 : i = i₀
    · subst h1
      have hne_next : (⟨i₀.val + 1, hi⟩ : Fin (d + 1)) ≠ i₀ := by
        intro h; have := congrArg Fin.val h; simp at this
      simp only [a', Function.update_self, Function.update_of_ne hne_next]
      have hle := σ.mono i₀ hi
      have hne : (σ.base i₀).val ≠ (σ.base ⟨i₀.val + 1, hi⟩).val := by
        intro heq
        have hlt := σ.tie i₀ hi heq
        have h0 : (σ.perm.symm i₀).val = 0 := by simp [i₀]
        omega
      omega
    · by_cases h2 : (⟨i.val + 1, hi⟩ : Fin (d + 1)) = i₀
      · simp only [a', Function.update_of_ne h1, h2, Function.update_self]
        have hle := σ.mono i hi
        rw [h2] at hle
        omega
      · simp only [a', Function.update_of_ne h1, Function.update_of_ne h2]
        exact σ.mono i hi
  · intro i hi heq
    have hπ' : ∀ x, π'.symm x = (cycleLeft d).symm (σ.perm.symm x) := fun _ => rfl
    by_cases h1 : i = i₀
    · subst h1
      have hne_next : (⟨i₀.val + 1, hi⟩ : Fin (d + 1)) ≠ i₀ := by
        intro h; have := congrArg Fin.val h; simp at this
      have hpos : 0 < (σ.perm.symm ⟨i₀.val + 1, hi⟩).val := by
        have hne0 : σ.perm.symm ⟨i₀.val + 1, hi⟩ ≠ 0 := by
          intro h
          have : (⟨i₀.val + 1, hi⟩ : Fin (d + 1)) = i₀ := by
            simpa [i₀] using congrArg σ.perm h
          exact hne_next this
        exact Nat.pos_of_ne_zero (fun h => hne0 (Fin.ext h))
      rw [hπ', hπ']
      have hlast0 : ((cycleLeft d).symm (σ.perm.symm i₀)).val = d := by
        have h0 : σ.perm.symm i₀ = 0 := by simp [i₀]
        rw [h0, cycleLeft_symm_apply_zero]; rfl
      rw [cycleLeft_symm_apply_pos _ hpos, hlast0]
      have := (σ.perm.symm ⟨i₀.val + 1, hi⟩).isLt
      omega
    · by_cases h2 : (⟨i.val + 1, hi⟩ : Fin (d + 1)) = i₀
      · -- `a' i = a i` and `a' (i + 1) = a (i + 1) + 1`, so `a i = a (i + 1) + 1`, impossible!
        simp only [a', Function.update_of_ne h1, h2, Function.update_self] at heq
        have hle := σ.mono i hi
        rw [h2] at hle
        omega
      · simp only [a', Function.update_of_ne h1, Function.update_of_ne h2] at heq
        have hlt := σ.tie i hi heq
        have hpos1 : 0 < (σ.perm.symm i).val := by
          have hne0 : σ.perm.symm i ≠ 0 := fun h => h1 (by simpa [i₀] using congrArg σ.perm h)
          exact Nat.pos_of_ne_zero (fun h => hne0 (Fin.ext h))
        have hpos2 : 0 < (σ.perm.symm ⟨i.val + 1, hi⟩).val := by
          have hne0 : σ.perm.symm ⟨i.val + 1, hi⟩ ≠ 0 :=
            fun h => h2 (by simpa [i₀] using congrArg σ.perm h)
          exact Nat.pos_of_ne_zero (fun h => hne0 (Fin.ext h))
        rw [hπ', hπ', cycleLeft_symm_apply_pos _ hpos2, cycleLeft_symm_apply_pos _ hpos1]
        omega

/-- Interior Case B (`j = last (d + 1)`, not on boundary `k_0 = 0`): decrement `a (π (last d))`
and shift `π` right, returning the adjacent simplex with `j' = 0`. -/
def pivotLast {d N : ℕ} (σ : KuhnSimplex (d + 1) N)
    (hnb : ¬ (σ.perm (Fin.last d) = 0 ∧ (σ.base 0).val = 0)) :
    KuhnSimplex (d + 1) N := by
  let i₁ := σ.perm (Fin.last d)
  have hi₁_pos : 0 < (σ.base i₁).val := by
    by_cases hz : i₁ = 0
    · have hne : (σ.base 0).val ≠ 0 := fun heq => hnb ⟨hz, heq⟩
      rw [hz]; omega
    · have hpos_i : 0 < i₁.val := Nat.pos_of_ne_zero (fun h => hz (Fin.ext h))
      let prev : Fin (d + 1) := ⟨i₁.val - 1, by omega⟩
      have hprev_lt : prev.val + 1 < d + 1 := by simp [prev]; omega
      have hprev_eq : (⟨prev.val + 1, hprev_lt⟩ : Fin (d + 1)) = i₁ := by
        ext; simp [prev]; omega
      have hle := σ.mono prev hprev_lt
      rw [hprev_eq] at hle
      have hne : (σ.base prev).val ≠ (σ.base i₁).val := by
        intro heq
        have hlt := σ.tie prev hprev_lt (by rwa [hprev_eq])
        rw [hprev_eq] at hlt
        have hlast : (σ.perm.symm i₁).val = d := by simp [i₁]
        have := (σ.perm.symm prev).isLt
        omega
      omega
  let a' : Fin (d + 1) → Fin (N + 1) :=
    Function.update σ.base i₁ ⟨(σ.base i₁).val - 1, by have := (σ.base i₁).isLt; omega⟩
  let π' : Equiv.Perm (Fin (d + 1)) := (cycleLeft d).symm.trans σ.perm
  refine ⟨a', π', ?_, ?_⟩
  · intro i hi
    by_cases h2 : (⟨i.val + 1, hi⟩ : Fin (d + 1)) = i₁
    · have hne_i : i ≠ i₁ := by
        intro h; rw [← h2] at h; have := congrArg Fin.val h; simp at this
      simp only [a', Function.update_of_ne hne_i, h2, Function.update_self]
      have hle := σ.mono i hi
      rw [h2] at hle
      have hne : (σ.base i).val ≠ (σ.base i₁).val := by
        intro heq
        have hlt := σ.tie i hi (by rwa [h2])
        rw [h2] at hlt
        have hlast : (σ.perm.symm i₁).val = d := by simp [i₁]
        have := (σ.perm.symm i).isLt
        omega
      omega
    · by_cases h1 : i = i₁
      · subst h1
        simp only [a', Function.update_self, Function.update_of_ne h2]
        have hle := σ.mono i₁ hi
        omega
      · simp only [a', Function.update_of_ne h1, Function.update_of_ne h2]
        exact σ.mono i hi
  · intro i hi heq
    have hπ' : ∀ x, π'.symm x = cycleLeft d (σ.perm.symm x) := fun _ => rfl
    by_cases h2 : (⟨i.val + 1, hi⟩ : Fin (d + 1)) = i₁
    · have hne_i : i ≠ i₁ := by
        intro h; rw [← h2] at h; have := congrArg Fin.val h; simp at this
      rw [hπ', hπ']
      have hz0 : (cycleLeft d (σ.perm.symm ⟨i.val + 1, hi⟩)).val = 0 := by
        rw [h2]
        have hlast : σ.perm.symm i₁ = Fin.last d := by simp [i₁]
        rw [hlast, cycleLeft_apply_last]; rfl
      have hlt_d : (σ.perm.symm i).val < d := by
        have hne_last : σ.perm.symm i ≠ Fin.last d :=
          fun h => hne_i (by simpa [i₁] using congrArg σ.perm h)
        have := (σ.perm.symm i).isLt
        have : (σ.perm.symm i).val ≠ d := fun h => hne_last (Fin.ext h)
        omega
      rw [hz0, cycleLeft_apply_lt _ hlt_d]
      omega
    · by_cases h1 : i = i₁
      · subst h1
        simp only [a', Function.update_self, Function.update_of_ne h2] at heq
        have hle := σ.mono i₁ hi
        omega
      · simp only [a', Function.update_of_ne h1, Function.update_of_ne h2] at heq
        have hlt := σ.tie i hi heq
        have hlt1 : (σ.perm.symm i).val < d := by
          have hne_last : σ.perm.symm i ≠ Fin.last d :=
            fun h => h1 (by simpa [i₁] using congrArg σ.perm h)
          have := (σ.perm.symm i).isLt
          have : (σ.perm.symm i).val ≠ d := fun h => hne_last (Fin.ext h)
          omega
        have hlt2 : (σ.perm.symm ⟨i.val + 1, hi⟩).val < d := by
          have hne_last : σ.perm.symm ⟨i.val + 1, hi⟩ ≠ Fin.last d :=
            fun h => h2 (by simpa [i₁] using congrArg σ.perm h)
          have := (σ.perm.symm ⟨i.val + 1, hi⟩).isLt
          have : (σ.perm.symm ⟨i.val + 1, hi⟩).val ≠ d := fun h => hne_last (Fin.ext h)
          omega
        rw [hπ', hπ', cycleLeft_apply_lt _ hlt2, cycleLeft_apply_lt _ hlt1]
        omega

/-- Interior Case C (`0 < j < last (d + 1)`, not on boundary `k_{s+1} = 0`): swap positions
`j - 1` and `j` in `π`, keeping `a` and `j` unchanged. -/
def pivotMid {d N : ℕ} (σ : KuhnSimplex (d + 1) N)
    (m : ℕ) (hm : m < d)
    (hnb : ¬ ((σ.perm ⟨m, by omega⟩).val = (σ.perm ⟨m + 1, by omega⟩).val + 1 ∧
      (σ.base (σ.perm ⟨m + 1, by omega⟩)).val = (σ.base (σ.perm ⟨m, by omega⟩)).val)) :
    KuhnSimplex (d + 1) N := by
  let p₀ : Fin (d + 1) := ⟨m, by omega⟩
  let p₁ : Fin (d + 1) := ⟨m + 1, by omega⟩
  let π' : Equiv.Perm (Fin (d + 1)) := (Equiv.swap p₀ p₁).trans σ.perm
  refine ⟨σ.base, π', σ.mono, ?_⟩
  intro i hi heq
  have hlt := σ.tie i hi heq
  have hπ' : ∀ x, π'.symm x = Equiv.swap p₀ p₁ (σ.perm.symm x) := fun _ => rfl
  rw [hπ', hπ']
  set u := σ.perm.symm ⟨i.val + 1, hi⟩
  set v := σ.perm.symm i
  -- Since `u.val < v.val`, swapping `p₀ = m` and `p₁ = m + 1` preserves `u < v`
  -- UNLESS `u = p₀` and `v = p₁`!
  by_cases huv : u = p₀ ∧ v = p₁
  · exfalso
    apply hnb
    have h1 : σ.perm p₀ = ⟨i.val + 1, hi⟩ := by
      rw [← huv.1]; simp [u]
    have h2 : σ.perm p₁ = i := by
      rw [← huv.2]; simp [v]
    change (σ.perm p₀).val = (σ.perm p₁).val + 1 ∧
      (σ.base (σ.perm p₁)).val = (σ.base (σ.perm p₀)).val
    rw [h1, h2]
    exact ⟨rfl, heq⟩
  · -- Check all cases of `Equiv.swap p₀ p₁` on `u` and `v` with `u.val < v.val`.
    have hp_ne : p₀ ≠ p₁ := by intro h; have := congrArg Fin.val h; simp [p₀, p₁] at this
    by_cases hu0 : u = p₀
    · have hv1 : v ≠ p₁ := fun h => huv ⟨hu0, h⟩
      have hv0 : v ≠ p₀ := fun h => by rw [hu0, h] at hlt; exact lt_irrefl _ hlt
      rw [hu0, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hv0 hv1]
      have : p₀.val < v.val := by rwa [← hu0]
      have : v.val ≠ p₁.val := fun h => hv1 (Fin.ext h)
      simp only [p₀, p₁] at *; omega
    · by_cases hu1 : u = p₁
      · have hv0 : v ≠ p₀ := fun h => by
          rw [hu1, h] at hlt; simp only [p₀, p₁] at hlt; omega
        have hv1 : v ≠ p₁ := fun h => by rw [hu1, h] at hlt; exact lt_irrefl _ hlt
        rw [hu1, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hv0 hv1]
        have : p₁.val < v.val := by rwa [← hu1]
        simp only [p₀, p₁] at *; omega
      · rw [Equiv.swap_apply_of_ne_of_ne hu0 hu1]
        by_cases hv0 : v = p₀
        · rw [hv0, Equiv.swap_apply_left]
          have : u.val < p₀.val := by rwa [← hv0]
          simp only [p₀, p₁] at *; omega
        · by_cases hv1 : v = p₁
          · rw [hv1, Equiv.swap_apply_right]
            have hu_ne_m : u.val ≠ p₀.val := fun h => hu0 (Fin.ext h)
            have : u.val < p₁.val := by rwa [← hv1]
            simp only [p₀, p₁] at *; omega
          · rw [Equiv.swap_apply_of_ne_of_ne hv0 hv1]
            exact hlt

/-- **The Master Facet-Pairing Involution** on `KuhnSimplex (d + 1) N × Fin (d + 2)`:
fixes every boundary facet, and pairs every interior facet with its unique adjacent simplex! -/
def pivot {d N : ℕ} (p : KuhnSimplex (d + 1) N × Fin (d + 2)) :
    KuhnSimplex (d + 1) N × Fin (d + 2) :=
  let σ := p.1
  let j := p.2
  if h0 : j.val = 0 then
    if hnb : σ.perm 0 = Fin.last d ∧ (σ.base (Fin.last d)).val = N then
      p
    else
      (pivotZero σ hnb, Fin.last (d + 1))
  else if hlast : j.val = d + 1 then
    if hnb : σ.perm (Fin.last d) = 0 ∧ (σ.base 0).val = 0 then
      p
    else
      (pivotLast σ hnb, 0)
  else
    have hm : j.val - 1 < d := by have := j.isLt; omega
    if hnb : (σ.perm ⟨j.val - 1, by omega⟩).val = (σ.perm ⟨j.val, by omega⟩).val + 1 ∧
        (σ.base (σ.perm ⟨j.val, by omega⟩)).val =
          (σ.base (σ.perm ⟨j.val - 1, by omega⟩)).val then
      p
    else
      (pivotMid σ (j.val - 1) hm (by
        have hidx : (⟨j.val - 1 + 1, by omega⟩ : Fin (d + 1)) = ⟨j.val, by omega⟩ := by
          ext; dsimp only; omega
        simpa [hidx] using hnb), j)

/-- Fixed points of `pivot` are **exactly** the boundary facets (`IsBoundaryFacet`). -/
theorem pivot_eq_self_iff {d N : ℕ} (p : KuhnSimplex (d + 1) N × Fin (d + 2)) :
    pivot p = p ↔ IsBoundaryFacet p := by
  rcases p with ⟨σ, j⟩
  unfold pivot IsBoundaryFacet
  by_cases h0 : j.val = 0
  · simp only [h0, ↓reduceDIte, ↓reduceIte]
    by_cases hnb : σ.perm 0 = Fin.last d ∧ (σ.base (Fin.last d)).val = N
    · simp [hnb]
    · simp only [hnb, ↓reduceDIte, iff_false]
      intro heq
      have h2 := congrArg (fun x => x.2.val) heq
      simp at h2
      omega
  · simp only [h0, ↓reduceDIte, ↓reduceIte]
    by_cases hlast : j.val = d + 1
    · simp only [hlast, ↓reduceDIte, ↓reduceIte]
      by_cases hnb : σ.perm (Fin.last d) = 0 ∧ (σ.base 0).val = 0
      · simp [hnb]
      · simp only [hnb, ↓reduceDIte, iff_false]
        intro heq
        have h2 := congrArg (fun x => x.2.val) heq
        simp at h2
        omega
    · simp only [hlast, ↓reduceDIte, ↓reduceIte]
      have hm : j.val - 1 < d := by have := j.isLt; omega
      have hm1 : j.val < d + 1 := by have := j.isLt; omega
      split_ifs with hnb
      · exact iff_of_true rfl ⟨hm, hm1, hnb⟩
      · constructor
        · intro heq
          exfalso
          have hperm := congrArg (fun x => x.1.perm ⟨j.val - 1, by omega⟩) heq
          simp only [pivotMid, Equiv.trans_apply] at hperm
          have heval : Equiv.swap (⟨j.val - 1, by omega⟩ : Fin (d + 1))
              ⟨j.val - 1 + 1, by omega⟩ ⟨j.val - 1, by omega⟩ = ⟨j.val - 1 + 1, by omega⟩ :=
            Equiv.swap_apply_left _ _
          rw [heval] at hperm
          have hinj := σ.perm.injective hperm
          have := congrArg Fin.val hinj
          simp at this
        · rintro ⟨_, _, h⟩
          exact False.elim (hnb h)

/-- `pivot` is a genuine involution: `pivot (pivot p) = p` everywhere! -/
theorem pivot_involutive {d N : ℕ} (p : KuhnSimplex (d + 1) N × Fin (d + 2)) :
    pivot (pivot p) = p := by
  rcases p with ⟨σ, j⟩
  unfold pivot
  by_cases h0 : j.val = 0
  · simp only [h0, ↓reduceDIte]
    by_cases hnb : σ.perm 0 = Fin.last d ∧ (σ.base (Fin.last d)).val = N
    · simp [h0, hnb]
    · simp only [hnb, ↓reduceDIte]
      have hlast' : (Fin.last (d + 1)).val = d + 1 := rfl
      simp only [hlast', Nat.add_one_ne_zero, ↓reduceDIte]
      have hnb' : ¬ ((pivotZero σ hnb).perm (Fin.last d) = 0 ∧
          ((pivotZero σ hnb).base 0).val = 0) := by
        rintro ⟨hperm0, hbase0⟩
        have hp : (pivotZero σ hnb).perm (Fin.last d) = σ.perm 0 := by
          simp [pivotZero, cycleLeft_apply_last]
        have h0eq : σ.perm 0 = 0 := hp.symm.trans hperm0
        have hb : ((pivotZero σ hnb).base 0).val = (σ.base 0).val + 1 := by
          simp [pivotZero, h0eq]
        omega
      simp only [hnb', ↓reduceDIte]
      refine Prod.ext (KuhnSimplex.ext ?_ ?_) (Fin.ext h0.symm)
      · funext i
        simp only [pivotLast, pivotZero, Equiv.trans_apply, cycleLeft_apply_last]
        by_cases hi : i = σ.perm 0
        · subst hi; ext; simp
        · simp [Function.update_of_ne hi]
      · ext k
        simp [pivotLast, pivotZero]
  · simp only [h0, ↓reduceDIte]
    by_cases hlast : j.val = d + 1
    · simp only [hlast, ↓reduceDIte]
      by_cases hnb : σ.perm (Fin.last d) = 0 ∧ (σ.base 0).val = 0
      · simp [hlast, hnb]
      · simp only [hnb, ↓reduceDIte]
        have hz0 : (0 : Fin (d + 2)).val = 0 := rfl
        simp only [hz0, ↓reduceDIte]
        have hi₁_pos : 0 < (σ.base (σ.perm (Fin.last d))).val := by
          by_cases hz : σ.perm (Fin.last d) = 0
          · have hne : (σ.base 0).val ≠ 0 := fun heq => hnb ⟨hz, heq⟩
            rw [hz]; omega
          · have hpos_i : 0 < (σ.perm (Fin.last d)).val :=
              Nat.pos_of_ne_zero (fun h => hz (Fin.ext (by simpa using h)))
            let prev : Fin (d + 1) := ⟨(σ.perm (Fin.last d)).val - 1, by omega⟩
            have hprev_lt : prev.val + 1 < d + 1 := by simp [prev]; omega
            have hprev_eq : (⟨prev.val + 1, hprev_lt⟩ : Fin (d + 1)) = σ.perm (Fin.last d) := by
              ext; simp [prev]; omega
            have hle := σ.mono prev hprev_lt
            rw [hprev_eq] at hle
            have hne : (σ.base prev).val ≠ (σ.base (σ.perm (Fin.last d))).val := by
              intro heq
              have hlt := σ.tie prev hprev_lt (by rwa [hprev_eq])
              rw [hprev_eq] at hlt
              have hlast_s : (σ.perm.symm (σ.perm (Fin.last d))).val = d := by simp
              have := (σ.perm.symm prev).isLt
              omega
            omega
        have hnb' : ¬ ((pivotLast σ hnb).perm 0 = Fin.last d ∧
            ((pivotLast σ hnb).base (Fin.last d)).val = N) := by
          rintro ⟨hperml, hbasel⟩
          have hp : (pivotLast σ hnb).perm 0 = σ.perm (Fin.last d) := by
            simp [pivotLast, cycleLeft_symm_apply_zero]
          have hleq : σ.perm (Fin.last d) = Fin.last d := hp.symm.trans hperml
          have hb : ((pivotLast σ hnb).base (Fin.last d)).val =
              (σ.base (Fin.last d)).val - 1 := by
            simp [pivotLast, hleq]
          have hpos_last : 0 < (σ.base (Fin.last d)).val := by rwa [← hleq]
          have hlt := (σ.base (Fin.last d)).isLt
          omega
        simp only [hnb', ↓reduceDIte]
        refine Prod.ext (KuhnSimplex.ext ?_ ?_) (Fin.ext hlast.symm)
        · funext i
          simp only [pivotZero, pivotLast, Equiv.trans_apply, cycleLeft_symm_apply_zero]
          by_cases hi : i = σ.perm (Fin.last d)
          · subst hi; ext; simp; omega
          · simp [Function.update_of_ne hi]
        · ext k
          simp [pivotZero, pivotLast]
    · simp only [hlast, ↓reduceDIte]
      have hm : j.val - 1 < d := by have := j.isLt; omega
      by_cases hnb : (σ.perm ⟨j.val - 1, by omega⟩).val = (σ.perm ⟨j.val, by omega⟩).val + 1 ∧
          (σ.base (σ.perm ⟨j.val, by omega⟩)).val =
            (σ.base (σ.perm ⟨j.val - 1, by omega⟩)).val
      · simp [h0, hlast, hnb]
      · simp only [hnb, ↓reduceDIte, h0, hlast]
        have hidx : (⟨j.val - 1 + 1, by omega⟩ : Fin (d + 1)) = ⟨j.val, by omega⟩ := by
          ext; dsimp only; omega
        have hnb_mid : ¬ ((σ.perm ⟨j.val - 1, by omega⟩).val =
            (σ.perm ⟨j.val - 1 + 1, by omega⟩).val + 1 ∧
            (σ.base (σ.perm ⟨j.val - 1 + 1, by omega⟩)).val =
              (σ.base (σ.perm ⟨j.val - 1, by omega⟩)).val) := by
          simpa [hidx] using hnb
        let σ' := pivotMid σ (j.val - 1) hm hnb_mid
        have hnb' : ¬ ((σ'.perm ⟨j.val - 1, by omega⟩).val = (σ'.perm ⟨j.val, by omega⟩).val + 1 ∧
            (σ'.base (σ'.perm ⟨j.val, by omega⟩)).val =
              (σ'.base (σ'.perm ⟨j.val - 1, by omega⟩)).val) := by
          rintro ⟨hval, hbase⟩
          have hp0 : σ'.perm ⟨j.val - 1, by omega⟩ = σ.perm ⟨j.val, by omega⟩ := by
            simp only [σ', pivotMid, Equiv.trans_apply, Equiv.swap_apply_left, hidx]
          have hp1 : σ'.perm ⟨j.val, by omega⟩ = σ.perm ⟨j.val - 1, by omega⟩ := by
            rw [← hidx]
            simp only [σ', pivotMid, Equiv.trans_apply, Equiv.swap_apply_right]
          rw [hp0, hp1] at hval hbase
          have hlt_s : (σ.perm ⟨j.val - 1, by omega⟩).val + 1 < d + 1 := by
            rw [← hval]; exact (σ.perm ⟨j.val, by omega⟩).isLt
          have hseq : (⟨(σ.perm ⟨j.val - 1, by omega⟩).val + 1, hlt_s⟩ : Fin (d + 1)) =
              σ.perm ⟨j.val, by omega⟩ := Fin.ext hval.symm
          have horder := σ.tie (σ.perm ⟨j.val - 1, by omega⟩) hlt_s (by rwa [hseq])
          rw [hseq] at horder
          simp at horder
          omega
        split_ifs with h1
        · exact absurd h1 hnb
        · refine Prod.ext (KuhnSimplex.ext rfl ?_) rfl
          ext k
          simp [pivotMid]

/-- **Facet Vertex Preservation**: `pivot` preserves the exact set of `d + 1` vertices on the
shared facet, so `IsDoorway` is invariant under `pivot`! -/
theorem pivot_preserves_doorway {d N : ℕ} (c : (Fin (d + 1) → ℕ) → Fin (d + 2))
    (p : KuhnSimplex (d + 1) N × Fin (d + 2)) :
    IsDoorway (fun k => c ((pivot p).1.vertex k)) (pivot p).2 ↔
      IsDoorway (fun k => c (p.1.vertex k)) p.2 := by
  -- Suffices to show one direction for all `p`, since `pivot` is involutive!
  suffices hfwd : ∀ q : KuhnSimplex (d + 1) N × Fin (d + 2),
      IsDoorway (fun k => c (q.1.vertex k)) q.2 →
        IsDoorway (fun k => c ((pivot q).1.vertex k)) (pivot q).2 by
    exact ⟨fun h => by simpa [pivot_involutive p] using hfwd (pivot p) h, hfwd p⟩
  rintro ⟨σ, j⟩ hdoor col
  unfold pivot
  by_cases h0 : j.val = 0
  · simp only [h0, ↓reduceDIte]
    by_cases hnb : σ.perm 0 = Fin.last d ∧ (σ.base (Fin.last d)).val = N
    · simp only [hnb]; exact hdoor col
    · simp only [hnb, ↓reduceDIte]
      obtain ⟨k, hkj, hck⟩ := hdoor col
      have hk_pos : 0 < k.val := by
        have : k.val ≠ 0 := fun h => hkj (Fin.ext (h.trans h0.symm))
        omega
      let k' : Fin (d + 2) := ⟨k.val - 1, by have := k.isLt; omega⟩
      refine ⟨k', ?_, ?_⟩
      · intro heq
        have hval := congrArg Fin.val heq
        have hkl := k.isLt
        dsimp only [k'] at hval
        simp only [Fin.val_last] at hval
        omega
      · convert hck using 2
        funext i
        unfold vertex pivotZero
        simp only [Equiv.symm_trans_apply]
        by_cases hi : i = σ.perm 0
        · subst hi
          have h0s : σ.perm.symm (σ.perm 0) = 0 := by simp
          simp only [Function.update_self, h0s, cycleLeft_symm_apply_zero, Fin.val_last]
          have hk'lt : ¬ d < k'.val := by
            have := k.isLt; simp [k']; omega
          simp [hk'lt, hk_pos]
        · have hpos_i : 0 < (σ.perm.symm i).val := by
            have hne0 : σ.perm.symm i ≠ 0 := fun h => hi (by simpa using congrArg σ.perm h)
            exact Nat.pos_of_ne_zero (fun h => hne0 (Fin.ext h))
          simp only [Function.update_of_ne hi, cycleLeft_symm_apply_pos _ hpos_i]
          have hiff : ((σ.perm.symm i).val - 1 < k'.val) ↔ ((σ.perm.symm i).val < k.val) := by
            simp only [k']; omega
          simp [hiff]
  · simp only [h0, ↓reduceDIte]
    by_cases hlast : j.val = d + 1
    · simp only [hlast, ↓reduceDIte]
      by_cases hnb : σ.perm (Fin.last d) = 0 ∧ (σ.base 0).val = 0
      · simp only [hnb]; exact hdoor col
      · simp only [hnb, ↓reduceDIte]
        obtain ⟨k, hkj, hck⟩ := hdoor col
        have hk_lt : k.val < d + 1 := by
          have := k.isLt
          have : k.val ≠ d + 1 := fun h => hkj (Fin.ext (h.trans hlast.symm))
          omega
        let k' : Fin (d + 2) := ⟨k.val + 1, by omega⟩
        refine ⟨k', ?_, ?_⟩
        · intro heq
          have := congrArg Fin.val heq; simp [k'] at this
        · convert hck using 2
          funext i
          unfold vertex pivotLast
          simp only [Equiv.symm_trans_apply, Equiv.symm_symm]
          by_cases hi : i = σ.perm (Fin.last d)
          · subst hi
            have hi₁_pos : 0 < (σ.base (σ.perm (Fin.last d))).val := by
              by_cases hz : σ.perm (Fin.last d) = 0
              · have hne : (σ.base 0).val ≠ 0 := fun heq => hnb ⟨hz, heq⟩
                rw [hz]; omega
              · have hpos_i : 0 < (σ.perm (Fin.last d)).val :=
                  Nat.pos_of_ne_zero (fun h => hz (Fin.ext h))
                let prev : Fin (d + 1) := ⟨(σ.perm (Fin.last d)).val - 1, by omega⟩
                have hprev_lt : prev.val + 1 < d + 1 := by simp [prev]; omega
                have hprev_eq : (⟨prev.val + 1, hprev_lt⟩ : Fin (d + 1)) =
                    σ.perm (Fin.last d) := by ext; simp [prev]; omega
                have hle := σ.mono prev hprev_lt
                rw [hprev_eq] at hle
                have hne : (σ.base prev).val ≠ (σ.base (σ.perm (Fin.last d))).val := by
                  intro heq
                  have hlt := σ.tie prev hprev_lt (by rwa [hprev_eq])
                  rw [hprev_eq] at hlt
                  have hlast_s : (σ.perm.symm (σ.perm (Fin.last d))).val = d := by simp
                  have := (σ.perm.symm prev).isLt
                  omega
                omega
            have hls : σ.perm.symm (σ.perm (Fin.last d)) = Fin.last d := by simp
            simp only [Function.update_self, hls, cycleLeft_apply_last, Fin.val_zero, Fin.val_last]
            have hk1 : 0 < k'.val := by simp [k']
            have hkn : ¬ d < k.val := by omega
            simp only [hk1, ↓reduceIte, hkn, add_zero]
            omega
          · have hlt_i : (σ.perm.symm i).val < d := by
              have hnel : σ.perm.symm i ≠ Fin.last d :=
                fun h => hi (by simpa using congrArg σ.perm h)
              have := (σ.perm.symm i).isLt
              have : (σ.perm.symm i).val ≠ d := fun h => hnel (Fin.ext h)
              omega
            simp only [Function.update_of_ne hi, cycleLeft_apply_lt _ hlt_i]
            have hiff : ((σ.perm.symm i).val + 1 < k'.val) ↔ ((σ.perm.symm i).val < k.val) := by
              simp only [k']; omega
            simp [hiff]
    · simp only [hlast, ↓reduceDIte]
      by_cases hnb : (σ.perm ⟨j.val - 1, by omega⟩).val = (σ.perm ⟨j.val, by omega⟩).val + 1 ∧
          (σ.base (σ.perm ⟨j.val, by omega⟩)).val =
            (σ.base (σ.perm ⟨j.val - 1, by omega⟩)).val
      · simp only [hnb]; exact hdoor col
      · simp only [hnb, ↓reduceDIte]
        obtain ⟨k, hkj, hck⟩ := hdoor col
        refine ⟨k, hkj, ?_⟩
        convert hck using 2
        funext i
        unfold vertex
        have hkne : k.val ≠ j.val := fun h => hkj (Fin.ext h)
        let p₀ : Fin (d + 1) := ⟨j.val - 1, by omega⟩
        let p₁ : Fin (d + 1) := ⟨j.val - 1 + 1, by omega⟩
        have hperm_eq :
            ((pivotMid σ (j.val - 1) (by have := j.isLt; omega) (by
              have hidx : (⟨j.val - 1 + 1, by omega⟩ : Fin (d + 1)) = ⟨j.val, by omega⟩ := by
                ext; dsimp only; omega
              simpa [hidx] using hnb)).perm.symm i) =
            Equiv.swap p₀ p₁ (σ.perm.symm i) := rfl
        have hiff : ((Equiv.swap p₀ p₁ (σ.perm.symm i)).val < k.val) ↔
            ((σ.perm.symm i).val < k.val) := by
          by_cases h1 : σ.perm.symm i = p₀
          · rw [h1, Equiv.swap_apply_left]; simp only [p₀, p₁]; omega
          · by_cases h2 : σ.perm.symm i = p₁
            · rw [h2, Equiv.swap_apply_right]; simp only [p₀, p₁]; omega
            · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
        have hbase_eq :
            (pivotMid σ (j.val - 1) (by have := j.isLt; omega) (by
              have hidx : (⟨j.val - 1 + 1, by omega⟩ : Fin (d + 1)) = ⟨j.val, by omega⟩ := by
                ext; dsimp only; omega
              simpa [hidx] using hnb)).base i = σ.base i := rfl
        rw [hbase_eq, hperm_eq]
        congr 1
        exact if_congr hiff rfl rfl

/-! ### Boundary Bijection: `k_{d+1} = 0` Boundary Face of `Δ^{d+1}` ≃ `KuhnSimplex d N` -/

/-- Any boundary doorway under a Sperner coloring MUST lie on face `k_{d+1} = 0` (`j = 0`)! -/
theorem boundary_doorway_must_be_zero {d N : ℕ} {c : (Fin (d + 1) → ℕ) → Fin (d + 2)}
    (hc : IsSpernerColoring (d + 1) N c)
    (p : KuhnSimplex (d + 1) N × Fin (d + 2))
    (hb : IsBoundaryFacet p)
    (hdoor : IsDoorway (fun k => c (p.1.vertex k)) p.2) :
    p.2 = 0 ∧ p.1.perm 0 = Fin.last d ∧ (p.1.base (Fin.last d)).val = N := by
  rcases p with ⟨σ, j⟩
  unfold IsBoundaryFacet at hb
  by_cases h0 : j.val = 0
  · simp only [h0, ↓reduceIte] at hb
    exact ⟨Fin.ext h0, hb.1, hb.2⟩
  · simp only [h0, ↓reduceIte] at hb
    by_cases hlast : j.val = d + 1
    · exfalso
      simp only [hlast, ↓reduceIte] at hb
      -- Every vertex `k ≠ last (d + 1)` has `vertex k 0 = 0`, so `bary 0 = 0`, so `c ≠ 0`!
      obtain ⟨k, hkj, hck⟩ := hdoor 0
      have hk_lt : k.val < d + 1 := by
        have := k.isLt
        have : k.val ≠ d + 1 := fun h => hkj (Fin.ext (h.trans hlast.symm))
        omega
      have hv0 : σ.vertex k 0 = 0 := by
        unfold vertex
        have hs0 : (σ.perm.symm 0).val = d := by
          have : σ.perm.symm 0 = Fin.last d := by rw [← hb.1]; simp
          rw [this]; rfl
        have hnot : ¬ (σ.perm.symm 0).val < k.val := by omega
        simp [hb.2, hnot]
      have hb0 : bary N (σ.vertex k) 0 = 0 := by
        simp [bary, extCoord, hv0]
      exact hc (σ.vertex k) 0 hb0 hck
    · exfalso
      simp only [hlast, ↓reduceIte] at hb
      rcases hb with ⟨hm, hm1, hval, hbase⟩
      let s := σ.perm ⟨j.val, hm1⟩
      have hs_lt : s.val + 1 < d + 1 := by
        rw [← hval]; exact (σ.perm ⟨j.val - 1, by omega⟩).isLt
      let cidx : Fin (d + 1) := ⟨s.val + 1, hs_lt⟩
      obtain ⟨k, hkj, hck⟩ := hdoor cidx
      have hkne : k.val ≠ j.val := fun h => hkj (Fin.ext h)
      have hseq : (⟨s.val + 1, hs_lt⟩ : Fin (d + 1)) = σ.perm ⟨j.val - 1, by omega⟩ :=
        Fin.ext hval.symm
      have hveq : σ.vertex k s = σ.vertex k ⟨s.val + 1, hs_lt⟩ := by
        unfold vertex
        rw [hseq, hbase]
        have h1 : (σ.perm.symm s).val = j.val := by simp [s]
        have h2 : (σ.perm.symm (σ.perm ⟨j.val - 1, by omega⟩)).val = j.val - 1 := by simp
        rw [h1, h2]
        have hiff : (j.val < k.val) ↔ (j.val - 1 < k.val) := by omega
        simp [hiff]
      have hbi : bary N (σ.vertex k) cidx.castSucc = 0 := by
        simp only [bary, extCoord, cidx, Fin.val_castSucc]
        have hs_lt' : s.val < d + 1 := s.isLt
        simp only [hs_lt, hs_lt', ↓reduceDIte]
        have heq_s : (⟨s.val, hs_lt'⟩ : Fin (d + 1)) = s := Fin.ext rfl
        rw [heq_s, hveq]
        omega
      exact hc (σ.vertex k) cidx.castSucc hbi hck

/-- Embed a `d`-simplex `τ : KuhnSimplex d N` onto the `k_{d+1} = 0` boundary face of `Δ^{d+1}`
(`j = 0`, `π 0 = last d`, `a (last d) = N`). -/
def embedBoundary {d N : ℕ} (τ : KuhnSimplex d N) : KuhnSimplex (d + 1) N × Fin (d + 2) := by
  let a : Fin (d + 1) → Fin (N + 1) := Fin.snoc τ.base ⟨N, Nat.lt_succ_self N⟩
  let π : Equiv.Perm (Fin (d + 1)) :=
    { toFun := fun k =>
        if h : k.val = 0 then Fin.last d
        else (τ.perm ⟨k.val - 1, by have := k.isLt; omega⟩).castSucc
      invFun := fun i =>
        if h : i.val = d then 0
        else (τ.perm.symm ⟨i.val, by omega⟩).succ
      left_inv := fun k => by
        by_cases h : k.val = 0
        · ext; simp [h]
        · have hne : (τ.perm ⟨k.val - 1, by have := k.isLt; omega⟩).val ≠ d :=
            (τ.perm _).isLt.ne
          ext
          simp only [h, ↓reduceDIte, Fin.val_castSucc, hne, Fin.eta, Equiv.symm_apply_apply,
            Fin.val_succ]
          omega
      right_inv := fun i => by
        by_cases h : i.val = d
        · ext; simp [h]
        · have hne : (τ.perm.symm ⟨i.val, by omega⟩).val + 1 ≠ 0 := Nat.succ_ne_zero _
          ext
          simp only [h, ↓reduceDIte, Fin.val_succ, hne, Nat.add_sub_cancel, Fin.eta,
            Equiv.apply_symm_apply, Fin.val_castSucc] }
  refine ⟨⟨a, π, ?_, ?_⟩, 0⟩
  · intro i hi
    by_cases hlast : i.val + 1 = d
    · have hi_lt : i.val < d := by omega
      have h1 : a i = τ.base ⟨i.val, hi_lt⟩ := by
        simp [a, Fin.snoc, hi_lt]; rfl
      have h2 : a ⟨i.val + 1, hi⟩ = ⟨N, Nat.lt_succ_self N⟩ := by
        have : (⟨i.val + 1, hi⟩ : Fin (d + 1)) = Fin.last d := Fin.ext hlast
        rw [this]; simp [a]
      rw [h1, h2]
      exact Nat.lt_succ_iff.mp (τ.base ⟨i.val, hi_lt⟩).isLt
    · have hi1 : i.val + 1 < d := by omega
      have hi0 : i.val < d := by omega
      have h1 : a i = τ.base ⟨i.val, hi0⟩ := by simp [a, Fin.snoc, hi0]; rfl
      have h2 : a ⟨i.val + 1, hi⟩ = τ.base ⟨i.val + 1, hi1⟩ := by simp [a, Fin.snoc, hi1]
      rw [h1, h2]
      exact τ.mono ⟨i.val, hi0⟩ hi1
  · intro i hi heq
    by_cases hlast : i.val + 1 = d
    · have h1 : (π.symm ⟨i.val + 1, hi⟩).val = 0 := by
        simp [π, hlast]
      have hi_ne : i.val ≠ d := by omega
      have h2 : (π.symm i).val = (τ.perm.symm ⟨i.val, by omega⟩).val + 1 := by
        simp [π, hi_ne]
      omega
    · have hi1 : i.val + 1 < d := by omega
      have hi0 : i.val < d := by omega
      have h1 : a i = τ.base ⟨i.val, hi0⟩ := by simp [a, Fin.snoc, hi0]; rfl
      have h2 : a ⟨i.val + 1, hi⟩ = τ.base ⟨i.val + 1, hi1⟩ := by simp [a, Fin.snoc, hi1]
      rw [h1, h2] at heq
      have hlt := τ.tie ⟨i.val, hi0⟩ hi1 heq
      dsimp only at hlt
      have hne0 : i.val ≠ d := by omega
      have hne1 : i.val + 1 ≠ d := by omega
      have hs0 : (π.symm i).val = (τ.perm.symm ⟨i.val, hi0⟩).val + 1 := by simp [π, hne0]
      have hs1 : (π.symm ⟨i.val + 1, hi⟩).val = (τ.perm.symm ⟨i.val + 1, hi1⟩).val + 1 := by
        simp [π, hne1]
      omega

/-- Every embedded boundary vertex equals `Fin.snoc (τ.vertex k) (N + 1)`! -/
theorem embedBoundary_vertex {d N : ℕ} (τ : KuhnSimplex d N) (k : Fin (d + 1)) :
    (embedBoundary τ).1.vertex k.succ = Fin.snoc (τ.vertex k) (N + 1) := by
  funext i
  by_cases h : i.val < d
  · have hi_ne : i.val ≠ d := by omega
    have hbase : ((embedBoundary τ).1.base i).val = (τ.base ⟨i.val, h⟩).val := by
      simp [embedBoundary, Fin.snoc, h]; rfl
    have hperm : ((embedBoundary τ).1.perm.symm i).val =
        (τ.perm.symm ⟨i.val, h⟩).val + 1 := by
      simp [embedBoundary, hi_ne]
    have hsnoc : Fin.snoc (α := fun _ => ℕ) (τ.vertex k) (N + 1) i = τ.vertex k ⟨i.val, h⟩ := by
      simp [Fin.snoc, h]; rfl
    rw [hsnoc]
    unfold vertex
    rw [hbase, hperm]
    simp
  · have hid : i = Fin.last d := Fin.ext (by have := i.isLt; simp only [Fin.val_last]; omega)
    subst hid
    have hbase : ((embedBoundary τ).1.base (Fin.last d)).val = N := by
      simp [embedBoundary]
    have hperm : ((embedBoundary τ).1.perm.symm (Fin.last d)).val = 0 := by
      simp [embedBoundary]
    unfold vertex
    rw [hbase, hperm]
    simp

/-- Restricted `d`-dimensional coloring on the `k_{d+1} = 0` boundary face. -/
def restrictColor {d N : ℕ} (c : (Fin (d + 1) → ℕ) → Fin (d + 2))
    (hc : IsSpernerColoring (d + 1) N c) (v : Fin d → ℕ) : Fin (d + 1) :=
  (c (Fin.snoc v (N + 1))).castPred (by
    apply hc (Fin.snoc v (N + 1)) (Fin.last (d + 1))
    simp only [bary, extCoord, Fin.val_last, lt_self_iff_false, ↓reduceDIte, lt_add_iff_pos_right,
      zero_lt_one]
    have hlast : (⟨d, Nat.lt_succ_self d⟩ : Fin (d + 1)) = Fin.last d := rfl
    rw [hlast, Fin.snoc_last]
    omega)

theorem restrictColor_castSucc {d N : ℕ} (c : (Fin (d + 1) → ℕ) → Fin (d + 2))
    (hc : IsSpernerColoring (d + 1) N c) (v : Fin d → ℕ) :
    (restrictColor c hc v).castSucc = c (Fin.snoc v (N + 1)) :=
  Fin.castSucc_castPred _ _

theorem restrictColor_isSperner {d N : ℕ} (c : (Fin (d + 1) → ℕ) → Fin (d + 2))
    (hc : IsSpernerColoring (d + 1) N c) :
    IsSpernerColoring d N (restrictColor c hc) := by
  intro v j hbj heq
  have hcast : c (Fin.snoc v (N + 1)) = j.castSucc := by
    rw [← restrictColor_castSucc c hc v, heq]
  apply hc (Fin.snoc v (N + 1)) j.castSucc ?_ hcast
  -- Show `bary N (Fin.snoc v (N + 1)) j.castSucc = bary N v j = 0`.
  have hext : ∀ m ≤ d + 1, extCoord N (Fin.snoc v (N + 1)) m = extCoord N v m := by
    intro m hm
    cases m with
    | zero => rfl
    | succ i =>
      by_cases hi : i < d
      · have hi1 : i < d + 1 := by omega
        simp [extCoord, hi, hi1, Fin.snoc]
      · have hid : i = d := by omega
        subst hid
        simp [extCoord, Fin.snoc]
  unfold bary at hbj ⊢
  rw [Fin.val_castSucc, hext (j.val + 1) (by omega), hext j.val (by omega)]
  exact hbj

/-- Exact bijection between panchromatic `d`-simplices on the `k_{d+1} = 0` face and boundary
doorways of `Δ^{d+1}`! -/
theorem card_boundary_doorways_eq {d N : ℕ} (c : (Fin (d + 1) → ℕ) → Fin (d + 2))
    (hc : IsSpernerColoring (d + 1) N c) :
    (Finset.univ.filter fun p : KuhnSimplex (d + 1) N × Fin (d + 2) =>
      IsBoundaryFacet p ∧ IsDoorway (fun k => c (p.1.vertex k)) p.2).card =
    (Finset.univ.filter fun τ : KuhnSimplex d N =>
      IsPanchromatic τ (restrictColor c hc)).card := by
  symm
  refine Finset.card_bij (fun τ _ => embedBoundary τ) ?_ ?_ ?_
  · intro τ hτ
    have hpanch : IsPanchromatic τ (restrictColor c hc) := (Finset.mem_filter.mp hτ).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
    · simp [IsBoundaryFacet, embedBoundary]
    · intro col
      obtain ⟨k, hk⟩ := hpanch col
      dsimp only at hk
      refine ⟨k.succ, Fin.succ_ne_zero k, ?_⟩
      change c ((embedBoundary τ).1.vertex k.succ) = col.castSucc
      rw [embedBoundary_vertex, ← restrictColor_castSucc c hc, hk]
  · intro τ₁ _ τ₂ _ heq
    have hbase := congrArg (fun p => p.1.base) heq
    have hperm := congrArg (fun p => p.1.perm) heq
    refine KuhnSimplex.ext ?_ ?_
    · funext i
      have h := congrFun hbase i.castSucc
      simpa [embedBoundary, Fin.snoc] using h
    · ext k
      have h := congrFun (congrArg DFunLike.coe hperm) k.succ
      have h' : (τ₁.perm k).castSucc = (τ₂.perm k).castSucc := by
        simpa [embedBoundary] using h
      exact congrArg Fin.val (Fin.castSucc_inj.mp h')
  · intro p hp
    rcases Finset.mem_filter.mp hp with ⟨_, hb, hdoor⟩
    obtain ⟨hj0, hp0, haN⟩ := boundary_doorway_must_be_zero hc p hb hdoor
    rcases p with ⟨σ, j⟩
    subst hj0
    -- Reconstruct `τ : KuhnSimplex d N` by projecting off coordinate `d`.
    let a_τ : Fin d → Fin (N + 1) := fun i => σ.base i.castSucc
    have hne_last : ∀ k : Fin d, (σ.perm k.succ).val < d := by
      intro k
      have hne : σ.perm k.succ ≠ Fin.last d := by
        intro h
        have := σ.perm.injective (h.trans hp0.symm)
        exact Fin.succ_ne_zero k this
      have := (σ.perm k.succ).isLt
      have : (σ.perm k.succ).val ≠ d := fun h => hne (Fin.ext h)
      omega
    have hne_zero : ∀ i : Fin d, 0 < (σ.perm.symm i.castSucc).val := by
      intro i
      have hne : σ.perm.symm i.castSucc ≠ 0 := by
        intro h
        have : i.castSucc = Fin.last d := by simpa [hp0] using congrArg σ.perm h
        exact Fin.castSucc_ne_last i this
      exact Nat.pos_of_ne_zero (fun h => hne (Fin.ext h))
    let π_τ : Equiv.Perm (Fin d) :=
      { toFun := fun k => ⟨(σ.perm k.succ).val, hne_last k⟩
        invFun := fun i => ⟨(σ.perm.symm i.castSucc).val - 1, by
          have h1 := (σ.perm.symm i.castSucc).isLt
          have h2 := hne_zero i
          omega⟩
        left_inv := fun k => by
          ext
          have heq_cast : (⟨(σ.perm k.succ).val, hne_last k⟩ : Fin d).castSucc = σ.perm k.succ :=
            Fin.ext rfl
          simp [heq_cast]
        right_inv := fun i => by
          ext
          have heq_succ : (⟨(σ.perm.symm i.castSucc).val - 1, by
              have h1 := (σ.perm.symm i.castSucc).isLt
              have h2 := hne_zero i
              omega⟩ : Fin d).succ = σ.perm.symm i.castSucc := by
            ext; simp; have := hne_zero i; omega
          simp [heq_succ] }
    let τ : KuhnSimplex d N :=
      { base := a_τ
        perm := π_τ
        mono := fun i hi => by
          have hi' : i.castSucc.val + 1 < d + 1 := by simp
          exact σ.mono i.castSucc hi'
        tie := fun i hi heq => by
          have hi' : i.castSucc.val + 1 < d + 1 := by simp
          have hlt := σ.tie i.castSucc hi' heq
          have hp1 := hne_zero i
          have hp2 := hne_zero ⟨i.val + 1, hi⟩
          have hcast_eq : (⟨i.castSucc.val + 1, hi'⟩ : Fin (d + 1)) =
              (⟨i.val + 1, hi⟩ : Fin d).castSucc := by ext; simp
          rw [hcast_eq] at hlt
          change (σ.perm.symm (⟨i.val + 1, hi⟩ : Fin d).castSucc).val - 1 <
            (σ.perm.symm i.castSucc).val - 1
          omega }
    have hembed : embedBoundary τ = (σ, 0) := by
      refine Prod.ext (KuhnSimplex.ext ?_ ?_) rfl
      · funext i
        by_cases hi : i.val < d
        · simp [embedBoundary, τ, a_τ, Fin.snoc, hi]
        · have hid : i = Fin.last d := Fin.ext (by have := i.isLt; simp only [Fin.val_last]; omega)
          subst hid
          ext
          simp only [embedBoundary, Fin.snoc_last]
          exact haN.symm
      · ext k
        by_cases hk : k.val = 0
        · have hk0 : k = 0 := Fin.ext hk
          subst hk0
          simp [embedBoundary, hp0]
        · have hk0 : k ≠ 0 := fun h => hk (by rw [h]; rfl)
          simp only [embedBoundary, τ, π_τ, Equiv.coe_fn_mk, hk, ↓reduceDIte, Fin.val_castSucc]
          have hks : (⟨k.val - 1, by have := k.isLt; omega⟩ : Fin d).succ = k := by
            ext; simp; omega
          rw [hks]
    refine ⟨τ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hembed⟩
    intro col
    obtain ⟨k, hkj, hck⟩ := hdoor col
    have hk_pos : 0 < k.val := Nat.pos_of_ne_zero (fun h => hkj (Fin.ext h))
    let k' : Fin (d + 1) := ⟨k.val - 1, by have := k.isLt; omega⟩
    have hk_eq : k'.succ = k := by ext; simp [k']; omega
    refine ⟨k', ?_⟩
    apply Fin.castSucc_inj.mp
    rw [restrictColor_castSucc, ← embedBoundary_vertex, hembed, hk_eq]
    exact hck

end KuhnSimplex

/-! ## §3 Constructive `d`-Dimensional Sperner's Lemma -/

open KuhnSimplex

/-- **`d`-Dimensional Sperner's Lemma (Parity Form)**:
For every dimension `d : ℕ`, grid parameter `N : ℕ`, and Sperner coloring `c` of `Δ^d_{N+1}`,
the number of panchromatic Kuhn `d`-simplices is **ODD**! -/
theorem sperner_odd (d N : ℕ) (c : (Fin d → ℕ) → Fin (d + 1))
    (hc : IsSpernerColoring d N c) :
    Odd (Finset.univ.filter fun σ : KuhnSimplex d N => IsPanchromatic σ c).card := by
  induction d with
  | zero =>
    -- In dimension 0, there is a unique empty 0-simplex, and `Fin 1` has a unique color `0`.
    have hcard : (Finset.univ.filter fun σ : KuhnSimplex 0 N => IsPanchromatic σ c).card = 1 := by
      let σ₀ : KuhnSimplex 0 N :=
        ⟨Fin.elim0, Equiv.refl _, fun i => i.elim0, fun i => i.elim0⟩
      have hset : (Finset.univ.filter fun σ : KuhnSimplex 0 N => IsPanchromatic σ c) = {σ₀} := by
        ext σ
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · intro _
          refine KuhnSimplex.ext ?_ ?_
          · funext i; exact i.elim0
          · ext i; exact i.elim0
        · rintro rfl y
          exact ⟨0, by dsimp only; rw [Fin.eq_zero y, Fin.eq_zero (c (σ₀.vertex 0))]⟩
      rw [hset]
      simp
    rw [hcard]
    exact odd_one
  | succ d ih =>
    rw [Nat.odd_iff]
    -- Step 1: Double-count doorways across simplices `σ` (`mod 2`).
    let D : Finset (KuhnSimplex (d + 1) N × Fin (d + 2)) :=
      Finset.univ.filter fun p => IsDoorway (fun k => c (p.1.vertex k)) p.2
    have hstep1 :
        (Finset.univ.filter fun σ : KuhnSimplex (d + 1) N => IsPanchromatic σ c).card % 2 =
          D.card % 2 := by
      have hsum_eq :
          D.card = ∑ σ : KuhnSimplex (d + 1) N,
            (Finset.univ.filter (IsDoorway fun k => c (σ.vertex k))).card := by
        have hfib : D = Finset.univ.biUnion fun σ : KuhnSimplex (d + 1) N =>
            (Finset.univ.filter (IsDoorway fun k => c (σ.vertex k))).map
              ⟨fun j => (σ, j), fun _ _ h => (Prod.mk.inj h).2⟩ := by
          ext ⟨σ, j⟩
          simp only [D, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
            Finset.mem_map]
          exact ⟨fun h => ⟨σ, j, h, rfl⟩, by
            rintro ⟨_, _, h, heq⟩
            rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
            exact h⟩
        rw [hfib, Finset.card_biUnion]
        · refine Finset.sum_congr rfl fun σ _ => Finset.card_map _
        · intro σ₁ _ σ₂ _ hne
          rw [Function.onFun, Finset.disjoint_left]
          intro p hp1 hp2
          simp only [Finset.mem_map] at hp1 hp2
          rcases hp1 with ⟨_, _, rfl⟩
          rcases hp2 with ⟨_, _, heq⟩
          exact hne (Prod.mk.inj heq).1.symm
      rw [hsum_eq, Finset.sum_nat_mod]
      have hcong :
          (∑ σ : KuhnSimplex (d + 1) N,
            (Finset.univ.filter (IsDoorway fun k => c (σ.vertex k))).card % 2) =
          (Finset.univ.filter fun σ : KuhnSimplex (d + 1) N => IsPanchromatic σ c).card := by
        simp_rw [card_doorways_mod_two]
        rw [Finset.sum_boole]
        simp only [Nat.cast_id]
        exact congrArg Finset.card (Finset.filter_congr fun _ _ => Iff.rfl)
      rw [hcong]
    -- Step 2: Pair interior doorways using `pivot` (`D.card % 2 = boundary doorways % 2`).
    have hstep2 :
        D.card % 2 =
          (Finset.univ.filter fun p : KuhnSimplex (d + 1) N × Fin (d + 2) =>
            IsBoundaryFacet p ∧ IsDoorway (fun k => c (p.1.vertex k)) p.2).card % 2 := by
      have hinv := card_mod_two_eq_fixed_of_involution D pivot
        (fun p hp => by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          exact (pivot_preserves_doorway c p).mpr (Finset.mem_filter.mp hp).2)
        (fun p _ => pivot_involutive p)
      rw [hinv]
      congr 2
      ext p
      simp only [D, Finset.mem_filter, Finset.mem_univ, true_and, pivot_eq_self_iff]
      tauto
    -- Step 3: Boundary doorways biject with panchromatic `d`-simplices on `k_{d+1} = 0`!
    rw [hstep1, hstep2, card_boundary_doorways_eq c hc]
    exact Nat.odd_iff.mp (ih (restrictColor c hc) (restrictColor_isSperner c hc))

/-- **`d`-Dimensional Sperner's Lemma (Existence Form)**:
Every Sperner coloring of `Δ^d_{N+1}` admits a panchromatic Kuhn `d`-simplex. -/
theorem sperner_exists (d N : ℕ) (c : (Fin d → ℕ) → Fin (d + 1))
    (hc : IsSpernerColoring d N c) :
    ∃ σ : KuhnSimplex d N, IsPanchromatic σ c := by
  have hodd := sperner_odd d N c hc
  have hpos : 0 < (Finset.univ.filter fun σ : KuhnSimplex d N => IsPanchromatic σ c).card := by
    rcases hodd with ⟨m, hm⟩; omega
  obtain ⟨σ, hσ⟩ := Finset.card_pos.mp hpos
  exact ⟨σ, (Finset.mem_filter.mp hσ).2⟩

end KuhnTriangulation

/-! ## §4 Constructive `ℝ`-Free Approximate Brouwer Fixed-Point Theorems over `ℚ` -/

section ApproxBrouwer

open KuhnSimplex

/-- Standard `d`-simplex in `ℚ^{d+1}`: `y j ≥ 0` and `∑ j, y j = 1`. -/
def InSimplex {d : ℕ} (y : Fin (d + 1) → ℚ) : Prop :=
  (∀ j, 0 ≤ y j) ∧ ∑ j : Fin (d + 1), y j = 1

/-- Standard `d`-hypercube `[0, 1]^d` in `ℚ^d`. -/
def InCube {d : ℕ} (x : Fin d → ℚ) : Prop :=
  ∀ i, 0 ≤ x i ∧ x i ≤ 1

/-- Normalized rational barycentric coordinates `y(v)_j = bary N v j / (N + 1) ∈ Δ^d`. -/
def gridPoint {d : ℕ} (N : ℕ) (v : Fin d → ℕ) (j : Fin (d + 1)) : ℚ :=
  (bary N v j : ℚ) / (N + 1 : ℚ)

theorem gridPoint_inSimplex {d N : ℕ} {v : Fin d → ℕ}
    (hle : ∀ i, v i ≤ N + 1)
    (hmono : ∀ (i : Fin d) (hi : i.val + 1 < d), v i ≤ v ⟨i.val + 1, hi⟩) :
    InSimplex (gridPoint N v) := by
  refine ⟨fun j => div_nonneg (Nat.cast_nonneg _) (by positivity), ?_⟩
  unfold gridPoint
  rw [← Finset.sum_div]
  have hsum : (∑ j : Fin (d + 1), (bary N v j : ℚ)) = (N + 1 : ℚ) := by
    exact_mod_cast bary_sum_eq hle hmono
  rw [hsum, div_self (by positivity)]

theorem gridPoint_vertex_diff_le {d N : ℕ} (σ : KuhnSimplex d N)
    (r s j : Fin (d + 1)) :
    |gridPoint N (σ.vertex r) j - gridPoint N (σ.vertex s) j| ≤ 1 / (N + 1 : ℚ) := by
  have hdiff := bary_vertex_diff_le_one σ r s j
  have h1 : (bary N (σ.vertex r) j : ℚ) ≤ (bary N (σ.vertex s) j : ℚ) + 1 := by
    exact_mod_cast hdiff.1
  have h2 : (bary N (σ.vertex s) j : ℚ) ≤ (bary N (σ.vertex r) j : ℚ) + 1 := by
    exact_mod_cast hdiff.2
  have hpos : (0 : ℚ) < (N + 1 : ℚ) := by positivity
  unfold gridPoint
  rw [← sub_div, abs_div, abs_of_pos hpos]
  refine div_le_div_of_nonneg_right ?_ hpos.le
  rw [abs_le]
  constructor <;> linarith

/-- **Constructive `ℝ`-Free Approximate Brouwer Fixed-Point Theorem on the Simplex `Δ^d` over `ℚ`**:
For any `L`-Lipschitz self-map `G : Δ^d → Δ^d` over `ℚ` (with `L ≥ 0`) and any rational tolerance
`η > 0`, there exists a rational point `y* ∈ Δ^d` such that `∀ j, |G y* j - y* j| ≤ η`! -/
theorem approx_brouwer_simplex_rat (d : ℕ)
    (G : (Fin (d + 1) → ℚ) → (Fin (d + 1) → ℚ))
    (hG_map : ∀ y, InSimplex y → InSimplex (G y))
    (L : ℚ) (hL : 0 ≤ L)
    (hG_lip : ∀ y₁ y₂, InSimplex y₁ → InSimplex y₂ → ∀ δ : ℚ,
      (∀ i, |y₁ i - y₂ i| ≤ δ) → ∀ j, |G y₁ j - G y₂ j| ≤ L * δ)
    (η : ℚ) (hη : 0 < η) :
    ∃ yStar : Fin (d + 1) → ℚ, InSimplex yStar ∧ ∀ j, |G yStar j - yStar j| ≤ η := by
  -- Choose grid resolution `N : ℕ` so that `((d + 1) * (L + 1)) / (N + 1) ≤ η`.
  obtain ⟨N, hN⟩ := exists_nat_gt (((d + 1 : ℚ) * (L + 1)) / η)
  have hN_pos : (0 : ℚ) < (N + 1 : ℚ) := by positivity
  have hstep_le : ((d + 1 : ℚ) * (L + 1)) / (N + 1 : ℚ) ≤ η := by
    have h1 : (d + 1 : ℚ) * (L + 1) < (N : ℚ) * η := (div_lt_iff₀ hη).mp hN
    have h2 : (d + 1 : ℚ) * (L + 1) ≤ η * (N + 1 : ℚ) := by nlinarith
    exact (div_le_iff₀ hN_pos).mpr h2
  -- Define the Sperner coloring `c v` via `Finset.min'` (100% computable!).
  let P (v : Fin d → ℕ) (j : Fin (d + 1)) : Prop :=
    0 < bary N v j ∧ G (gridPoint N v) j ≤ gridPoint N v j
  have hP_dec : ∀ v, DecidablePred (P v) := fun v j => by
    unfold P; infer_instance
  let _ := hP_dec
  let c : (Fin d → ℕ) → Fin (d + 1) := fun v =>
    if h : (Finset.univ.filter (P v)).Nonempty then
      (Finset.univ.filter (P v)).min' h
    else if h2 : (Finset.univ.filter (fun j : Fin (d + 1) => 0 < bary N v j)).Nonempty then
      (Finset.univ.filter (fun j : Fin (d + 1) => 0 < bary N v j)).min' h2
    else 0
  have hc_sperner : IsSpernerColoring d N c := by
    intro v j hbj heq
    by_cases h1 : (Finset.univ.filter (P v)).Nonempty
    · have hmem : c v ∈ Finset.univ.filter (P v) := by
        unfold c; simp only [h1, ↓reduceDIte]; exact Finset.min'_mem _ h1
      have hpos : 0 < bary N v (c v) := (Finset.mem_filter.mp hmem).2.1
      rw [heq] at hpos; omega
    · by_cases h2 : (Finset.univ.filter (fun j' : Fin (d + 1) => 0 < bary N v j')).Nonempty
      · have hmem : c v ∈ Finset.univ.filter (fun j' : Fin (d + 1) => 0 < bary N v j') := by
          unfold c; simp only [h1, h2, ↓reduceDIte]; exact Finset.min'_mem _ h2
        have hpos : 0 < bary N v (c v) := (Finset.mem_filter.mp hmem).2
        rw [heq] at hpos; omega
      · exfalso
        have hall : ∀ j' : Fin (d + 1), bary N v j' = 0 := by
          intro j'
          by_contra hne
          exact h2 ⟨j', Finset.mem_filter.mpr ⟨Finset.mem_univ j', Nat.pos_of_ne_zero hne⟩⟩
        have hle_ext : ∀ m ≤ d + 1, extCoord N v m = 0 := by
          intro m hm
          induction m with
          | zero => rfl
          | succ m ih =>
            have h0 := ih (by omega)
            have hstep : bary N v ⟨m, by omega⟩ = 0 := hall ⟨m, by omega⟩
            unfold bary at hstep
            rw [h0] at hstep
            omega
        have htop := hle_ext (d + 1) le_rfl
        simp [extCoord] at htop
  -- Apply Sperner's Lemma!
  obtain ⟨σ, hσ⟩ := sperner_exists d N c hc_sperner
  let yStar := gridPoint N (σ.vertex 0)
  have hyStar_in : InSimplex yStar :=
    gridPoint_inSimplex (σ.vertex_le 0) (σ.vertex_mono 0)
  -- For every vertex `k` of `σ`, `Finset.univ.filter (P (σ.vertex k))` is ALWAYS nonempty.
  have hP_nonempty : ∀ k : Fin (d + 1), (Finset.univ.filter (P (σ.vertex k))).Nonempty := by
    intro k
    by_contra hno
    have hno' : ∀ j : Fin (d + 1), 0 < bary N (σ.vertex k) j →
        gridPoint N (σ.vertex k) j < G (gridPoint N (σ.vertex k)) j := by
      intro j hbj
      by_contra hle
      push Not at hle
      exact hno ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hbj, hle⟩⟩
    have hyk_in : InSimplex (gridPoint N (σ.vertex k)) :=
      gridPoint_inSimplex (σ.vertex_le k) (σ.vertex_mono k)
    have hGyk_in : InSimplex (G (gridPoint N (σ.vertex k))) := hG_map _ hyk_in
    have hge : ∀ j : Fin (d + 1), gridPoint N (σ.vertex k) j ≤ G (gridPoint N (σ.vertex k)) j := by
      intro j
      by_cases hbj : 0 < bary N (σ.vertex k) j
      · exact (hno' j hbj).le
      · have hz : bary N (σ.vertex k) j = 0 := by omega
        have hyz : gridPoint N (σ.vertex k) j = 0 := by simp [gridPoint, hz]
        rw [hyz]
        exact hGyk_in.1 j
    have hsum_pos : 0 < ∑ j : Fin (d + 1), bary N (σ.vertex k) j := by
      rw [bary_sum_eq (σ.vertex_le k) (σ.vertex_mono k)]; omega
    obtain ⟨j₀, _, hj₀⟩ := Finset.exists_ne_zero_of_sum_ne_zero (Nat.ne_of_gt hsum_pos)
    have hstrict : gridPoint N (σ.vertex k) j₀ < G (gridPoint N (σ.vertex k)) j₀ :=
      hno' j₀ (Nat.pos_of_ne_zero hj₀)
    have hsum_lt :
        ∑ j : Fin (d + 1), gridPoint N (σ.vertex k) j <
          ∑ j : Fin (d + 1), G (gridPoint N (σ.vertex k)) j :=
      Finset.sum_lt_sum (fun j _ => hge j) ⟨j₀, Finset.mem_univ j₀, hstrict⟩
    linarith [hyk_in.2, hGyk_in.2]
  -- Upper bound on `G yStar j - yStar j` for every `j : Fin (d + 1)`:
  have hupper : ∀ j : Fin (d + 1), G yStar j - yStar j ≤ (L + 1) / (N + 1 : ℚ) := by
    intro j
    obtain ⟨k, hk⟩ := hσ j
    have hPk : P (σ.vertex k) j := by
      rw [← hk]
      have hmem : c (σ.vertex k) ∈ Finset.univ.filter (P (σ.vertex k)) := by
        unfold c; simp only [hP_nonempty k, ↓reduceDIte]; exact Finset.min'_mem _ _
      exact (Finset.mem_filter.mp hmem).2
    have hyk_in : InSimplex (gridPoint N (σ.vertex k)) :=
      gridPoint_inSimplex (σ.vertex_le k) (σ.vertex_mono k)
    have hlip := hG_lip yStar (gridPoint N (σ.vertex k)) hyStar_in hyk_in (1 / (N + 1 : ℚ))
      (fun i => gridPoint_vertex_diff_le σ 0 k i) j
    have hyd := gridPoint_vertex_diff_le σ k 0 j
    have hlip_u : G yStar j - G (gridPoint N (σ.vertex k)) j ≤ L * (1 / (N + 1 : ℚ)) :=
      (abs_le.mp hlip).2
    have hyd_u : gridPoint N (σ.vertex k) j - yStar j ≤ 1 / (N + 1 : ℚ) :=
      (abs_le.mp hyd).2
    have hGj : G (gridPoint N (σ.vertex k)) j ≤ gridPoint N (σ.vertex k) j := hPk.2
    have hcomb : L * (1 / (N + 1 : ℚ)) + 1 / (N + 1 : ℚ) = (L + 1) / (N + 1 : ℚ) := by ring
    linarith
  -- Lower bound via `∑_i (G yStar i - yStar i) = 0`:
  have hGstar_in : InSimplex (G yStar) := hG_map yStar hyStar_in
  refine ⟨yStar, hyStar_in, fun j => ?_⟩
  rw [abs_le]
  constructor
  · have hsum_zero : ∑ i : Fin (d + 1), (G yStar i - yStar i) = 0 := by
      rw [Finset.sum_sub_distrib, hGstar_in.2, hyStar_in.2, sub_self]
    have hsplit : (G yStar j - yStar j) +
        ∑ i ∈ Finset.univ.erase j, (G yStar i - yStar i) = 0 := by
      rw [Finset.add_sum_erase Finset.univ (fun i => G yStar i - yStar i) (Finset.mem_univ j),
        hsum_zero]
    have hsum_er :
        ∑ i ∈ Finset.univ.erase j, (G yStar i - yStar i) ≤
          (d : ℚ) * ((L + 1) / (N + 1 : ℚ)) := by
      calc ∑ i ∈ Finset.univ.erase j, (G yStar i - yStar i)
          ≤ ∑ _i ∈ Finset.univ.erase j, ((L + 1) / (N + 1 : ℚ)) :=
            Finset.sum_le_sum fun i _ => hupper i
        _ = ((Finset.univ.erase j).card : ℚ) * ((L + 1) / (N + 1 : ℚ)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ = (d : ℚ) * ((L + 1) / (N + 1 : ℚ)) := by simp
    have hle_eta : (d : ℚ) * ((L + 1) / (N + 1 : ℚ)) ≤ η := by
      have h1 : (d : ℚ) * ((L + 1) / (N + 1 : ℚ)) ≤
          ((d + 1 : ℚ) * (L + 1)) / (N + 1 : ℚ) := by
        rw [mul_div_assoc']
        refine div_le_div_of_nonneg_right ?_ hN_pos.le
        nlinarith
      exact le_trans h1 hstep_le
    linarith
  · have h1 : (L + 1) / (N + 1 : ℚ) ≤ ((d + 1 : ℚ) * (L + 1)) / (N + 1 : ℚ) := by
      refine div_le_div_of_nonneg_right ?_ hN_pos.le
      nlinarith
    exact le_trans (hupper j) (le_trans h1 hstep_le)

/-! ### Retraction `Δ^d ↔ [0, 1]^d` & Approximate Brouwer on the Hypercube `[0, 1]^d` -/

/-- Affine embedding `ι : [0, 1]^d → Δ^d`: `x_i ↦ x_i / (d + 1)` for `i < d`, last coordinate
`1 - (∑ x_i) / (d + 1) ≥ 1 / (d + 1) > 0`. -/
def cubeToSimplex {d : ℕ} (x : Fin d → ℚ) (j : Fin (d + 1)) : ℚ :=
  if h : j.val < d then x ⟨j.val, h⟩ / (d + 1 : ℚ)
  else 1 - (∑ i : Fin d, x i) / (d + 1 : ℚ)

/-- Piecewise-linear retraction `ρ : Δ^d → [0, 1]^d`: `y ↦ (min 1 ((d + 1) * y_i))_{i < d}`. -/
def simplexToCube {d : ℕ} (y : Fin (d + 1) → ℚ) (i : Fin d) : ℚ :=
  min 1 ((d + 1 : ℚ) * y i.castSucc)

theorem cubeToSimplex_inSimplex {d : ℕ} {x : Fin d → ℚ} (hx : InCube x) :
    InSimplex (cubeToSimplex x) := by
  have hd_pos : (0 : ℚ) < (d + 1 : ℚ) := by positivity
  constructor
  · intro j
    unfold cubeToSimplex
    split_ifs with h
    · exact div_nonneg (hx ⟨j.val, h⟩).1 hd_pos.le
    · have hsum_le : ∑ i : Fin d, x i ≤ (d : ℚ) := by
        calc ∑ i : Fin d, x i ≤ ∑ _i : Fin d, (1 : ℚ) :=
              Finset.sum_le_sum fun i _ => (hx i).2
          _ = (d : ℚ) := by simp
      have hdiv_le : (∑ i : Fin d, x i) / (d + 1 : ℚ) ≤ 1 := by
        rw [div_le_one hd_pos]; linarith
      linarith
  · rw [Fin.sum_univ_castSucc]
    have hinit : ∑ i : Fin d, cubeToSimplex x i.castSucc = (∑ i : Fin d, x i) / (d + 1 : ℚ) := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [cubeToSimplex, i.isLt]
    have hlast : cubeToSimplex x (Fin.last d) = 1 - (∑ i : Fin d, x i) / (d + 1 : ℚ) := by
      simp [cubeToSimplex]
    rw [hinit, hlast]
    ring

theorem simplexToCube_inCube {d : ℕ} {y : Fin (d + 1) → ℚ} (hy : InSimplex y) :
    InCube (simplexToCube y) := fun i =>
  ⟨le_min zero_le_one (mul_nonneg (by positivity) (hy.1 i.castSucc)), min_le_left _ _⟩

theorem simplexToCube_lip {d : ℕ} (y₁ y₂ : Fin (d + 1) → ℚ) {δ : ℚ}
    (hδ : ∀ j, |y₁ j - y₂ j| ≤ δ) (i : Fin d) :
    |simplexToCube y₁ i - simplexToCube y₂ i| ≤ (d + 1 : ℚ) * δ := by
  unfold simplexToCube
  set a := (d + 1 : ℚ) * y₁ i.castSucc
  set b := (d + 1 : ℚ) * y₂ i.castSucc
  have h1 : |min 1 a - min 1 b| ≤ |a - b| := by
    rcases le_total 1 a with ha1 | ha1 <;> rcases le_total 1 b with hb1 | hb1
    · rw [min_eq_left ha1, min_eq_left hb1, sub_self, abs_zero]; exact abs_nonneg _
    · rw [min_eq_left ha1, min_eq_right hb1, abs_of_nonneg (by linarith),
        abs_of_nonneg (by linarith)]
      linarith
    · rw [min_eq_right ha1, min_eq_left hb1, abs_of_nonpos (by linarith),
        abs_of_nonpos (by linarith)]
      linarith
    · rw [min_eq_right ha1, min_eq_right hb1]
  have h2 : |a - b| = (d + 1 : ℚ) * |y₁ i.castSucc - y₂ i.castSucc| := by
    have heq : a - b = (d + 1 : ℚ) * (y₁ i.castSucc - y₂ i.castSucc) := by ring
    rw [heq, abs_mul, abs_of_pos (by positivity)]
  rw [h2] at h1
  exact le_trans h1 (mul_le_mul_of_nonneg_left (hδ i.castSucc) (by positivity))

/-- **Constructive `ℝ`-Free Approximate Brouwer Fixed-Point Theorem on `[0, 1]^d` over `ℚ`**:
For any `L`-Lipschitz self-map `H : [0, 1]^d → [0, 1]^d` over `ℚ` (with `L ≥ 0`) and any rational
tolerance `γ > 0`, there exists a rational point `x* ∈ ([0, 1] ∩ ℚ)^d` such that
`∀ i, |H x* i - x* i| ≤ γ`! -/
theorem approx_brouwer_cube_rat (d : ℕ)
    (H : (Fin d → ℚ) → (Fin d → ℚ))
    (hH_map : ∀ x, InCube x → InCube (H x))
    (L : ℚ) (hL : 0 ≤ L)
    (hH_lip : ∀ x₁ x₂, InCube x₁ → InCube x₂ → ∀ δ : ℚ,
      (∀ i, |x₁ i - x₂ i| ≤ δ) → ∀ i, |H x₁ i - H x₂ i| ≤ L * δ)
    (γ : ℚ) (hγ : 0 < γ) :
    ∃ xStar : Fin d → ℚ, InCube xStar ∧ ∀ i, |H xStar i - xStar i| ≤ γ := by
  let G : (Fin (d + 1) → ℚ) → (Fin (d + 1) → ℚ) := fun y => cubeToSimplex (H (simplexToCube y))
  have hd_pos : (0 : ℚ) < (d + 1 : ℚ) := by positivity
  have hG_map : ∀ y, InSimplex y → InSimplex (G y) := fun y hy =>
    cubeToSimplex_inSimplex (hH_map _ (simplexToCube_inCube hy))
  have hG_lip : ∀ y₁ y₂, InSimplex y₁ → InSimplex y₂ → ∀ δ : ℚ,
      (∀ i, |y₁ i - y₂ i| ≤ δ) → ∀ j, |G y₁ j - G y₂ j| ≤ (d + 1 : ℚ) * L * δ := by
    intro y₁ y₂ hy₁ hy₂ δ hδ j
    have hH_d : ∀ i : Fin d,
        |H (simplexToCube y₁) i - H (simplexToCube y₂) i| ≤ L * ((d + 1 : ℚ) * δ) :=
      fun i => hH_lip _ _ (simplexToCube_inCube hy₁) (simplexToCube_inCube hy₂)
        ((d + 1 : ℚ) * δ) (simplexToCube_lip y₁ y₂ hδ) i
    unfold G cubeToSimplex
    split_ifs with hj
    · rw [← sub_div, abs_div, abs_of_pos hd_pos]
      have h1 : |H (simplexToCube y₁) ⟨j.val, hj⟩ - H (simplexToCube y₂) ⟨j.val, hj⟩| /
          (d + 1 : ℚ) ≤ (L * ((d + 1 : ℚ) * δ)) / (d + 1 : ℚ) :=
        div_le_div_of_nonneg_right (hH_d ⟨j.val, hj⟩) hd_pos.le
      have h2 : (L * ((d + 1 : ℚ) * δ)) / (d + 1 : ℚ) = L * δ := by
        field_simp [ne_of_gt hd_pos]
      have hδ_nn : 0 ≤ δ := le_trans (abs_nonneg _) (hδ 0)
      have hd_ge : (1 : ℚ) ≤ (d + 1 : ℚ) := by
        have : (0 : ℚ) ≤ (d : ℚ) := Nat.cast_nonneg d
        linarith
      have h3 : L * δ ≤ (d + 1 : ℚ) * L * δ := by
        have hLδ : 0 ≤ L * δ := mul_nonneg hL hδ_nn
        nlinarith
      exact le_trans h1 (by linarith)
    · have hsub :
          (1 - (∑ i : Fin d, H (simplexToCube y₁) i) / (d + 1 : ℚ)) -
          (1 - (∑ i : Fin d, H (simplexToCube y₂) i) / (d + 1 : ℚ)) =
          (∑ i : Fin d, (H (simplexToCube y₂) i - H (simplexToCube y₁) i)) / (d + 1 : ℚ) := by
        rw [Finset.sum_sub_distrib]; ring
      rw [hsub, abs_div, abs_of_pos hd_pos]
      have hsum_le :
          |∑ i : Fin d, (H (simplexToCube y₂) i - H (simplexToCube y₁) i)| ≤
            (d : ℚ) * (L * ((d + 1 : ℚ) * δ)) := by
        calc |∑ i : Fin d, (H (simplexToCube y₂) i - H (simplexToCube y₁) i)|
            ≤ ∑ i : Fin d, |H (simplexToCube y₂) i - H (simplexToCube y₁) i| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _i : Fin d, (L * ((d + 1 : ℚ) * δ)) := by
              refine Finset.sum_le_sum fun i _ => ?_
              rw [abs_sub_comm]; exact hH_d i
          _ = (d : ℚ) * (L * ((d + 1 : ℚ) * δ)) := by
              rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      have hdiv : |∑ i : Fin d, (H (simplexToCube y₂) i - H (simplexToCube y₁) i)| / (d + 1 : ℚ) ≤
          (d : ℚ) * L * δ := by
        calc _ ≤ ((d : ℚ) * (L * ((d + 1 : ℚ) * δ))) / (d + 1 : ℚ) :=
              div_le_div_of_nonneg_right hsum_le hd_pos.le
          _ = (d : ℚ) * L * δ := by field_simp [ne_of_gt hd_pos]
      have hδ_nn : 0 ≤ δ := le_trans (abs_nonneg _) (hδ 0)
      nlinarith
  obtain ⟨yStar, hyStar_in, hfix⟩ :=
    approx_brouwer_simplex_rat d G hG_map ((d + 1 : ℚ) * L) (mul_nonneg hd_pos.le hL) hG_lip
      (γ / (d + 1 : ℚ)) (div_pos hγ hd_pos)
  let xStar := simplexToCube yStar
  refine ⟨xStar, simplexToCube_inCube hyStar_in, fun i => ?_⟩
  have hi_fix := hfix i.castSucc
  have hGi : G yStar i.castSucc = H xStar i / (d + 1 : ℚ) := by
    simp [G, xStar, cubeToSimplex, i.isLt]
  rw [hGi] at hi_fix
  have hscaled : |H xStar i - (d + 1 : ℚ) * yStar i.castSucc| ≤ γ := by
    have hmul : |H xStar i - (d + 1 : ℚ) * yStar i.castSucc| =
        (d + 1 : ℚ) * |H xStar i / (d + 1 : ℚ) - yStar i.castSucc| := by
      have heq : H xStar i - (d + 1 : ℚ) * yStar i.castSucc =
          (d + 1 : ℚ) * (H xStar i / (d + 1 : ℚ) - yStar i.castSucc) := by
        field_simp [ne_of_gt hd_pos]
      rw [heq, abs_mul, abs_of_pos hd_pos]
    rw [hmul]
    calc (d + 1 : ℚ) * |H xStar i / (d + 1 : ℚ) - yStar i.castSucc|
        ≤ (d + 1 : ℚ) * (γ / (d + 1 : ℚ)) := mul_le_mul_of_nonneg_left hi_fix hd_pos.le
      _ = γ := mul_div_cancel₀ γ (ne_of_gt hd_pos)
  have hH_le1 : H xStar i ≤ 1 := (hH_map xStar (simplexToCube_inCube hyStar_in) i).2
  -- Since `H xStar i ≤ 1`, clamping `(d + 1) * yStar i` down to `min 1 ((d + 1) * yStar i)`
  -- can ONLY decrease its distance to `H xStar i`!
  change |H xStar i - min 1 ((d + 1 : ℚ) * yStar i.castSucc)| ≤ γ
  rcases le_total 1 ((d + 1 : ℚ) * yStar i.castSucc) with hge1 | hle1
  · rw [min_eq_left hge1]
    have h1 := (abs_le.mp hscaled).1
    rw [abs_le]
    constructor <;> linarith
  · rw [min_eq_right hle1]
    exact hscaled

end ApproxBrouwer

end Rati.Math.Sperner

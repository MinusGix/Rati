/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Bargaining.ROSE
import Rati.Math.CompactExtrema

/-!
# Mixed-Strategy ROSE Value (Diffractor Post 4 — Full Formulation)

This module formalizes Diffractor's **exact** ROSE Value from
*Threat-Resistant Bargaining Megapost: Introducing the ROSE Value* (`04_rose_value_megapost.md`),
over **compact-continuous strategic games** and **factorized mixed strategy spaces**
`∏_{i} Δ(A_i)`, complementing the `ℝ`-free finite pure-action formalization in
`Rati.Bargaining.ROSE`:

1. **§1 Compact-Continuous Strategic Games (`CompactGame n`) & Recursive `N`-Player ROSE**:
   * `CompactGame n` (compact nonempty strategy spaces `S i`, continuous payoffs `U`).
   * `compactContextValAux`, `compactContextVal`, `compactPrefixMax`, `compactInitVal`,
     `compactRoseVal`, with continuity proved inductively via Berge's Maximum Theorem
     (`continuous_cMax`).
   * All Propositions 3–13 of Post 4:
     - **Prop 3 (Linearity & Shift-Invariance)**: `compactRoseVal_scale`,
       `compactRoseVal_parallelAdd`, `compactRoseVal_linear`, `compactRoseVal_shift`.
     - **Prop 4 (Pareto Efficiency)**: `compactInitVal_pareto`, `compactRoseVal_pareto`.
     - **Prop 5 (Lipschitz Continuity)**: `compactInitVal_lipschitz`, `compactRoseVal_lipschitz`.
     - **Prop 6 (Surjective Strategy-Map Invariance)**: `compactRoseVal_surjective_invariance`.
     - **Props 7 & 8 (Unified Perturbation Invariance → Threat-Resistance & Money-Redundancy)**:
       `compactRoseVal_perturb_invariance`, `compactRoseVal_threat_resistant`,
       `compactRoseVal_money_redundant`.
     - **Prop 9 (Symmetry)**: `compactRoseVal_symmetric`.
     - **Prop 10 (Complete Null Player — BOTH Halves!)**:
       `compactRoseVal_nullPlayer` (`R(c) = 0`) AND `compactRoseVal_removeNull`
       (`R^{G'}(i) = R^G(i)` for all `i ≠ c`).
     - **Prop 11 (Maximin Dominance)**: `compactInitVal_ge_maximin`, `compactRoseVal_ge_maximin`.
     - **Prop 12 (Sub-Max)**: `compactInitVal_le_max`, `compactRoseVal_le_max`.
     - **Prop 13 (First-Mover Action Monotonicity)**: `compactInitVal_first_action_mono`.

2. **§2 Mixed-Strategy Extension of Finite Games (`NPlayerGame.mixed`, `mixedRoseVal`)**:
   * `expectedPayoff`, `NPlayerGame.mixed`, `mixedInitVal`, `mixedRoseVal`, `mixedMaximinVal`.
   * Lifts all Propositions 3–13 to finite games `G : NPlayerGame n ℝ`, including:
     - **Full Mixture Redundancy Invariance (`mixedRoseVal_mixture_invariance`)**: adding pure
       actions equivalent to arbitrary probabilistic mixtures of existing actions leaves
       `mixedRoseVal` unchanged (fails for pure-action ROSE!).
     - **Mixed Maximin Dominance (`mixedRoseVal_ge_mixedMaximin`)**: every player receives at
       least their mixed-strategy maximin value (fails for pure-action ROSE!).
     - **Parallel-Game Linearity (`mixedRoseVal_linear`)** and **Perturbation / Threat / Payment
       Invariance (`mixedRoseVal_threat_resistant`, `mixedRoseVal_money_redundant`)**, valid even
       with correlated mixtures over product action sets `A_i × B_i`.
     - **Null-Player Removal (`mixedRoseVal_removeNull`)**.

3. **§3 2-Player Mixed ROSE (`mixedRose2₁`, `mixedRose2₂`) & Payoff Dominance**:
   * Exact `n = 2` coincidence (`mixedRoseVal_two_eq_mixedRose2`) and 2-player Payoff Dominance
     (`mixedRose2_payoff_dominance`, `mixedRose2_payoff_dominance_strict`).

4. **§4 Separation Witnesses (Post 4 Digression 6)**:
   * **Alex Mennen's Game (`alexMennenGame`)**: proves pure `rose2` yields `(3/4, -3/4)`
     (violating Bob's mixed maximin `-1/2`), whereas `mixedRose2` yields `(1/2, -1/2)`.
   * **Matching Pennies (`matchingPenniesReal`)**: proves mixed commitment premium is `0`
     (contrasting with pure ROSE's `-2`).
-/

namespace Rati.Bargaining

open Rati.Math

/-! ### §1 Compact-Continuous Strategic Games & Recursive `N`-Player ROSE -/

section CompactROSE

/-- A compact-continuous `n`-player strategic game (Post 4, line 45): each player `i : Fin n`
has a compact nonempty strategy space `S i`, and each payoff function `U · i : (∀ j, S j) → ℝ`
is continuous. -/
structure CompactGame (n : ℕ) where
  S : Fin n → Type*
  [topS : ∀ i, TopologicalSpace (S i)]
  [compactS : ∀ i, CompactSpace (S i)]
  [nonemptyS : ∀ i, Nonempty (S i)]
  U : (∀ i, S i) → Fin n → ℝ
  continuousU : ∀ i, Continuous (fun x => U x i)

attribute [instance] CompactGame.topS CompactGame.compactS CompactGame.nonemptyS

/-- Joint continuity of `Function.update` in `(x, v)` on a product of topological spaces. -/
theorem continuous_update_prod {n : ℕ} {S : Fin n → Type*} [∀ i, TopologicalSpace (S i)]
    (k : Fin n) :
    Continuous (fun p : (∀ j, S j) × S k => Function.update p.1 k p.2) := by
  refine continuous_pi fun j => ?_
  by_cases hj : j = k
  · subst hj
    simpa using (continuous_snd : Continuous (fun p : (∀ i, S i) × S j => p.2))
  · have hfn : (fun p : (∀ i, S i) × S k => Function.update p.1 k p.2 j) =
        fun p : (∀ i, S i) × S k => p.1 j := funext fun p => Function.update_of_ne hj p.2 p.1
    rw [hfn]
    exact (continuous_apply j).comp continuous_fst

/-- Continuity of `v ↦ Function.update x k v` for fixed `x`. -/
theorem continuous_update_right {n : ℕ} {S : Fin n → Type*} [∀ i, TopologicalSpace (S i)]
    (x : ∀ j, S j) (k : Fin n) :
    Continuous (fun v : S k => Function.update x k v) :=
  (continuous_update_prod k).comp (continuous_const.prodMk continuous_id)

variable {n : ℕ}

/-- **Definition 3 — Recursive Contextual Value for Compact Games (Post 4, lines 556–566)**:
`compactContextValAux G σ a r h x` computes `V^σ_{x, a:b}` where `b = n - 1 - r` (0-indexed),
maximizing over compact nonempty strategy spaces via `cMax`. -/
noncomputable def compactContextValAux (G : CompactGame n) (σ : Equiv.Perm (Fin n)) (a : ℕ) :
    (r : ℕ) → (r < n) → (∀ i, G.S i) → ℝ
  | 0, _, x =>
    cMax (fun v : G.S (σ ⟨n - 1, by omega⟩) =>
      ∑ k ∈ Finset.univ.filter (fun k : Fin n => a ≤ k.val),
        G.U (Function.update x (σ ⟨n - 1, by omega⟩) v) (σ k))
  | r + 1, _, x =>
    cMax (fun v : G.S (σ ⟨n - 1 - (r + 1), by omega⟩) =>
      compactContextValAux G σ a r (by omega)
        (Function.update x (σ ⟨n - 1 - (r + 1), by omega⟩) v) -
      compactContextValAux G σ (n - 1 - r) r (by omega)
        (Function.update x (σ ⟨n - 1 - (r + 1), by omega⟩) v))

/-- Contextual value `V^σ_{x, a:b}` indexed directly by rank `b : Fin n`. -/
noncomputable def compactContextVal (G : CompactGame n) (σ : Equiv.Perm (Fin n)) (a : ℕ)
    (b : Fin n) (x : ∀ i, G.S i) : ℝ :=
  compactContextValAux G σ a (n - 1 - b.val) (by omega) x

/-- Prefix maximum `max_x V^σ_{x, 0:(k-1)}` for `1 ≤ k ≤ n`, and `0` for `k = 0`. -/
noncomputable def compactPrefixMax (G : CompactGame n) (σ : Equiv.Perm (Fin n)) (k : ℕ) : ℝ :=
  if hk : 0 < k ∧ k ≤ n then
    cMax (fun x : ∀ i, G.S i => compactContextVal G σ 0 ⟨k - 1, by omega⟩ x)
  else 0

/-- **Definition 4 — Initiative Value `V^σ_b`** for compact games. -/
noncomputable def compactInitVal (G : CompactGame n) (σ : Equiv.Perm (Fin n)) (b : Fin n) : ℝ :=
  compactPrefixMax G σ (b.val + 1) - compactPrefixMax G σ b.val

/-- **Definition 4 — ROSE Value `R(i)`** for compact games. -/
noncomputable def compactRoseVal (G : CompactGame n) (i : Fin n) : ℝ :=
  (∑ σ : Equiv.Perm (Fin n), compactInitVal G σ (σ.symm i)) / ((n.factorial : ℕ) : ℝ)

/-- Every contextual value `x ↦ compactContextValAux G σ a r h x` is continuous
(proved by structural induction via Berge's Maximum Theorem `continuous_cMax`). -/
theorem continuous_compactContextValAux (G : CompactGame n) (σ : Equiv.Perm (Fin n)) :
    ∀ (r : ℕ) (hr : r < n) (a : ℕ), Continuous (compactContextValAux G σ a r hr)
  | 0, hr, a => by
    change Continuous (fun x => compactContextValAux G σ a 0 hr x)
    unfold compactContextValAux
    refine continuous_cMax (F := fun p : (∀ i, G.S i) × G.S (σ ⟨n - 1, by omega⟩) =>
      ∑ k ∈ Finset.univ.filter (fun k : Fin n => a ≤ k.val),
        G.U (Function.update p.1 (σ ⟨n - 1, by omega⟩) p.2) (σ k)) ?_
    exact continuous_finsetSum _ fun k _ =>
      (G.continuousU (σ k)).comp (continuous_update_prod (σ ⟨n - 1, by omega⟩))
  | r + 1, hr, a => by
    change Continuous (fun x => compactContextValAux G σ a (r + 1) hr x)
    unfold compactContextValAux
    have ih1 := continuous_compactContextValAux G σ r (by omega) a
    have ih2 := continuous_compactContextValAux G σ r (by omega) (n - 1 - r)
    refine continuous_cMax (F := fun p : (∀ i, G.S i) × G.S (σ ⟨n - 1 - (r + 1), by omega⟩) =>
      compactContextValAux G σ a r (by omega)
        (Function.update p.1 (σ ⟨n - 1 - (r + 1), by omega⟩) p.2) -
      compactContextValAux G σ (n - 1 - r) r (by omega)
        (Function.update p.1 (σ ⟨n - 1 - (r + 1), by omega⟩) p.2)) ?_
    exact (ih1.comp (continuous_update_prod _)).sub (ih2.comp (continuous_update_prod _))

theorem continuous_compactContextVal (G : CompactGame n) (σ : Equiv.Perm (Fin n))
    (a : ℕ) (b : Fin n) : Continuous (compactContextVal G σ a b) :=
  continuous_compactContextValAux G σ (n - 1 - b.val) (by omega) a

/-- Helper: `compactContextValAux G σ a r h x` depends only on `x (σ k)` for `k.val < n - 1 - r`. -/
theorem compactContextValAux_congr_prefix (G : CompactGame n) (σ : Equiv.Perm (Fin n)) :
    ∀ (r : ℕ) (hr : r < n) (a : ℕ) (x y : ∀ i, G.S i),
      (∀ k : Fin n, k.val < n - 1 - r → x (σ k) = y (σ k)) →
      compactContextValAux G σ a r hr x = compactContextValAux G σ a r hr y
  | 0, hr, a, x, y, hxy => by
    unfold compactContextValAux
    congr 1; funext v
    refine Finset.sum_congr rfl fun k _ => ?_
    have hupd : Function.update x (σ ⟨n - 1, by omega⟩) v =
        Function.update y (σ ⟨n - 1, by omega⟩) v := by
      funext i
      by_cases hi : i = σ ⟨n - 1, by omega⟩
      · subst hi; simp
      · simp only [Function.update_of_ne hi]
        have hlt : (σ.symm i).val < n - 1 := by
          have hne : σ.symm i ≠ ⟨n - 1, by omega⟩ := fun h =>
            hi (by simpa using congrArg σ h)
          have hle := (σ.symm i).isLt
          have hne' : (σ.symm i).val ≠ n - 1 := fun h => hne (Fin.ext h)
          omega
        have := hxy (σ.symm i) hlt
        rwa [Equiv.apply_symm_apply] at this
    rw [hupd]
  | r + 1, hr, a, x, y, hxy => by
    unfold compactContextValAux
    congr 1; funext v
    have hupd_eq : ∀ k : Fin n, k.val < n - 1 - r →
        Function.update x (σ ⟨n - 1 - (r + 1), by omega⟩) v (σ k) =
        Function.update y (σ ⟨n - 1 - (r + 1), by omega⟩) v (σ k) := by
      intro k hk
      by_cases hkeq : k = ⟨n - 1 - (r + 1), by omega⟩
      · rw [hkeq]; simp
      · have hne : σ k ≠ σ ⟨n - 1 - (r + 1), by omega⟩ := fun h => hkeq (σ.injective h)
        simp only [Function.update_of_ne hne]
        have hklt : k.val < n - 1 - (r + 1) := by
          have : k.val ≠ n - 1 - (r + 1) := fun h => hkeq (Fin.ext h)
          omega
        exact hxy k hklt
    rw [compactContextValAux_congr_prefix G σ r (by omega) a _ _ hupd_eq,
      compactContextValAux_congr_prefix G σ r (by omega) (n - 1 - r) _ _ hupd_eq]

/-- Helper: At rank `0` (`b = 0`), `compactContextVal G σ 0 ⟨0, _⟩ x` is independent of `x`. -/
theorem compactContextVal_zero_const (G : CompactGame n) (σ : Equiv.Perm (Fin n))
    (hn : 0 < n) (x y : ∀ i, G.S i) :
    compactContextVal G σ 0 ⟨0, hn⟩ x = compactContextVal G σ 0 ⟨0, hn⟩ y := by
  unfold compactContextVal
  refine compactContextValAux_congr_prefix G σ (n - 1) (by omega) 0 x y fun k hk => ?_
  omega

/-- Helper: `compactPrefixMax G σ n` equals the global maximum social surplus `cMax (∑_i U · i)`. -/
theorem compactPrefixMax_top (G : CompactGame n) (σ : Equiv.Perm (Fin n)) (hn : 0 < n) :
    compactPrefixMax G σ n = cMax (fun x : ∀ i, G.S i => ∑ i : Fin n, G.U x i) := by
  have hcond : 0 < n ∧ n ≤ n := ⟨hn, le_rfl⟩
  simp only [compactPrefixMax, hcond, and_self, ↓reduceDIte, compactContextVal]
  have hstep : ∀ x : ∀ i, G.S i,
      compactContextValAux G σ 0 (n - 1 - (n - 1)) (by omega) x =
      cMax (fun v : G.S (σ ⟨n - 1, by omega⟩) =>
        ∑ i : Fin n, G.U (Function.update x (σ ⟨n - 1, by omega⟩) v) i) := by
    intro x
    have h0 : compactContextValAux G σ 0 (n - 1 - (n - 1)) (by omega) x =
        compactContextValAux G σ 0 0 (by omega) x := by congr 1; omega
    rw [h0]
    unfold compactContextValAux
    congr 1; funext v
    have hfilt : Finset.univ.filter (fun k : Fin n => 0 ≤ k.val) = Finset.univ := by
      ext k; simp
    rw [hfilt]
    exact Equiv.sum_comp σ (fun i => G.U (Function.update x (σ ⟨n - 1, by omega⟩) v) i)
  have hcont_sum : Continuous (fun x : ∀ i, G.S i => ∑ i : Fin n, G.U x i) :=
    continuous_finsetSum _ fun i _ => G.continuousU i
  have hcont_inner : ∀ x : ∀ i, G.S i,
      Continuous (fun v : G.S (σ ⟨n - 1, by omega⟩) =>
        ∑ i : Fin n, G.U (Function.update x (σ ⟨n - 1, by omega⟩) v) i) := fun x =>
    hcont_sum.comp (continuous_update_right x _)
  have hcont_outer : Continuous (fun x : ∀ i, G.S i =>
      cMax (fun v : G.S (σ ⟨n - 1, by omega⟩) =>
        ∑ i : Fin n, G.U (Function.update x (σ ⟨n - 1, by omega⟩) v) i)) :=
    continuous_cMax (hcont_sum.comp (continuous_update_prod _))
  simp_rw [hstep]
  apply le_antisymm
  · refine (cMax_le_iff hcont_outer).mpr fun x => (cMax_le_iff (hcont_inner x)).mpr fun v => ?_
    exact le_cMax hcont_sum (Function.update x (σ ⟨n - 1, by omega⟩) v)
  · refine (cMax_le_iff hcont_sum).mpr fun x => ?_
    have hself : Function.update x (σ ⟨n - 1, by omega⟩) (x (σ ⟨n - 1, by omega⟩)) = x :=
      Function.update_eq_self _ _
    have h1 := le_cMax (hcont_inner x) (x (σ ⟨n - 1, by omega⟩))
    rw [hself] at h1
    exact le_trans h1 (le_cMax hcont_outer x)

/-! #### Proposition 4: Pareto Efficiency (Post 4, lines 618–620) -/

theorem compactInitVal_pareto (G : CompactGame n) (σ : Equiv.Perm (Fin n)) (hn : 0 < n) :
    ∑ b : Fin n, compactInitVal G σ b = cMax (fun x : ∀ i, G.S i => ∑ i : Fin n, G.U x i) := by
  unfold compactInitVal
  rw [Fin.sum_univ_eq_sum_range (fun k => compactPrefixMax G σ (k + 1) - compactPrefixMax G σ k) n]
  rw [Finset.sum_range_sub (compactPrefixMax G σ) n]
  have h0 : compactPrefixMax G σ 0 = 0 := by simp [compactPrefixMax]
  rw [h0, sub_zero, compactPrefixMax_top G σ hn]

theorem compactRoseVal_pareto (G : CompactGame n) (hn : 0 < n) :
    ∑ i : Fin n, compactRoseVal G i = cMax (fun x : ∀ i, G.S i => ∑ i : Fin n, G.U x i) := by
  unfold compactRoseVal
  rw [← Finset.sum_div, Finset.sum_comm]
  have hinner : ∀ σ : Equiv.Perm (Fin n),
      ∑ i : Fin n, compactInitVal G σ (σ.symm i) =
      cMax (fun x : ∀ i, G.S i => ∑ i : Fin n, G.U x i) := fun σ => by
    rw [Equiv.sum_comp σ.symm (compactInitVal G σ)]
    exact compactInitVal_pareto G σ hn
  rw [Finset.sum_congr rfl fun σ _ => hinner σ, Finset.sum_const, Finset.card_univ,
    Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
  have hne : ((n.factorial : ℕ) : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  exact mul_div_cancel_left₀ _ hne

/-! #### Propositions 11 & 12: Maximin Dominance & Sub-Max (Post 4, lines 682–695) -/

/-- Player `i`'s maximin payoff in a compact-continuous game:
`max_{v ∈ S i} min_{x} U (update x i v) i`. -/
noncomputable def compactMaximinVal (G : CompactGame n) (i : Fin n) : ℝ :=
  cMax (fun v : G.S i => cMin (fun x : ∀ j, G.S j => G.U (Function.update x i v) i))

/-- Player `i`'s global maximum attainable payoff `max_x U x i`. -/
noncomputable def compactMaxPayoff (G : CompactGame n) (i : Fin n) : ℝ :=
  cMax (fun x : ∀ j, G.S j => G.U x i)

theorem compactContextValAux_diff_bounds (G : CompactGame n) (σ : Equiv.Perm (Fin n)) :
    ∀ (r : ℕ) (hr : r < n) (a : ℕ) (ha : a < n - 1 - r) (x : ∀ i, G.S i),
      (∃ y : ∀ i, G.S i, (∀ k : Fin n, k.val < n - 1 - r → y (σ k) = x (σ k)) ∧
        G.U y (σ ⟨a, by omega⟩) ≤
          compactContextValAux G σ a r hr x - compactContextValAux G σ (a + 1) r hr x) ∧
      (∃ z : ∀ i, G.S i, (∀ k : Fin n, k.val < n - 1 - r → z (σ k) = x (σ k)) ∧
        compactContextValAux G σ a r hr x - compactContextValAux G σ (a + 1) r hr x ≤
          G.U z (σ ⟨a, by omega⟩))
  | 0, hr, a, ha, x => by
    unfold compactContextValAux
    let b : Fin n := ⟨n - 1, by omega⟩
    let fa : G.S (σ b) → ℝ := fun v => G.U (Function.update x (σ b) v) (σ ⟨a, by omega⟩)
    let g : G.S (σ b) → ℝ := fun v =>
      ∑ k ∈ Finset.univ.filter (fun k : Fin n => a + 1 ≤ k.val),
        G.U (Function.update x (σ b) v) (σ k)
    have hcont_fa : Continuous fa := (G.continuousU _).comp (continuous_update_right x (σ b))
    have hcont_g : Continuous g :=
      continuous_finsetSum _ fun k _ => (G.continuousU _).comp (continuous_update_right x (σ b))
    have hcont_fg : Continuous (fun v => fa v + g v) := hcont_fa.add hcont_g
    have hsplit : ∀ v,
        (∑ k ∈ Finset.univ.filter (fun k : Fin n => a ≤ k.val),
          G.U (Function.update x (σ b) v) (σ k)) = fa v + g v := by
      intro v
      have hmem : (⟨a, by omega⟩ : Fin n) ∈ Finset.univ.filter (fun k : Fin n => a ≤ k.val) := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact le_rfl
      rw [← Finset.add_sum_erase _ _ hmem]
      congr 1
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext k
      simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hne, hle⟩
        have hne' : k.val ≠ a := fun h => hne (Fin.ext h)
        omega
      · intro hge
        exact ⟨fun h => by have := congrArg Fin.val h; dsimp at this; omega, by omega⟩
    change (∃ y, _ ∧ _ ≤ cMax (fun v => ∑ k ∈ Finset.univ.filter (fun k : Fin n => a ≤ k.val),
        G.U (Function.update x (σ b) v) (σ k)) - cMax g) ∧
      (∃ z, _ ∧ cMax (fun v => ∑ k ∈ Finset.univ.filter (fun k : Fin n => a ≤ k.val),
        G.U (Function.update x (σ b) v) (σ k)) - cMax g ≤ _)
    rw [show (fun v => ∑ k ∈ Finset.univ.filter (fun k : Fin n => a ≤ k.val),
        G.U (Function.update x (σ b) v) (σ k)) = (fun v => fa v + g v) from funext hsplit]
    constructor
    · rcases cMax_exists hcont_g with ⟨v, hv⟩
      refine ⟨Function.update x (σ b) v, fun k hk => ?_, ?_⟩
      · have hne : σ k ≠ σ b := fun h => by
          have := congrArg Fin.val (σ.injective h); dsimp [b] at this; omega
        exact Function.update_of_ne hne v x
      · rw [hv]
        have := le_cMax hcont_fg v
        linarith
    · rcases cMax_exists hcont_fg with ⟨v, hv⟩
      refine ⟨Function.update x (σ b) v, fun k hk => ?_, ?_⟩
      · have hne : σ k ≠ σ b := fun h => by
          have := congrArg Fin.val (σ.injective h); dsimp [b] at this; omega
        exact Function.update_of_ne hne v x
      · rw [hv]
        have := le_cMax hcont_g v
        linarith
  | r + 1, hr, a, ha, x => by
    unfold compactContextValAux
    let b : Fin n := ⟨n - 1 - (r + 1), by omega⟩
    let F : G.S (σ b) → ℝ := fun v =>
      compactContextValAux G σ a r (by omega) (Function.update x (σ b) v) -
      compactContextValAux G σ (n - 1 - r) r (by omega) (Function.update x (σ b) v)
    let H : G.S (σ b) → ℝ := fun v =>
      compactContextValAux G σ (a + 1) r (by omega) (Function.update x (σ b) v) -
      compactContextValAux G σ (n - 1 - r) r (by omega) (Function.update x (σ b) v)
    have hcont_F : Continuous F :=
      ((continuous_compactContextValAux G σ r (by omega) a).comp (continuous_update_right x _)).sub
      ((continuous_compactContextValAux G σ r (by omega) (n - 1 - r)).comp
        (continuous_update_right x _))
    have hcont_H : Continuous H :=
      ((continuous_compactContextValAux G σ r (by omega) (a + 1)).comp
        (continuous_update_right x _)).sub
      ((continuous_compactContextValAux G σ r (by omega) (n - 1 - r)).comp
        (continuous_update_right x _))
    change (∃ y, _ ∧ _ ≤ cMax F - cMax H) ∧ (∃ z, _ ∧ cMax F - cMax H ≤ _)
    constructor
    · rcases cMax_exists hcont_H with ⟨v, hv⟩
      rcases (compactContextValAux_diff_bounds G σ r (by omega) a (by omega)
        (Function.update x (σ b) v)).1 with ⟨y, hy_eq, hy_le⟩
      refine ⟨y, fun k hk => ?_, ?_⟩
      · have h1 := hy_eq k (by omega)
        have hne : σ k ≠ σ b := fun h => by
          have := congrArg Fin.val (σ.injective h); dsimp [b] at this; omega
        rw [Function.update_of_ne hne] at h1
        exact h1
      · have hFG : F v - H v =
            compactContextValAux G σ a r (by omega) (Function.update x (σ b) v) -
            compactContextValAux G σ (a + 1) r (by omega) (Function.update x (σ b) v) := by
          dsimp [F, H]; ring
        rw [hv]
        have hle := le_cMax hcont_F v
        linarith
    · rcases cMax_exists hcont_F with ⟨v, hv⟩
      rcases (compactContextValAux_diff_bounds G σ r (by omega) a (by omega)
        (Function.update x (σ b) v)).2 with ⟨z, hz_eq, hz_le⟩
      refine ⟨z, fun k hk => ?_, ?_⟩
      · have h1 := hz_eq k (by omega)
        have hne : σ k ≠ σ b := fun h => by
          have := congrArg Fin.val (σ.injective h); dsimp [b] at this; omega
        rw [Function.update_of_ne hne] at h1
        exact h1
      · have hFG : F v - H v =
            compactContextValAux G σ a r (by omega) (Function.update x (σ b) v) -
            compactContextValAux G σ (a + 1) r (by omega) (Function.update x (σ b) v) := by
          dsimp [F, H]; ring
        rw [hv]
        have hle := le_cMax hcont_H v
        linarith

theorem compactContextValAux_diag_bounds (G : CompactGame n) (σ : Equiv.Perm (Fin n)) :
    ∀ (r : ℕ) (hr : r < n) (b : Fin n), b.val = n - 1 - r → ∀ (x : ∀ i, G.S i),
      compactMaximinVal G (σ b) ≤ compactContextValAux G σ b.val r hr x ∧
      compactContextValAux G σ b.val r hr x ≤ compactMaxPayoff G (σ b)
  | 0, hr, b, hb, x => by
    have hb_top : (⟨n - 1, by omega⟩ : Fin n) = b := Fin.ext (by simp [hb])
    unfold compactContextValAux
    have hfilt : Finset.univ.filter (fun k : Fin n => b.val ≤ k.val) = {b} := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff]
      omega
    simp_rw [hfilt, Finset.sum_singleton]
    have hcont_mm : Continuous (fun v : G.S (σ b) =>
        cMin (fun y : ∀ j, G.S j => G.U (Function.update y (σ b) v) (σ b))) :=
      continuous_cMin (F := fun p : G.S (σ b) × (∀ j, G.S j) =>
        G.U (Function.update p.2 (σ b) p.1) (σ b))
        ((G.continuousU (σ b)).comp ((continuous_update_prod (σ b)).comp
          (continuous_snd.prodMk continuous_fst)))
    have hcont_v : Continuous (fun w : G.S (σ ⟨n - 1, by omega⟩) =>
        G.U (Function.update x (σ ⟨n - 1, by omega⟩) w) (σ b)) :=
      (G.continuousU (σ b)).comp (continuous_update_right x _)
    constructor
    · refine (cMax_le_iff hcont_mm).mpr fun v => ?_
      let v' : G.S (σ ⟨n - 1, by omega⟩) := hb_top.symm ▸ v
      have hcont_y : Continuous (fun y : ∀ j, G.S j => G.U (Function.update y (σ b) v) (σ b)) :=
        (G.continuousU (σ b)).comp ((continuous_update_prod (σ b)).comp
          (continuous_id.prodMk continuous_const))
      have h1 := cMin_le hcont_y x
      have hupd : ∀ (j : Fin n) (hj : j = b),
          Function.update x (σ j) (hj.symm ▸ v) = Function.update x (σ b) v := by
        intro j hj; subst hj; rfl
      have h2 := le_cMax hcont_v v'
      rw [hupd ⟨n - 1, by omega⟩ hb_top] at h2
      exact le_trans h1 h2
    · refine (cMax_le_iff hcont_v).mpr fun v => ?_
      exact le_cMax (G.continuousU (σ b)) (Function.update x (σ ⟨n - 1, by omega⟩) v)
  | r' + 1, hr, b, hb, x => by
    have hb_eq' : (⟨n - 1 - (r' + 1), by omega⟩ : Fin n) = b := Fin.ext (by simp [hb])
    have hb_next : b.val + 1 = n - 1 - r' := by omega
    unfold compactContextValAux
    have hcont_mm : Continuous (fun v : G.S (σ b) =>
        cMin (fun y : ∀ j, G.S j => G.U (Function.update y (σ b) v) (σ b))) :=
      continuous_cMin (F := fun p : G.S (σ b) × (∀ j, G.S j) =>
        G.U (Function.update p.2 (σ b) p.1) (σ b))
        ((G.continuousU (σ b)).comp ((continuous_update_prod (σ b)).comp
          (continuous_snd.prodMk continuous_fst)))
    have hcont_body : Continuous (fun w : G.S (σ ⟨n - 1 - (r' + 1), by omega⟩) =>
        compactContextValAux G σ b.val r' (by omega)
          (Function.update x (σ ⟨n - 1 - (r' + 1), by omega⟩) w) -
        compactContextValAux G σ (n - 1 - r') r' (by omega)
          (Function.update x (σ ⟨n - 1 - (r' + 1), by omega⟩) w)) :=
      ((continuous_compactContextValAux G σ r' (by omega) b.val).comp
        (continuous_update_right x _)).sub
      ((continuous_compactContextValAux G σ r' (by omega) (n - 1 - r')).comp
        (continuous_update_right x _))
    constructor
    · refine (cMax_le_iff hcont_mm).mpr fun v => ?_
      let v' : G.S (σ ⟨n - 1 - (r' + 1), by omega⟩) := hb_eq'.symm ▸ v
      rcases (compactContextValAux_diff_bounds G σ r' (by omega) b.val (by omega)
        (Function.update x (σ ⟨n - 1 - (r' + 1), by omega⟩) v')).1 with ⟨y, hy_eq, hy_le⟩
      have hsame_b : y (σ b) = v := by
        have h1 := hy_eq b (by omega)
        have hupd : ∀ (j : Fin n) (hj : j = b),
            Function.update x (σ j) (hj.symm ▸ v) = Function.update x (σ b) v := by
          intro j hj; subst hj; rfl
        rw [hupd ⟨n - 1 - (r' + 1), by omega⟩ hb_eq', Function.update_self] at h1
        exact h1
      have hupd_y : Function.update y (σ b) v = y := by
        rw [← hsame_b, Function.update_eq_self]
      have hcont_z : Continuous (fun z : ∀ j, G.S j => G.U (Function.update z (σ b) v) (σ b)) :=
        (G.continuousU (σ b)).comp ((continuous_update_prod (σ b)).comp
          (continuous_id.prodMk continuous_const))
      have hmin_le : cMin (fun z : ∀ j, G.S j => G.U (Function.update z (σ b) v) (σ b)) ≤
          G.U y (σ b) := by
        have := cMin_le hcont_z y
        rwa [hupd_y] at this
      have hb_fin : (⟨b.val, by omega⟩ : Fin n) = b := Fin.eta b b.isLt
      rw [hb_fin] at hy_le
      have hle_max := le_cMax hcont_body v'
      rw [← hb_next] at hle_max ⊢
      exact le_trans (le_trans hmin_le hy_le) hle_max
    · refine (cMax_le_iff hcont_body).mpr fun v => ?_
      rcases (compactContextValAux_diff_bounds G σ r' (by omega) b.val (by omega)
        (Function.update x (σ ⟨n - 1 - (r' + 1), by omega⟩) v)).2 with ⟨z, _, hz_le⟩
      have hb_fin : (⟨b.val, by omega⟩ : Fin n) = b := Fin.eta b b.isLt
      rw [hb_fin] at hz_le
      rw [← hb_next]
      exact le_trans hz_le (le_cMax (G.continuousU (σ b)) z)

theorem compactContextVal_diag_bounds (G : CompactGame n) (σ : Equiv.Perm (Fin n))
    (b : Fin n) (x : ∀ i, G.S i) :
    compactMaximinVal G (σ b) ≤ compactContextVal G σ b.val b x ∧
    compactContextVal G σ b.val b x ≤ compactMaxPayoff G (σ b) :=
  compactContextValAux_diag_bounds G σ (n - 1 - b.val) (by omega) b (by omega) x

theorem compactInitVal_sandwiched_by_diag (G : CompactGame n) (σ : Equiv.Perm (Fin n))
    (b : Fin n) :
    cMin (fun x : ∀ i, G.S i => compactContextVal G σ b.val b x) ≤ compactInitVal G σ b ∧
    compactInitVal G σ b ≤ cMax (fun x : ∀ i, G.S i => compactContextVal G σ b.val b x) := by
  have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) b.isLt
  by_cases hb0 : b.val = 0
  · have hb_eq : b = ⟨0, hn⟩ := Fin.ext hb0
    subst hb_eq
    unfold compactInitVal
    have h0 : compactPrefixMax G σ 0 = 0 := by simp [compactPrefixMax]
    have h1 : compactPrefixMax G σ 1 =
        cMax (fun x : ∀ i, G.S i => compactContextVal G σ 0 ⟨0, hn⟩ x) := by
      have hcond : 0 < 1 ∧ 1 ≤ n := ⟨by omega, by omega⟩
      simp [compactPrefixMax, hcond]
    rw [h0, sub_zero, h1]
    have hconst : ∀ x y : ∀ i, G.S i,
        compactContextVal G σ 0 ⟨0, hn⟩ x = compactContextVal G σ 0 ⟨0, hn⟩ y :=
      compactContextVal_zero_const G σ hn
    have hcont := continuous_compactContextVal G σ 0 ⟨0, hn⟩
    let x₀ : ∀ i, G.S i := Classical.arbitrary _
    have hcMin : cMin (fun x => compactContextVal G σ 0 ⟨0, hn⟩ x) =
        compactContextVal G σ 0 ⟨0, hn⟩ x₀ := by
      apply le_antisymm
      · exact cMin_le hcont x₀
      · exact (le_cMin_iff hcont).mpr fun x => (hconst x x₀).ge
    have hcMax : cMax (fun x => compactContextVal G σ 0 ⟨0, hn⟩ x) =
        compactContextVal G σ 0 ⟨0, hn⟩ x₀ := by
      apply le_antisymm
      · exact (cMax_le_iff hcont).mpr fun x => (hconst x x₀).le
      · exact le_cMax hcont x₀
    rw [hcMin, hcMax]
    exact ⟨le_rfl, le_rfl⟩
  · have hb_pos : 0 < b.val := Nat.pos_of_ne_zero hb0
    have hcond1 : 0 < b.val + 1 ∧ b.val + 1 ≤ n := ⟨by omega, by omega⟩
    have hcond0 : 0 < b.val ∧ b.val ≤ n := ⟨hb_pos, by omega⟩
    have hinit : compactInitVal G σ b =
        cMax (fun x : ∀ i, G.S i => compactContextVal G σ 0 b x) -
        cMax (fun x : ∀ i, G.S i => compactContextVal G σ 0 ⟨b.val - 1, by omega⟩ x) := by
      simp [compactInitVal, compactPrefixMax, hcond1, hcond0]
    rw [hinit]
    have hstep : ∀ x : ∀ i, G.S i,
        compactContextVal G σ 0 ⟨b.val - 1, by omega⟩ x =
        cMax (fun v : G.S (σ ⟨b.val - 1, by omega⟩) =>
          compactContextVal G σ 0 b (Function.update x (σ ⟨b.val - 1, by omega⟩) v) -
          compactContextVal G σ b.val b (Function.update x (σ ⟨b.val - 1, by omega⟩) v)) := by
      intro x
      conv_lhs => unfold compactContextVal
      have hb_next : n - 1 - (n - 1 - b.val) = b.val := by omega
      have haux : compactContextValAux G σ 0 (n - 1 - (b.val - 1)) (by omega) x =
          compactContextValAux G σ 0 ((n - 1 - b.val) + 1) (by omega) x := by congr 1; omega
      rw [haux]
      unfold compactContextValAux
      have hfin : (⟨n - 1 - (n - 1 - b.val + 1), by omega⟩ : Fin n) = ⟨b.val - 1, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      simp only [hb_next]
      exact congrArg (fun idx : Fin n =>
        cMax (fun v : G.S (σ idx) =>
          compactContextVal G σ 0 b (Function.update x (σ idx) v) -
          compactContextVal G σ b.val b (Function.update x (σ idx) v))) hfin
    have hcont0b := continuous_compactContextVal G σ 0 b
    have hcontbb := continuous_compactContextVal G σ b.val b
    have hcontprev := continuous_compactContextVal G σ 0 ⟨b.val - 1, by omega⟩
    constructor
    · rcases cMax_exists hcontprev with ⟨x, hx⟩
      rw [hx, hstep x]
      have hcont_v : Continuous (fun v : G.S (σ ⟨b.val - 1, by omega⟩) =>
          compactContextVal G σ 0 b (Function.update x (σ ⟨b.val - 1, by omega⟩) v) -
          compactContextVal G σ b.val b (Function.update x (σ ⟨b.val - 1, by omega⟩) v)) :=
        (hcont0b.comp (continuous_update_right x _)).sub
        (hcontbb.comp (continuous_update_right x _))
      rcases cMax_exists hcont_v with ⟨v, hv⟩
      rw [hv]
      set z := Function.update x (σ ⟨b.val - 1, by omega⟩) v
      have hle1 := le_cMax hcont0b z
      have hle2 := cMin_le hcontbb z
      linarith
    · rcases cMax_exists hcont0b with ⟨x, hx⟩
      rw [hx]
      have hprev_ge :
          compactContextVal G σ 0 b x - compactContextVal G σ b.val b x ≤
          compactContextVal G σ 0 ⟨b.val - 1, by omega⟩ x := by
        rw [hstep x]
        have hcont_v : Continuous (fun v : G.S (σ ⟨b.val - 1, by omega⟩) =>
            compactContextVal G σ 0 b (Function.update x (σ ⟨b.val - 1, by omega⟩) v) -
            compactContextVal G σ b.val b (Function.update x (σ ⟨b.val - 1, by omega⟩) v)) :=
          (hcont0b.comp (continuous_update_right x _)).sub
          (hcontbb.comp (continuous_update_right x _))
        have hself : Function.update x (σ ⟨b.val - 1, by omega⟩)
            (x (σ ⟨b.val - 1, by omega⟩)) = x := Function.update_eq_self _ _
        have h1 := le_cMax hcont_v (x (σ ⟨b.val - 1, by omega⟩))
        rwa [hself] at h1
      have hle1 := le_cMax hcontprev x
      have hle2 := le_cMax hcontbb x
      linarith

/-- **Proposition 11.1 — Maximin Dominance for Initiative Values (Compact Games)**. -/
theorem compactInitVal_ge_maximin (G : CompactGame n) (σ : Equiv.Perm (Fin n)) (b : Fin n) :
    compactMaximinVal G (σ b) ≤ compactInitVal G σ b := by
  have h1 := (compactInitVal_sandwiched_by_diag G σ b).1
  have h2 : compactMaximinVal G (σ b) ≤
      cMin (fun x => compactContextVal G σ b.val b x) :=
    (le_cMin_iff (continuous_compactContextVal G σ b.val b)).mpr fun x =>
      (compactContextVal_diag_bounds G σ b x).1
  exact le_trans h2 h1

/-- **Proposition 11.2 — Maximin Dominance for ROSE Values (Compact Games)**. -/
theorem compactRoseVal_ge_maximin (G : CompactGame n) (i : Fin n) :
    compactMaximinVal G i ≤ compactRoseVal G i := by
  unfold compactRoseVal
  have hpos : (0 : ℝ) < ((n.factorial : ℕ) : ℝ) := by exact_mod_cast Nat.factorial_pos n
  rw [le_div_iff₀ hpos]
  have hterm : ∀ σ : Equiv.Perm (Fin n),
      compactMaximinVal G i ≤ compactInitVal G σ (σ.symm i) := fun σ => by
    have h := compactInitVal_ge_maximin G σ (σ.symm i)
    simpa using h
  have hsum : ∑ _σ : Equiv.Perm (Fin n), compactMaximinVal G i ≤
      ∑ σ : Equiv.Perm (Fin n), compactInitVal G σ (σ.symm i) :=
    Finset.sum_le_sum fun σ _ => hterm σ
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul,
    mul_comm] at hsum
  exact hsum

/-- **Proposition 12.1 — Sub-Max for Initiative Values (Compact Games)**. -/
theorem compactInitVal_le_max (G : CompactGame n) (σ : Equiv.Perm (Fin n)) (b : Fin n) :
    compactInitVal G σ b ≤ compactMaxPayoff G (σ b) := by
  have h1 := (compactInitVal_sandwiched_by_diag G σ b).2
  have h2 : cMax (fun x => compactContextVal G σ b.val b x) ≤ compactMaxPayoff G (σ b) :=
    (cMax_le_iff (continuous_compactContextVal G σ b.val b)).mpr fun x =>
      (compactContextVal_diag_bounds G σ b x).2
  exact le_trans h1 h2

/-- **Proposition 12.2 — Sub-Max for ROSE Values (Compact Games)**. -/
theorem compactRoseVal_le_max (G : CompactGame n) (i : Fin n) :
    compactRoseVal G i ≤ compactMaxPayoff G i := by
  unfold compactRoseVal
  have hpos : (0 : ℝ) < ((n.factorial : ℕ) : ℝ) := by exact_mod_cast Nat.factorial_pos n
  rw [div_le_iff₀ hpos]
  have hterm : ∀ σ : Equiv.Perm (Fin n),
      compactInitVal G σ (σ.symm i) ≤ compactMaxPayoff G i := fun σ => by
    have h := compactInitVal_le_max G σ (σ.symm i)
    simpa using h
  have hsum : ∑ σ : Equiv.Perm (Fin n), compactInitVal G σ (σ.symm i) ≤
      ∑ _σ : Equiv.Perm (Fin n), compactMaxPayoff G i :=
    Finset.sum_le_sum fun σ _ => hterm σ
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul,
    mul_comm] at hsum
  exact hsum

/-! #### Proposition 10: Complete Null Player (Both Halves — Post 4, line 674) -/

/-- **Proposition 10 (Part 1)**: Any player with identically `0` utility receives `0`. -/
theorem compactInitVal_nullPlayer (G : CompactGame n) (σ : Equiv.Perm (Fin n)) (b : Fin n)
    (hnull : ∀ x, G.U x (σ b) = 0) :
    compactInitVal G σ b = 0 := by
  have hlo : 0 ≤ compactInitVal G σ b := by
    have h := compactInitVal_ge_maximin G σ b
    have hm : compactMaximinVal G (σ b) = 0 := by
      unfold compactMaximinVal
      have h0 : ∀ v : G.S (σ b),
          cMin (fun x : ∀ j, G.S j => G.U (Function.update x (σ b) v) (σ b)) = 0 := fun v => by
        simp_rw [hnull, cMin_const]
      simp_rw [h0, cMax_const]
    linarith
  have hhi : compactInitVal G σ b ≤ 0 := by
    have h := compactInitVal_le_max G σ b
    have hm : compactMaxPayoff G (σ b) = 0 := by
      unfold compactMaxPayoff; simp_rw [hnull, cMax_const]
    linarith
  exact le_antisymm hhi hlo

theorem compactRoseVal_nullPlayer (G : CompactGame n) (i : Fin n) (hnull : ∀ x, G.U x i = 0) :
    compactRoseVal G i = 0 := by
  unfold compactRoseVal
  have hterm : ∀ σ : Equiv.Perm (Fin n), compactInitVal G σ (σ.symm i) = 0 := fun σ =>
    compactInitVal_nullPlayer G σ (σ.symm i) (fun x => by simpa using hnull x)
  simp [hterm]

/-- Remove player `c : Fin (n + 1)` from an `(n + 1)`-player compact game, plugging the
unique strategy of `c` into `G.U`. -/
noncomputable def CompactGame.removePlayer (G : CompactGame (n + 1)) (c : Fin (n + 1)) :
    CompactGame n where
  S j := G.S (c.succAbove j)
  U y j := G.U (c.insertNth (Classical.arbitrary (G.S c)) y) (c.succAbove j)
  continuousU j := by
    have hcont_ins : Continuous
        (fun y : ∀ k : Fin n, G.S (c.succAbove k) =>
          c.insertNth (Classical.arbitrary (G.S c)) y) := by
      refine continuous_pi fun i => ?_
      refine c.succAboveCases (α := fun i => Continuous
        (fun y : ∀ k : Fin n, G.S (c.succAbove k) =>
          c.insertNth (Classical.arbitrary (G.S c)) y i)) ?_ ?_ i
      · simp only [Fin.insertNth_apply_same]
        exact continuous_const
      · intro k
        simp only [Fin.insertNth_apply_succAbove]
        exact continuous_apply k
    exact (G.continuousU (c.succAbove j)).comp hcont_ins

/-- Insert rank `r` mapped to player `c` into an `n`-player permutation `τ`, yielding an
`(n + 1)`-player permutation `insPerm c r τ` with `r ↦ c`, `r.succAbove k ↦ c.succAbove (τ k)`. -/
def insPerm (c r : Fin (n + 1)) (τ : Equiv.Perm (Fin n)) : Equiv.Perm (Fin (n + 1)) where
  toFun := r.insertNth (α := fun _ => Fin (n + 1)) c (fun k => c.succAbove (τ k))
  invFun := c.insertNth (α := fun _ => Fin (n + 1)) r (fun k => r.succAbove (τ.symm k))
  left_inv i := by
    refine r.succAboveCases (α := fun i =>
      c.insertNth (α := fun _ => Fin (n + 1)) r (fun k => r.succAbove (τ.symm k))
        (r.insertNth (α := fun _ => Fin (n + 1)) c (fun k => c.succAbove (τ k)) i) = i) ?_ ?_ i
    · simp
    · intro k; simp
  right_inv i := by
    refine c.succAboveCases (α := fun i =>
      r.insertNth (α := fun _ => Fin (n + 1)) c (fun k => c.succAbove (τ k))
        (c.insertNth (α := fun _ => Fin (n + 1)) r (fun k => r.succAbove (τ.symm k)) i) = i) ?_ ?_ i
    · simp
    · intro k; simp

@[simp]
theorem insPerm_apply_same (c r : Fin (n + 1)) (τ : Equiv.Perm (Fin n)) :
    insPerm c r τ r = c := by
  simp [insPerm]

@[simp]
theorem insPerm_apply_succAbove (c r : Fin (n + 1)) (τ : Equiv.Perm (Fin n)) (k : Fin n) :
    insPerm c r τ (r.succAbove k) = c.succAbove (τ k) := by
  simp [insPerm]

@[simp]
theorem insPerm_symm_same (c r : Fin (n + 1)) (τ : Equiv.Perm (Fin n)) :
    (insPerm c r τ).symm c = r := by
  simp [insPerm]

@[simp]
theorem insPerm_symm_succAbove (c r : Fin (n + 1)) (τ : Equiv.Perm (Fin n)) (k : Fin n) :
    (insPerm c r τ).symm (c.succAbove k) = r.succAbove (τ.symm k) := by
  simp [insPerm]

/-- `insPerm c` is a bijection `Fin (n + 1) × Equiv.Perm (Fin n) ≃ Equiv.Perm (Fin (n + 1))`. -/
theorem insPerm_bijective (c : Fin (n + 1)) :
    Function.Bijective (fun p : Fin (n + 1) × Equiv.Perm (Fin n) => insPerm c p.1 p.2) := by
  have hinj : Function.Injective
      (fun p : Fin (n + 1) × Equiv.Perm (Fin n) => insPerm c p.1 p.2) := by
    rintro ⟨r₁, τ₁⟩ ⟨r₂, τ₂⟩ h
    have hr : r₁ = r₂ := by
      have h1 := congrArg (fun σ : Equiv.Perm (Fin (n + 1)) => σ.symm c) h
      simpa using h1
    subst hr
    have hτ : τ₁ = τ₂ := by
      ext k
      have h1 := congrArg (fun σ : Equiv.Perm (Fin (n + 1)) => σ (r₁.succAbove k)) h
      simp only [insPerm_apply_succAbove] at h1
      exact congrArg Fin.val (Fin.succAbove_right_injective h1)
    exact Prod.ext rfl hτ
  have hcard : Fintype.card (Fin (n + 1) × Equiv.Perm (Fin n)) =
      Fintype.card (Equiv.Perm (Fin (n + 1))) := by
    simp [Fintype.card_prod, Fintype.card_perm, Fintype.card_fin, Nat.factorial_succ]
  exact (Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, hcard⟩

private theorem val_succAbove_eq (r : Fin (n + 1)) (j : Fin n) :
    (r.succAbove j).val = if j.val < r.val then j.val else j.val + 1 := by
  by_cases h : j.castSucc < r
  · have hlt : j.val < r.val := h
    rw [Fin.succAbove_of_castSucc_lt r j h]
    simp [hlt]
  · have hge : r ≤ j.castSucc := le_of_not_gt h
    have hnot : ¬ j.val < r.val := fun hlt => h hlt
    rw [Fin.succAbove_of_le_castSucc r j hge]
    simp [hnot]

/-- Helper relating `Function.update` under `Fin.removeNth c` when player `c` is subsingleton. -/
private theorem removeNth_eq_of_insertNth {α : Fin (n + 1) → Type*} (c : Fin (n + 1))
    [Subsingleton (α c)] [Nonempty (α c)] (x : ∀ i, α i) :
    c.insertNth (Classical.arbitrary (α c)) (c.removeNth x) = x := by
  funext i
  refine c.succAboveCases (α := fun i =>
    c.insertNth (Classical.arbitrary (α c)) (c.removeNth x) i = x i) ?_ ?_ i
  · simp only [Fin.insertNth_apply_same]; exact Subsingleton.elim _ _
  · intro k; simp [Fin.removeNth]

private theorem removeNth_update_succAbove {α : Fin (n + 1) → Type*} (c : Fin (n + 1))
    (x : ∀ i, α i) (k : Fin n) (v : α (c.succAbove k)) :
    c.removeNth (Function.update x (c.succAbove k) v) =
      Function.update (c.removeNth x) k v := by
  funext j
  change Function.update x (c.succAbove k) v (c.succAbove j) =
    Function.update (fun m => x (c.succAbove m)) k v j
  by_cases hj : j = k
  · subst hj; simp
  · have hne : c.succAbove j ≠ c.succAbove k := fun h => hj (Fin.succAbove_right_injective h)
    simp [Function.update_of_ne hj, Function.update_of_ne hne]

private theorem update_subsingleton_eq {α : Fin (n + 1) → Type*} (c : Fin (n + 1))
    [Subsingleton (α c)] (x : ∀ i, α i) (v : α c) :
    Function.update x c v = x := by
  funext i
  by_cases hi : i = c
  · subst hi; simp [Subsingleton.elim v (x i)]
  · simp [Function.update_of_ne hi]

/-- Core recursive invariant for removing a 1-strategy null player `c` placed at rank `r`:
expresses `compactContextValAux G (insPerm c r τ)` in terms of `G.removePlayer c` and `τ`. -/
theorem compactContextValAux_removeNull (G : CompactGame (n + 1)) (c : Fin (n + 1))
    [Subsingleton (G.S c)] (hnull : ∀ x, G.U x c = 0)
    (r : Fin (n + 1)) (τ : Equiv.Perm (Fin n)) :
    ∀ (m : ℕ) (hm : m < n + 1) (a : ℕ) (ha : a ≤ n - m) (x : ∀ i, G.S i),
      (∀ (hgt : r.val < n - m),
        compactContextValAux G (insPerm c r τ) a m hm x =
        compactContextValAux (G.removePlayer c) τ
          (if a ≤ r.val then a else a - 1) m (by omega) (c.removeNth x)) ∧
      (∀ (heq : n - m = r.val),
        compactContextValAux G (insPerm c r τ) a m hm x =
          if hlt : r.val < n then
            if a = r.val then 0
            else compactContextValAux (G.removePlayer c) τ a (n - 1 - r.val) (by omega)
                (c.removeNth x) -
              compactContextValAux (G.removePlayer c) τ r.val (n - 1 - r.val) (by omega)
                (c.removeNth x)
          else
            if a = n then 0
            else ∑ k ∈ Finset.univ.filter (fun k : Fin n => a ≤ k.val),
              (G.removePlayer c).U (c.removeNth x) (τ k)) ∧
      (∀ (hlt : n - m < r.val),
        compactContextValAux G (insPerm c r τ) a m hm x =
        compactContextValAux (G.removePlayer c) τ a (m - 1) (by omega) (c.removeNth x)) := by
  intro m
  induction m with
  | zero =>
    intro hm a ha x
    have hsub0 : n - 0 = n := Nat.sub_zero n
    have hU_eq : ∀ y : ∀ i, G.S i, ∀ j : Fin n,
        G.U y (c.succAbove j) = (G.removePlayer c).U (c.removeNth y) j := fun y j => by
      change G.U y (c.succAbove j) =
        G.U (c.insertNth (Classical.arbitrary (G.S c)) (c.removeNth y)) (c.succAbove j)
      rw [removeNth_eq_of_insertNth c y]
    refine ⟨fun hgt => ?_, fun heq => ?_, fun hlt => ?_⟩
    · -- `r.val < n`: last rank `n` is `r.succAbove ⟨n - 1, _⟩`.
      have hn_pos : 0 < n := by omega
      have hlast_eq : (⟨n, by omega⟩ : Fin (n + 1)) = r.succAbove ⟨n - 1, by omega⟩ := by
        apply Fin.ext
        rw [val_succAbove_eq]
        dsimp; split_ifs <;> omega
      unfold compactContextValAux
      have hperm_last : insPerm c r τ ⟨n, by omega⟩ = c.succAbove (τ ⟨n - 1, by omega⟩) := by
        rw [hlast_eq, insPerm_apply_succAbove]
      have hsum_eq' : ∀ y : ∀ i, G.S i,
          ∑ k ∈ Finset.univ.filter (fun k : Fin (n + 1) => a ≤ k.val),
            G.U y (insPerm c r τ k) =
          ∑ j ∈ Finset.univ.filter (fun j : Fin n => (if a ≤ r.val then a else a - 1) ≤ j.val),
            (G.removePlayer c).U (c.removeNth y) (τ j) := by
        intro y
        rw [Finset.sum_filter, Finset.sum_filter, Fin.sum_univ_succAbove _ r]
        simp only [insPerm_apply_same, hnull y, ite_self, zero_add, insPerm_apply_succAbove]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hcond : (a ≤ (r.succAbove j).val) ↔ ((if a ≤ r.val then a else a - 1) ≤ j.val) := by
          rw [val_succAbove_eq]; split_ifs <;> omega
        simp only [hcond, hU_eq y (τ j)]
      change cMax (fun v : G.S (insPerm c r τ ⟨n, by omega⟩) =>
          ∑ k ∈ Finset.univ.filter (fun k : Fin (n + 1) => a ≤ k.val),
            G.U (Function.update x (insPerm c r τ ⟨n, by omega⟩) v) (insPerm c r τ k)) = _
      simp_rw [hsum_eq']
      have hcast : ∀ (idx : Fin (n + 1)) (hidx : idx = c.succAbove (τ ⟨n - 1, by omega⟩)),
          cMax (fun v : G.S idx =>
            ∑ j ∈ Finset.univ.filter (fun j : Fin n => (if a ≤ r.val then a else a - 1) ≤ j.val),
              (G.removePlayer c).U (c.removeNth (Function.update x idx v)) (τ j)) =
          cMax (fun v : (G.removePlayer c).S (τ ⟨n - 1, by omega⟩) =>
            ∑ j ∈ Finset.univ.filter (fun j : Fin n => (if a ≤ r.val then a else a - 1) ≤ j.val),
              (G.removePlayer c).U (Function.update (c.removeNth x) (τ ⟨n - 1, by omega⟩) v)
                (τ j)) := by
        intro idx hidx; subst hidx
        congr 1; funext v
        exact Finset.sum_congr rfl fun j _ => by
          rw [removeNth_update_succAbove]; rfl
      exact hcast (insPerm c r τ ⟨n, by omega⟩) hperm_last
    · -- `n = r.val`: last rank `n` IS the null player `c`!
      have hr_eq : r = ⟨n, by omega⟩ := Fin.ext (by dsimp; omega)
      have hnotlt : ¬ r.val < n := by omega
      simp only [hnotlt, ↓reduceDIte]
      unfold compactContextValAux
      have hperm_c : insPerm c r τ ⟨n, by omega⟩ = c := by rw [← hr_eq]; simp
      have hconst : ∀ v : G.S (insPerm c r τ ⟨n, by omega⟩),
          Function.update x (insPerm c r τ ⟨n, by omega⟩) v = x := fun v => by
        have hsub : Subsingleton (G.S (insPerm c r τ ⟨n, by omega⟩)) :=
          hperm_c.symm ▸ inferInstance
        funext i
        by_cases hi : i = insPerm c r τ ⟨n, by omega⟩
        · subst hi; simp only [Function.update_self]; exact Subsingleton.elim _ _
        · simp [Function.update_of_ne hi]
      change cMax (fun v : G.S (insPerm c r τ ⟨n, by omega⟩) =>
          ∑ k ∈ Finset.univ.filter (fun k : Fin (n + 1) => a ≤ k.val),
            G.U (Function.update x (insPerm c r τ ⟨n, by omega⟩) v) (insPerm c r τ k)) = _
      simp_rw [hconst, cMax_const]
      rw [Finset.sum_filter, Fin.sum_univ_succAbove _ r]
      simp only [insPerm_apply_same, hnull x, ite_self, zero_add, insPerm_apply_succAbove]
      split_ifs with han
      · refine Finset.sum_eq_zero fun j _ => ?_
        have hlt_j : (r.succAbove j).val < n := by
          rw [val_succAbove_eq]; have := j.isLt; split_ifs <;> omega
        have : ¬ a ≤ (r.succAbove j).val := by omega
        simp [this]
      · rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hval : (r.succAbove j).val = j.val := by
          rw [val_succAbove_eq]; have := j.isLt; split_ifs <;> omega
        simp only [hval, hU_eq x (τ j)]
    · -- `n < r.val`: impossible since `r.val < n + 1`!
      omega
  | succ m ih =>
    intro hm a ha x
    refine ⟨fun hgt => ?_, fun heq => ?_, fun hlt => ?_⟩
    · -- Case 1: `r.val < n - (m + 1)`. Both `n - (m + 1)` and `n - m` are `> r.val`!
      have hn_pos : 0 < n := by omega
      let b_n : Fin n := ⟨n - 1 - (m + 1), by omega⟩
      have hb_eq : (⟨n - (m + 1), by omega⟩ : Fin (n + 1)) = r.succAbove b_n := by
        apply Fin.ext
        rw [val_succAbove_eq]
        dsimp [b_n]; split_ifs <;> omega
      have hperm_b : insPerm c r τ ⟨n - (m + 1), by omega⟩ = c.succAbove (τ b_n) := by
        rw [hb_eq, insPerm_apply_succAbove]
      unfold compactContextValAux
      have hterm : ∀ v : G.S (insPerm c r τ ⟨n - (m + 1), by omega⟩),
          compactContextValAux G (insPerm c r τ) a m (by omega)
              (Function.update x (insPerm c r τ ⟨n - (m + 1), by omega⟩) v) -
          compactContextValAux G (insPerm c r τ) (n - m) m (by omega)
              (Function.update x (insPerm c r τ ⟨n - (m + 1), by omega⟩) v) =
          compactContextValAux (G.removePlayer c) τ (if a ≤ r.val then a else a - 1) m (by omega)
              (c.removeNth (Function.update x (insPerm c r τ ⟨n - (m + 1), by omega⟩) v)) -
          compactContextValAux (G.removePlayer c) τ (n - 1 - m) m (by omega)
              (c.removeNth (Function.update x (insPerm c r τ ⟨n - (m + 1), by omega⟩) v)) := by
        intro v
        have h1 := (ih (by omega) a (by omega)
          (Function.update x (insPerm c r τ ⟨n - (m + 1), by omega⟩) v)).1 (by omega)
        have h2 := (ih (by omega) (n - m) (by omega)
          (Function.update x (insPerm c r τ ⟨n - (m + 1), by omega⟩) v)).1 (by omega)
        have hnotle : ¬ (n - m ≤ r.val) := by omega
        have hsub : n - m - 1 = n - 1 - m := by omega
        simp only [hnotle, ↓reduceIte, hsub] at h2
        rw [h1, h2]
      change cMax (fun v : G.S (insPerm c r τ ⟨n - (m + 1), by omega⟩) =>
          compactContextValAux G (insPerm c r τ) a m (by omega)
              (Function.update x (insPerm c r τ ⟨n - (m + 1), by omega⟩) v) -
          compactContextValAux G (insPerm c r τ) (n - m) m (by omega)
              (Function.update x (insPerm c r τ ⟨n - (m + 1), by omega⟩) v)) = _
      simp_rw [hterm]
      have hcast : ∀ (idx : Fin (n + 1)) (hidx : idx = c.succAbove (τ b_n)),
          cMax (fun v : G.S idx =>
            compactContextValAux (G.removePlayer c) τ (if a ≤ r.val then a else a - 1) m (by omega)
                (c.removeNth (Function.update x idx v)) -
            compactContextValAux (G.removePlayer c) τ (n - 1 - m) m (by omega)
                (c.removeNth (Function.update x idx v))) =
          cMax (fun v : (G.removePlayer c).S (τ b_n) =>
            compactContextValAux (G.removePlayer c) τ (if a ≤ r.val then a else a - 1) m (by omega)
                (Function.update (c.removeNth x) (τ b_n) v) -
            compactContextValAux (G.removePlayer c) τ (n - 1 - m) m (by omega)
                (Function.update (c.removeNth x) (τ b_n) v)) := by
        intro idx hidx; subst hidx
        congr 1; funext v
        have hupd : c.removeNth (Function.update x (c.succAbove (τ b_n)) v) =
            Function.update (c.removeNth x) (τ b_n) v := removeNth_update_succAbove c x (τ b_n) v
        change compactContextValAux (G.removePlayer c) τ _ m _
            (c.removeNth (Function.update x (c.succAbove (τ b_n)) v)) -
          compactContextValAux (G.removePlayer c) τ _ m _
            (c.removeNth (Function.update x (c.succAbove (τ b_n)) v)) = _
        rw [hupd]; rfl
      exact hcast (insPerm c r τ ⟨n - (m + 1), by omega⟩) hperm_b
    · -- Case 2: `n - (m + 1) = r.val`. Here `r.val < n` and rank `r` is the null player `c`!
      have hrlt : r.val < n := by omega
      have hm_eq : m = n - 1 - r.val := by omega
      have hr_fin : (⟨n - (m + 1), by omega⟩ : Fin (n + 1)) = r := Fin.ext (by dsimp; omega)
      have hperm_c : insPerm c r τ ⟨n - (m + 1), by omega⟩ = c := by rw [hr_fin]; simp
      simp only [hrlt, ↓reduceDIte]
      unfold compactContextValAux
      have hconst : ∀ v : G.S (insPerm c r τ ⟨n - (m + 1), by omega⟩),
          Function.update x (insPerm c r τ ⟨n - (m + 1), by omega⟩) v = x := fun v => by
        have hsub : Subsingleton (G.S (insPerm c r τ ⟨n - (m + 1), by omega⟩)) :=
          hperm_c.symm ▸ inferInstance
        funext i
        by_cases hi : i = insPerm c r τ ⟨n - (m + 1), by omega⟩
        · subst hi; simp only [Function.update_self]; exact Subsingleton.elim _ _
        · simp [Function.update_of_ne hi]
      change cMax (fun v : G.S (insPerm c r τ ⟨n - (m + 1), by omega⟩) =>
          compactContextValAux G (insPerm c r τ) a m (by omega)
              (Function.update x (insPerm c r τ ⟨n - (m + 1), by omega⟩) v) -
          compactContextValAux G (insPerm c r τ) (n - m) m (by omega)
              (Function.update x (insPerm c r τ ⟨n - (m + 1), by omega⟩) v)) = _
      simp_rw [hconst, cMax_const]
      have h1 := (ih (by omega) a (by omega) x).1 (by omega)
      have h2 := (ih (by omega) (n - m) (by omega) x).1 (by omega)
      have hale : a ≤ r.val := by omega
      have hnotle : ¬ (n - m ≤ r.val) := by omega
      have hsub : n - m - 1 = r.val := by omega
      simp only [hale, ↓reduceIte] at h1
      simp only [hnotle, ↓reduceIte, hsub] at h2
      rw [h1, h2]
      have hm_cast1 : compactContextValAux (G.removePlayer c) τ a m (by omega) (c.removeNth x) =
          compactContextValAux (G.removePlayer c) τ a (n - 1 - r.val) (by omega)
            (c.removeNth x) := by congr 1
      have hm_cast2 : compactContextValAux (G.removePlayer c) τ r.val m (by omega)
            (c.removeNth x) =
          compactContextValAux (G.removePlayer c) τ r.val (n - 1 - r.val) (by omega)
            (c.removeNth x) := by congr 1
      rw [hm_cast1, hm_cast2]
      split_ifs with har
      · subst har; ring
      · rfl
    · -- Case 3: `n - (m + 1) < r.val`. Subcases: `n - m = r.val` vs `n - m < r.val`!
      have hn_pos : 0 < n := by omega
      let b_n : Fin n := ⟨n - 1 - m, by omega⟩
      have hb_eq : (⟨n - (m + 1), by omega⟩ : Fin (n + 1)) = r.succAbove b_n := by
        apply Fin.ext
        rw [val_succAbove_eq]
        dsimp [b_n]; split_ifs <;> omega
      have hperm_b : insPerm c r τ ⟨n - (m + 1), by omega⟩ = c.succAbove (τ b_n) := by
        rw [hb_eq, insPerm_apply_succAbove]
      by_cases hnext_eq : n - m = r.val
      · -- Subcase 3a: next rank `n - m` IS `r.val`!
        by_cases hrlt : r.val < n
        · -- `r.val < n`, so `m ≥ 1` and `m - 1 = n - 1 - r.val`!
          have hm1 : m = (m - 1) + 1 := by omega
          have hm_sub : m - 1 = n - 1 - r.val := by omega
          unfold compactContextValAux
          have hterm : ∀ v : G.S (insPerm c r τ ⟨n - (m + 1), by omega⟩),
              compactContextValAux G (insPerm c r τ) a m (by omega)
                  (Function.update x (insPerm c r τ ⟨n - (m + 1), by omega⟩) v) -
              compactContextValAux G (insPerm c r τ) (n - m) m (by omega)
                  (Function.update x (insPerm c r τ ⟨n - (m + 1), by omega⟩) v) =
              compactContextValAux (G.removePlayer c) τ a (n - 1 - r.val) (by omega)
                  (c.removeNth (Function.update x (insPerm c r τ ⟨n - (m + 1), by omega⟩) v)) -
              compactContextValAux (G.removePlayer c) τ r.val (n - 1 - r.val) (by omega)
                  (c.removeNth (Function.update x (insPerm c r τ ⟨n - (m + 1), by omega⟩) v)) := by
            intro v
            have h1 := (ih (by omega) a (by omega)
              (Function.update x (insPerm c r τ ⟨n - (m + 1), by omega⟩) v)).2.1 hnext_eq
            have h2 := (ih (by omega) (n - m) (by omega)
              (Function.update x (insPerm c r τ ⟨n - (m + 1), by omega⟩) v)).2.1 hnext_eq
            have hane : a ≠ r.val := by omega
            simp only [hrlt, ↓reduceDIte, hane, ↓reduceIte] at h1
            have h2_0 : compactContextValAux G (insPerm c r τ) (n - m) m (by omega)
                (Function.update x (insPerm c r τ ⟨n - (m + 1), by omega⟩) v) = 0 := by
              rw [h2]; simp [hrlt, hnext_eq]
            rw [h1, h2_0, sub_zero]
          change cMax (fun v : G.S (insPerm c r τ ⟨n - (m + 1), by omega⟩) =>
              compactContextValAux G (insPerm c r τ) a m (by omega)
                  (Function.update x (insPerm c r τ ⟨n - (m + 1), by omega⟩) v) -
              compactContextValAux G (insPerm c r τ) (n - m) m (by omega)
                  (Function.update x (insPerm c r τ ⟨n - (m + 1), by omega⟩) v)) = _
          simp_rw [hterm]
          have hrhs : compactContextValAux (G.removePlayer c) τ a m (by omega) (c.removeNth x) =
              cMax (fun v : (G.removePlayer c).S (τ b_n) =>
                compactContextValAux (G.removePlayer c) τ a (n - 1 - r.val) (by omega)
                    (Function.update (c.removeNth x) (τ b_n) v) -
                compactContextValAux (G.removePlayer c) τ r.val (n - 1 - r.val) (by omega)
                    (Function.update (c.removeNth x) (τ b_n) v)) := by
            have hstep_m : compactContextValAux (G.removePlayer c) τ a m (by omega)
                (c.removeNth x) =
                compactContextValAux (G.removePlayer c) τ a ((m - 1) + 1) (by omega)
                (c.removeNth x) := by congr 1
            rw [hstep_m]
            have hidx_eq : (⟨n - 1 - (m - 1 + 1), by omega⟩ : Fin n) = b_n :=
              Fin.ext (by dsimp [b_n]; omega)
            have hcast_m : ∀ (q : ℕ) (hq : q = n - 1 - r.val) (hqlt : q < n)
                (idx : Fin n) (hidx : idx = b_n),
                cMax (fun v : (G.removePlayer c).S (τ idx) =>
                  compactContextValAux (G.removePlayer c) τ a q hqlt
                      (Function.update (c.removeNth x) (τ idx) v) -
                  compactContextValAux (G.removePlayer c) τ (n - 1 - q) q hqlt
                      (Function.update (c.removeNth x) (τ idx) v)) =
                cMax (fun v : (G.removePlayer c).S (τ b_n) =>
                  compactContextValAux (G.removePlayer c) τ a (n - 1 - r.val) (by omega)
                      (Function.update (c.removeNth x) (τ b_n) v) -
                  compactContextValAux (G.removePlayer c) τ r.val (n - 1 - r.val) (by omega)
                      (Function.update (c.removeNth x) (τ b_n) v)) := by
              intro q hq hqlt idx hidx; subst hq; subst hidx
              have hrr : n - 1 - (n - 1 - r.val) = r.val := by omega
              simp only [hrr]
            exact hcast_m (m - 1) hm_sub (by omega) ⟨n - 1 - (m - 1 + 1), by omega⟩ hidx_eq
          have hgoal_rhs : compactContextValAux (G.removePlayer c) τ a (m + 1 - 1) (by omega)
              (c.removeNth x) =
              compactContextValAux (G.removePlayer c) τ a m (by omega) (c.removeNth x) := rfl
          rw [hgoal_rhs, hrhs]
          have hcast : ∀ (idx : Fin (n + 1)) (hidx : idx = c.succAbove (τ b_n)),
              cMax (fun v : G.S idx =>
                compactContextValAux (G.removePlayer c) τ a (n - 1 - r.val) (by omega)
                    (c.removeNth (Function.update x idx v)) -
                compactContextValAux (G.removePlayer c) τ r.val (n - 1 - r.val) (by omega)
                    (c.removeNth (Function.update x idx v))) =
              cMax (fun v : (G.removePlayer c).S (τ b_n) =>
                compactContextValAux (G.removePlayer c) τ a (n - 1 - r.val) (by omega)
                    (Function.update (c.removeNth x) (τ b_n) v) -
                compactContextValAux (G.removePlayer c) τ r.val (n - 1 - r.val) (by omega)
                    (Function.update (c.removeNth x) (τ b_n) v)) := by
            intro idx hidx; subst hidx
            congr 1; funext v
            have hupd : c.removeNth (Function.update x (c.succAbove (τ b_n)) v) =
                Function.update (c.removeNth x) (τ b_n) v :=
              removeNth_update_succAbove c x (τ b_n) v
            change compactContextValAux (G.removePlayer c) τ _ _ _
                (c.removeNth (Function.update x (c.succAbove (τ b_n)) v)) -
              compactContextValAux (G.removePlayer c) τ _ _ _
                (c.removeNth (Function.update x (c.succAbove (τ b_n)) v)) = _
            rw [hupd]; rfl
          exact hcast (insPerm c r τ ⟨n - (m + 1), by omega⟩) hperm_b
        · -- `r.val = n`, so `m = 0`!
          have hm0 : m = 0 := by omega
          subst hm0
          unfold compactContextValAux
          have hterm : ∀ v : G.S (insPerm c r τ ⟨n - 1, by omega⟩),
              compactContextValAux G (insPerm c r τ) a 0 (by omega)
                  (Function.update x (insPerm c r τ ⟨n - 1, by omega⟩) v) -
              compactContextValAux G (insPerm c r τ) (n - 0) 0 (by omega)
                  (Function.update x (insPerm c r τ ⟨n - 1, by omega⟩) v) =
              ∑ k ∈ Finset.univ.filter (fun k : Fin n => a ≤ k.val),
                (G.removePlayer c).U
                  (c.removeNth (Function.update x (insPerm c r τ ⟨n - 1, by omega⟩) v)) (τ k) := by
            intro v
            have h1 := (ih (by omega) a (by omega)
              (Function.update x (insPerm c r τ ⟨n - 1, by omega⟩) v)).2.1 hnext_eq
            have h2 := (ih (by omega) (n - 0) (by omega)
              (Function.update x (insPerm c r τ ⟨n - 1, by omega⟩) v)).2.1 hnext_eq
            have hane : a ≠ n := by omega
            simp only [hrlt, ↓reduceDIte, hane, ↓reduceIte] at h1
            have h2_0 : compactContextValAux G (insPerm c r τ) (n - 0) 0 (by omega)
                (Function.update x (insPerm c r τ ⟨n - 1, by omega⟩) v) = 0 := by
              rw [h2]; split_ifs <;> first | rfl | omega
            rw [h1, h2_0, sub_zero]
          change cMax (fun v : G.S (insPerm c r τ ⟨n - 1, by omega⟩) =>
              compactContextValAux G (insPerm c r τ) a 0 (by omega)
                  (Function.update x (insPerm c r τ ⟨n - 1, by omega⟩) v) -
              compactContextValAux G (insPerm c r τ) (n - 0) 0 (by omega)
                  (Function.update x (insPerm c r τ ⟨n - 1, by omega⟩) v)) = _
          simp_rw [hterm]
          have hbn_eq : b_n = ⟨n - 1, by omega⟩ := rfl
          have hcast : ∀ (idx : Fin (n + 1)) (hidx : idx = c.succAbove (τ ⟨n - 1, by omega⟩)),
              cMax (fun v : G.S idx =>
                ∑ k ∈ Finset.univ.filter (fun k : Fin n => a ≤ k.val),
                  (G.removePlayer c).U (c.removeNth (Function.update x idx v)) (τ k)) =
              cMax (fun v : (G.removePlayer c).S (τ ⟨n - 1, by omega⟩) =>
                ∑ k ∈ Finset.univ.filter (fun k : Fin n => a ≤ k.val),
                  (G.removePlayer c).U (Function.update (c.removeNth x) (τ ⟨n - 1, by omega⟩) v)
                    (τ k)) := by
            intro idx hidx; subst hidx
            congr 1; funext v
            exact Finset.sum_congr rfl fun k _ => by
              rw [removeNth_update_succAbove]; rfl
          exact hcast (insPerm c r τ ⟨n - 1, by omega⟩) (by simpa [hbn_eq] using hperm_b)
      · -- Subcase 3b: `n - m < r.val`! Here `m ≥ 1`.
        have hm_pos : 0 < m := by omega
        have hm_eq : m = (m - 1) + 1 := by omega
        unfold compactContextValAux
        have hterm : ∀ v : G.S (insPerm c r τ ⟨n - (m + 1), by omega⟩),
            compactContextValAux G (insPerm c r τ) a m (by omega)
                (Function.update x (insPerm c r τ ⟨n - (m + 1), by omega⟩) v) -
            compactContextValAux G (insPerm c r τ) (n - m) m (by omega)
                (Function.update x (insPerm c r τ ⟨n - (m + 1), by omega⟩) v) =
            compactContextValAux (G.removePlayer c) τ a (m - 1) (by omega)
                (c.removeNth (Function.update x (insPerm c r τ ⟨n - (m + 1), by omega⟩) v)) -
            compactContextValAux (G.removePlayer c) τ (n - 1 - (m - 1)) (m - 1) (by omega)
                (c.removeNth (Function.update x (insPerm c r τ ⟨n - (m + 1), by omega⟩) v)) := by
          intro v
          have h1 := (ih (by omega) a (by omega)
            (Function.update x (insPerm c r τ ⟨n - (m + 1), by omega⟩) v)).2.2 (by omega)
          have h2 := (ih (by omega) (n - m) (by omega)
            (Function.update x (insPerm c r τ ⟨n - (m + 1), by omega⟩) v)).2.2 (by omega)
          have hsub : n - 1 - (m - 1) = n - m := by omega
          rw [h1, h2, hsub]
        change cMax (fun v : G.S (insPerm c r τ ⟨n - (m + 1), by omega⟩) =>
            compactContextValAux G (insPerm c r τ) a m (by omega)
                (Function.update x (insPerm c r τ ⟨n - (m + 1), by omega⟩) v) -
            compactContextValAux G (insPerm c r τ) (n - m) m (by omega)
                (Function.update x (insPerm c r τ ⟨n - (m + 1), by omega⟩) v)) = _
        simp_rw [hterm]
        have hrhs : compactContextValAux (G.removePlayer c) τ a m (by omega) (c.removeNth x) =
            cMax (fun v : (G.removePlayer c).S (τ b_n) =>
              compactContextValAux (G.removePlayer c) τ a (m - 1) (by omega)
                  (Function.update (c.removeNth x) (τ b_n) v) -
              compactContextValAux (G.removePlayer c) τ (n - 1 - (m - 1)) (m - 1) (by omega)
                  (Function.update (c.removeNth x) (τ b_n) v)) := by
          have hstep_m : compactContextValAux (G.removePlayer c) τ a m (by omega) (c.removeNth x) =
              compactContextValAux (G.removePlayer c) τ a ((m - 1) + 1) (by omega)
                (c.removeNth x) := by congr 1
          rw [hstep_m]
          have hidx_eq : (⟨n - 1 - (m - 1 + 1), by omega⟩ : Fin n) = b_n :=
            Fin.ext (by dsimp [b_n]; omega)
          exact congrArg (fun idx : Fin n =>
            cMax (fun v : (G.removePlayer c).S (τ idx) =>
              compactContextValAux (G.removePlayer c) τ a (m - 1) (by omega)
                  (Function.update (c.removeNth x) (τ idx) v) -
              compactContextValAux (G.removePlayer c) τ (n - 1 - (m - 1)) (m - 1) (by omega)
                  (Function.update (c.removeNth x) (τ idx) v))) hidx_eq
        have hgoal_rhs : compactContextValAux (G.removePlayer c) τ a (m + 1 - 1) (by omega)
            (c.removeNth x) =
            compactContextValAux (G.removePlayer c) τ a m (by omega) (c.removeNth x) := rfl
        rw [hgoal_rhs, hrhs]
        have hcast : ∀ (idx : Fin (n + 1)) (hidx : idx = c.succAbove (τ b_n)),
            cMax (fun v : G.S idx =>
              compactContextValAux (G.removePlayer c) τ a (m - 1) (by omega)
                  (c.removeNth (Function.update x idx v)) -
              compactContextValAux (G.removePlayer c) τ (n - 1 - (m - 1)) (m - 1) (by omega)
                  (c.removeNth (Function.update x idx v))) =
            cMax (fun v : (G.removePlayer c).S (τ b_n) =>
              compactContextValAux (G.removePlayer c) τ a (m - 1) (by omega)
                  (Function.update (c.removeNth x) (τ b_n) v) -
              compactContextValAux (G.removePlayer c) τ (n - 1 - (m - 1)) (m - 1) (by omega)
                  (Function.update (c.removeNth x) (τ b_n) v)) := by
          intro idx hidx; subst hidx
          congr 1; funext v
          have hupd : c.removeNth (Function.update x (c.succAbove (τ b_n)) v) =
              Function.update (c.removeNth x) (τ b_n) v :=
            removeNth_update_succAbove c x (τ b_n) v
          change compactContextValAux (G.removePlayer c) τ _ _ _
              (c.removeNth (Function.update x (c.succAbove (τ b_n)) v)) -
            compactContextValAux (G.removePlayer c) τ _ _ _
              (c.removeNth (Function.update x (c.succAbove (τ b_n)) v)) = _
          rw [hupd]; rfl
        exact hcast (insPerm c r τ ⟨n - (m + 1), by omega⟩) hperm_b

/-- Helper: `c.removeNth` is surjective from `(∀ i, G.S i)` onto `(∀ j, (G.removePlayer c).S j)`. -/
private theorem removeNth_surjective (G : CompactGame (n + 1)) (c : Fin (n + 1)) :
    Function.Surjective (fun x : ∀ i, G.S i => c.removeNth x) := by
  intro y
  refine ⟨c.insertNth (Classical.arbitrary (G.S c)) y, ?_⟩
  funext j
  simp [Fin.removeNth]

/-- **Proposition 10 (Part 2, Per-Ordering)**: Removing a 1-strategy null player `c` placed at
any rank `r` leaves EVERY other player's initiative value identically unchanged! -/
theorem compactInitVal_removeNull (G : CompactGame (n + 1)) (c : Fin (n + 1))
    [Subsingleton (G.S c)] (hnull : ∀ x, G.U x c = 0)
    (r : Fin (n + 1)) (τ : Equiv.Perm (Fin n)) (k : Fin n) :
    compactInitVal G (insPerm c r τ) (r.succAbove k) = compactInitVal (G.removePlayer c) τ k := by
  have hpm : ∀ j : ℕ, j ≤ n + 1 →
      compactPrefixMax G (insPerm c r τ) j =
        compactPrefixMax (G.removePlayer c) τ (if j ≤ r.val then j else j - 1) := by
    intro j hj
    by_cases hj0 : j = 0
    · subst hj0; simp [compactPrefixMax]
    · have hcondG : 0 < j ∧ j ≤ n + 1 := ⟨by omega, hj⟩
      simp only [compactPrefixMax, hcondG, and_self, ↓reduceDIte, compactContextVal,
        Nat.add_sub_cancel]
      by_cases hlt : j - 1 < r.val
      · have hle : j ≤ r.val := by omega
        have hcondR : 0 < j ∧ j ≤ n := ⟨by omega, by omega⟩
        simp only [hle, ↓reduceIte, hcondR, and_self, ↓reduceDIte]
        have hfn : ∀ x : ∀ i, G.S i,
            compactContextValAux G (insPerm c r τ) 0 (n - (j - 1)) (by omega) x =
            compactContextValAux (G.removePlayer c) τ 0 (n - 1 - (j - 1)) (by omega)
              (c.removeNth x) := fun x => by
          have h := (compactContextValAux_removeNull G c hnull r τ (n - (j - 1)) (by omega) 0
            (by omega) x).2.2 (by omega)
          have hsub : n - (j - 1) - 1 = n - 1 - (j - 1) := by omega
          simpa [hsub] using h
        simp_rw [hfn]
        exact cMax_comp_surj _ (removeNth_surjective G c)
      · by_cases heq : j - 1 = r.val
        · -- `j = r.val + 1`: `compactPrefixMax G (r + 1) = compactPrefixMax (removePlayer c) r`!
          have hnotle : ¬ j ≤ r.val := by omega
          have hsub1 : j - 1 = r.val := heq
          simp only [hnotle, ↓reduceIte, hsub1]
          by_cases hr0 : r.val = 0
          · have hnotpos : ¬ (0 < r.val ∧ r.val ≤ n) := by omega
            simp only [hnotpos, ↓reduceDIte]
            have hfn : ∀ x : ∀ i, G.S i,
                compactContextValAux G (insPerm c r τ) 0 (n - r.val) (by omega) x = 0 := fun x => by
              have h := (compactContextValAux_removeNull G c hnull r τ (n - r.val) (by omega) 0
                (by omega) x).2.1 (by omega)
              rw [h]; split_ifs <;> first | rfl | omega
            simp_rw [hfn, cMax_const]
          · have hcondR : 0 < r.val ∧ r.val ≤ n := ⟨by omega, by omega⟩
            simp only [hcondR, and_self, ↓reduceDIte]
            by_cases hrlt : r.val < n
            · have hfn : ∀ x : ∀ i, G.S i,
                  compactContextValAux G (insPerm c r τ) 0 (n - r.val) (by omega) x =
                  compactContextValAux (G.removePlayer c) τ 0 (n - 1 - r.val) (by omega)
                      (c.removeNth x) -
                    compactContextValAux (G.removePlayer c) τ r.val (n - 1 - r.val) (by omega)
                      (c.removeNth x) := fun x => by
                have h := (compactContextValAux_removeNull G c hnull r τ (n - r.val) (by omega) 0
                  (by omega) x).2.1 (by omega)
                have h0ne : (0 : ℕ) ≠ r.val := by omega
                simp only [hrlt, ↓reduceDIte, h0ne, ↓reduceIte] at h
                exact h
              simp_rw [hfn]
              rw [cMax_comp_surj
                (fun y : ∀ i, (G.removePlayer c).S i =>
                  compactContextValAux (G.removePlayer c) τ 0 (n - 1 - r.val) (by omega) y -
                  compactContextValAux (G.removePlayer c) τ r.val (n - 1 - r.val) (by omega) y)
                (removeNth_surjective G c)]
              -- Now show `cMax_y (V_{y, 0:r} - V_{y, r:r}) = cMax_y V_{y, 0:(r-1)}`!
              let rprev : Fin n := ⟨r.val - 1, by omega⟩
              have hunfold : ∀ y : ∀ i, (G.removePlayer c).S i,
                  compactContextValAux (G.removePlayer c) τ 0 (n - 1 - (r.val - 1)) (by omega) y =
                  cMax (fun v : (G.removePlayer c).S (τ rprev) =>
                    compactContextValAux (G.removePlayer c) τ 0 (n - 1 - r.val) (by omega)
                        (Function.update y (τ rprev) v) -
                    compactContextValAux (G.removePlayer c) τ r.val (n - 1 - r.val) (by omega)
                        (Function.update y (τ rprev) v)) := by
                intro y
                have hstep : compactContextValAux (G.removePlayer c) τ 0
                    (n - 1 - (r.val - 1)) (by omega) y =
                    compactContextValAux (G.removePlayer c) τ 0
                    ((n - 1 - r.val) + 1) (by omega) y := by congr 1; omega
                rw [hstep]
                conv_lhs => unfold compactContextValAux
                have hidx : (⟨n - 1 - (n - 1 - r.val + 1), by omega⟩ : Fin n) = rprev :=
                  Fin.ext (by dsimp [rprev]; omega)
                have hrr : n - 1 - (n - 1 - r.val) = r.val := by omega
                simp only [hrr]
                exact congrArg (fun idx : Fin n =>
                  cMax (fun v : (G.removePlayer c).S (τ idx) =>
                    compactContextValAux (G.removePlayer c) τ 0 (n - 1 - r.val) (by omega)
                        (Function.update y (τ idx) v) -
                    compactContextValAux (G.removePlayer c) τ r.val (n - 1 - r.val) (by omega)
                        (Function.update y (τ idx) v))) hidx
              have hcont_diff : Continuous (fun y : ∀ i, (G.removePlayer c).S i =>
                  compactContextValAux (G.removePlayer c) τ 0 (n - 1 - r.val) (by omega) y -
                  compactContextValAux (G.removePlayer c) τ r.val (n - 1 - r.val) (by omega) y) :=
                (continuous_compactContextValAux (G.removePlayer c) τ _ _ 0).sub
                (continuous_compactContextValAux (G.removePlayer c) τ _ _ r.val)
              have hcont_prev := continuous_compactContextValAux (G.removePlayer c) τ
                (n - 1 - (r.val - 1)) (by omega) 0
              apply le_antisymm
              · refine (cMax_le_iff hcont_diff).mpr fun y => ?_
                have hself : Function.update y (τ rprev) (y (τ rprev)) = y :=
                  Function.update_eq_self _ _
                have hcont_v : Continuous (fun v : (G.removePlayer c).S (τ rprev) =>
                    compactContextValAux (G.removePlayer c) τ 0 (n - 1 - r.val) (by omega)
                        (Function.update y (τ rprev) v) -
                    compactContextValAux (G.removePlayer c) τ r.val (n - 1 - r.val) (by omega)
                        (Function.update y (τ rprev) v)) :=
                  hcont_diff.comp (continuous_update_right y (τ rprev))
                have hle_v := le_cMax hcont_v (y (τ rprev))
                rw [hself] at hle_v
                rw [← hunfold y] at hle_v
                exact le_trans hle_v (le_cMax hcont_prev y)
              · refine (cMax_le_iff hcont_prev).mpr fun y => ?_
                rw [hunfold y]
                have hcont_v : Continuous (fun v : (G.removePlayer c).S (τ rprev) =>
                    compactContextValAux (G.removePlayer c) τ 0 (n - 1 - r.val) (by omega)
                        (Function.update y (τ rprev) v) -
                    compactContextValAux (G.removePlayer c) τ r.val (n - 1 - r.val) (by omega)
                        (Function.update y (τ rprev) v)) :=
                  hcont_diff.comp (continuous_update_right y (τ rprev))
                exact (cMax_le_iff hcont_v).mpr fun v =>
                  le_cMax hcont_diff (Function.update y (τ rprev) v)
            · -- `r.val = n` (null player is last, and `n > 0`):
              have hrn : r.val = n := by omega
              have hfn : ∀ x : ∀ i, G.S i,
                  compactContextValAux G (insPerm c r τ) 0 (n - r.val) (by omega) x =
                  ∑ k ∈ Finset.univ.filter (fun k : Fin n => 0 ≤ k.val),
                    (G.removePlayer c).U (c.removeNth x) (τ k) := fun x => by
                have h := (compactContextValAux_removeNull G c hnull r τ (n - r.val) (by omega) 0
                  (by omega) x).2.1 (by omega)
                have h0ne : (0 : ℕ) ≠ n := by omega
                simp only [hrlt, ↓reduceDIte, h0ne, ↓reduceIte] at h
                exact h
              simp_rw [hfn]
              rw [cMax_comp_surj
                (fun y : ∀ i, (G.removePlayer c).S i =>
                  ∑ k ∈ Finset.univ.filter (fun k : Fin n => 0 ≤ k.val),
                    (G.removePlayer c).U y (τ k))
                (removeNth_surjective G c)]
              have htop := compactPrefixMax_top (G.removePlayer c) τ (by omega)
              have hcond_n : 0 < n ∧ n ≤ n := ⟨by omega, le_rfl⟩
              simp only [compactPrefixMax, hcond_n, and_self, ↓reduceDIte,
                compactContextVal] at htop
              have hcast : compactContextValAux (G.removePlayer c) τ 0
                  (n - 1 - (r.val - 1)) (by omega) =
                  compactContextValAux (G.removePlayer c) τ 0 (n - 1 - (n - 1)) (by omega) := by
                congr 1; omega
              rw [hcast, htop]
              congr 1; funext y
              have hfilt : Finset.univ.filter (fun k : Fin n => 0 ≤ k.val) = Finset.univ := by
                ext k; simp
              rw [hfilt]
              exact Equiv.sum_comp τ (fun i => (G.removePlayer c).U y i)
        · -- `j - 1 > r.val`:
          have hnotle : ¬ j ≤ r.val := by omega
          have hcondR : 0 < j - 1 ∧ j - 1 ≤ n := ⟨by omega, by omega⟩
          simp only [hnotle, ↓reduceIte, hcondR, and_self, ↓reduceDIte]
          have hfn : ∀ x : ∀ i, G.S i,
              compactContextValAux G (insPerm c r τ) 0 (n - (j - 1)) (by omega) x =
              compactContextValAux (G.removePlayer c) τ 0 (n - 1 - (j - 1 - 1)) (by omega)
                (c.removeNth x) := fun x => by
            have h := (compactContextValAux_removeNull G c hnull r τ (n - (j - 1)) (by omega) 0
              (by omega) x).1 (by omega)
            simp only [Nat.zero_le, ↓reduceIte] at h
            have hsub : n - (j - 1) = n - 1 - (j - 1 - 1) := by omega
            simpa [hsub] using h
          simp_rw [hfn]
          exact cMax_comp_surj _ (removeNth_surjective G c)
  unfold compactInitVal
  rw [hpm ((r.succAbove k).val + 1) (by omega), hpm (r.succAbove k).val (by omega)]
  rw [val_succAbove_eq]
  split_ifs <;> try omega
  · rfl
  · rfl

/-- **Proposition 10 (Part 2 — Full Null-Player Removal Invariance, Post 4 line 674)**:
Removing a 1-strategy null player `c` (`Subsingleton (G.S c)` and `∀ x, G.U x c = 0`) leaves
every other player's ROSE value identically unchanged! -/
theorem compactRoseVal_removeNull (G : CompactGame (n + 1)) (c : Fin (n + 1))
    [Subsingleton (G.S c)] (hnull : ∀ x, G.U x c = 0) (j : Fin n) :
    compactRoseVal G (c.succAbove j) = compactRoseVal (G.removePlayer c) j := by
  unfold compactRoseVal
  have hsum : ∑ σ : Equiv.Perm (Fin (n + 1)),
        compactInitVal G σ (σ.symm (c.succAbove j)) =
      ∑ p : Fin (n + 1) × Equiv.Perm (Fin n),
        compactInitVal G (insPerm c p.1 p.2)
          ((insPerm c p.1 p.2).symm (c.succAbove j)) := by
    exact (Fintype.sum_bijective
      (fun p : Fin (n + 1) × Equiv.Perm (Fin n) => insPerm c p.1 p.2)
      (insPerm_bijective c) _ _ (fun _ => rfl)).symm
  rw [hsum, Fintype.sum_prod_type]
  have hinner : ∀ r : Fin (n + 1),
      ∑ τ : Equiv.Perm (Fin n),
        compactInitVal G (insPerm c r τ) ((insPerm c r τ).symm (c.succAbove j)) =
      ∑ τ : Equiv.Perm (Fin n), compactInitVal (G.removePlayer c) τ (τ.symm j) := fun r => by
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [insPerm_symm_succAbove, compactInitVal_removeNull G c hnull r τ (τ.symm j)]
  rw [Finset.sum_congr rfl fun r _ => hinner r, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  rw [Nat.factorial_succ, Nat.cast_mul]
  have hne : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  rw [mul_div_mul_left _ _ hne]

/-! #### Proposition 3: Linearity & Shift-Invariance (Post 4, lines 610–612) -/

/-- Positive scaling of a compact game `d • G` (`d ≥ 0`). -/
def CompactGame.scale (d : ℝ) (G : CompactGame n) : CompactGame n where
  S := G.S
  U x i := d * G.U x i
  continuousU i := continuous_const.mul (G.continuousU i)

/-- Parallel sum of two compact games `G ⊕ H` played simultaneously on product strategy spaces. -/
def CompactGame.parallelAdd (G H : CompactGame n) : CompactGame n where
  S i := G.S i × H.S i
  U x i := G.U (fun j => (x j).1) i + H.U (fun j => (x j).2) i
  continuousU i :=
    ((G.continuousU i).comp (continuous_pi fun j => continuous_fst.comp (continuous_apply j))).add
    ((H.continuousU i).comp (continuous_pi fun j => continuous_snd.comp (continuous_apply j)))

/-- Constant shift of a compact game: `U x i ↦ U x i + c i`. -/
def CompactGame.shift (c : Fin n → ℝ) (G : CompactGame n) : CompactGame n where
  S := G.S
  U x i := G.U x i + c i
  continuousU i := (G.continuousU i).add continuous_const

theorem compactContextValAux_scale (G : CompactGame n) (σ : Equiv.Perm (Fin n))
    {d : ℝ} (hd : 0 ≤ d) :
    ∀ (r : ℕ) (hr : r < n) (a : ℕ) (x : ∀ i, G.S i),
      compactContextValAux (G.scale d) σ a r hr x = d * compactContextValAux G σ a r hr x
  | 0, hr, a, x => by
    unfold compactContextValAux
    have hfun :
        (fun v : G.S (σ ⟨n - 1, by omega⟩) =>
          ∑ k ∈ Finset.univ.filter (fun k : Fin n => a ≤ k.val),
            (G.scale d).U (Function.update x (σ ⟨n - 1, by omega⟩) v) (σ k)) =
        (fun v : G.S (σ ⟨n - 1, by omega⟩) =>
          d * ∑ k ∈ Finset.univ.filter (fun k : Fin n => a ≤ k.val),
            G.U (Function.update x (σ ⟨n - 1, by omega⟩) v) (σ k)) := by
      funext v; simp only [CompactGame.scale, Finset.mul_sum]
    have hcont : Continuous (fun v : G.S (σ ⟨n - 1, by omega⟩) =>
        ∑ k ∈ Finset.univ.filter (fun k : Fin n => a ≤ k.val),
          G.U (Function.update x (σ ⟨n - 1, by omega⟩) v) (σ k)) :=
      continuous_finsetSum _ fun k _ => (G.continuousU _).comp (continuous_update_right x _)
    change cMax (fun v : G.S (σ ⟨n - 1, by omega⟩) =>
        ∑ k ∈ Finset.univ.filter (fun k : Fin n => a ≤ k.val),
          (G.scale d).U (Function.update x (σ ⟨n - 1, by omega⟩) v) (σ k)) = _
    rw [hfun]
    exact cMax_mul_nonneg hcont hd
  | r + 1, hr, a, x => by
    unfold compactContextValAux
    have hfun :
        (fun v : G.S (σ ⟨n - 1 - (r + 1), by omega⟩) =>
          compactContextValAux (G.scale d) σ a r (by omega)
              (Function.update x (σ ⟨n - 1 - (r + 1), by omega⟩) v) -
          compactContextValAux (G.scale d) σ (n - 1 - r) r (by omega)
              (Function.update x (σ ⟨n - 1 - (r + 1), by omega⟩) v)) =
        (fun v : G.S (σ ⟨n - 1 - (r + 1), by omega⟩) =>
          d * (compactContextValAux G σ a r (by omega)
              (Function.update x (σ ⟨n - 1 - (r + 1), by omega⟩) v) -
            compactContextValAux G σ (n - 1 - r) r (by omega)
              (Function.update x (σ ⟨n - 1 - (r + 1), by omega⟩) v))) := by
      funext v
      have h1 : compactContextValAux (G.scale d) σ a r (by omega)
          (Function.update x (σ ⟨n - 1 - (r + 1), by omega⟩) v) =
          d * compactContextValAux G σ a r (by omega)
            (Function.update x (σ ⟨n - 1 - (r + 1), by omega⟩) v) :=
        compactContextValAux_scale G σ hd r (by omega) a
          (Function.update x (σ ⟨n - 1 - (r + 1), by omega⟩) v)
      have h2 : compactContextValAux (G.scale d) σ (n - 1 - r) r (by omega)
          (Function.update x (σ ⟨n - 1 - (r + 1), by omega⟩) v) =
          d * compactContextValAux G σ (n - 1 - r) r (by omega)
            (Function.update x (σ ⟨n - 1 - (r + 1), by omega⟩) v) :=
        compactContextValAux_scale G σ hd r (by omega) (n - 1 - r)
          (Function.update x (σ ⟨n - 1 - (r + 1), by omega⟩) v)
      rw [h1, h2]
      ring
    have hcont : Continuous (fun v : G.S (σ ⟨n - 1 - (r + 1), by omega⟩) =>
        compactContextValAux G σ a r (by omega)
            (Function.update x (σ ⟨n - 1 - (r + 1), by omega⟩) v) -
        compactContextValAux G σ (n - 1 - r) r (by omega)
            (Function.update x (σ ⟨n - 1 - (r + 1), by omega⟩) v)) :=
      ((continuous_compactContextValAux G σ r (by omega) a).comp
        (continuous_update_right x _)).sub
      ((continuous_compactContextValAux G σ r (by omega) (n - 1 - r)).comp
        (continuous_update_right x _))
    change cMax (fun v : G.S (σ ⟨n - 1 - (r + 1), by omega⟩) =>
        compactContextValAux (G.scale d) σ a r (by omega)
            (Function.update x (σ ⟨n - 1 - (r + 1), by omega⟩) v) -
        compactContextValAux (G.scale d) σ (n - 1 - r) r (by omega)
            (Function.update x (σ ⟨n - 1 - (r + 1), by omega⟩) v)) = _
    rw [hfun]
    exact cMax_mul_nonneg hcont hd

theorem compactInitVal_scale (G : CompactGame n) (σ : Equiv.Perm (Fin n)) (b : Fin n)
    {d : ℝ} (hd : 0 ≤ d) :
    compactInitVal (G.scale d) σ b = d * compactInitVal G σ b := by
  have hpm : ∀ k, compactPrefixMax (G.scale d) σ k = d * compactPrefixMax G σ k := fun k => by
    unfold compactPrefixMax
    split_ifs
    · unfold compactContextVal
      have hfun :
          (fun x : ∀ i, G.S i =>
            compactContextValAux (G.scale d) σ 0 (n - 1 - (k - 1)) (by omega) x) =
          (fun x : ∀ i, G.S i =>
            d * compactContextValAux G σ 0 (n - 1 - (k - 1)) (by omega) x) :=
        funext fun x => compactContextValAux_scale G σ hd _ _ _ x
      change cMax (fun x : ∀ i, G.S i =>
        compactContextValAux (G.scale d) σ 0 (n - 1 - (k - 1)) (by omega) x) = _
      rw [hfun]
      exact cMax_mul_nonneg (continuous_compactContextValAux G σ _ _ 0) hd
    · ring
  unfold compactInitVal
  rw [hpm, hpm]; ring

theorem compactRoseVal_scale (G : CompactGame n) (i : Fin n) {d : ℝ} (hd : 0 ≤ d) :
    compactRoseVal (G.scale d) i = d * compactRoseVal G i := by
  unfold compactRoseVal
  simp_rw [compactInitVal_scale G _ _ hd, ← Finset.mul_sum, mul_div_assoc]

private theorem update_prod_fst' {α : Fin n → Type*} {β : Fin n → Type*}
    (x : ∀ i, α i × β i) (k : Fin n) (v : α k × β k) :
    (fun j => (Function.update x k v j).1) = Function.update (fun j => (x j).1) k v.1 := by
  funext j
  by_cases hj : j = k
  · subst hj; simp
  · simp [Function.update_of_ne hj]

private theorem update_prod_snd' {α : Fin n → Type*} {β : Fin n → Type*}
    (x : ∀ i, α i × β i) (k : Fin n) (v : α k × β k) :
    (fun j => (Function.update x k v j).2) = Function.update (fun j => (x j).2) k v.2 := by
  funext j
  by_cases hj : j = k
  · subst hj; simp
  · simp [Function.update_of_ne hj]

theorem compactContextValAux_parallelAdd (G H : CompactGame n) (σ : Equiv.Perm (Fin n)) :
    ∀ (r : ℕ) (hr : r < n) (a : ℕ) (x : ∀ i, (G.parallelAdd H).S i),
      compactContextValAux (G.parallelAdd H) σ a r hr x =
      compactContextValAux G σ a r hr (fun j => (x j).1) +
      compactContextValAux H σ a r hr (fun j => (x j).2)
  | 0, hr, a, x => by
    unfold compactContextValAux
    have hfun :
        (fun v : G.S (σ ⟨n - 1, by omega⟩) × H.S (σ ⟨n - 1, by omega⟩) =>
          ∑ k ∈ Finset.univ.filter (fun k : Fin n => a ≤ k.val),
            (G.parallelAdd H).U (Function.update x (σ ⟨n - 1, by omega⟩) v) (σ k)) =
        (fun v : G.S (σ ⟨n - 1, by omega⟩) × H.S (σ ⟨n - 1, by omega⟩) =>
          (∑ k ∈ Finset.univ.filter (fun k : Fin n => a ≤ k.val),
            G.U (Function.update (fun j => (x j).1) (σ ⟨n - 1, by omega⟩) v.1) (σ k)) +
          (∑ k ∈ Finset.univ.filter (fun k : Fin n => a ≤ k.val),
            H.U (Function.update (fun j => (x j).2) (σ ⟨n - 1, by omega⟩) v.2) (σ k))) := by
      funext v
      simp only [CompactGame.parallelAdd, Finset.sum_add_distrib]
      rw [update_prod_fst' (α := G.S) (β := H.S) x _ v,
        update_prod_snd' (α := G.S) (β := H.S) x _ v]
    have hcontG : Continuous (fun v₁ : G.S (σ ⟨n - 1, by omega⟩) =>
        ∑ k ∈ Finset.univ.filter (fun k : Fin n => a ≤ k.val),
          G.U (Function.update (fun j => (x j).1) (σ ⟨n - 1, by omega⟩) v₁) (σ k)) :=
      continuous_finsetSum _ fun k _ => (G.continuousU _).comp (continuous_update_right _ _)
    have hcontH : Continuous (fun v₂ : H.S (σ ⟨n - 1, by omega⟩) =>
        ∑ k ∈ Finset.univ.filter (fun k : Fin n => a ≤ k.val),
          H.U (Function.update (fun j => (x j).2) (σ ⟨n - 1, by omega⟩) v₂) (σ k)) :=
      continuous_finsetSum _ fun k _ => (H.continuousU _).comp (continuous_update_right _ _)
    change cMax (fun v : G.S (σ ⟨n - 1, by omega⟩) × H.S (σ ⟨n - 1, by omega⟩) =>
        ∑ k ∈ Finset.univ.filter (fun k : Fin n => a ≤ k.val),
          (G.parallelAdd H).U (Function.update x (σ ⟨n - 1, by omega⟩) v) (σ k)) = _
    rw [hfun]
    exact cMax_prod_add hcontG hcontH
  | r + 1, hr, a, x => by
    unfold compactContextValAux
    have hfun :
        (fun v : G.S (σ ⟨n - 1 - (r + 1), by omega⟩) × H.S (σ ⟨n - 1 - (r + 1), by omega⟩) =>
          compactContextValAux (G.parallelAdd H) σ a r (by omega)
              (Function.update x (σ ⟨n - 1 - (r + 1), by omega⟩) v) -
          compactContextValAux (G.parallelAdd H) σ (n - 1 - r) r (by omega)
              (Function.update x (σ ⟨n - 1 - (r + 1), by omega⟩) v)) =
        (fun v : G.S (σ ⟨n - 1 - (r + 1), by omega⟩) × H.S (σ ⟨n - 1 - (r + 1), by omega⟩) =>
          (compactContextValAux G σ a r (by omega)
              (Function.update (fun j => (x j).1) (σ ⟨n - 1 - (r + 1), by omega⟩) v.1) -
           compactContextValAux G σ (n - 1 - r) r (by omega)
              (Function.update (fun j => (x j).1) (σ ⟨n - 1 - (r + 1), by omega⟩) v.1)) +
          (compactContextValAux H σ a r (by omega)
              (Function.update (fun j => (x j).2) (σ ⟨n - 1 - (r + 1), by omega⟩) v.2) -
           compactContextValAux H σ (n - 1 - r) r (by omega)
              (Function.update (fun j => (x j).2) (σ ⟨n - 1 - (r + 1), by omega⟩) v.2))) := by
      funext v
      have h1 := compactContextValAux_parallelAdd G H σ r (by omega) a
        (Function.update x (σ ⟨n - 1 - (r + 1), by omega⟩) v)
      have h2 := compactContextValAux_parallelAdd G H σ r (by omega) (n - 1 - r)
        (Function.update x (σ ⟨n - 1 - (r + 1), by omega⟩) v)
      have hfst : (fun j => (Function.update x (σ ⟨n - 1 - (r + 1), by omega⟩) v j).1) =
          Function.update (fun j => (x j).1) (σ ⟨n - 1 - (r + 1), by omega⟩) v.1 :=
        update_prod_fst' (α := G.S) (β := H.S) x _ v
      have hsnd : (fun j => (Function.update x (σ ⟨n - 1 - (r + 1), by omega⟩) v j).2) =
          Function.update (fun j => (x j).2) (σ ⟨n - 1 - (r + 1), by omega⟩) v.2 :=
        update_prod_snd' (α := G.S) (β := H.S) x _ v
      rw [h1, h2, hfst, hsnd]
      ring
    have hcontG : Continuous (fun v₁ : G.S (σ ⟨n - 1 - (r + 1), by omega⟩) =>
        compactContextValAux G σ a r (by omega)
            (Function.update (fun j => (x j).1) (σ ⟨n - 1 - (r + 1), by omega⟩) v₁) -
        compactContextValAux G σ (n - 1 - r) r (by omega)
            (Function.update (fun j => (x j).1) (σ ⟨n - 1 - (r + 1), by omega⟩) v₁)) :=
      ((continuous_compactContextValAux G σ r (by omega) a).comp
        (continuous_update_right _ _)).sub
      ((continuous_compactContextValAux G σ r (by omega) (n - 1 - r)).comp
        (continuous_update_right _ _))
    have hcontH : Continuous (fun v₂ : H.S (σ ⟨n - 1 - (r + 1), by omega⟩) =>
        compactContextValAux H σ a r (by omega)
            (Function.update (fun j => (x j).2) (σ ⟨n - 1 - (r + 1), by omega⟩) v₂) -
        compactContextValAux H σ (n - 1 - r) r (by omega)
            (Function.update (fun j => (x j).2) (σ ⟨n - 1 - (r + 1), by omega⟩) v₂)) :=
      ((continuous_compactContextValAux H σ r (by omega) a).comp
        (continuous_update_right _ _)).sub
      ((continuous_compactContextValAux H σ r (by omega) (n - 1 - r)).comp
        (continuous_update_right _ _))
    change cMax (fun v : G.S (σ ⟨n - 1 - (r + 1), by omega⟩) ×
        H.S (σ ⟨n - 1 - (r + 1), by omega⟩) =>
        compactContextValAux (G.parallelAdd H) σ a r (by omega)
            (Function.update x (σ ⟨n - 1 - (r + 1), by omega⟩) v) -
        compactContextValAux (G.parallelAdd H) σ (n - 1 - r) r (by omega)
            (Function.update x (σ ⟨n - 1 - (r + 1), by omega⟩) v)) = _
    rw [hfun]
    exact cMax_prod_add hcontG hcontH

theorem compactInitVal_parallelAdd (G H : CompactGame n) (σ : Equiv.Perm (Fin n)) (b : Fin n) :
    compactInitVal (G.parallelAdd H) σ b = compactInitVal G σ b + compactInitVal H σ b := by
  have hpm : ∀ k, compactPrefixMax (G.parallelAdd H) σ k =
      compactPrefixMax G σ k + compactPrefixMax H σ k := fun k => by
    unfold compactPrefixMax
    split_ifs
    · unfold compactContextVal
      have hfun :
          (fun x : ∀ i, G.S i × H.S i =>
            compactContextValAux (G.parallelAdd H) σ 0 (n - 1 - (k - 1)) (by omega) x) =
          (fun x : ∀ i, G.S i × H.S i =>
            compactContextValAux G σ 0 (n - 1 - (k - 1)) (by omega) (fun j => (x j).1) +
            compactContextValAux H σ 0 (n - 1 - (k - 1)) (by omega) (fun j => (x j).2)) :=
        funext fun x => compactContextValAux_parallelAdd G H σ _ _ _ x
      have hcontG := continuous_compactContextValAux G σ (n - 1 - (k - 1)) (by omega) 0
      have hcontH := continuous_compactContextValAux H σ (n - 1 - (k - 1)) (by omega) 0
      have hcontGH : Continuous (fun x : ∀ i, G.S i × H.S i =>
          compactContextValAux G σ 0 (n - 1 - (k - 1)) (by omega) (fun j => (x j).1) +
          compactContextValAux H σ 0 (n - 1 - (k - 1)) (by omega) (fun j => (x j).2)) :=
        (hcontG.comp (continuous_pi fun j => continuous_fst.comp (continuous_apply j))).add
        (hcontH.comp (continuous_pi fun j => continuous_snd.comp (continuous_apply j)))
      change cMax (fun x : ∀ i, G.S i × H.S i =>
        compactContextValAux (G.parallelAdd H) σ 0 (n - 1 - (k - 1)) (by omega) x) = _
      rw [hfun]
      apply le_antisymm
      · exact (cMax_le_iff hcontGH).mpr fun x =>
          add_le_add (le_cMax hcontG (fun j => (x j).1)) (le_cMax hcontH (fun j => (x j).2))
      · rcases cMax_exists hcontG with ⟨xG, hxG⟩
        rcases cMax_exists hcontH with ⟨xH, hxH⟩
        rw [hxG, hxH]
        exact le_cMax hcontGH (fun j => (xG j, xH j))
    · ring
  unfold compactInitVal
  rw [hpm, hpm]; ring

theorem compactRoseVal_parallelAdd (G H : CompactGame n) (i : Fin n) :
    compactRoseVal (G.parallelAdd H) i = compactRoseVal G i + compactRoseVal H i := by
  unfold compactRoseVal
  simp_rw [compactInitVal_parallelAdd, Finset.sum_add_distrib, add_div]

theorem compactRoseVal_linear (G H : CompactGame n) (i : Fin n)
    {d e : ℝ} (hd : 0 ≤ d) (he : 0 ≤ e) :
    compactRoseVal ((G.scale d).parallelAdd (H.scale e)) i =
      d * compactRoseVal G i + e * compactRoseVal H i := by
  rw [compactRoseVal_parallelAdd, compactRoseVal_scale G i hd, compactRoseVal_scale H i he]

theorem compactContextValAux_shift (G : CompactGame n) (c : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) :
    ∀ (r : ℕ) (hr : r < n) (a : ℕ), a ≤ n - 1 - r → ∀ (x : ∀ i, G.S i),
      compactContextValAux (G.shift c) σ a r hr x =
      compactContextValAux G σ a r hr x +
        ∑ k ∈ Finset.univ.filter (fun k : Fin n => a ≤ k.val ∧ k.val ≤ n - 1 - r), c (σ k)
  | 0, hr, a, _ha, x => by
    unfold compactContextValAux
    have hfilt : Finset.univ.filter (fun k : Fin n => a ≤ k.val ∧ k.val ≤ n - 1 - 0) =
        Finset.univ.filter (fun k : Fin n => a ≤ k.val) := by
      ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
    rw [hfilt]
    have hfun :
        (fun v : G.S (σ ⟨n - 1, by omega⟩) =>
          ∑ k ∈ Finset.univ.filter (fun k : Fin n => a ≤ k.val),
            (G.shift c).U (Function.update x (σ ⟨n - 1, by omega⟩) v) (σ k)) =
        (fun v : G.S (σ ⟨n - 1, by omega⟩) =>
          (∑ k ∈ Finset.univ.filter (fun k : Fin n => a ≤ k.val),
            G.U (Function.update x (σ ⟨n - 1, by omega⟩) v) (σ k)) +
          ∑ k ∈ Finset.univ.filter (fun k : Fin n => a ≤ k.val), c (σ k)) := by
      funext v; simp only [CompactGame.shift, Finset.sum_add_distrib]
    have hcont : Continuous (fun v : G.S (σ ⟨n - 1, by omega⟩) =>
        ∑ k ∈ Finset.univ.filter (fun k : Fin n => a ≤ k.val),
          G.U (Function.update x (σ ⟨n - 1, by omega⟩) v) (σ k)) :=
      continuous_finsetSum _ fun k _ => (G.continuousU _).comp (continuous_update_right x _)
    change cMax (fun v : G.S (σ ⟨n - 1, by omega⟩) =>
        ∑ k ∈ Finset.univ.filter (fun k : Fin n => a ≤ k.val),
          (G.shift c).U (Function.update x (σ ⟨n - 1, by omega⟩) v) (σ k)) = _
    rw [hfun]
    exact cMax_add_const hcont _
  | r + 1, hr, a, ha, x => by
    unfold compactContextValAux
    have hdiff :
        (∑ k ∈ Finset.univ.filter (fun k : Fin n => a ≤ k.val ∧ k.val ≤ n - 1 - r), c (σ k)) -
        (∑ k ∈ Finset.univ.filter (fun k : Fin n => n - 1 - r ≤ k.val ∧ k.val ≤ n - 1 - r),
          c (σ k)) =
        ∑ k ∈ Finset.univ.filter (fun k : Fin n => a ≤ k.val ∧ k.val ≤ n - 1 - (r + 1)),
          c (σ k) := by
      have hsing : Finset.univ.filter (fun k : Fin n => n - 1 - r ≤ k.val ∧ k.val ≤ n - 1 - r) =
          {⟨n - 1 - r, by omega⟩} := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff]
        omega
      have hmem : (⟨n - 1 - r, by omega⟩ : Fin n) ∈
          Finset.univ.filter (fun k : Fin n => a ≤ k.val ∧ k.val ≤ n - 1 - r) := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
      rw [hsing, Finset.sum_singleton, ← Finset.add_sum_erase _ _ hmem]
      have herase :
          (Finset.univ.filter (fun k : Fin n => a ≤ k.val ∧ k.val ≤ n - 1 - r)).erase
            ⟨n - 1 - r, by omega⟩ =
          Finset.univ.filter (fun k : Fin n => a ≤ k.val ∧ k.val ≤ n - 1 - (r + 1)) := by
        ext k
        simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and, ne_eq,
          Fin.ext_iff]
        omega
      rw [herase]; ring
    have hfun :
        (fun v : G.S (σ ⟨n - 1 - (r + 1), by omega⟩) =>
          compactContextValAux (G.shift c) σ a r (by omega)
              (Function.update x (σ ⟨n - 1 - (r + 1), by omega⟩) v) -
          compactContextValAux (G.shift c) σ (n - 1 - r) r (by omega)
              (Function.update x (σ ⟨n - 1 - (r + 1), by omega⟩) v)) =
        (fun v : G.S (σ ⟨n - 1 - (r + 1), by omega⟩) =>
          (compactContextValAux G σ a r (by omega)
              (Function.update x (σ ⟨n - 1 - (r + 1), by omega⟩) v) -
           compactContextValAux G σ (n - 1 - r) r (by omega)
              (Function.update x (σ ⟨n - 1 - (r + 1), by omega⟩) v)) +
          ∑ k ∈ Finset.univ.filter (fun k : Fin n => a ≤ k.val ∧ k.val ≤ n - 1 - (r + 1)),
            c (σ k)) := by
      funext v
      have h1 : compactContextValAux (G.shift c) σ a r (by omega)
          (Function.update x (σ ⟨n - 1 - (r + 1), by omega⟩) v) =
          compactContextValAux G σ a r (by omega)
            (Function.update x (σ ⟨n - 1 - (r + 1), by omega⟩) v) +
            ∑ k ∈ Finset.univ.filter (fun k : Fin n => a ≤ k.val ∧ k.val ≤ n - 1 - r), c (σ k) :=
        compactContextValAux_shift G c σ r (by omega) a (by omega)
          (Function.update x (σ ⟨n - 1 - (r + 1), by omega⟩) v)
      have h2 : compactContextValAux (G.shift c) σ (n - 1 - r) r (by omega)
          (Function.update x (σ ⟨n - 1 - (r + 1), by omega⟩) v) =
          compactContextValAux G σ (n - 1 - r) r (by omega)
            (Function.update x (σ ⟨n - 1 - (r + 1), by omega⟩) v) +
            ∑ k ∈ Finset.univ.filter (fun k : Fin n => n - 1 - r ≤ k.val ∧ k.val ≤ n - 1 - r),
              c (σ k) :=
        compactContextValAux_shift G c σ r (by omega) (n - 1 - r) (by omega)
          (Function.update x (σ ⟨n - 1 - (r + 1), by omega⟩) v)
      rw [h1, h2]; linarith
    have hcont : Continuous (fun v : G.S (σ ⟨n - 1 - (r + 1), by omega⟩) =>
        compactContextValAux G σ a r (by omega)
            (Function.update x (σ ⟨n - 1 - (r + 1), by omega⟩) v) -
        compactContextValAux G σ (n - 1 - r) r (by omega)
            (Function.update x (σ ⟨n - 1 - (r + 1), by omega⟩) v)) :=
      ((continuous_compactContextValAux G σ r (by omega) a).comp
        (continuous_update_right x _)).sub
      ((continuous_compactContextValAux G σ r (by omega) (n - 1 - r)).comp
        (continuous_update_right x _))
    change cMax (fun v : G.S (σ ⟨n - 1 - (r + 1), by omega⟩) =>
        compactContextValAux (G.shift c) σ a r (by omega)
            (Function.update x (σ ⟨n - 1 - (r + 1), by omega⟩) v) -
        compactContextValAux (G.shift c) σ (n - 1 - r) r (by omega)
            (Function.update x (σ ⟨n - 1 - (r + 1), by omega⟩) v)) = _
    rw [hfun]
    exact cMax_add_const hcont _

theorem compactInitVal_shift (G : CompactGame n) (c : Fin n → ℝ)
    (σ : Equiv.Perm (Fin n)) (b : Fin n) :
    compactInitVal (G.shift c) σ b = compactInitVal G σ b + c (σ b) := by
  have hpm : ∀ k, k ≤ n → compactPrefixMax (G.shift c) σ k =
      compactPrefixMax G σ k + ∑ j ∈ Finset.univ.filter (fun j : Fin n => j.val < k), c (σ j) := by
    intro k hk
    unfold compactPrefixMax
    split_ifs with hpos
    · unfold compactContextVal
      have hfun :
          (fun x : ∀ i, G.S i =>
            compactContextValAux (G.shift c) σ 0 (n - 1 - (k - 1)) (by omega) x) =
          (fun x : ∀ i, G.S i =>
            compactContextValAux G σ 0 (n - 1 - (k - 1)) (by omega) x +
              ∑ j ∈ Finset.univ.filter (fun j : Fin n => j.val < k), c (σ j)) := by
        funext x
        have h := compactContextValAux_shift G c σ (n - 1 - (k - 1)) (by omega) 0 (by omega) x
        have hfilt :
            Finset.univ.filter (fun j : Fin n => 0 ≤ j.val ∧ j.val ≤ n - 1 - (n - 1 - (k - 1))) =
            Finset.univ.filter (fun j : Fin n => j.val < k) := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
        rwa [hfilt] at h
      change cMax (fun x : ∀ i, G.S i =>
        compactContextValAux (G.shift c) σ 0 (n - 1 - (k - 1)) (by omega) x) = _
      rw [hfun]
      exact cMax_add_const (continuous_compactContextValAux G σ _ _ 0) _
    · have hk0 : k = 0 := by omega
      subst hk0; simp
  unfold compactInitVal
  rw [hpm (b.val + 1) (by omega), hpm b.val (by omega)]
  have hmem : b ∈ Finset.univ.filter (fun j : Fin n => j.val < b.val + 1) := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
  rw [← Finset.add_sum_erase _ _ hmem]
  have herase :
      (Finset.univ.filter (fun j : Fin n => j.val < b.val + 1)).erase b =
      Finset.univ.filter (fun j : Fin n => j.val < b.val) := by
    ext j; simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and, ne_eq,
      Fin.ext_iff]; omega
  rw [herase]; ring

theorem compactRoseVal_shift (G : CompactGame n) (c : Fin n → ℝ) (i : Fin n) :
    compactRoseVal (G.shift c) i = compactRoseVal G i + c i := by
  unfold compactRoseVal
  have hterm : ∀ σ : Equiv.Perm (Fin n),
      compactInitVal (G.shift c) σ (σ.symm i) = compactInitVal G σ (σ.symm i) + c i := fun σ => by
    have h := compactInitVal_shift G c σ (σ.symm i)
    simpa using h
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_perm,
    Fintype.card_fin, nsmul_eq_mul, add_div]
  have hne : ((n.factorial : ℕ) : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  rw [mul_div_cancel_left₀ _ hne]

/-! #### Proposition 5: Lipschitz Continuity (Post 4, lines 624–626) -/

theorem compactContextValAux_lipschitz
    (S : Fin n → Type*) [∀ i, TopologicalSpace (S i)] [∀ i, CompactSpace (S i)]
    [∀ i, Nonempty (S i)]
    (U₁ U₂ : (∀ i, S i) → Fin n → ℝ)
    (hU₁ : ∀ i, Continuous (fun x => U₁ x i))
    (hU₂ : ∀ i, Continuous (fun x => U₂ x i))
    (σ : Equiv.Perm (Fin n)) {ε : ℝ} (hε : 0 ≤ ε)
    (hdiff : ∀ (x : ∀ i, S i) (i : Fin n), |U₁ x i - U₂ x i| ≤ ε) :
    ∀ (r : ℕ) (hr : r < n) (a : ℕ) (x : ∀ i, S i),
      |compactContextValAux ⟨S, U₁, hU₁⟩ σ a r hr x -
       compactContextValAux ⟨S, U₂, hU₂⟩ σ a r hr x| ≤
        (2 : ℝ) ^ r * (n : ℝ) * ε := by
  intro r
  induction r with
  | zero =>
    intro hr a x
    unfold compactContextValAux
    have hc1 : Continuous (fun v : S (σ ⟨n - 1, by omega⟩) =>
        ∑ k ∈ Finset.univ.filter (fun k : Fin n => a ≤ k.val),
          U₁ (Function.update x (σ ⟨n - 1, by omega⟩) v) (σ k)) :=
      continuous_finsetSum _ fun k _ => (hU₁ _).comp (continuous_update_right x _)
    have hc2 : Continuous (fun v : S (σ ⟨n - 1, by omega⟩) =>
        ∑ k ∈ Finset.univ.filter (fun k : Fin n => a ≤ k.val),
          U₂ (Function.update x (σ ⟨n - 1, by omega⟩) v) (σ k)) :=
      continuous_finsetSum _ fun k _ => (hU₂ _).comp (continuous_update_right x _)
    refine abs_cMax_sub_le hc1 hc2 fun v => ?_
    rw [← Finset.sum_sub_distrib]
    have htri := Finset.abs_sum_le_sum_abs
      (fun k : Fin n => U₁ (Function.update x (σ ⟨n - 1, by omega⟩) v) (σ k) -
        U₂ (Function.update x (σ ⟨n - 1, by omega⟩) v) (σ k))
      (Finset.univ.filter (fun k : Fin n => a ≤ k.val))
    have hsum_le :
        ∑ k ∈ Finset.univ.filter (fun k : Fin n => a ≤ k.val),
          |U₁ (Function.update x (σ ⟨n - 1, by omega⟩) v) (σ k) -
           U₂ (Function.update x (σ ⟨n - 1, by omega⟩) v) (σ k)| ≤
        ∑ _k ∈ Finset.univ.filter (fun k : Fin n => a ≤ k.val), ε :=
      Finset.sum_le_sum fun k _ => hdiff _ _
    have hcard : ((Finset.univ.filter (fun k : Fin n => a ≤ k.val)).card : ℝ) ≤ (n : ℝ) := by
      have : (Finset.univ.filter (fun k : Fin n => a ≤ k.val)).card ≤ n :=
        le_trans (Finset.card_filter_le _ _) (by simp)
      exact_mod_cast this
    rw [Finset.sum_const, nsmul_eq_mul] at hsum_le
    calc
      |∑ k ∈ Finset.univ.filter (fun k : Fin n => a ≤ k.val), _|
          ≤ ((Finset.univ.filter (fun k : Fin n => a ≤ k.val)).card : ℝ) * ε :=
            le_trans htri hsum_le
      _ ≤ (n : ℝ) * ε := mul_le_mul_of_nonneg_right hcard hε
      _ = (2 : ℝ) ^ 0 * (n : ℝ) * ε := by ring
  | succ r ih =>
    intro hr a x
    unfold compactContextValAux
    have hc1 : Continuous (fun v : S (σ ⟨n - 1 - (r + 1), by omega⟩) =>
        compactContextValAux ⟨S, U₁, hU₁⟩ σ a r (by omega)
            (Function.update x (σ ⟨n - 1 - (r + 1), by omega⟩) v) -
        compactContextValAux ⟨S, U₁, hU₁⟩ σ (n - 1 - r) r (by omega)
            (Function.update x (σ ⟨n - 1 - (r + 1), by omega⟩) v)) :=
      ((continuous_compactContextValAux ⟨S, U₁, hU₁⟩ σ r (by omega) a).comp
        (continuous_update_right x _)).sub
      ((continuous_compactContextValAux ⟨S, U₁, hU₁⟩ σ r (by omega) (n - 1 - r)).comp
        (continuous_update_right x _))
    have hc2 : Continuous (fun v : S (σ ⟨n - 1 - (r + 1), by omega⟩) =>
        compactContextValAux ⟨S, U₂, hU₂⟩ σ a r (by omega)
            (Function.update x (σ ⟨n - 1 - (r + 1), by omega⟩) v) -
        compactContextValAux ⟨S, U₂, hU₂⟩ σ (n - 1 - r) r (by omega)
            (Function.update x (σ ⟨n - 1 - (r + 1), by omega⟩) v)) :=
      ((continuous_compactContextValAux ⟨S, U₂, hU₂⟩ σ r (by omega) a).comp
        (continuous_update_right x _)).sub
      ((continuous_compactContextValAux ⟨S, U₂, hU₂⟩ σ r (by omega) (n - 1 - r)).comp
        (continuous_update_right x _))
    refine abs_cMax_sub_le hc1 hc2 fun v => ?_
    set y := Function.update x (σ ⟨n - 1 - (r + 1), by omega⟩) v
    have h1 := ih (by omega) a y
    have h2 := ih (by omega) (n - 1 - r) y
    have hrearr :
        (compactContextValAux ⟨S, U₁, hU₁⟩ σ a r (by omega) y -
         compactContextValAux ⟨S, U₁, hU₁⟩ σ (n - 1 - r) r (by omega) y) -
        (compactContextValAux ⟨S, U₂, hU₂⟩ σ a r (by omega) y -
         compactContextValAux ⟨S, U₂, hU₂⟩ σ (n - 1 - r) r (by omega) y) =
        (compactContextValAux ⟨S, U₁, hU₁⟩ σ a r (by omega) y -
         compactContextValAux ⟨S, U₂, hU₂⟩ σ a r (by omega) y) -
        (compactContextValAux ⟨S, U₁, hU₁⟩ σ (n - 1 - r) r (by omega) y -
         compactContextValAux ⟨S, U₂, hU₂⟩ σ (n - 1 - r) r (by omega) y) := by ring
    rw [hrearr]
    have htri := abs_sub
      (compactContextValAux ⟨S, U₁, hU₁⟩ σ a r (by omega) y -
       compactContextValAux ⟨S, U₂, hU₂⟩ σ a r (by omega) y)
      (compactContextValAux ⟨S, U₁, hU₁⟩ σ (n - 1 - r) r (by omega) y -
       compactContextValAux ⟨S, U₂, hU₂⟩ σ (n - 1 - r) r (by omega) y)
    calc
      |_ - _| ≤ (2 : ℝ) ^ r * (n : ℝ) * ε + (2 : ℝ) ^ r * (n : ℝ) * ε := by linarith
      _ = (2 : ℝ) ^ (r + 1) * (n : ℝ) * ε := by rw [pow_succ]; ring

theorem compactInitVal_lipschitz
    (S : Fin n → Type*) [∀ i, TopologicalSpace (S i)] [∀ i, CompactSpace (S i)]
    [∀ i, Nonempty (S i)]
    (U₁ U₂ : (∀ i, S i) → Fin n → ℝ)
    (hU₁ : ∀ i, Continuous (fun x => U₁ x i))
    (hU₂ : ∀ i, Continuous (fun x => U₂ x i))
    (σ : Equiv.Perm (Fin n)) (b : Fin n) {ε : ℝ} (hε : 0 ≤ ε)
    (hdiff : ∀ (x : ∀ i, S i) (i : Fin n), |U₁ x i - U₂ x i| ≤ ε) :
    |compactInitVal ⟨S, U₁, hU₁⟩ σ b - compactInitVal ⟨S, U₂, hU₂⟩ σ b| ≤
      (2 : ℝ) ^ n * (n : ℝ) * ε := by
  have hpm : ∀ k,
      |compactPrefixMax ⟨S, U₁, hU₁⟩ σ k - compactPrefixMax ⟨S, U₂, hU₂⟩ σ k| ≤
      (2 : ℝ) ^ (n - 1) * (n : ℝ) * ε := by
    intro k
    unfold compactPrefixMax
    split_ifs with hk
    · refine abs_cMax_sub_le
        (continuous_compactContextVal ⟨S, U₁, hU₁⟩ σ 0 ⟨k - 1, by omega⟩)
        (continuous_compactContextVal ⟨S, U₂, hU₂⟩ σ 0 ⟨k - 1, by omega⟩) fun x => ?_
      have h1 := compactContextValAux_lipschitz S U₁ U₂ hU₁ hU₂ σ hε hdiff
        (n - 1 - (k - 1)) (by omega) 0 x
      have hpow : (2 : ℝ) ^ (n - 1 - (k - 1)) ≤ (2 : ℝ) ^ (n - 1) :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      have hn_nonneg : (0 : ℝ) ≤ (n : ℝ) * ε := mul_nonneg (Nat.cast_nonneg n) hε
      calc
        |compactContextVal ⟨S, U₁, hU₁⟩ σ 0 ⟨k - 1, by omega⟩ x -
          compactContextVal ⟨S, U₂, hU₂⟩ σ 0 ⟨k - 1, by omega⟩ x|
            ≤ (2 : ℝ) ^ (n - 1 - (k - 1)) * ((n : ℝ) * ε) := by
              unfold compactContextVal; linarith
        _ ≤ (2 : ℝ) ^ (n - 1) * ((n : ℝ) * ε) := mul_le_mul_of_nonneg_right hpow hn_nonneg
        _ = (2 : ℝ) ^ (n - 1) * (n : ℝ) * ε := by ring
    · simp only [sub_self, abs_zero]; positivity
  unfold compactInitVal
  have hrearr :
      (compactPrefixMax ⟨S, U₁, hU₁⟩ σ (b.val + 1) - compactPrefixMax ⟨S, U₁, hU₁⟩ σ b.val) -
      (compactPrefixMax ⟨S, U₂, hU₂⟩ σ (b.val + 1) - compactPrefixMax ⟨S, U₂, hU₂⟩ σ b.val) =
      (compactPrefixMax ⟨S, U₁, hU₁⟩ σ (b.val + 1) - compactPrefixMax ⟨S, U₂, hU₂⟩ σ (b.val + 1)) -
      (compactPrefixMax ⟨S, U₁, hU₁⟩ σ b.val - compactPrefixMax ⟨S, U₂, hU₂⟩ σ b.val) := by ring
  rw [hrearr]
  have htri := abs_sub
    (compactPrefixMax ⟨S, U₁, hU₁⟩ σ (b.val + 1) - compactPrefixMax ⟨S, U₂, hU₂⟩ σ (b.val + 1))
    (compactPrefixMax ⟨S, U₁, hU₁⟩ σ b.val - compactPrefixMax ⟨S, U₂, hU₂⟩ σ b.val)
  have h1 := hpm (b.val + 1)
  have h2 := hpm b.val
  have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) b.isLt
  have hpow : (2 : ℝ) ^ (n - 1) + (2 : ℝ) ^ (n - 1) = (2 : ℝ) ^ n := by
    have : n = (n - 1) + 1 := by omega
    conv_rhs => rw [this, pow_succ]
    ring
  calc
    |_ - _| ≤ (2 : ℝ) ^ (n - 1) * (n : ℝ) * ε + (2 : ℝ) ^ (n - 1) * (n : ℝ) * ε := by linarith
    _ = ((2 : ℝ) ^ (n - 1) + (2 : ℝ) ^ (n - 1)) * (n : ℝ) * ε := by ring
    _ = (2 : ℝ) ^ n * (n : ℝ) * ε := by rw [hpow]

theorem compactRoseVal_lipschitz
    (S : Fin n → Type*) [∀ i, TopologicalSpace (S i)] [∀ i, CompactSpace (S i)]
    [∀ i, Nonempty (S i)]
    (U₁ U₂ : (∀ i, S i) → Fin n → ℝ)
    (hU₁ : ∀ i, Continuous (fun x => U₁ x i))
    (hU₂ : ∀ i, Continuous (fun x => U₂ x i))
    (i : Fin n) {ε : ℝ} (hε : 0 ≤ ε)
    (hdiff : ∀ (x : ∀ j, S j) (j : Fin n), |U₁ x j - U₂ x j| ≤ ε) :
    |compactRoseVal ⟨S, U₁, hU₁⟩ i - compactRoseVal ⟨S, U₂, hU₂⟩ i| ≤
      (2 : ℝ) ^ n * (n : ℝ) * ε := by
  unfold compactRoseVal
  have hpos : (0 : ℝ) < ((n.factorial : ℕ) : ℝ) := by exact_mod_cast Nat.factorial_pos n
  rw [← sub_div, abs_div, abs_of_pos hpos, div_le_iff₀ hpos, ← Finset.sum_sub_distrib]
  have htri := Finset.abs_sum_le_sum_abs
    (fun σ : Equiv.Perm (Fin n) =>
      compactInitVal ⟨S, U₁, hU₁⟩ σ (σ.symm i) - compactInitVal ⟨S, U₂, hU₂⟩ σ (σ.symm i))
    Finset.univ
  have hsum :
      ∑ σ : Equiv.Perm (Fin n),
        |compactInitVal ⟨S, U₁, hU₁⟩ σ (σ.symm i) - compactInitVal ⟨S, U₂, hU₂⟩ σ (σ.symm i)| ≤
      ∑ _σ : Equiv.Perm (Fin n), (2 : ℝ) ^ n * (n : ℝ) * ε :=
    Finset.sum_le_sum fun σ _ =>
      compactInitVal_lipschitz S U₁ U₂ hU₁ hU₂ σ (σ.symm i) hε hdiff
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul,
    mul_comm] at hsum
  exact le_trans htri hsum

/-! #### Proposition 6: Surjective Strategy-Map Invariance (Post 4, lines 634–636) -/

theorem compactContextValAux_surj (G G' : CompactGame n) (f : ∀ i, G'.S i → G.S i)
    (hf : ∀ i, Function.Surjective (f i))
    (hU : ∀ x i, G'.U x i = G.U (fun j => f j (x j)) i)
    (σ : Equiv.Perm (Fin n)) :
    ∀ (r : ℕ) (hr : r < n) (a : ℕ) (x : ∀ i, G'.S i),
      compactContextValAux G' σ a r hr x =
      compactContextValAux G σ a r hr (fun j => f j (x j))
  | 0, hr, a, x => by
    unfold compactContextValAux
    let k := σ ⟨n - 1, by omega⟩
    have hcomp : ∀ v : G'.S k,
        (∑ j ∈ Finset.univ.filter (fun j : Fin n => a ≤ j.val),
          G'.U (Function.update x k v) (σ j)) =
        (∑ j ∈ Finset.univ.filter (fun j : Fin n => a ≤ j.val),
          G.U (Function.update (fun i => f i (x i)) k (f k v)) (σ j)) := fun v => by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hU]
      congr 1; funext i
      by_cases hi : i = k
      · subst hi; simp
      · simp [Function.update_of_ne hi]
    have hfun :
        (fun v : G'.S k => ∑ j ∈ Finset.univ.filter (fun j : Fin n => a ≤ j.val),
          G'.U (Function.update x k v) (σ j)) =
        (fun v : G'.S k => ∑ j ∈ Finset.univ.filter (fun j : Fin n => a ≤ j.val),
          G.U (Function.update (fun i => f i (x i)) k (f k v)) (σ j)) := funext hcomp
    rw [hfun]
    exact cMax_comp_surj
      (fun w : G.S k => ∑ j ∈ Finset.univ.filter (fun j : Fin n => a ≤ j.val),
        G.U (Function.update (fun i => f i (x i)) k w) (σ j)) (hf k)
  | r + 1, hr, a, x => by
    unfold compactContextValAux
    let k := σ ⟨n - 1 - (r + 1), by omega⟩
    have hcomp : ∀ v : G'.S k,
        compactContextValAux G' σ a r (by omega) (Function.update x k v) -
        compactContextValAux G' σ (n - 1 - r) r (by omega) (Function.update x k v) =
        compactContextValAux G σ a r (by omega) (Function.update (fun i => f i (x i)) k (f k v)) -
        compactContextValAux G σ (n - 1 - r) r (by omega)
          (Function.update (fun i => f i (x i)) k (f k v)) := fun v => by
      rw [compactContextValAux_surj G G' f hf hU σ r (by omega) a,
        compactContextValAux_surj G G' f hf hU σ r (by omega) (n - 1 - r)]
      have hupd : (fun i => f i (Function.update x k v i)) =
          Function.update (fun i => f i (x i)) k (f k v) := by
        funext i
        by_cases hi : i = k
        · subst hi; simp
        · simp [Function.update_of_ne hi]
      rw [hupd]
    have hfun :
        (fun v : G'.S k =>
          compactContextValAux G' σ a r (by omega) (Function.update x k v) -
          compactContextValAux G' σ (n - 1 - r) r (by omega) (Function.update x k v)) =
        (fun v : G'.S k =>
          compactContextValAux G σ a r (by omega)
            (Function.update (fun i => f i (x i)) k (f k v)) -
          compactContextValAux G σ (n - 1 - r) r (by omega)
            (Function.update (fun i => f i (x i)) k (f k v))) := funext hcomp
    rw [hfun]
    exact cMax_comp_surj
      (fun w : G.S k =>
        compactContextValAux G σ a r (by omega) (Function.update (fun i => f i (x i)) k w) -
        compactContextValAux G σ (n - 1 - r) r (by omega)
          (Function.update (fun i => f i (x i)) k w))
      (hf k)

theorem compactInitVal_surjective_invariance (G G' : CompactGame n) (f : ∀ i, G'.S i → G.S i)
    (hf : ∀ i, Function.Surjective (f i))
    (hU : ∀ x i, G'.U x i = G.U (fun j => f j (x j)) i)
    (σ : Equiv.Perm (Fin n)) (b : Fin n) :
    compactInitVal G' σ b = compactInitVal G σ b := by
  have hsurj_pi : Function.Surjective (fun x : ∀ i, G'.S i => fun i => f i (x i)) := by
    intro y
    exact ⟨fun i => Classical.choose (hf i (y i)),
      funext fun i => Classical.choose_spec (hf i (y i))⟩
  have hpm : ∀ k, compactPrefixMax G' σ k = compactPrefixMax G σ k := fun k => by
    unfold compactPrefixMax
    split_ifs
    · unfold compactContextVal
      simp_rw [compactContextValAux_surj G G' f hf hU σ]
      exact cMax_comp_surj _ hsurj_pi
    · rfl
  unfold compactInitVal
  rw [hpm, hpm]

theorem compactRoseVal_surjective_invariance (G G' : CompactGame n) (f : ∀ i, G'.S i → G.S i)
    (hf : ∀ i, Function.Surjective (f i))
    (hU : ∀ x i, G'.U x i = G.U (fun j => f j (x j)) i) (i : Fin n) :
    compactRoseVal G' i = compactRoseVal G i := by
  unfold compactRoseVal
  simp_rw [compactInitVal_surjective_invariance G G' f hf hU]

/-! #### Props 7 & 8: Master Perturbation Invariance (Threat-Resistance & Money-Redundancy) -/

/-- Augment a compact game `G` with compact nonempty continuous additive perturbations `D i`. -/
def CompactGame.addPerturb (G : CompactGame n)
    (D : Fin n → Type*) [∀ i, TopologicalSpace (D i)] [∀ i, CompactSpace (D i)]
    [∀ i, Nonempty (D i)]
    (δ : ∀ i, D i → Fin n → ℝ)
    (hδ : ∀ i j, Continuous (fun d : D i => δ i d j)) : CompactGame n where
  S i := G.S i × D i
  U x i := G.U (fun j => (x j).1) i + ∑ k : Fin n, δ k (x k).2 i
  continuousU i :=
    ((G.continuousU i).comp (continuous_pi fun j => continuous_fst.comp (continuous_apply j))).add
    (continuous_finsetSum Finset.univ fun k _ =>
      (hδ k i).comp (continuous_snd.comp (continuous_apply k)))

theorem compactContextValAux_addPerturb (G : CompactGame n)
    (D : Fin n → Type*) [∀ i, TopologicalSpace (D i)] [∀ i, CompactSpace (D i)]
    [∀ i, Nonempty (D i)]
    (δ : ∀ i, D i → Fin n → ℝ)
    (hδ : ∀ i j, Continuous (fun d : D i => δ i d j))
    (hzero : ∀ i, ∃ d₀ : D i, ∀ j, δ i d₀ j = 0)
    (hnonpos : ∀ (i : Fin n) (d : D i) (S : Finset (Fin n)), i ∈ S → ∑ j ∈ S, δ i d j ≤ 0)
    (σ : Equiv.Perm (Fin n)) :
    ∀ (r : ℕ) (hr : r < n) (a : ℕ), a ≤ n - 1 - r →
      ∀ (x : ∀ i, (G.addPerturb D δ hδ).S i),
        compactContextValAux (G.addPerturb D δ hδ) σ a r hr x =
        compactContextValAux G σ a r hr (fun i => (x i).1) +
          ∑ k ∈ Finset.univ.filter (fun k : Fin n => k.val < n - 1 - r),
            ∑ j ∈ Finset.univ.filter (fun j : Fin n => a ≤ j.val ∧ j.val ≤ n - 1 - r),
              δ (σ k) (x (σ k)).2 (σ j)
  | 0, hr, a, ha, x => by
    unfold compactContextValAux
    let b : Fin n := ⟨n - 1, by omega⟩
    let S_j : Finset (Fin n) := Finset.univ.filter (fun j : Fin n => a ≤ j.val)
    have hS_eq : Finset.univ.filter (fun j : Fin n => a ≤ j.val ∧ j.val ≤ n - 1 - 0) = S_j := by
      ext j; simp only [S_j, Finset.mem_filter, Finset.mem_univ, true_and]; omega
    rw [hS_eq]
    have hval : ∀ v : (G.addPerturb D δ hδ).S (σ b),
        ∑ j ∈ S_j, (G.addPerturb D δ hδ).U (Function.update x (σ b) v) (σ j) =
        ((∑ j ∈ S_j, G.U (Function.update (fun i => (x i).1) (σ b) v.1) (σ j)) +
          ∑ k ∈ Finset.univ.filter (fun k : Fin n => k.val < n - 1),
            ∑ j ∈ S_j, δ (σ k) (x (σ k)).2 (σ j)) +
          ∑ j ∈ S_j, δ (σ b) v.2 (σ j) := by
      intro v
      have hfst : (fun j => (Function.update x (σ b) v j).1) =
          Function.update (fun i => (x i).1) (σ b) v.1 :=
        update_prod_fst' (α := G.S) (β := D) x (σ b) v
      have hsum1 :
          ∑ j ∈ S_j, (G.addPerturb D δ hδ).U (Function.update x (σ b) v) (σ j) =
          (∑ j ∈ S_j, G.U (Function.update (fun i => (x i).1) (σ b) v.1) (σ j)) +
          (∑ j ∈ S_j, ∑ m : Fin n, δ m (Function.update x (σ b) v m).2 (σ j)) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        change G.U (fun i => (Function.update x (σ b) v i).1) (σ j) +
            ∑ m : Fin n, δ m (Function.update x (σ b) v m).2 (σ j) = _
        rw [hfst]
      rw [hsum1]
      have hswap :
          ∑ j ∈ S_j, ∑ m : Fin n, δ m (Function.update x (σ b) v m).2 (σ j) =
          ∑ k : Fin n, ∑ j ∈ S_j, δ (σ k) (Function.update x (σ b) v (σ k)).2 (σ j) := by
        rw [Finset.sum_comm]
        exact (Equiv.sum_comp σ
          (fun m => ∑ j ∈ S_j, δ m (Function.update x (σ b) v m).2 (σ j))).symm
      rw [hswap, ← Finset.add_sum_erase _ _ (Finset.mem_univ b)]
      have herase : (Finset.univ : Finset (Fin n)).erase b =
          Finset.univ.filter (fun k : Fin n => k.val < n - 1) := by
        ext k
        have hklt := k.isLt
        have hbval : b.val = n - 1 := rfl
        simp only [Finset.mem_erase, Finset.mem_univ, and_true, true_and, Finset.mem_filter, ne_eq,
          Fin.ext_iff, hbval]
        omega
      rw [herase]
      have hother :
          ∑ k ∈ Finset.univ.filter (fun k : Fin n => k.val < n - 1),
            ∑ j ∈ S_j, δ (σ k) (Function.update x (σ b) v (σ k)).2 (σ j) =
          ∑ k ∈ Finset.univ.filter (fun k : Fin n => k.val < n - 1),
            ∑ j ∈ S_j, δ (σ k) (x (σ k)).2 (σ j) := by
        refine Finset.sum_congr rfl fun k hk => ?_
        have hne : σ k ≠ σ b := fun h => by
          have := congrArg Fin.val (σ.injective h)
          have hklt := (Finset.mem_filter.mp hk).2
          dsimp [b] at this; omega
        simp [Function.update_of_ne hne]
      rw [hother]
      simp only [Function.update_self]; ring
    change cMax (fun v : G.S (σ b) × D (σ b) =>
        ∑ j ∈ S_j, (G.addPerturb D δ hδ).U (Function.update x (σ b) v) (σ j)) = _
    rw [show (fun v : G.S (σ b) × D (σ b) =>
        ∑ j ∈ S_j, (G.addPerturb D δ hδ).U (Function.update x (σ b) v) (σ j)) = _ from funext hval]
    have hcont_d : Continuous (fun d : D (σ b) => ∑ j ∈ S_j, δ (σ b) d (σ j)) :=
      continuous_finsetSum _ fun j _ => hδ (σ b) (σ j)
    have hbd_le : ∀ d : D (σ b), ∑ j ∈ S_j, δ (σ b) d (σ j) ≤ 0 := by
      intro d
      have hmap : ∑ j ∈ S_j, δ (σ b) d (σ j) = ∑ m ∈ S_j.image σ, δ (σ b) d m := by
        rw [Finset.sum_image (fun x _ y _ h => σ.injective h)]
      rw [hmap]
      refine hnonpos (σ b) d (S_j.image σ) ?_
      refine Finset.mem_image.mpr ⟨b, ?_, rfl⟩
      simp only [S_j, b, Finset.mem_filter, Finset.mem_univ, true_and]; omega
    rcases hzero (σ b) with ⟨d₀, hd₀⟩
    have hmax_d : cMax (fun d : D (σ b) => ∑ j ∈ S_j, δ (σ b) d (σ j)) = 0 := by
      apply le_antisymm
      · exact (cMax_le_iff hcont_d).mpr hbd_le
      · have h1 := le_cMax hcont_d d₀
        simpa [hd₀] using h1
    have hcont_v1 : Continuous (fun v₁ : G.S (σ b) =>
        ∑ j ∈ S_j, G.U (Function.update (fun i => (x i).1) (σ b) v₁) (σ j)) :=
      continuous_finsetSum _ fun j _ => (G.continuousU _).comp (continuous_update_right _ _)
    have hcont_v1c : Continuous (fun v₁ : G.S (σ b) =>
        (∑ j ∈ S_j, G.U (Function.update (fun i => (x i).1) (σ b) v₁) (σ j)) +
        ∑ k ∈ Finset.univ.filter (fun k : Fin n => k.val < n - 1),
          ∑ j ∈ S_j, δ (σ k) (x (σ k)).2 (σ j)) := hcont_v1.add continuous_const
    rw [cMax_prod_add hcont_v1c hcont_d, hmax_d, add_zero, cMax_add_const hcont_v1]
    simp only [Nat.sub_zero]; rfl
  | r + 1, hr, a, ha, x => by
    unfold compactContextValAux
    let b : Fin n := ⟨n - 1 - (r + 1), by omega⟩
    let b1 : Fin n := ⟨n - 1 - r, by omega⟩
    let S_ab : Finset (Fin n) :=
      Finset.univ.filter (fun j : Fin n => a ≤ j.val ∧ j.val ≤ n - 1 - (r + 1))
    have hval : ∀ v : (G.addPerturb D δ hδ).S (σ b),
        compactContextValAux (G.addPerturb D δ hδ) σ a r (by omega) (Function.update x (σ b) v) -
        compactContextValAux (G.addPerturb D δ hδ) σ (n - 1 - r) r (by omega)
          (Function.update x (σ b) v) =
        ((compactContextValAux G σ a r (by omega) (Function.update (fun i => (x i).1) (σ b) v.1) -
          compactContextValAux G σ (n - 1 - r) r (by omega)
            (Function.update (fun i => (x i).1) (σ b) v.1)) +
          ∑ k ∈ Finset.univ.filter (fun k : Fin n => k.val < n - 1 - (r + 1)),
            ∑ j ∈ S_ab, δ (σ k) (x (σ k)).2 (σ j)) +
          ∑ j ∈ S_ab, δ (σ b) v.2 (σ j) := by
      intro v
      have hih1 := compactContextValAux_addPerturb G D δ hδ hzero hnonpos σ r (by omega) a
        (by omega) (Function.update x (σ b) v)
      have hih2 := compactContextValAux_addPerturb G D δ hδ hzero hnonpos σ r (by omega) (n - 1 - r)
        (by omega) (Function.update x (σ b) v)
      have hfst : (fun i => (Function.update x (σ b) v i).1) =
          Function.update (fun i => (x i).1) (σ b) v.1 :=
        update_prod_fst' (α := G.S) (β := D) x (σ b) v
      rw [hih1, hih2, hfst]
      have hdiff_j : ∀ k : Fin n,
          (∑ j ∈ Finset.univ.filter (fun j : Fin n => a ≤ j.val ∧ j.val ≤ n - 1 - r),
            δ (σ k) (Function.update x (σ b) v (σ k)).2 (σ j)) -
          (∑ j ∈ Finset.univ.filter (fun j : Fin n => n - 1 - r ≤ j.val ∧ j.val ≤ n - 1 - r),
            δ (σ k) (Function.update x (σ b) v (σ k)).2 (σ j)) =
          ∑ j ∈ S_ab, δ (σ k) (Function.update x (σ b) v (σ k)).2 (σ j) := by
        intro k
        have hsing : Finset.univ.filter (fun j : Fin n => n - 1 - r ≤ j.val ∧ j.val ≤ n - 1 - r) =
            {b1} := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
            b1, Fin.ext_iff]; omega
        have hmem : b1 ∈ Finset.univ.filter (fun j : Fin n => a ≤ j.val ∧ j.val ≤ n - 1 - r) := by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, b1]; omega
        rw [hsing, Finset.sum_singleton, ← Finset.add_sum_erase _ _ hmem]
        have herase :
            (Finset.univ.filter (fun j : Fin n => a ≤ j.val ∧ j.val ≤ n - 1 - r)).erase b1 =
            S_ab := by
          ext j
          simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and, S_ab, b1,
            ne_eq, Fin.ext_iff]; omega
        rw [herase]; ring
      have hsub_k :
          (∑ k ∈ Finset.univ.filter (fun k : Fin n => k.val < n - 1 - r),
            ∑ j ∈ Finset.univ.filter (fun j : Fin n => a ≤ j.val ∧ j.val ≤ n - 1 - r),
              δ (σ k) (Function.update x (σ b) v (σ k)).2 (σ j)) -
          (∑ k ∈ Finset.univ.filter (fun k : Fin n => k.val < n - 1 - r),
            ∑ j ∈ Finset.univ.filter (fun j : Fin n => n - 1 - r ≤ j.val ∧ j.val ≤ n - 1 - r),
              δ (σ k) (Function.update x (σ b) v (σ k)).2 (σ j)) =
          ∑ k ∈ Finset.univ.filter (fun k : Fin n => k.val < n - 1 - r),
            ∑ j ∈ S_ab, δ (σ k) (Function.update x (σ b) v (σ k)).2 (σ j) := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun k _ => hdiff_j k
      have hb_mem : b ∈ Finset.univ.filter (fun k : Fin n => k.val < n - 1 - r) := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, b]; omega
      have hsplit_k :
          ∑ k ∈ Finset.univ.filter (fun k : Fin n => k.val < n - 1 - r),
            ∑ j ∈ S_ab, δ (σ k) (Function.update x (σ b) v (σ k)).2 (σ j) =
          (∑ j ∈ S_ab, δ (σ b) v.2 (σ j)) +
          ∑ k ∈ Finset.univ.filter (fun k : Fin n => k.val < n - 1 - (r + 1)),
            ∑ j ∈ S_ab, δ (σ k) (x (σ k)).2 (σ j) := by
        rw [← Finset.add_sum_erase _ _ hb_mem]
        have herase_k :
            (Finset.univ.filter (fun k : Fin n => k.val < n - 1 - r)).erase b =
            Finset.univ.filter (fun k : Fin n => k.val < n - 1 - (r + 1)) := by
          ext k
          simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and, b, ne_eq,
            Fin.ext_iff]; omega
        rw [herase_k]
        simp only [Function.update_self]
        congr 1
        refine Finset.sum_congr rfl fun k hk => ?_
        have hne : σ k ≠ σ b := fun h => by
          have := congrArg Fin.val (σ.injective h)
          have hklt := (Finset.mem_filter.mp hk).2
          dsimp [b] at this; omega
        simp [Function.update_of_ne hne]
      linarith
    change cMax (fun v : G.S (σ b) × D (σ b) =>
        compactContextValAux (G.addPerturb D δ hδ) σ a r (by omega) (Function.update x (σ b) v) -
        compactContextValAux (G.addPerturb D δ hδ) σ (n - 1 - r) r (by omega)
          (Function.update x (σ b) v)) = _
    rw [show (fun v : G.S (σ b) × D (σ b) =>
        compactContextValAux (G.addPerturb D δ hδ) σ a r (by omega) (Function.update x (σ b) v) -
        compactContextValAux (G.addPerturb D δ hδ) σ (n - 1 - r) r (by omega)
          (Function.update x (σ b) v)) = _ from funext hval]
    have hcont_d : Continuous (fun d : D (σ b) => ∑ j ∈ S_ab, δ (σ b) d (σ j)) :=
      continuous_finsetSum _ fun j _ => hδ (σ b) (σ j)
    have hbd_le : ∀ d : D (σ b), ∑ j ∈ S_ab, δ (σ b) d (σ j) ≤ 0 := by
      intro d
      have hmap : ∑ j ∈ S_ab, δ (σ b) d (σ j) = ∑ m ∈ S_ab.image σ, δ (σ b) d m := by
        rw [Finset.sum_image (fun x _ y _ h => σ.injective h)]
      rw [hmap]
      refine hnonpos (σ b) d (S_ab.image σ) ?_
      refine Finset.mem_image.mpr ⟨b, ?_, rfl⟩
      simp only [S_ab, b, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨ha, le_rfl⟩
    rcases hzero (σ b) with ⟨d₀, hd₀⟩
    have hmax_d : cMax (fun d : D (σ b) => ∑ j ∈ S_ab, δ (σ b) d (σ j)) = 0 := by
      apply le_antisymm
      · exact (cMax_le_iff hcont_d).mpr hbd_le
      · have h1 := le_cMax hcont_d d₀
        simpa [hd₀] using h1
    have hcont_v1 : Continuous (fun v₁ : G.S (σ b) =>
        compactContextValAux G σ a r (by omega) (Function.update (fun i => (x i).1) (σ b) v₁) -
        compactContextValAux G σ (n - 1 - r) r (by omega)
          (Function.update (fun i => (x i).1) (σ b) v₁)) :=
      ((continuous_compactContextValAux G σ r (by omega) a).comp
        (continuous_update_right _ _)).sub
      ((continuous_compactContextValAux G σ r (by omega) (n - 1 - r)).comp
        (continuous_update_right _ _))
    have hcont_v1c : Continuous (fun v₁ : G.S (σ b) =>
        (compactContextValAux G σ a r (by omega) (Function.update (fun i => (x i).1) (σ b) v₁) -
         compactContextValAux G σ (n - 1 - r) r (by omega)
           (Function.update (fun i => (x i).1) (σ b) v₁)) +
        ∑ k ∈ Finset.univ.filter (fun k : Fin n => k.val < n - 1 - (r + 1)),
          ∑ j ∈ S_ab, δ (σ k) (x (σ k)).2 (σ j)) := hcont_v1.add continuous_const
    rw [cMax_prod_add hcont_v1c hcont_d, hmax_d, add_zero, cMax_add_const hcont_v1]

theorem compactInitVal_perturb_invariance (G : CompactGame n)
    (D : Fin n → Type*) [∀ i, TopologicalSpace (D i)] [∀ i, CompactSpace (D i)]
    [∀ i, Nonempty (D i)]
    (δ : ∀ i, D i → Fin n → ℝ)
    (hδ : ∀ i j, Continuous (fun d : D i => δ i d j))
    (hzero : ∀ i, ∃ d₀ : D i, ∀ j, δ i d₀ j = 0)
    (hnonpos : ∀ (i : Fin n) (d : D i) (S : Finset (Fin n)), i ∈ S → ∑ j ∈ S, δ i d j ≤ 0)
    (σ : Equiv.Perm (Fin n)) (b : Fin n) :
    compactInitVal (G.addPerturb D δ hδ) σ b = compactInitVal G σ b := by
  have hpm : ∀ k, compactPrefixMax (G.addPerturb D δ hδ) σ k = compactPrefixMax G σ k := by
    intro k
    unfold compactPrefixMax
    split_ifs with hk
    · unfold compactContextVal
      have hfun :
          (fun x : ∀ i, G.S i × D i =>
            compactContextValAux (G.addPerturb D δ hδ) σ 0 (n - 1 - (k - 1)) (by omega) x) =
          (fun x : ∀ i, G.S i × D i =>
            compactContextValAux G σ 0 (n - 1 - (k - 1)) (by omega) (fun j => (x j).1) +
              ∑ m ∈ Finset.univ.filter (fun m : Fin n => m.val < k - 1),
                ∑ j ∈ Finset.univ.filter (fun j : Fin n => j.val ≤ k - 1),
                  δ (σ m) (x (σ m)).2 (σ j)) := by
        funext x
        have h := compactContextValAux_addPerturb G D δ hδ hzero hnonpos σ
          (n - 1 - (k - 1)) (by omega) 0 (by omega) x
        have heq1 : n - 1 - (n - 1 - (k - 1)) = k - 1 := by omega
        simp only [heq1, Nat.zero_le, true_and] at h
        exact h
      have hcontG := continuous_compactContextValAux G σ (n - 1 - (k - 1)) (by omega) 0
      have hcontP : Continuous (fun x : ∀ i, G.S i × D i =>
          compactContextValAux (G.addPerturb D δ hδ) σ 0 (n - 1 - (k - 1)) (by omega) x) :=
        continuous_compactContextValAux (G.addPerturb D δ hδ) σ (n - 1 - (k - 1)) (by omega) 0
      rw [hfun] at hcontP
      change cMax (fun x : ∀ i, G.S i × D i =>
        compactContextValAux (G.addPerturb D δ hδ) σ 0 (n - 1 - (k - 1)) (by omega) x) = _
      rw [hfun]
      apply le_antisymm
      · refine (cMax_le_iff hcontP).mpr fun x => ?_
        have hsum_le :
            ∑ m ∈ Finset.univ.filter (fun m : Fin n => m.val < k - 1),
              ∑ j ∈ Finset.univ.filter (fun j : Fin n => j.val ≤ k - 1),
                δ (σ m) (x (σ m)).2 (σ j) ≤ 0 := by
          refine Finset.sum_nonpos fun m hm => ?_
          set S := Finset.univ.filter (fun j : Fin n => j.val ≤ k - 1)
          have hmap : ∑ j ∈ S, δ (σ m) (x (σ m)).2 (σ j) =
              ∑ j ∈ S.image σ, δ (σ m) (x (σ m)).2 j := by
            rw [Finset.sum_image (fun a _ b _ h => σ.injective h)]
          rw [hmap]
          refine hnonpos (σ m) (x (σ m)).2 (S.image σ) ?_
          have hmlt := (Finset.mem_filter.mp hm).2
          exact Finset.mem_image.mpr ⟨m, by simp [S]; omega, rfl⟩
        linarith [le_cMax hcontG (fun j => (x j).1)]
      · refine (cMax_le_iff hcontG).mpr fun y => ?_
        let d₀ : ∀ i, D i := fun i => Classical.choose (hzero i)
        have hd₀ : ∀ i j, δ i (d₀ i) j = 0 := fun i => Classical.choose_spec (hzero i)
        have h1 := le_cMax hcontP (fun j => (y j, d₀ j))
        simpa [hd₀] using h1
    · rfl
  unfold compactInitVal
  rw [hpm, hpm]

theorem compactRoseVal_perturb_invariance (G : CompactGame n)
    (D : Fin n → Type*) [∀ i, TopologicalSpace (D i)] [∀ i, CompactSpace (D i)]
    [∀ i, Nonempty (D i)]
    (δ : ∀ i, D i → Fin n → ℝ)
    (hδ : ∀ i j, Continuous (fun d : D i => δ i d j))
    (hzero : ∀ i, ∃ d₀ : D i, ∀ j, δ i d₀ j = 0)
    (hnonpos : ∀ (i : Fin n) (d : D i) (S : Finset (Fin n)), i ∈ S → ∑ j ∈ S, δ i d j ≤ 0)
    (i : Fin n) :
    compactRoseVal (G.addPerturb D δ hδ) i = compactRoseVal G i := by
  unfold compactRoseVal
  simp_rw [compactInitVal_perturb_invariance G D δ hδ hzero hnonpos]

/-- **Proposition 7 — Threat-Resistance (Compact Destruction Games, Post 4 line 640)**. -/
theorem compactRoseVal_threat_resistant (G : CompactGame n)
    (D : Fin n → Type*) [∀ i, TopologicalSpace (D i)] [∀ i, CompactSpace (D i)]
    [∀ i, Nonempty (D i)]
    (δ : ∀ i, D i → Fin n → ℝ)
    (hδ : ∀ i j, Continuous (fun d : D i => δ i d j))
    (hzero : ∀ i, ∃ d₀ : D i, ∀ j, δ i d₀ j = 0)
    (hburn : ∀ i d j, δ i d j ≤ 0) (i : Fin n) :
    compactRoseVal (G.addPerturb D δ hδ) i = compactRoseVal G i :=
  compactRoseVal_perturb_invariance G D δ hδ hzero
    (fun k d _ _ => Finset.sum_nonpos fun j _ => hburn k d j) i

/-- **Proposition 8 — Money-Redundancy (Compact Payment Games, Post 4 line 652)**. -/
theorem compactRoseVal_money_redundant (G : CompactGame n)
    (D : Fin n → Type*) [∀ i, TopologicalSpace (D i)] [∀ i, CompactSpace (D i)]
    [∀ i, Nonempty (D i)]
    (δ : ∀ i, D i → Fin n → ℝ)
    (hδ : ∀ i j, Continuous (fun d : D i => δ i d j))
    (hzero : ∀ i, ∃ d₀ : D i, ∀ j, δ i d₀ j = 0)
    (hbal : ∀ i d, ∑ j : Fin n, δ i d j = 0)
    (hpay : ∀ i d j, j ≠ i → 0 ≤ δ i d j) (i : Fin n) :
    compactRoseVal (G.addPerturb D δ hδ) i = compactRoseVal G i := by
  refine compactRoseVal_perturb_invariance G D δ hδ hzero (fun k d S hkS => ?_) i
  have hsplit : (∑ j ∈ S, δ k d j) + (∑ j ∈ Finset.univ \ S, δ k d j) = 0 := by
    rw [← Finset.sum_union Finset.disjoint_sdiff,
      Finset.union_sdiff_of_subset (Finset.subset_univ S)]
    exact hbal k d
  have hcompl_nonneg : 0 ≤ ∑ j ∈ Finset.univ \ S, δ k d j := by
    refine Finset.sum_nonneg fun j hj => hpay k d j fun heq => ?_
    exact (Finset.mem_sdiff.mp hj).2 (heq ▸ hkS)
  linarith

/-! #### Proposition 9: Symmetry (Post 4, line 668) -/

theorem compactRoseVal_symmetric (G : CompactGame n) (τ : Equiv.Perm (Fin n))
    (e : ∀ j, G.S (τ.symm j) ≃ G.S j)
    (hU : ∀ (x : ∀ j, G.S j) (i : Fin n),
      G.U (fun j => e j (x (τ.symm j))) (τ i) = G.U x i) (i : Fin n) :
    compactRoseVal G (τ i) = compactRoseVal G i := by
  let push : (∀ j, G.S j) → (∀ j, G.S j) := fun x j => e j (x (τ.symm j))
  have hpush_surj : Function.Surjective push := by
    intro y
    refine ⟨fun k => cast (congrArg G.S (τ.symm_apply_apply k)) ((e (τ k)).symm (y (τ k))),
      funext fun j => ?_⟩
    dsimp [push]
    have hcast : ∀ (m : Fin n) (hm : τ m = j),
        cast (congrArg G.S (τ.symm_apply_apply m)) ((e (τ m)).symm (y (τ m))) =
        cast (congrArg G.S (by rw [← hm, τ.symm_apply_apply])) ((e j).symm (y j)) := by
      intro m hm; subst hm; rfl
    rw [hcast (τ.symm j) (τ.apply_symm_apply j)]
    exact Equiv.apply_symm_apply (e j) (y j)
  let e_fwd : ∀ k, G.S k ≃ G.S (τ k) := fun k =>
    (Equiv.cast (congrArg G.S (τ.symm_apply_apply k).symm)).trans (e (τ k))
  have he_fwd : ∀ (x : ∀ j, G.S j) (k : Fin n) (v : G.S k),
      Function.update (push x) (τ k) (e_fwd k v) = push (Function.update x k v) := by
    intro x k v
    funext j
    by_cases hj : j = τ k
    · subst hj
      simp only [Function.update_self, push, e_fwd, Equiv.trans_apply, Equiv.cast_apply]
      congr 1
      have harg : ∀ (m : Fin n) (hm : m = k),
          cast (congrArg G.S hm.symm) v = Function.update x k v m := by
        intro m hm; subst hm; simp
      exact harg (τ.symm (τ k)) (τ.symm_apply_apply k)
    · have hne : τ.symm j ≠ k := fun h => hj (by simpa using congrArg τ h)
      simp only [Function.update_of_ne hj, push, Function.update_of_ne hne]
  have hctx : ∀ (σ : Equiv.Perm (Fin n)) (r : ℕ) (hr : r < n) (a : ℕ) (x : ∀ j, G.S j),
      compactContextValAux G (τ * σ) a r hr (push x) = compactContextValAux G σ a r hr x := by
    intro σ r
    induction r with
    | zero =>
      intro hr a x
      unfold compactContextValAux
      let b : Fin n := ⟨n - 1, by omega⟩
      change cMax (fun v : G.S (τ (σ b)) =>
          ∑ k ∈ Finset.univ.filter (fun k : Fin n => a ≤ k.val),
            G.U (Function.update (push x) (τ (σ b)) v) (τ (σ k))) = _
      rw [← cMax_comp_surj
        (fun v : G.S (τ (σ b)) =>
          ∑ k ∈ Finset.univ.filter (fun k : Fin n => a ≤ k.val),
            G.U (Function.update (push x) (τ (σ b)) v) (τ (σ k)))
        (e_fwd (σ b)).surjective]
      congr 1; funext v
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [he_fwd]
      exact hU (Function.update x (σ b) v) (σ k)
    | succ r ih =>
      intro hr a x
      unfold compactContextValAux
      let b : Fin n := ⟨n - 1 - (r + 1), by omega⟩
      change cMax (fun v : G.S (τ (σ b)) =>
          compactContextValAux G (τ * σ) a r (by omega) (Function.update (push x) (τ (σ b)) v) -
          compactContextValAux G (τ * σ) (n - 1 - r) r (by omega)
            (Function.update (push x) (τ (σ b)) v)) = _
      rw [← cMax_comp_surj
        (fun v : G.S (τ (σ b)) =>
          compactContextValAux G (τ * σ) a r (by omega) (Function.update (push x) (τ (σ b)) v) -
          compactContextValAux G (τ * σ) (n - 1 - r) r (by omega)
            (Function.update (push x) (τ (σ b)) v))
        (e_fwd (σ b)).surjective]
      congr 1; funext v
      rw [he_fwd, ih (by omega) a, ih (by omega) (n - 1 - r)]
  have hinit : ∀ (σ : Equiv.Perm (Fin n)) (b : Fin n),
      compactInitVal G (τ * σ) b = compactInitVal G σ b := by
    intro σ b
    have hpm : ∀ k, compactPrefixMax G (τ * σ) k = compactPrefixMax G σ k := fun k => by
      unfold compactPrefixMax
      split_ifs
      · unfold compactContextVal
        rw [← cMax_comp_surj _ hpush_surj]
        congr 1; funext x
        exact hctx σ (n - 1 - (k - 1)) (by omega) 0 x
      · rfl
    unfold compactInitVal
    rw [hpm, hpm]
  unfold compactRoseVal
  congr 1
  refine Finset.sum_bij (fun σ _ => τ.symm * σ) ?_ ?_ ?_ ?_
  · intro _ _; exact Finset.mem_univ _
  · intro σ₁ _ σ₂ _ h; exact mul_left_cancel h
  · intro σ _
    refine ⟨τ * σ, Finset.mem_univ _, ?_⟩
    ext x; simp [Equiv.Perm.mul_apply]
  · intro σ _
    have hsym : (τ.symm * σ).symm i = σ.symm (τ i) := by
      have h1 : (τ.symm * σ) (σ.symm (τ i)) = i := by simp [Equiv.Perm.mul_apply]
      exact (Equiv.symm_apply_eq (τ.symm * σ)).mpr h1.symm
    have hmul : τ * (τ.symm * σ) = σ := by
      ext x; simp [Equiv.Perm.mul_apply]
    rw [hsym, ← hinit (τ.symm * σ) (σ.symm (τ i)), hmul]

/-! #### Proposition 13: First-Mover Action Monotonicity (Post 4, line 698) -/

theorem compactInitVal_zero_eq (G : CompactGame n) (hn : 0 < n)
    (σ : Equiv.Perm (Fin n)) (x : ∀ j, G.S j) :
    compactInitVal G σ ⟨0, hn⟩ = compactContextValAux G σ 0 (n - 1) (by omega) x := by
  have h0 : compactPrefixMax G σ 0 = 0 := by simp [compactPrefixMax]
  have hcond : 0 < 1 ∧ 1 ≤ n := ⟨by omega, by omega⟩
  have h1 : compactPrefixMax G σ 1 =
      cMax (fun y : ∀ j, G.S j => compactContextVal G σ 0 ⟨0, hn⟩ y) := by
    simp [compactPrefixMax, hcond]
  unfold compactInitVal
  rw [h0, sub_zero, h1]
  have hcont := continuous_compactContextVal G σ 0 ⟨0, hn⟩
  apply le_antisymm
  · exact (cMax_le_iff hcont).mpr fun y => (compactContextVal_zero_const G σ hn y x).le
  · exact le_cMax hcont x

theorem compactInitVal_first_action_mono (G G' : CompactGame n) (hn : 0 < n)
    (σ : Equiv.Perm (Fin n))
    (e : ∀ j, j ≠ σ ⟨0, hn⟩ → G.S j ≃ G'.S j)
    (ι : G.S (σ ⟨0, hn⟩) → G'.S (σ ⟨0, hn⟩))
    (hU : ∀ (x : ∀ j, G.S j) (k : Fin n),
      G'.U (fun j => if h : j = σ ⟨0, hn⟩ then h ▸ ι (x (σ ⟨0, hn⟩)) else e j h (x j)) k =
        G.U x k) :
    compactInitVal G σ ⟨0, hn⟩ ≤ compactInitVal G' σ ⟨0, hn⟩ := by
  let p0 : Fin n := σ ⟨0, hn⟩
  let embed : (∀ j, G.S j) → (∀ j, G'.S j) :=
    fun x j => if h : j = p0 then h ▸ ι (x p0) else e j h (x j)
  have hembed_upd : ∀ (x : ∀ j, G.S j) (k : Fin n) (hk : k ≠ p0) (v : G.S k),
      Function.update (embed x) k (e k hk v) = embed (Function.update x k v) := by
    intro x k hk v
    funext j
    by_cases hj : j = k
    · subst hj; simp [embed, hk]
    · simp only [Function.update_of_ne hj, embed]
      split_ifs with hp
      · subst hp; simp [Function.update_of_ne hk.symm]
      · simp
  have hlater : ∀ (r : ℕ) (hr : r < n - 1) (a : ℕ) (x : ∀ j, G.S j),
      compactContextValAux G' σ a r (by omega) (embed x) =
      compactContextValAux G σ a r (by omega) x := by
    intro r
    induction r with
    | zero =>
      intro hr a x
      unfold compactContextValAux
      let b : Fin n := ⟨n - 1, by omega⟩
      have hne : σ b ≠ p0 := fun h => by
        have := congrArg Fin.val (σ.injective h); dsimp [b] at this; omega
      rw [← cMax_comp_surj _ (e (σ b) hne).surjective]
      congr 1; funext v
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [hembed_upd x (σ b) hne v]
      exact hU (Function.update x (σ b) v) (σ k)
    | succ r ih =>
      intro hr a x
      unfold compactContextValAux
      let b : Fin n := ⟨n - 1 - (r + 1), by omega⟩
      have hne : σ b ≠ p0 := fun h => by
        have := congrArg Fin.val (σ.injective h); dsimp [b] at this; omega
      rw [← cMax_comp_surj _ (e (σ b) hne).surjective]
      congr 1; funext v
      rw [hembed_upd x (σ b) hne v, ih (by omega) a, ih (by omega) (n - 1 - r)]
  let x₀ : ∀ j, G.S j := Classical.arbitrary _
  rw [compactInitVal_zero_eq G hn σ x₀, compactInitVal_zero_eq G' hn σ (embed x₀)]
  rcases Nat.eq_zero_or_pos (n - 1) with hnm0 | hnm_pos
  · have hctxG : compactContextValAux G σ 0 (n - 1) (by omega) x₀ =
        compactContextValAux G σ 0 0 (by omega) x₀ := by congr 1
    have hctxG' : compactContextValAux G' σ 0 (n - 1) (by omega) (embed x₀) =
        compactContextValAux G' σ 0 0 (by omega) (embed x₀) := by congr 1
    rw [hctxG, hctxG']
    unfold compactContextValAux
    have h0_eq : (⟨n - 1, by omega⟩ : Fin n) = ⟨0, hn⟩ := Fin.ext (by dsimp; omega)
    have hcontG : Continuous (fun v : G.S (σ ⟨n - 1, by omega⟩) =>
        ∑ k ∈ Finset.univ.filter (fun k : Fin n => 0 ≤ k.val),
          G.U (Function.update x₀ (σ ⟨n - 1, by omega⟩) v) (σ k)) :=
      continuous_finsetSum _ fun k _ => (G.continuousU _).comp (continuous_update_right x₀ _)
    have hcontG' : Continuous (fun w : G'.S (σ ⟨n - 1, by omega⟩) =>
        ∑ k ∈ Finset.univ.filter (fun k : Fin n => 0 ≤ k.val),
          G'.U (Function.update (embed x₀) (σ ⟨n - 1, by omega⟩) w) (σ k)) :=
      continuous_finsetSum _ fun k _ => (G'.continuousU _).comp (continuous_update_right _ _)
    refine (cMax_le_iff hcontG).mpr fun v => ?_
    let hv' : G'.S (σ ⟨n - 1, by omega⟩) := h0_eq.symm ▸ ι (h0_eq ▸ v)
    have hle := le_cMax hcontG' hv'
    refine le_trans ?_ hle
    refine le_of_eq (Finset.sum_congr rfl fun k _ => ?_)
    have hupd : Function.update (embed x₀) (σ ⟨n - 1, by omega⟩) hv' =
        embed (Function.update x₀ (σ ⟨n - 1, by omega⟩) v) := by
      funext j
      have hj_eq : j = p0 := by
        have h1 := j.isLt; have h2 := p0.isLt; exact Fin.ext (by omega)
      subst hj_eq
      have hgen : ∀ (idx : Fin n) (hidx : idx = ⟨0, hn⟩) (w : G.S (σ idx)),
          Function.update (embed x₀) (σ idx) (hidx.symm ▸ ι (hidx ▸ w)) p0 =
          embed (Function.update x₀ (σ idx) w) p0 := by
        intro idx hidx w; subst hidx; simp [embed, p0]
      exact hgen ⟨n - 1, by omega⟩ h0_eq v
    rw [hupd, hU]
  · obtain ⟨r', hr'⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hnm_pos)
    have hctxG : compactContextValAux G σ 0 (n - 1) (by omega) x₀ =
        compactContextValAux G σ 0 (r' + 1) (by omega) x₀ := by congr 1
    have hctxG' : compactContextValAux G' σ 0 (n - 1) (by omega) (embed x₀) =
        compactContextValAux G' σ 0 (r' + 1) (by omega) (embed x₀) := by congr 1
    rw [hctxG, hctxG']
    unfold compactContextValAux
    have hcontG : Continuous (fun v : G.S (σ ⟨n - 1 - (r' + 1), by omega⟩) =>
        compactContextValAux G σ 0 r' (by omega)
            (Function.update x₀ (σ ⟨n - 1 - (r' + 1), by omega⟩) v) -
        compactContextValAux G σ (n - 1 - r') r' (by omega)
            (Function.update x₀ (σ ⟨n - 1 - (r' + 1), by omega⟩) v)) :=
      ((continuous_compactContextValAux G σ r' (by omega) 0).comp
        (continuous_update_right x₀ _)).sub
      ((continuous_compactContextValAux G σ r' (by omega) (n - 1 - r')).comp
        (continuous_update_right x₀ _))
    have hcontG' : Continuous (fun w : G'.S (σ ⟨n - 1 - (r' + 1), by omega⟩) =>
        compactContextValAux G' σ 0 r' (by omega)
            (Function.update (embed x₀) (σ ⟨n - 1 - (r' + 1), by omega⟩) w) -
        compactContextValAux G' σ (n - 1 - r') r' (by omega)
            (Function.update (embed x₀) (σ ⟨n - 1 - (r' + 1), by omega⟩) w)) :=
      ((continuous_compactContextValAux G' σ r' (by omega) 0).comp
        (continuous_update_right (embed x₀) _)).sub
      ((continuous_compactContextValAux G' σ r' (by omega) (n - 1 - r')).comp
        (continuous_update_right (embed x₀) _))
    refine (cMax_le_iff hcontG).mpr fun v => ?_
    have h0_eq : (⟨n - 1 - (r' + 1), by omega⟩ : Fin n) = ⟨0, hn⟩ := Fin.ext (by dsimp; omega)
    let hv' : G'.S (σ ⟨n - 1 - (r' + 1), by omega⟩) := h0_eq.symm ▸ ι (h0_eq ▸ v)
    have hle := le_cMax hcontG' hv'
    have hupd : Function.update (embed x₀) (σ ⟨n - 1 - (r' + 1), by omega⟩) hv' =
        embed (Function.update x₀ (σ ⟨n - 1 - (r' + 1), by omega⟩) v) := by
      funext j
      by_cases hj : j = p0
      · subst hj
        have hgen : ∀ (idx : Fin n) (hidx : idx = ⟨0, hn⟩) (w : G.S (σ idx)),
            Function.update (embed x₀) (σ idx) (hidx.symm ▸ ι (hidx ▸ w)) p0 =
            embed (Function.update x₀ (σ idx) w) p0 := by
          intro idx hidx w; subst hidx; simp [embed, p0]
        exact hgen ⟨n - 1 - (r' + 1), by omega⟩ h0_eq v
      · have hj' : j ≠ σ ⟨n - 1 - (r' + 1), by omega⟩ := by rwa [h0_eq]
        simp [embed, hj, hj']
    rw [hupd, hlater r' (by omega) 0, hlater r' (by omega) (n - 1 - r')] at hle
    exact hle

end CompactROSE

/-! ### §2 Mixed-Strategy Extension of Finite Games (`NPlayerGame.mixed`, `mixedRoseVal`) -/

section MixedFiniteROSE

variable {n : ℕ}

/-- Expected utility of player `k` under a factorized mixed strategy profile
`μ : ∀ i, Simplex (G.A i)` in a finite `n`-player game `G : NPlayerGame n ℝ`. -/
def expectedPayoff (G : NPlayerGame n ℝ) (μ : ∀ i, Simplex (G.A i)) (k : Fin n) : ℝ :=
  ∑ x : ∀ i, G.A i, (∏ i : Fin n, (μ i).1 (x i)) * G.U x k

/-- Continuity of `μ ↦ expectedPayoff G μ k`. -/
theorem continuous_expectedPayoff (G : NPlayerGame n ℝ) (k : Fin n) :
    Continuous (fun μ : ∀ i, Simplex (G.A i) => expectedPayoff G μ k) :=
  continuous_finsetSum Finset.univ fun x _ =>
    (continuous_finsetProd Finset.univ fun i _ =>
      (continuous_simplex_apply (x i)).comp (continuous_apply i)).mul continuous_const

/-- **Mixed-Strategy Extension (`NPlayerGame.mixed`)** of a finite `n`-player game `G`:
each player `i` chooses from the compact probability simplex `Simplex (G.A i)`, with
multilinear expected utilities `expectedPayoff G`. -/
def NPlayerGame.mixed (G : NPlayerGame n ℝ) : CompactGame n where
  S i := Simplex (G.A i)
  U := expectedPayoff G
  continuousU := continuous_expectedPayoff G

/-- **Mixed-Strategy Initiative Value** `V^σ_b` of a finite `n`-player game (Post 4, Def 4). -/
noncomputable def mixedInitVal (G : NPlayerGame n ℝ) (σ : Equiv.Perm (Fin n)) (b : Fin n) : ℝ :=
  compactInitVal G.mixed σ b

/-- **Mixed-Strategy ROSE Value** `R(i)` of a finite `n`-player game (Post 4, Def 4). -/
noncomputable def mixedRoseVal (G : NPlayerGame n ℝ) (i : Fin n) : ℝ :=
  compactRoseVal G.mixed i

/-- **Mixed-Strategy Maximin Value** of player `i` in a finite `n`-player game:
`max_{ν ∈ Δ(A_i)} min_{μ_{-i} ∈ ∏ Δ(A_j)} E[U_i]`. -/
noncomputable def mixedMaximinVal (G : NPlayerGame n ℝ) (i : Fin n) : ℝ :=
  compactMaximinVal G.mixed i

/-- Expected social welfare equals `∑ x, (∏ i, μ i (x i)) * ∑ k, G.U x k`. -/
theorem sum_expectedPayoff (G : NPlayerGame n ℝ) (μ : ∀ i, Simplex (G.A i)) :
    ∑ k : Fin n, expectedPayoff G μ k =
      ∑ x : ∀ i, G.A i, (∏ i : Fin n, (μ i).1 (x i)) * ∑ k : Fin n, G.U x k := by
  unfold expectedPayoff
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Finset.mul_sum]

/-- **Proposition 4.2 (Mixed ROSE Pareto Efficiency, Post 4 line 620)**:
The mixed-strategy ROSE values sum to the exact maximum pure-profile social surplus! -/
theorem mixedRoseVal_pareto (G : NPlayerGame n ℝ) (hn : 0 < n) :
    ∑ i : Fin n, mixedRoseVal G i = finMax (fun x : ∀ i, G.A i => ∑ i : Fin n, G.U x i) := by
  unfold mixedRoseVal
  rw [compactRoseVal_pareto G.mixed hn]
  have hfun : (fun μ : ∀ i, G.mixed.S i => ∑ i : Fin n, G.mixed.U μ i) =
      fun μ : ∀ i, Simplex (G.A i) =>
        ∑ x : ∀ i, G.A i, (∏ i : Fin n, (μ i).1 (x i)) * ∑ i : Fin n, G.U x i :=
    funext fun μ => sum_expectedPayoff G μ
  rw [hfun]
  exact cMax_expected_eq_finMax (fun x : ∀ i, G.A i => ∑ i : Fin n, G.U x i)

/-- **Proposition 11.2 (Mixed Maximin Dominance, Post 4 line 684)**:
Every player receives at least their mixed-strategy maximin value under mixed ROSE! -/
theorem mixedRoseVal_ge_mixedMaximin (G : NPlayerGame n ℝ) (i : Fin n) :
    mixedMaximinVal G i ≤ mixedRoseVal G i :=
  compactRoseVal_ge_maximin G.mixed i

/-- Pure maximin is always `≤` mixed maximin (so mixed ROSE dominates pure maximin too). -/
theorem pureMaximin_le_mixedMaximin (G : NPlayerGame n ℝ) (i : Fin n) :
    maximinVal G i ≤ mixedMaximinVal G i := by
  classical
  unfold maximinVal mixedMaximinVal compactMaximinVal
  have hcont_mm : Continuous (fun ν : G.mixed.S i =>
      cMin (fun μ : ∀ j, G.mixed.S j => G.mixed.U (Function.update μ i ν) i)) :=
    continuous_cMin (F := fun p : G.mixed.S i × (∀ j, G.mixed.S j) =>
      G.mixed.U (Function.update p.2 i p.1) i)
      ((G.mixed.continuousU i).comp ((continuous_update_prod (S := G.mixed.S) i).comp
        (continuous_snd.prodMk continuous_fst)))
  refine finMax_le_iff.mpr fun a₀ => ?_
  have hle_inner : finMin (fun x : ∀ j, G.A j => G.U (Function.update x i a₀) i) ≤
      cMin (fun μ : ∀ j, G.mixed.S j => G.mixed.U (Function.update μ i (pureStrat a₀)) i) := by
    have hcont_μ : Continuous (fun μ : ∀ j, G.mixed.S j =>
        G.mixed.U (Function.update μ i (pureStrat a₀)) i) :=
      (G.mixed.continuousU i).comp ((continuous_update_prod (S := G.mixed.S) i).comp
        (continuous_id.prodMk continuous_const))
    refine (le_cMin_iff hcont_μ).mpr fun μ => ?_
    let μ' : ∀ j, Simplex (G.A j) := μ
    change finMin (fun x : ∀ j, G.A j => G.U (Function.update x i a₀) i) ≤
      ∑ x : ∀ j, G.A j, (∏ j : Fin n, (Function.update μ' i (pureStrat a₀) j).1 (x j)) * G.U x i
    have hrew : ∑ x : ∀ j, G.A j,
        (∏ j : Fin n, (Function.update μ' i (pureStrat a₀) j).1 (x j)) * G.U x i =
        ∑ x : ∀ j, G.A j,
          (∏ j : Fin n, (Function.update μ' i (pureStrat a₀) j).1 (x j)) *
            G.U (Function.update x i a₀) i := by
      refine Finset.sum_congr rfl fun x _ => ?_
      by_cases hx : x i = a₀
      · have hupd : Function.update x i a₀ = x := by rw [← hx, Function.update_eq_self]
        rw [hupd]
      · have hzero : (∏ j : Fin n, (Function.update μ' i (pureStrat a₀) j).1 (x j)) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hx])
        rw [hzero, zero_mul, zero_mul]
    rw [hrew]
    exact finMin_le_sum_prod_simplex (Function.update μ' i (pureStrat a₀))
      (fun x => G.U (Function.update x i a₀) i)
  exact le_trans hle_inner (le_cMax hcont_mm (pureStrat a₀))

/-- **Proposition 12.2 (Sub-Max for Mixed ROSE, Post 4 line 694)**:
Every player's mixed ROSE value is at most their maximum pure base-game payoff `maxPayoff G i`! -/
theorem mixedRoseVal_le_max (G : NPlayerGame n ℝ) (i : Fin n) :
    mixedRoseVal G i ≤ maxPayoff G i := by
  have h1 := compactRoseVal_le_max G.mixed i
  have h2 : compactMaxPayoff G.mixed i = maxPayoff G i :=
    cMax_expected_eq_finMax (fun x : ∀ j, G.A j => G.U x i)
  rwa [h2] at h1

/-- **Proposition 10 (Part 1 — Null Player gets `0`)**. -/
theorem mixedRoseVal_nullPlayer (G : NPlayerGame n ℝ) (i : Fin n) (hnull : ∀ x, G.U x i = 0) :
    mixedRoseVal G i = 0 := by
  refine compactRoseVal_nullPlayer G.mixed i fun μ => ?_
  change ∑ x : ∀ j, G.A j, (∏ j : Fin n, (μ j).1 (x j)) * G.U x i = 0
  simp [hnull]

/-- Remove player `c : Fin (n + 1)` from a finite `(n + 1)`-player game. -/
noncomputable def NPlayerGame.removePlayer (G : NPlayerGame (n + 1) ℝ) (c : Fin (n + 1)) :
    NPlayerGame n ℝ where
  A j := G.A (c.succAbove j)
  U y j := G.U (c.insertNth (Classical.arbitrary (G.A c)) y) (c.succAbove j)

/-- **Proposition 10 (Part 2 — Full Null-Player Removal for Mixed ROSE, Post 4 line 674)**:
Removing a 1-action null player `c` (`Subsingleton (G.A c)` and `∀ x, G.U x c = 0`) leaves
every other player's mixed ROSE value identically unchanged! -/
theorem mixedRoseVal_removeNull (G : NPlayerGame (n + 1) ℝ) (c : Fin (n + 1))
    [Subsingleton (G.A c)] (hnull : ∀ x, G.U x c = 0) (j : Fin n) :
    mixedRoseVal G (c.succAbove j) = mixedRoseVal (G.removePlayer c) j := by
  have hnull_m : ∀ μ : ∀ i, G.mixed.S i, G.mixed.U μ c = 0 := fun μ => by
    change ∑ x : ∀ i, G.A i, (∏ i : Fin (n + 1), (μ i).1 (x i)) * G.U x c = 0
    simp [hnull]
  have h1 := @compactRoseVal_removeNull n G.mixed c
    (inferInstanceAs (Subsingleton (Simplex (G.A c)))) hnull_m j
  rw [show mixedRoseVal G (c.succAbove j) = compactRoseVal G.mixed (c.succAbove j) from rfl, h1]
  -- Show `(G.mixed).removePlayer c` has the exact same payoffs as `(G.removePlayer c).mixed`:
  refine compactRoseVal_surjective_invariance (G.removePlayer c).mixed (G.mixed.removePlayer c)
    (fun _ => id) (fun _ => Function.surjective_id) (fun μ k => ?_) j
  let μ' : ∀ i : Fin n, Simplex (G.A (c.succAbove i)) := μ
  change ∑ x : ∀ i, G.A i,
      (∏ i : Fin (n + 1),
        (c.insertNth (α := fun i => Simplex (G.A i))
          (Classical.arbitrary (Simplex (G.A c))) μ' i).1 (x i)) *
        G.U x (c.succAbove k) =
    ∑ y : ∀ i : Fin n, G.A (c.succAbove i),
      (∏ i : Fin n, (μ' i).1 (y i)) *
        G.U (c.insertNth (Classical.arbitrary (G.A c)) y) (c.succAbove k)
  let e : (∀ i : Fin n, G.A (c.succAbove i)) ≃ (∀ i : Fin (n + 1), G.A i) :=
    { toFun := fun y => c.insertNth (Classical.arbitrary (G.A c)) y
      invFun := fun x => c.removeNth x
      left_inv := fun y => by funext i; simp [Fin.removeNth]
      right_inv := fun x => removeNth_eq_of_insertNth c x }
  rw [← Equiv.sum_comp e]
  refine Finset.sum_congr rfl fun y _ => ?_
  congr 1
  rw [Fin.prod_univ_succAbove _ c]
  have hc1 : (c.insertNth (α := fun i => Simplex (G.A i))
      (Classical.arbitrary (Simplex (G.A c))) μ' c).1 (e y c) = 1 := by
    simp only [Fin.insertNth_apply_same]
    have hu : (Finset.univ : Finset (G.A c)) = {e y c} := by
      ext a; simp [Subsingleton.elim a (e y c)]
    have hsum := (Classical.arbitrary (Simplex (G.A c))).2.2
    rw [← Finset.sum_singleton (Classical.arbitrary (Simplex (G.A c))).1 (e y c), ← hu]
    exact hsum
  rw [hc1, one_mul]
  refine Finset.prod_congr rfl fun i _ => ?_
  simp [e]

/-! #### Proposition 3: Scaling, Parallel Additivity (with Correlated Mixtures!), & Shift -/

/-- Marginalization lemma for product action spaces: for any joint profile
`μ : ∀ i, Simplex (A i × B i)`, the expected value of a function depending only on the
first coordinates equals the expectation under the first marginals `fun i => (μ i).marg₁`! -/
theorem sum_prod_simplex_fst {A B : Fin n → Type*} [∀ i, Fintype (A i)] [∀ i, Fintype (B i)]
    (μ : ∀ i, Simplex (A i × B i)) (f : (∀ i, A i) → ℝ) :
    ∑ x : ∀ i, A i × B i, (∏ i : Fin n, (μ i).1 (x i)) * f (fun j => (x j).1) =
    ∑ a : ∀ i, A i, (∏ i : Fin n, (μ i).marg₁.1 (a i)) * f a := by
  let e : ((∀ i, A i) × (∀ i, B i)) ≃ (∀ i, A i × B i) :=
    { toFun := fun p i => (p.1 i, p.2 i)
      invFun := fun x => (fun i => (x i).1, fun i => (x i).2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  dsimp only [e, Equiv.coe_fn_mk]
  rw [← Finset.sum_mul]
  congr 1
  change ∑ b : ∀ i, B i, ∏ i : Fin n, (μ i).1 (a i, b i) =
    ∏ i : Fin n, ∑ b : B i, (μ i).1 (a i, b)
  exact (Fintype.prod_sum (fun i b => (μ i).1 (a i, b))).symm

/-- Symmetric marginalization lemma for the second coordinates. -/
theorem sum_prod_simplex_snd {A B : Fin n → Type*} [∀ i, Fintype (A i)] [∀ i, Fintype (B i)]
    (μ : ∀ i, Simplex (A i × B i)) (g : (∀ i, B i) → ℝ) :
    ∑ x : ∀ i, A i × B i, (∏ i : Fin n, (μ i).1 (x i)) * g (fun j => (x j).2) =
    ∑ b : ∀ i, B i, (∏ i : Fin n, (μ i).marg₂.1 (b i)) * g b := by
  let e : ((∀ i, B i) × (∀ i, A i)) ≃ (∀ i, A i × B i) :=
    { toFun := fun p i => (p.2 i, p.1 i)
      invFun := fun x => (fun i => (x i).2, fun i => (x i).1)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun b _ => ?_
  dsimp only [e, Equiv.coe_fn_mk]
  rw [← Finset.sum_mul]
  congr 1
  change ∑ a : ∀ i, A i, ∏ i : Fin n, (μ i).1 (a i, b i) =
    ∏ i : Fin n, ∑ a : A i, (μ i).1 (a, b i)
  exact (Fintype.prod_sum (fun i a => (μ i).1 (a, b i))).symm

/-- Single-coordinate marginalization lemma: for any function `h : A m → ℝ` of player `m`'s
action alone, the expected value over `μ` equals `∑ a : A m, (μ m).1 a * h a`. -/
theorem sum_prod_simplex_coord {A : Fin n → Type*} [∀ i, Fintype (A i)]
    (μ : ∀ i, Simplex (A i)) (m : Fin n) (h : A m → ℝ) :
    ∑ x : ∀ i, A i, (∏ i : Fin n, (μ i).1 (x i)) * h (x m) =
    ∑ a : A m, (μ m).1 a * h a := by
  have hterm : ∀ x : ∀ i, A i,
      (∏ i : Fin n, (μ i).1 (x i)) * h (x m) =
      ∏ i : Fin n, (if hi : i = m then (μ m).1 (hi ▸ x i) * h (hi ▸ x i) else (μ i).1 (x i)) := by
    intro x
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ m),
      ← Finset.mul_prod_erase _ _ (Finset.mem_univ m)]
    simp only [↓reduceDIte]
    have hrest : ∏ i ∈ Finset.univ.erase m,
        (if hi : i = m then (μ m).1 (hi ▸ x i) * h (hi ▸ x i) else (μ i).1 (x i)) =
        ∏ i ∈ Finset.univ.erase m, (μ i).1 (x i) := by
      refine Finset.prod_congr rfl fun i hi => ?_
      have hne : i ≠ m := (Finset.mem_erase.mp hi).1
      simp [hne]
    rw [hrest]; ring
  simp_rw [hterm]
  rw [← Fintype.prod_sum (fun i (a : A i) =>
        if hi : i = m then (μ m).1 (hi ▸ a) * h (hi ▸ a) else (μ i).1 a),
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ m)]
  have hother : ∏ i ∈ Finset.univ.erase m,
      ∑ a : A i, (if hi : i = m then (μ m).1 (hi ▸ a) * h (hi ▸ a) else (μ i).1 a) = 1 := by
    refine Finset.prod_eq_one fun i hi => ?_
    have hne : i ≠ m := (Finset.mem_erase.mp hi).1
    simp only [hne, ↓reduceDIte]
    exact (μ i).2.2
  rw [hother, mul_one]
  simp

theorem mixedRoseVal_scale (G : NPlayerGame n ℝ) (i : Fin n) {d : ℝ} (hd : 0 ≤ d) :
    mixedRoseVal (G.scale d) i = d * mixedRoseVal G i := by
  have hU : ∀ (μ : ∀ j, Simplex (G.A j)) (k : Fin n),
      (G.scale d).mixed.U μ k = (G.mixed.scale d).U μ k := fun μ k => by
    change ∑ x : ∀ j, G.A j, (∏ j : Fin n, (μ j).1 (x j)) * (d * G.U x k) =
      d * ∑ x : ∀ j, G.A j, (∏ j : Fin n, (μ j).1 (x j)) * G.U x k
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => by ring
  have h1 := compactRoseVal_surjective_invariance (G.mixed.scale d) (G.scale d).mixed
    (fun _ => id) (fun _ => Function.surjective_id) hU i
  unfold mixedRoseVal
  rw [h1, compactRoseVal_scale G.mixed i hd]

/-- **Proposition 3.1/3.2 (Parallel-Game Additivity with Correlated Mixtures)**:
Even though `(G.parallelAdd H).mixed` allows players to correlate their mixed choices across
`G` and `H` (`Simplex (G.A i × H.A i)`), `mixedRoseVal` is strictly additive! -/
theorem mixedRoseVal_parallelAdd (G H : NPlayerGame n ℝ) (i : Fin n) :
    mixedRoseVal (G.parallelAdd H) i = mixedRoseVal G i + mixedRoseVal H i := by
  have h1 := compactRoseVal_surjective_invariance (G.mixed.parallelAdd H.mixed)
    (G.parallelAdd H).mixed
    (fun j p => (p.marg₁, p.marg₂))
    (fun _ => Simplex.margPair_surjective)
    (fun μ k => by
      change ∑ x : ∀ j, G.A j × H.A j,
          (∏ j : Fin n, (μ j).1 (x j)) * (G.U (fun j => (x j).1) k + H.U (fun j => (x j).2) k) =
        expectedPayoff G (fun j => (μ j).marg₁) k + expectedPayoff H (fun j => (μ j).marg₂) k
      simp_rw [mul_add, Finset.sum_add_distrib]
      rw [sum_prod_simplex_fst μ (fun a => G.U a k),
        sum_prod_simplex_snd μ (fun b => H.U b k)]
      rfl) i
  unfold mixedRoseVal
  rw [h1, compactRoseVal_parallelAdd]

theorem mixedRoseVal_linear (G H : NPlayerGame n ℝ) (i : Fin n)
    {d e : ℝ} (hd : 0 ≤ d) (he : 0 ≤ e) :
    mixedRoseVal ((G.scale d).parallelAdd (H.scale e)) i =
      d * mixedRoseVal G i + e * mixedRoseVal H i := by
  rw [mixedRoseVal_parallelAdd, mixedRoseVal_scale G i hd, mixedRoseVal_scale H i he]

theorem mixedRoseVal_shift (G : NPlayerGame n ℝ) (c : Fin n → ℝ) (i : Fin n) :
    mixedRoseVal (G.shift c) i = mixedRoseVal G i + c i := by
  have h1 := compactRoseVal_surjective_invariance (G.mixed.shift c) (G.shift c).mixed
    (fun _ => id) (fun _ => Function.surjective_id)
    (fun μ k => by
      let μ' : ∀ j, Simplex (G.A j) := μ
      change ∑ x : ∀ j, G.A j, (∏ j : Fin n, (μ' j).1 (x j)) * (G.U x k + c k) =
        expectedPayoff G μ' k + c k
      simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, prod_simplex_sum_eq_one μ',
        one_mul]
      rfl) i
  unfold mixedRoseVal
  rw [h1, compactRoseVal_shift]

/-! #### Proposition 5: Lipschitz Continuity of Mixed ROSE -/

theorem mixedRoseVal_lipschitz
    (A : Fin n → Type*) [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    (U₁ U₂ : (∀ i, A i) → Fin n → ℝ) (i : Fin n) {ε : ℝ} (hε : 0 ≤ ε)
    (hdiff : ∀ (x : ∀ j, A j) (j : Fin n), |U₁ x j - U₂ x j| ≤ ε) :
    |mixedRoseVal ⟨A, U₁⟩ i - mixedRoseVal ⟨A, U₂⟩ i| ≤ (2 : ℝ) ^ n * (n : ℝ) * ε := by
  refine compactRoseVal_lipschitz (fun j => Simplex (A j))
    (expectedPayoff ⟨A, U₁⟩) (expectedPayoff ⟨A, U₂⟩)
    (continuous_expectedPayoff ⟨A, U₁⟩) (continuous_expectedPayoff ⟨A, U₂⟩) i hε ?_
  intro μ j
  unfold expectedPayoff
  rw [← Finset.sum_sub_distrib]
  have h1 : |∑ x : ∀ k, A k, ((∏ k : Fin n, (μ k).1 (x k)) * U₁ x j -
      (∏ k : Fin n, (μ k).1 (x k)) * U₂ x j)| ≤
      ∑ x : ∀ k, A k, |(∏ k : Fin n, (μ k).1 (x k)) * (U₁ x j - U₂ x j)| := by
    have heq : (fun x : ∀ k, A k => (∏ k : Fin n, (μ k).1 (x k)) * U₁ x j -
        (∏ k : Fin n, (μ k).1 (x k)) * U₂ x j) =
        fun x => (∏ k : Fin n, (μ k).1 (x k)) * (U₁ x j - U₂ x j) := funext fun x => by ring
    rw [heq]
    exact Finset.abs_sum_le_sum_abs _ _
  have h2 : ∑ x : ∀ k, A k, |(∏ k : Fin n, (μ k).1 (x k)) * (U₁ x j - U₂ x j)| ≤
      ∑ x : ∀ k, A k, (∏ k : Fin n, (μ k).1 (x k)) * ε := by
    refine Finset.sum_le_sum fun x _ => ?_
    have hnonneg : 0 ≤ ∏ k : Fin n, (μ k).1 (x k) :=
      Finset.prod_nonneg fun k _ => (μ k).2.1 (x k)
    rw [abs_mul, abs_of_nonneg hnonneg]
    exact mul_le_mul_of_nonneg_left (hdiff x j) hnonneg
  rw [← Finset.sum_mul, prod_simplex_sum_eq_one μ, one_mul] at h2
  exact le_trans h1 h2

/-! #### Proposition 6: FULL Mixture Redundancy Invariance (Post 4, Desideratum 5 & Prop 6.2) -/

/-- **Proposition 6 — Full Mixture Redundancy Invariance (`mixedRoseVal_mixture_invariance`)**:
Suppose `G'` is obtained from `G` by replacing/expanding each player `i`'s action set `G.A i`
to `G'.A i` such that:
1. Every action `a' : G'.A i` is payoff-equivalent to a **probabilistic mixture**
   `K i a' : Simplex (G.A i)` of `G`'s actions (for all profiles `x'`, `G'.U x' k` equals the
   expected payoff in `G` under `fun j => K j (x' j)`), and
2. Every original pure action `a : G.A i` is still available in `G'.A i` (via `ι i a` with
   `K i (ι i a) = pureStrat a`).

Then `mixedRoseVal G' k = mixedRoseVal G k` for ALL players `k`!
(Note: This full probabilistic-mixture redundancy invariance **FAILS** for pure-action ROSE.) -/
theorem mixedRoseVal_mixture_invariance (G G' : NPlayerGame n ℝ)
    [∀ i, DecidableEq (G.A i)]
    (K : ∀ i, G'.A i → Simplex (G.A i))
    (ι : ∀ i, G.A i → G'.A i)
    (hι : ∀ i a, K i (ι i a) = pureStrat a)
    (hU : ∀ (x' : ∀ i, G'.A i) (k : Fin n),
      G'.U x' k = expectedPayoff G (fun i => K i (x' i)) k)
    (i : Fin n) :
    mixedRoseVal G' i = mixedRoseVal G i := by
  have hsurj : ∀ j : Fin n, Function.Surjective (Simplex.pushforward (K j)) := by
    intro j p
    classical
    refine ⟨Simplex.map (ι j) p, Subtype.ext (funext fun a => ?_)⟩
    change ∑ b' : G'.A j, (∑ a' : G.A j, p.1 a' * (pureStrat (ι j a')).1 b') * (K j b').1 a = p.1 a
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    have hinner : ∀ a' : G.A j,
        ∑ b' : G'.A j, p.1 a' * (pureStrat (ι j a')).1 b' * (K j b').1 a =
          p.1 a' * (pureStrat a').1 a := fun a' => by
      rw [Finset.sum_eq_single (ι j a')]
      · simp [hι j a']
      · intro b' _ hb'; simp [hb']
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [Finset.sum_congr rfl fun a' _ => hinner a', Finset.sum_eq_single a]
    · simp
    · intro a' _ ha'; simp [Ne.symm ha']
    · intro h; exact absurd (Finset.mem_univ a) h
  refine compactRoseVal_surjective_invariance G.mixed G'.mixed
    (fun j => Simplex.pushforward (K j)) hsurj (fun μ' k => ?_) i
  change ∑ x' : ∀ j, G'.A j, (∏ j : Fin n, (μ' j).1 (x' j)) * G'.U x' k =
    ∑ x : ∀ j, G.A j, (∏ j : Fin n, (Simplex.pushforward (K j) (μ' j)).1 (x j)) * G.U x k
  simp_rw [hU, expectedPayoff, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  have hfactor : ∑ x' : ∀ j, G'.A j,
      (∏ j : Fin n, (μ' j).1 (x' j)) * ((∏ j : Fin n, (K j (x' j)).1 (x j)) * G.U x k) =
      (∑ x' : ∀ j, G'.A j, ∏ j : Fin n, (μ' j).1 (x' j) * (K j (x' j)).1 (x j)) * G.U x k := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun x' _ => ?_
    rw [Finset.prod_mul_distrib, mul_assoc]
  rw [hfactor]
  congr 1
  change ∑ x' : ∀ j, G'.A j, ∏ j : Fin n, (μ' j).1 (x' j) * (K j (x' j)).1 (x j) =
    ∏ j : Fin n, ∑ b' : G'.A j, (μ' j).1 b' * (K j b').1 (x j)
  exact (Fintype.prod_sum (fun j b' => (μ' j).1 b' * (K j b').1 (x j))).symm

/-! #### Propositions 7 & 8: Threat-Resistance & Money-Redundancy (with Correlated Mixtures!) -/

/-- **Master Perturbation Invariance for Mixed ROSE (`mixedRoseVal_perturb_invariance`)**:
Even with correlated mixtures over `G.A i × D i`, any non-productive perturbation kit
(`∀ i d S, i ∈ S → ∑_{j ∈ S} δ i d j ≤ 0`, with a `0` option) leaves `mixedRoseVal` invariant! -/
theorem mixedRoseVal_perturb_invariance (G : NPlayerGame n ℝ)
    (D : Fin n → Type*) [∀ i, Fintype (D i)] [∀ i, Nonempty (D i)]
    (δ : ∀ i, D i → Fin n → ℝ)
    (hzero : ∀ i, ∃ d₀ : D i, ∀ j, δ i d₀ j = 0)
    (hnonpos : ∀ (i : Fin n) (d : D i) (S : Finset (Fin n)), i ∈ S → ∑ j ∈ S, δ i d j ≤ 0)
    (i : Fin n) :
    mixedRoseVal (G.addPerturb D δ) i = mixedRoseVal G i := by
  let δm : ∀ j, Simplex (D j) → Fin n → ℝ := fun j q k => ∑ d : D j, q.1 d * δ j d k
  have hδm : ∀ j k, Continuous (fun q : Simplex (D j) => δm j q k) := fun j k =>
    continuous_finsetSum Finset.univ fun d _ => (continuous_simplex_apply d).mul continuous_const
  have h1 := compactRoseVal_surjective_invariance
    (G.mixed.addPerturb (fun j => Simplex (D j)) δm hδm)
    (G.addPerturb D δ).mixed
    (fun j p => (p.marg₁, p.marg₂))
    (fun _ => Simplex.margPair_surjective)
    (fun μ k => by
      let μ' : ∀ j, Simplex (G.A j × D j) := μ
      change ∑ x : ∀ j, G.A j × D j,
          (∏ j : Fin n, (μ' j).1 (x j)) *
            (G.U (fun j => (x j).1) k + ∑ m : Fin n, δ m (x m).2 k) =
        expectedPayoff G (fun j => (μ' j).marg₁) k + ∑ m : Fin n, δm m (μ' m).marg₂ k
      simp_rw [mul_add, Finset.sum_add_distrib]
      congr 1
      · exact sum_prod_simplex_fst μ' (fun a => G.U a k)
      · simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [sum_prod_simplex_coord μ' m (fun ad => δ m ad.2 k)]
        change ∑ ad : G.A m × D m, (μ' m).1 ad * δ m ad.2 k =
          ∑ d : D m, (∑ a : G.A m, (μ' m).1 (a, d)) * δ m d k
        rw [Fintype.sum_prod_type_right]
        refine Finset.sum_congr rfl fun d _ => ?_
        rw [Finset.sum_mul]) i
  have hzero_m : ∀ j, ∃ q₀ : Simplex (D j), ∀ k, δm j q₀ k = 0 := by
    classical
    intro j
    rcases hzero j with ⟨d₀, hd₀⟩
    refine ⟨pureStrat d₀, fun k => ?_⟩
    change ∑ d : D j, (pureStrat d₀).1 d * δ j d k = 0
    rw [Finset.sum_eq_single d₀]
    · simp [hd₀ k]
    · intro d _ hd; simp [hd]
    · intro h; exact absurd (Finset.mem_univ d₀) h
  have hnonpos_m : ∀ (j : Fin n) (q : Simplex (D j)) (S : Finset (Fin n)),
      j ∈ S → ∑ k ∈ S, δm j q k ≤ 0 := fun j q S hjS => by
    change ∑ k ∈ S, ∑ d : D j, q.1 d * δ j d k ≤ 0
    rw [Finset.sum_comm]
    refine Finset.sum_nonpos fun d _ => ?_
    rw [← Finset.mul_sum]
    exact mul_nonpos_of_nonneg_of_nonpos (q.2.1 d) (hnonpos j d S hjS)
  unfold mixedRoseVal
  rw [h1, compactRoseVal_perturb_invariance G.mixed (fun j => Simplex (D j)) δm hδm hzero_m
    hnonpos_m i]

/-- **Proposition 7.2 (Threat-Resistance for Mixed ROSE, Post 4 line 644)**. -/
theorem mixedRoseVal_threat_resistant (G : NPlayerGame n ℝ)
    (D : Fin n → Type*) [∀ i, Fintype (D i)] [∀ i, Nonempty (D i)]
    (δ : ∀ i, D i → Fin n → ℝ)
    (hzero : ∀ i, ∃ d₀ : D i, ∀ j, δ i d₀ j = 0)
    (hburn : ∀ i d j, δ i d j ≤ 0) (i : Fin n) :
    mixedRoseVal (G.addPerturb D δ) i = mixedRoseVal G i :=
  mixedRoseVal_perturb_invariance G D δ hzero
    (fun k d _ _ => Finset.sum_nonpos fun j _ => hburn k d j) i

/-- **Proposition 8.2 (Money-Redundancy for Mixed ROSE, Post 4 line 654)**. -/
theorem mixedRoseVal_money_redundant (G : NPlayerGame n ℝ)
    (D : Fin n → Type*) [∀ i, Fintype (D i)] [∀ i, Nonempty (D i)]
    (δ : ∀ i, D i → Fin n → ℝ)
    (hzero : ∀ i, ∃ d₀ : D i, ∀ j, δ i d₀ j = 0)
    (hbal : ∀ i d, ∑ j : Fin n, δ i d j = 0)
    (hpay : ∀ i d j, j ≠ i → 0 ≤ δ i d j) (i : Fin n) :
    mixedRoseVal (G.addPerturb D δ) i = mixedRoseVal G i := by
  refine mixedRoseVal_perturb_invariance G D δ hzero (fun k d S hkS => ?_) i
  have hsplit : (∑ j ∈ S, δ k d j) + (∑ j ∈ Finset.univ \ S, δ k d j) = 0 := by
    rw [← Finset.sum_union Finset.disjoint_sdiff,
      Finset.union_sdiff_of_subset (Finset.subset_univ S)]
    exact hbal k d
  have hcompl_nonneg : 0 ≤ ∑ j ∈ Finset.univ \ S, δ k d j := by
    refine Finset.sum_nonneg fun j hj => hpay k d j fun heq => ?_
    exact (Finset.mem_sdiff.mp hj).2 (heq ▸ hkS)
  linarith

/-! #### Proposition 9 & Proposition 13: Symmetry & First-Mover Action Monotonicity -/

/-- Lift an equivalence `α ≃ β` to an equivalence `Simplex α ≃ Simplex β`. -/
def simplexEquiv {α β : Type*} [Fintype α] [Fintype β] (e : α ≃ β) :
    Simplex α ≃ Simplex β where
  toFun p := ⟨fun b => p.1 (e.symm b),
    ⟨fun b => p.2.1 _, by rw [Equiv.sum_comp e.symm p.1, p.2.2]⟩⟩
  invFun q := ⟨fun a => q.1 (e a),
    ⟨fun a => q.2.1 _, by rw [Equiv.sum_comp e q.1, q.2.2]⟩⟩
  left_inv p := Subtype.ext (funext fun a => by simp)
  right_inv q := Subtype.ext (funext fun b => by simp)

/-- **Proposition 9 (Symmetry of Mixed ROSE, Post 4 line 668)**. -/
theorem mixedRoseVal_symmetric (G : NPlayerGame n ℝ) (τ : Equiv.Perm (Fin n))
    (e : ∀ j, G.A (τ.symm j) ≃ G.A j)
    (hU : ∀ (x : ∀ j, G.A j) (i : Fin n),
      G.U (fun j => e j (x (τ.symm j))) (τ i) = G.U x i) (i : Fin n) :
    mixedRoseVal G (τ i) = mixedRoseVal G i := by
  refine compactRoseVal_symmetric G.mixed τ (fun j => simplexEquiv (e j)) (fun μ k => ?_) i
  let μ' : ∀ j, Simplex (G.A j) := μ
  change ∑ y : ∀ j, G.A j,
      (∏ j : Fin n, (μ' (τ.symm j)).1 ((e j).symm (y j))) * G.U y (τ k) =
    ∑ x : ∀ j, G.A j, (∏ j : Fin n, (μ' j).1 (x j)) * G.U x k
  let push : (∀ j, G.A j) ≃ (∀ j, G.A j) :=
    { toFun := fun x j => e j (x (τ.symm j))
      invFun := fun y k => cast (congrArg G.A (τ.symm_apply_apply k)) ((e (τ k)).symm (y (τ k)))
      left_inv := fun x => funext fun k => by
        have h1 : ∀ (m : Fin n) (hm : m = k),
            cast (congrArg G.A hm) (x m) = x k := fun m hm => by subst hm; rfl
        simp only [Equiv.symm_apply_apply]
        exact h1 (τ.symm (τ k)) (τ.symm_apply_apply k)
      right_inv := fun y => funext fun j => by
        dsimp only
        have hcast : ∀ (m : Fin n) (hm : τ m = j),
            cast (congrArg G.A (τ.symm_apply_apply m)) ((e (τ m)).symm (y (τ m))) =
            cast (congrArg G.A (by rw [← hm, τ.symm_apply_apply])) ((e j).symm (y j)) := by
          intro m hm; subst hm; rfl
        rw [hcast (τ.symm j) (τ.apply_symm_apply j)]
        exact Equiv.apply_symm_apply (e j) (y j) }
  rw [← Equiv.sum_comp push]
  refine Finset.sum_congr rfl fun x _ => ?_
  have hprod : ∏ j : Fin n, (μ' (τ.symm j)).1 ((e j).symm (push x j)) =
      ∏ j : Fin n, (μ' j).1 (x j) := by
    have hpt : ∀ j : Fin n, (μ' (τ.symm j)).1 ((e j).symm (push x j)) =
        (μ' (τ.symm j)).1 (x (τ.symm j)) := fun j => by simp [push]
    simp_rw [hpt]
    exact Equiv.prod_comp τ.symm (fun j => (μ' j).1 (x j))
  rw [hprod]
  dsimp only [push, Equiv.coe_fn_mk]
  rw [hU x k]

/-- **Proposition 13 (First-Mover Action Monotonicity for Mixed ROSE, Post 4 line 698)**. -/
theorem mixedInitVal_first_action_mono (G G' : NPlayerGame n ℝ) (hn : 0 < n)
    (σ : Equiv.Perm (Fin n))
    (e : ∀ j, j ≠ σ ⟨0, hn⟩ → G.A j ≃ G'.A j)
    (ι : G.A (σ ⟨0, hn⟩) → G'.A (σ ⟨0, hn⟩))
    (hU : ∀ (x : ∀ j, G.A j) (k : Fin n),
      G'.U (fun j => if h : j = σ ⟨0, hn⟩ then h ▸ ι (x (σ ⟨0, hn⟩)) else e j h (x j)) k =
        G.U x k) :
    mixedInitVal G σ ⟨0, hn⟩ ≤ mixedInitVal G' σ ⟨0, hn⟩ := by
  classical
  refine compactInitVal_first_action_mono G.mixed G'.mixed hn σ
    (fun j hj => simplexEquiv (e j hj)) (Simplex.map ι) (fun μ k => ?_)
  let μ' : ∀ j, Simplex (G.A j) := μ
  change ∑ y : ∀ j, G'.A j,
      (∏ j : Fin n, (if h : j = σ ⟨0, hn⟩ then h ▸ Simplex.map ι (μ' (σ ⟨0, hn⟩))
        else simplexEquiv (e j h) (μ' j)).1 (y j)) * G'.U y k =
    ∑ x : ∀ j, G.A j, (∏ j : Fin n, (μ' j).1 (x j)) * G.U x k
  -- Pushforward each `x : ∀ j, G.A j` via `emb x`:
  let emb : (∀ j, G.A j) → (∀ j, G'.A j) :=
    fun x j => if h : j = σ ⟨0, hn⟩ then h ▸ ι (x (σ ⟨0, hn⟩)) else e j h (x j)
  have hRHS : ∑ x : ∀ j, G.A j, (∏ j : Fin n, (μ' j).1 (x j)) * G.U x k =
      ∑ x : ∀ j, G.A j, (∏ j : Fin n, (μ' j).1 (x j)) * G'.U (emb x) k :=
    Finset.sum_congr rfl fun x _ => by rw [hU x k]
  rw [hRHS]
  -- Expand `(Simplex.map ι (μ' (σ ⟨0, hn⟩))).1 (y (σ ⟨0, hn⟩))`:
  have hprob : ∀ y : ∀ j, G'.A j,
      ∏ j : Fin n, (if h : j = σ ⟨0, hn⟩ then h ▸ Simplex.map ι (μ' (σ ⟨0, hn⟩))
        else simplexEquiv (e j h) (μ' j)).1 (y j) =
      ∑ x : ∀ j, G.A j, if emb x = y then ∏ j : Fin n, (μ' j).1 (x j) else 0 := by
    intro y
    have hsplit : ∀ j : Fin n,
        (if h : j = σ ⟨0, hn⟩ then h ▸ Simplex.map ι (μ' (σ ⟨0, hn⟩))
          else simplexEquiv (e j h) (μ' j)).1 (y j) =
        ∑ a : G.A j, if (if h : j = σ ⟨0, hn⟩ then h ▸ ι (h ▸ a) else e j h a) = y j
          then (μ' j).1 a else 0 := by
      intro j
      by_cases hj : j = σ ⟨0, hn⟩
      · subst hj
        simp only [↓reduceDIte, Simplex.map, Simplex.pushforward, pureStrat_apply]
        refine Finset.sum_congr rfl fun a _ => ?_
        by_cases hya : y (σ ⟨0, hn⟩) = ι a
        · simp [hya]
        · have hne : ι a ≠ y (σ ⟨0, hn⟩) := fun h => hya h.symm
          simp [hya, hne]
      · simp only [hj, ↓reduceDIte, simplexEquiv, Equiv.coe_fn_mk]
        rw [Finset.sum_eq_single ((e j hj).symm (y j))]
        · simp
        · intro a _ ha
          have hne : e j hj a ≠ y j := fun h => ha (by rw [← h, Equiv.symm_apply_apply])
          simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
    simp_rw [hsplit]
    rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hxy : emb x = y
    · simp only [hxy, ↓reduceIte]
      refine Finset.prod_congr rfl fun j _ => ?_
      have hj_eq : (if h : j = σ ⟨0, hn⟩ then h ▸ ι (h ▸ x j) else e j h (x j)) = y j := by
        have h1 := congrFun hxy j
        dsimp [emb] at h1
        by_cases hj : j = σ ⟨0, hn⟩
        · subst hj; simpa using h1
        · simpa [hj] using h1
      simp [hj_eq]
    · simp only [hxy, ↓reduceIte]
      have hex : ∃ j, emb x j ≠ y j := by
        by_contra hall; push Not at hall; exact hxy (funext hall)
      rcases hex with ⟨j, hjne⟩
      refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
      have hne' : (if h : j = σ ⟨0, hn⟩ then h ▸ ι (h ▸ x j) else e j h (x j)) ≠ y j := by
        dsimp [emb] at hjne
        by_cases hj : j = σ ⟨0, hn⟩
        · subst hj; simpa using hjne
        · simpa [hj] using hjne
      simp [hne']
  simp_rw [hprob, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_eq_single (emb x)]
  · simp
  · intro y _ hy; simp [Ne.symm hy]
  · intro h; exact absurd (Finset.mem_univ _) h

end MixedFiniteROSE

/-! ### §3 2-Player Mixed ROSE (`mixedRose2₁`, `mixedRose2₂`) & Payoff Dominance -/

section TwoPlayerMixedROSE

variable {A B : Type*} [Fintype A] [Nonempty A] [Fintype B] [Nonempty B]

/-- Expected payoff in a 2-player game under mixed strategies `(ν, w)`. -/
def exp2 (u : A → B → ℝ) (ν : Simplex A) (w : Simplex B) : ℝ :=
  ∑ a : A, ∑ b : B, ν.1 a * w.1 b * u a b

omit [Nonempty A] [Nonempty B] in
theorem continuous_exp2 (u : A → B → ℝ) :
    Continuous (fun p : Simplex A × Simplex B => exp2 u p.1 p.2) :=
  continuous_finsetSum _ fun a _ => continuous_finsetSum _ fun b _ =>
    (((continuous_simplex_apply a).comp continuous_fst).mul
      ((continuous_simplex_apply b).comp continuous_snd)).mul continuous_const

/-- Maximum surplus Player 1 can extract when committing to mixed strategy `ν : Simplex A`
(Post 4, line 350): `S_{1,ν} = max_b E_{ν×b}[u₁ + u₂] - max_b E_{ν×b}[u₂]`. -/
noncomputable def mixedExtractSurp₁ (G : TwoPlayerGame A B ℝ) (ν : Simplex A) : ℝ :=
  finMax (fun b : B => ∑ a : A, ν.1 a * (G.u₁ a b + G.u₂ a b)) -
  finMax (fun b : B => ∑ a : A, ν.1 a * G.u₂ a b)

/-- Maximum surplus Player 2 can extract when committing to mixed strategy `w : Simplex B`:
`S_{2,w} = max_a E_{a×w}[u₁ + u₂] - max_a E_{a×w}[u₁]`. -/
noncomputable def mixedExtractSurp₂ (G : TwoPlayerGame A B ℝ) (w : Simplex B) : ℝ :=
  finMax (fun a : A => ∑ b : B, w.1 b * (G.u₁ a b + G.u₂ a b)) -
  finMax (fun a : A => ∑ b : B, w.1 b * G.u₁ a b)

/-- Helper: `finMax` of continuous functions on a finite set is continuous. -/
theorem continuous_finMax {Z α : Type*} [TopologicalSpace Z] [Fintype α] [Nonempty α]
    {f : Z → α → ℝ} (hf : ∀ a, Continuous (fun z => f z a)) :
    Continuous (fun z : Z => finMax (f z)) := by
  classical
  have hsup : ∀ (s : Finset α) (hs : s.Nonempty),
      Continuous (fun z : Z => s.sup' hs (f z)) := by
    intro s
    refine Finset.induction_on s (fun hs => absurd hs Finset.not_nonempty_empty) ?_
    intro a s _ ih _
    by_cases hs : s.Nonempty
    · have heq : (fun z : Z => (insert a s).sup' (Finset.insert_nonempty a s) (f z)) =
          fun z : Z => max (f z a) (s.sup' hs (f z)) := by
        funext z; exact Finset.sup'_insert hs (f z)
      rw [heq]
      exact (hf a).max (ih hs)
    · rw [Finset.not_nonempty_iff_eq_empty] at hs
      subst hs
      simpa using hf a
  exact hsup Finset.univ Finset.univ_nonempty

omit [Nonempty A] in
theorem continuous_mixedExtractSurp₁ (G : TwoPlayerGame A B ℝ) :
    Continuous (mixedExtractSurp₁ G) :=
  (continuous_finMax fun _ =>
      continuous_finsetSum _ fun a _ => (continuous_simplex_apply a).mul continuous_const).sub
  (continuous_finMax fun _ =>
      continuous_finsetSum _ fun a _ => (continuous_simplex_apply a).mul continuous_const)

omit [Nonempty B] in
theorem continuous_mixedExtractSurp₂ (G : TwoPlayerGame A B ℝ) :
    Continuous (mixedExtractSurp₂ G) :=
  (continuous_finMax fun _ =>
      continuous_finsetSum _ fun b _ => (continuous_simplex_apply b).mul continuous_const).sub
  (continuous_finMax fun _ =>
      continuous_finsetSum _ fun b _ => (continuous_simplex_apply b).mul continuous_const)

/-- Player 1's mixed initiative payoff `v⁺₁(G) = max_{ν ∈ ΔA} S_{1,ν}`. -/
noncomputable def mixedInitROSE₁ (G : TwoPlayerGame A B ℝ) : ℝ := cMax (mixedExtractSurp₁ G)

/-- Player 2's mixed initiative payoff `v⁺₂(G) = max_{w ∈ ΔB} S_{2,w}`. -/
noncomputable def mixedInitROSE₂ (G : TwoPlayerGame A B ℝ) : ℝ := cMax (mixedExtractSurp₂ G)

/-- Player 1's mixed yielding payoff `v⁻₁(G) = M - v⁺₂(G)`. -/
noncomputable def mixedYieldROSE₁ (G : TwoPlayerGame A B ℝ) : ℝ :=
  maxSurplus G - mixedInitROSE₂ G

/-- Player 2's mixed yielding payoff `v⁻₂(G) = M - v⁺₁(G)`. -/
noncomputable def mixedYieldROSE₂ (G : TwoPlayerGame A B ℝ) : ℝ :=
  maxSurplus G - mixedInitROSE₁ G

/-- **2-Player Mixed ROSE Value (Post 4, lines 356–360)**. -/
noncomputable def mixedRose2₁ (G : TwoPlayerGame A B ℝ) : ℝ :=
  (mixedInitROSE₁ G + mixedYieldROSE₁ G) / 2

noncomputable def mixedRose2₂ (G : TwoPlayerGame A B ℝ) : ℝ :=
  (mixedInitROSE₂ G + mixedYieldROSE₂ G) / 2

theorem mixedRose2_closed_form (G : TwoPlayerGame A B ℝ) :
    mixedRose2₁ G = (maxSurplus G + mixedInitROSE₁ G - mixedInitROSE₂ G) / 2 ∧
    mixedRose2₂ G = (maxSurplus G + mixedInitROSE₂ G - mixedInitROSE₁ G) / 2 := by
  constructor <;> simp only [mixedRose2₁, mixedRose2₂, mixedYieldROSE₁, mixedYieldROSE₂] <;> ring

theorem mixedRose2_pareto (G : TwoPlayerGame A B ℝ) :
    mixedRose2₁ G + mixedRose2₂ G = maxSurplus G := by
  simp only [mixedRose2₁, mixedRose2₂, mixedYieldROSE₁, mixedYieldROSE₂]; ring

/-- Helper: maximizing a linear function over `Simplex α` equals `finMax`. -/
theorem cMax_simplex_linear {α : Type*} [Fintype α] [Nonempty α] (f : α → ℝ) :
    cMax (fun p : Simplex α => ∑ a : α, p.1 a * f a) = finMax f := by
  classical
  have hcont : Continuous (fun p : Simplex α => ∑ a : α, p.1 a * f a) :=
    continuous_finsetSum _ fun a _ => (continuous_simplex_apply a).mul continuous_const
  apply le_antisymm
  · refine (cMax_le_iff hcont).mpr fun p => ?_
    have hle : ∑ a : α, p.1 a * f a ≤ ∑ a : α, p.1 a * finMax f :=
      Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (le_finMax f a) (p.2.1 a)
    rw [← Finset.sum_mul, p.2.2, one_mul] at hle
    exact hle
  · rcases finMax_exists f with ⟨a₀, ha₀⟩
    rw [ha₀]
    have hval : ∑ a : α, (pureStrat a₀).1 a * f a = f a₀ := by
      rw [Finset.sum_eq_single a₀]
      · simp
      · intro a _ ha; simp [ha]
      · intro h; exact absurd (Finset.mem_univ a₀) h
    rw [← hval]
    exact le_cMax hcont (pureStrat a₀)

omit [Nonempty A] in
/-- Helper: `cMax` over `Simplex B` of `exp2 u ν w` equals `finMax_b (∑_a ν a * u a b)`. -/
theorem cMax_exp2_right (u : A → B → ℝ) (ν : Simplex A) :
    cMax (fun w : Simplex B => exp2 u ν w) = finMax (fun b : B => ∑ a : A, ν.1 a * u a b) := by
  have hfn : (fun w : Simplex B => exp2 u ν w) =
      fun w : Simplex B => ∑ b : B, w.1 b * (∑ a : A, ν.1 a * u a b) := by
    funext w
    unfold exp2
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => by ring
  rw [hfn]
  exact cMax_simplex_linear _

omit [Nonempty B] in
theorem cMax_exp2_left (u : A → B → ℝ) (w : Simplex B) :
    cMax (fun ν : Simplex A => exp2 u ν w) = finMax (fun a : A => ∑ b : B, w.1 b * u a b) := by
  have hfn : (fun ν : Simplex A => exp2 u ν w) =
      fun ν : Simplex A => ∑ a : A, ν.1 a * (∑ b : B, w.1 b * u a b) := by
    funext ν
    unfold exp2
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => by ring
  rw [hfn]
  exact cMax_simplex_linear _

/-- **2-Player Mixed ROSE Payoff Dominance (`mixedRose2_payoff_dominance`)**:
If `G.u₂ a b ≤ G.u₁ a b` for all `a, b`, then `mixedRose2₂ G ≤ mixedRose2₁ G`! -/
theorem mixedRose2_payoff_dominance (G : TwoPlayerGame A B ℝ)
    (hdom : ∀ a b, G.u₂ a b ≤ G.u₁ a b) :
    mixedRose2₂ G ≤ mixedRose2₁ G := by
  have hinit : mixedInitROSE₂ G ≤ mixedInitROSE₁ G := by
    refine (cMax_le_iff (continuous_mixedExtractSurp₂ G)).mpr fun w₀ => ?_
    rcases finMax_exists (fun a : A => ∑ b : B, w₀.1 b * (G.u₁ a b + G.u₂ a b)) with ⟨a₀, ha₀⟩
    rcases finMax_exists (fun b : B => G.u₂ a₀ b) with ⟨b₁, hb₁⟩
    have hS2 : mixedExtractSurp₂ G w₀ ≤ ∑ b : B, w₀.1 b * G.u₂ a₀ b := by
      unfold mixedExtractSurp₂
      rw [ha₀]
      have h1 := le_finMax (fun a : A => ∑ b : B, w₀.1 b * G.u₁ a b) a₀
      have hsplit : ∑ b : B, w₀.1 b * (G.u₁ a₀ b + G.u₂ a₀ b) =
          (∑ b : B, w₀.1 b * G.u₁ a₀ b) + ∑ b : B, w₀.1 b * G.u₂ a₀ b := by
        simp_rw [mul_add, Finset.sum_add_distrib]
      linarith
    have hu2 : ∑ b : B, w₀.1 b * G.u₂ a₀ b ≤ G.u₂ a₀ b₁ := by
      have hle : ∑ b : B, w₀.1 b * G.u₂ a₀ b ≤ ∑ b : B, w₀.1 b * G.u₂ a₀ b₁ :=
        Finset.sum_le_sum fun b _ =>
          mul_le_mul_of_nonneg_left (hb₁ ▸ le_finMax (fun b => G.u₂ a₀ b) b) (w₀.2.1 b)
      rw [← Finset.sum_mul, w₀.2.2, one_mul] at hle
      exact hle
    have hu12 : G.u₂ a₀ b₁ ≤ G.u₁ a₀ b₁ := hdom a₀ b₁
    classical
    have hS1 : G.u₁ a₀ b₁ ≤ mixedExtractSurp₁ G (pureStrat a₀) := by
      unfold mixedExtractSurp₁
      have hsum_pure : ∀ f : A → B → ℝ, ∀ b : B,
          ∑ a : A, (pureStrat a₀).1 a * f a b = f a₀ b := fun f b => by
        rw [Finset.sum_eq_single a₀]
        · simp
        · intro a _ ha; simp [ha]
        · intro h; exact absurd (Finset.mem_univ a₀) h
      simp_rw [hsum_pure (fun a b => G.u₁ a b + G.u₂ a b), hsum_pure G.u₂]
      rw [hb₁]
      have := le_finMax (fun b : B => G.u₁ a₀ b + G.u₂ a₀ b) b₁
      linarith
    exact le_trans (le_trans (le_trans hS2 hu2) (le_trans hu12 hS1))
      (le_cMax (continuous_mixedExtractSurp₁ G) (pureStrat a₀))
  have hcf := mixedRose2_closed_form G
  rw [hcf.1, hcf.2]
  linarith

/-- Strict 2-player Mixed Payoff Dominance: `u₂ < u₁` everywhere implies
`mixedRose2₂ G < mixedRose2₁ G`. -/
theorem mixedRose2_payoff_dominance_strict (G : TwoPlayerGame A B ℝ)
    (hdom : ∀ a b, G.u₂ a b < G.u₁ a b) :
    mixedRose2₂ G < mixedRose2₁ G := by
  have hinit : mixedInitROSE₂ G < mixedInitROSE₁ G := by
    unfold mixedInitROSE₂ mixedInitROSE₁
    rcases cMax_exists (continuous_mixedExtractSurp₂ G) with ⟨w₀, hw₀⟩
    rw [hw₀]
    rcases finMax_exists (fun a : A => ∑ b : B, w₀.1 b * (G.u₁ a b + G.u₂ a b)) with ⟨a₀, ha₀⟩
    rcases finMax_exists (fun b : B => G.u₂ a₀ b) with ⟨b₁, hb₁⟩
    have hS2 : mixedExtractSurp₂ G w₀ ≤ ∑ b : B, w₀.1 b * G.u₂ a₀ b := by
      unfold mixedExtractSurp₂
      rw [ha₀]
      have h1 := le_finMax (fun a : A => ∑ b : B, w₀.1 b * G.u₁ a b) a₀
      have hsplit : ∑ b : B, w₀.1 b * (G.u₁ a₀ b + G.u₂ a₀ b) =
          (∑ b : B, w₀.1 b * G.u₁ a₀ b) + ∑ b : B, w₀.1 b * G.u₂ a₀ b := by
        simp_rw [mul_add, Finset.sum_add_distrib]
      linarith
    have hu2 : ∑ b : B, w₀.1 b * G.u₂ a₀ b ≤ G.u₂ a₀ b₁ := by
      have hle : ∑ b : B, w₀.1 b * G.u₂ a₀ b ≤ ∑ b : B, w₀.1 b * G.u₂ a₀ b₁ :=
        Finset.sum_le_sum fun b _ =>
          mul_le_mul_of_nonneg_left (hb₁ ▸ le_finMax (fun b => G.u₂ a₀ b) b) (w₀.2.1 b)
      rw [← Finset.sum_mul, w₀.2.2, one_mul] at hle
      exact hle
    have hu12 : G.u₂ a₀ b₁ < G.u₁ a₀ b₁ := hdom a₀ b₁
    classical
    have hS1 : G.u₁ a₀ b₁ ≤ mixedExtractSurp₁ G (pureStrat a₀) := by
      unfold mixedExtractSurp₁
      have hsum_pure : ∀ f : A → B → ℝ, ∀ b : B,
          ∑ a : A, (pureStrat a₀).1 a * f a b = f a₀ b := fun f b => by
        rw [Finset.sum_eq_single a₀]
        · simp
        · intro a _ ha; simp [ha]
        · intro h; exact absurd (Finset.mem_univ a₀) h
      simp_rw [hsum_pure (fun a b => G.u₁ a b + G.u₂ a b), hsum_pure G.u₂]
      rw [hb₁]
      have := le_finMax (fun b : B => G.u₁ a₀ b + G.u₂ a₀ b) b₁
      linarith
    exact lt_of_le_of_lt (le_trans hS2 hu2)
      (lt_of_lt_of_le hu12 (le_trans hS1 (le_cMax (continuous_mixedExtractSurp₁ G) (pureStrat a₀))))
  have hcf := mixedRose2_closed_form G
  rw [hcf.1, hcf.2]
  linarith

/-- **`mixedRoseVal_two_eq_mixedRose2`**: For `n = 2`, the recursive `N`-player mixed ROSE value
coincides identically with `mixedRose2₁, mixedRose2₂`! -/
theorem mixedRoseVal_two_eq_mixedRose2 {A B : Type u} [Fintype A] [Nonempty A]
    [Fintype B] [Nonempty B] (G : TwoPlayerGame A B ℝ) :
    mixedRoseVal G.toNPlayer 0 = mixedRose2₁ G ∧
    mixedRoseVal G.toNPlayer 1 = mixedRose2₂ G := by
  let H := G.toNPlayer
  have hM : cMax (fun μ : ∀ i, H.mixed.S i => ∑ i : Fin 2, H.mixed.U μ i) = maxSurplus G := by
    change cMax (fun μ : ∀ i, Simplex (H.A i) => ∑ i : Fin 2, expectedPayoff H μ i) = maxSurplus G
    have hfun : (fun μ : ∀ i, Simplex (H.A i) => ∑ i : Fin 2, expectedPayoff H μ i) =
        fun μ : ∀ i, Simplex (H.A i) =>
          ∑ x : ∀ i, H.A i, (∏ i : Fin 2, (μ i).1 (x i)) * ∑ i : Fin 2, H.U x i :=
      funext fun μ => sum_expectedPayoff H μ
    rw [hfun, cMax_expected_eq_finMax]
    unfold maxSurplus
    let toPair : (∀ i, H.A i) → A × B := fun x => (x 0, x 1)
    let fromPair : A × B → (∀ i, H.A i) := fun p i =>
      match i with | ⟨0, _⟩ => p.1 | ⟨1, _⟩ => p.2
    rw [← finMax_comp_surj _ (fun p => ⟨fromPair p, rfl⟩ : Function.Surjective toPair)]
    congr 1; funext x; rw [Fin.sum_univ_two]; rfl
  have hexp_pair : ∀ (μ : ∀ i, Simplex (H.A i)) (f : A → B → ℝ),
      ∑ x : ∀ i, H.A i, (∏ i : Fin 2, (μ i).1 (x i)) * f (x 0) (x 1) =
      exp2 f (μ 0) (μ 1) := by
    intro μ f
    let e : A × B ≃ (∀ i, H.A i) :=
      { toFun := fun p i => match i with | ⟨0, _⟩ => p.1 | ⟨1, _⟩ => p.2
        invFun := fun x => (x 0, x 1)
        left_inv := fun _ => rfl
        right_inv := fun x => funext fun i => by fin_cases i <;> rfl }
    rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
    unfold exp2
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [Fin.prod_univ_two]; rfl
  have hf0 : Finset.univ.filter (fun k : Fin 2 => 0 ≤ k.val) = {0, 1} := by decide
  have hf1 : Finset.univ.filter (fun k : Fin 2 => 1 ≤ k.val) = {1} := by decide
  have h1_init0 : compactInitVal H.mixed 1 0 = mixedInitROSE₁ G := by
    let μ₀ : ∀ i, H.mixed.S i := Classical.arbitrary _
    change compactInitVal H.mixed 1 ⟨0, by omega⟩ = mixedInitROSE₁ G
    rw [compactInitVal_zero_eq H.mixed (by omega) 1 μ₀]
    change compactContextValAux H.mixed 1 0 1 (by omega) μ₀ = mixedInitROSE₁ G
    unfold compactContextValAux mixedInitROSE₁ mixedExtractSurp₁
    change cMax (fun ν : Simplex A =>
        cMax (fun w : Simplex B => ∑ k ∈ Finset.univ.filter (fun k : Fin 2 => 0 ≤ k.val),
          H.mixed.U (Function.update (Function.update μ₀ 0 ν) 1 w) k) -
        cMax (fun w : Simplex B => ∑ k ∈ Finset.univ.filter (fun k : Fin 2 => 1 ≤ k.val),
          H.mixed.U (Function.update (Function.update μ₀ 0 ν) 1 w) k)) = _
    congr 1; funext ν
    simp only [hf0, hf1, Finset.sum_pair (by decide : (0 : Fin 2) ≠ 1), Finset.sum_singleton]
    have hsum1 : (fun w : Simplex B =>
        H.mixed.U (Function.update (Function.update μ₀ 0 ν) 1 w) 0 +
        H.mixed.U (Function.update (Function.update μ₀ 0 ν) 1 w) 1) =
        fun w : Simplex B => exp2 (fun a b => G.u₁ a b + G.u₂ a b) ν w := by
      funext w
      let μ : ∀ i, Simplex (H.A i) := Function.update (Function.update μ₀ 0 ν) 1 w
      have hadd : H.mixed.U μ 0 + H.mixed.U μ 1 =
          ∑ x : ∀ i, H.A i,
            (∏ i : Fin 2, (μ i).1 (x i)) * (G.u₁ (x 0) (x 1) + G.u₂ (x 0) (x 1)) := by
        change expectedPayoff H μ 0 + expectedPayoff H μ 1 = _
        unfold expectedPayoff; rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun x _ => by change _ * G.u₁ _ _ + _ * G.u₂ _ _ = _; ring
      change H.mixed.U μ 0 + H.mixed.U μ 1 = _
      rw [hadd]
      exact (hexp_pair μ (fun a b => G.u₁ a b + G.u₂ a b)).trans
        (by simp [μ, Function.update]; rfl)
    have hsum2 : (fun w : Simplex B =>
        H.mixed.U (Function.update (Function.update μ₀ 0 ν) 1 w) 1) =
        fun w : Simplex B => exp2 G.u₂ ν w := by
      funext w
      let μ : ∀ i, Simplex (H.A i) := Function.update (Function.update μ₀ 0 ν) 1 w
      change ∑ x : ∀ i, H.A i, (∏ i : Fin 2, (μ i).1 (x i)) * G.u₂ (x 0) (x 1) = _
      exact (hexp_pair μ G.u₂).trans (by simp [μ, Function.update]; rfl)
    rw [hsum1, hsum2, cMax_exp2_right, cMax_exp2_right]
  have h1_init1 : compactInitVal H.mixed 1 1 = mixedYieldROSE₂ G := by
    have hp := compactInitVal_pareto H.mixed 1 (by omega)
    rw [Fin.sum_univ_two, h1_init0, hM] at hp
    unfold mixedYieldROSE₂; linarith
  let sw : Equiv.Perm (Fin 2) := Equiv.swap 0 1
  have hsw_init0 : compactInitVal H.mixed sw 0 = mixedInitROSE₂ G := by
    let μ₀ : ∀ i, H.mixed.S i := Classical.arbitrary _
    change compactInitVal H.mixed sw ⟨0, by omega⟩ = mixedInitROSE₂ G
    rw [compactInitVal_zero_eq H.mixed (by omega) sw μ₀]
    change compactContextValAux H.mixed sw 0 1 (by omega) μ₀ = mixedInitROSE₂ G
    unfold compactContextValAux mixedInitROSE₂ mixedExtractSurp₂
    have hsw0 : sw 0 = 1 := by decide
    have hsw1 : sw 1 = 0 := by decide
    change cMax (fun w : Simplex B =>
        cMax (fun ν : Simplex A => ∑ k ∈ Finset.univ.filter (fun k : Fin 2 => 0 ≤ k.val),
          H.mixed.U (Function.update (Function.update μ₀ 1 w) 0 ν) (sw k)) -
        cMax (fun ν : Simplex A => ∑ k ∈ Finset.univ.filter (fun k : Fin 2 => 1 ≤ k.val),
          H.mixed.U (Function.update (Function.update μ₀ 1 w) 0 ν) (sw k))) = _
    congr 1; funext w
    simp only [hf0, hf1, Finset.sum_pair (by decide : (0 : Fin 2) ≠ 1), Finset.sum_singleton,
      hsw0, hsw1]
    have hsum1 : (fun ν : Simplex A =>
        H.mixed.U (Function.update (Function.update μ₀ 1 w) 0 ν) 1 +
        H.mixed.U (Function.update (Function.update μ₀ 1 w) 0 ν) 0) =
        fun ν : Simplex A => exp2 (fun a b => G.u₁ a b + G.u₂ a b) ν w := by
      funext ν
      let μ : ∀ i, Simplex (H.A i) := Function.update (Function.update μ₀ 1 w) 0 ν
      have hadd : H.mixed.U μ 1 + H.mixed.U μ 0 =
          ∑ x : ∀ i, H.A i,
            (∏ i : Fin 2, (μ i).1 (x i)) * (G.u₁ (x 0) (x 1) + G.u₂ (x 0) (x 1)) := by
        change expectedPayoff H μ 1 + expectedPayoff H μ 0 = _
        unfold expectedPayoff; rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun x _ => by change _ * G.u₂ _ _ + _ * G.u₁ _ _ = _; ring
      change H.mixed.U μ 1 + H.mixed.U μ 0 = _
      rw [hadd]
      exact (hexp_pair μ (fun a b => G.u₁ a b + G.u₂ a b)).trans
        (by simp [μ, Function.update]; rfl)
    have hsum2 : (fun ν : Simplex A =>
        H.mixed.U (Function.update (Function.update μ₀ 1 w) 0 ν) 0) =
        fun ν : Simplex A => exp2 G.u₁ ν w := by
      funext ν
      let μ : ∀ i, Simplex (H.A i) := Function.update (Function.update μ₀ 1 w) 0 ν
      change ∑ x : ∀ i, H.A i, (∏ i : Fin 2, (μ i).1 (x i)) * G.u₁ (x 0) (x 1) = _
      exact (hexp_pair μ G.u₁).trans (by simp [μ, Function.update]; rfl)
    rw [hsum1, hsum2, cMax_exp2_left, cMax_exp2_left]
  have hsw_init1 : compactInitVal H.mixed sw 1 = mixedYieldROSE₁ G := by
    have hp := compactInitVal_pareto H.mixed sw (by omega)
    rw [Fin.sum_univ_two, hsw_init0, hM] at hp
    unfold mixedYieldROSE₁; linarith
  have huniv : (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, sw} := by decide
  have hne : (1 : Equiv.Perm (Fin 2)) ≠ sw := by decide
  constructor
  · unfold mixedRoseVal compactRoseVal mixedRose2₁
    rw [huniv, Finset.sum_pair hne]
    have h1 : (1 : Equiv.Perm (Fin 2)).symm 0 = 0 := by decide
    have h2 : sw.symm 0 = 1 := by decide
    rw [h1, h2, h1_init0, hsw_init1]
    norm_num
  · unfold mixedRoseVal compactRoseVal mixedRose2₂
    rw [huniv, Finset.sum_pair hne]
    have h1 : (1 : Equiv.Perm (Fin 2)).symm 1 = 1 := by decide
    have h2 : sw.symm 1 = 0 := by decide
    rw [h1, h2, h1_init1, hsw_init0]
    norm_num; ring

end TwoPlayerMixedROSE

/-! ### §4 Separation Witnesses: Alex Mennen's Game & Matching Pennies (Post 4 Digression 6) -/

section SeparationWitnesses

/-- **Alex Mennen's Zero-Sum Game (Post 4, Digression 6, line 324)**:
Alice (`Fin 3`) plays `0 = Heads`, `1 = Tails`, or `2 = Pass`; Bob (`Bool`) plays
`false = Heads` or `true = Tails`. Matching pays `(1, -1)`, mismatching pays `(-1, 1)`,
and `Pass` pays `(1/2, -1/2)`. -/
noncomputable def alexMennenGame : TwoPlayerGame (Fin 3) Bool ℝ where
  u₁ a b :=
    match a, b with
    | ⟨0, _⟩, false => 1
    | ⟨0, _⟩, true  => -1
    | ⟨1, _⟩, false => -1
    | ⟨1, _⟩, true  => 1
    | ⟨2, _⟩, _     => 1 / 2
  u₂ a b :=
    match a, b with
    | ⟨0, _⟩, false => -1
    | ⟨0, _⟩, true  => 1
    | ⟨1, _⟩, false => 1
    | ⟨1, _⟩, true  => -1
    | ⟨2, _⟩, _     => -(1 / 2)

private theorem finMax_bool_real (f : Bool → ℝ) :
    finMax f = max (f false) (f true) := by
  apply le_antisymm
  · exact finMax_le_iff.mpr fun b => by cases b <;> simp
  · exact max_le (le_finMax f false) (le_finMax f true)

private theorem finMax_fin3_real (f : Fin 3 → ℝ) :
    finMax f = max (max (f 0) (f 1)) (f 2) := by
  apply le_antisymm
  · exact finMax_le_iff.mpr fun i => by fin_cases i <;> simp [le_max_iff]
  · exact max_le (max_le (le_finMax f 0) (le_finMax f 1)) (le_finMax f 2)

private theorem alexMennen_maxSurplus : maxSurplus alexMennenGame = 0 := by
  unfold maxSurplus
  have h0 : ∀ p : Fin 3 × Bool, alexMennenGame.u₁ p.1 p.2 + alexMennenGame.u₂ p.1 p.2 = 0 := by
    rintro ⟨a, b⟩
    fin_cases a <;> cases b <;> norm_num [alexMennenGame]
  simp_rw [h0, finMax_const]

/-- **Pure-Strategy ROSE on Alex Mennen's Game (`(3/4, -3/4)`)**:
Pure ROSE gives Bob `-3/4`, strictly below Bob's mixed maximin `-1/2`! -/
theorem alexMennen_pure_rose2 :
    rose2₁ alexMennenGame = 3 / 4 ∧ rose2₂ alexMennenGame = -(3 / 4) := by
  have h1 : initROSE₁ alexMennenGame = 1 / 2 := by
    unfold initROSE₁ extractSurp₁
    rw [finMax_fin3_real]
    simp only [finMax_bool_real, alexMennenGame]
    norm_num
  have h2 : initROSE₂ alexMennenGame = -1 := by
    unfold initROSE₂ extractSurp₂
    rw [finMax_bool_real]
    simp only [finMax_fin3_real, alexMennenGame]
    norm_num
  have hcf := rose2_closed_form alexMennenGame
  rw [hcf.1, hcf.2, alexMennen_maxSurplus, h1, h2]
  constructor <;> norm_num

/-- **Mixed-Strategy ROSE on Alex Mennen's Game (`(1/2, -1/2)`)**:
Diffractor's mixed-strategy ROSE yields `(1/2, -1/2)`, meeting Bob's mixed maximin `-1/2`
and strictly separating mixed ROSE from pure ROSE (`1/2 ≠ 3/4` and `-1/2 ≠ -3/4`)! -/
theorem alexMennen_mixed_rose2 :
    mixedRose2₁ alexMennenGame = 1 / 2 ∧
    mixedRose2₂ alexMennenGame = -(1 / 2) ∧
    mixedRose2₁ alexMennenGame ≠ rose2₁ alexMennenGame ∧
    mixedRose2₂ alexMennenGame ≠ rose2₂ alexMennenGame := by
  have h1 : mixedInitROSE₁ alexMennenGame = 1 / 2 := by
    unfold mixedInitROSE₁
    apply le_antisymm
    · refine (cMax_le_iff (continuous_mixedExtractSurp₁ alexMennenGame)).mpr fun ν => ?_
      unfold mixedExtractSurp₁
      have hsum0 : ∀ b : Bool,
          ∑ a : Fin 3, ν.1 a * (alexMennenGame.u₁ a b + alexMennenGame.u₂ a b) = 0 := fun b => by
        rw [Fin.sum_univ_three]
        cases b <;> norm_num [alexMennenGame]
      simp_rw [hsum0, finMax_const]
      rw [finMax_bool_real]
      have hprob := ν.2.2
      rw [Fin.sum_univ_three] at hprob
      have hp0 := ν.2.1 0
      have hp1 := ν.2.1 1
      have hp2 := ν.2.1 2
      have hf : ∑ a : Fin 3, ν.1 a * alexMennenGame.u₂ a false =
          -ν.1 0 + ν.1 1 - ν.1 2 / 2 := by
        rw [Fin.sum_univ_three]; simp only [alexMennenGame]; ring
      have ht : ∑ a : Fin 3, ν.1 a * alexMennenGame.u₂ a true =
          ν.1 0 - ν.1 1 - ν.1 2 / 2 := by
        rw [Fin.sum_univ_three]; simp only [alexMennenGame]; ring
      rw [hf, ht]
      have hmax_ge :
          -(1 / 2 : ℝ) ≤ max (-ν.1 0 + ν.1 1 - ν.1 2 / 2) (ν.1 0 - ν.1 1 - ν.1 2 / 2) := by
        rcases le_total (ν.1 0) (ν.1 1) with h01 | h10
        · exact le_trans (by linarith) (le_max_left _ _)
        · exact le_trans (by linarith) (le_max_right _ _)
      linarith
    · have hle := le_cMax (continuous_mixedExtractSurp₁ alexMennenGame) (pureStrat (2 : Fin 3))
      have hval : mixedExtractSurp₁ alexMennenGame (pureStrat (2 : Fin 3)) = 1 / 2 := by
        unfold mixedExtractSurp₁
        rw [finMax_bool_real, finMax_bool_real]
        simp only [Fin.sum_univ_three, pureStrat_apply, alexMennenGame]
        norm_num
      linarith
  have h2 : mixedInitROSE₂ alexMennenGame = -(1 / 2) := by
    unfold mixedInitROSE₂
    apply le_antisymm
    · refine (cMax_le_iff (continuous_mixedExtractSurp₂ alexMennenGame)).mpr fun w => ?_
      unfold mixedExtractSurp₂
      have hsum0 : ∀ a : Fin 3,
          ∑ b : Bool, w.1 b * (alexMennenGame.u₁ a b + alexMennenGame.u₂ a b) = 0 := fun a => by
        rw [Fintype.sum_bool]
        fin_cases a <;> norm_num [alexMennenGame]
      simp_rw [hsum0, finMax_const]
      have hpass : (1 / 2 : ℝ) ≤
          finMax (fun a : Fin 3 => ∑ b : Bool, w.1 b * alexMennenGame.u₁ a b) := by
        have hle := le_finMax (fun a : Fin 3 => ∑ b : Bool, w.1 b * alexMennenGame.u₁ a b) 2
        have hw := w.2.2
        rw [Fintype.sum_bool] at hw
        have h2v : ∑ b : Bool, w.1 b * alexMennenGame.u₁ 2 b = 1 / 2 := by
          rw [Fintype.sum_bool]; simp only [alexMennenGame]; linarith
        linarith
      linarith
    · let w_half : Simplex Bool :=
        ⟨fun _ => 1 / 2, ⟨fun _ => by norm_num, by rw [Fintype.sum_bool]; norm_num⟩⟩
      have hle := le_cMax (continuous_mixedExtractSurp₂ alexMennenGame) w_half
      have hval : mixedExtractSurp₂ alexMennenGame w_half = -(1 / 2) := by
        unfold mixedExtractSurp₂
        rw [finMax_fin3_real, finMax_fin3_real]
        simp only [Fintype.sum_bool, w_half, alexMennenGame]
        norm_num
      linarith
  have hcf := mixedRose2_closed_form alexMennenGame
  have hpure := alexMennen_pure_rose2
  rw [hcf.1, hcf.2, alexMennen_maxSurplus, h1, h2]
  exact ⟨by norm_num, by norm_num, by rw [hpure.1]; norm_num, by rw [hpure.2]; norm_num⟩

/-- **Matching Pennies over `ℝ`**: Under mixed-strategy ROSE, both players achieve initiative
value `1` by mixing `50/50`, giving zero commitment premium (`1 + 1 - 2 = 0`) — contrasting
with pure-strategy ROSE's `-2`. -/
def matchingPenniesReal : TwoPlayerGame Bool Bool ℝ where
  u₁ a b := if a = b then 2 else 0
  u₂ a b := if a = b then 0 else 2

theorem matchingPennies_mixed_zero_premium :
    mixedInitROSE₁ matchingPenniesReal = 1 ∧
    mixedInitROSE₂ matchingPenniesReal = 1 ∧
    mixedInitROSE₁ matchingPenniesReal + mixedInitROSE₂ matchingPenniesReal -
      maxSurplus matchingPenniesReal = 0 := by
  have hM : maxSurplus matchingPenniesReal = 2 := by
    unfold maxSurplus
    have h2 : ∀ p : Bool × Bool, matchingPenniesReal.u₁ p.1 p.2 +
        matchingPenniesReal.u₂ p.1 p.2 = 2 := by
      rintro ⟨a, b⟩; cases a <;> cases b <;> norm_num [matchingPenniesReal]
    simp_rw [h2, finMax_const]
  let half : Simplex Bool :=
    ⟨fun _ => 1 / 2, ⟨fun _ => by norm_num, by rw [Fintype.sum_bool]; norm_num⟩⟩
  have h1 : mixedInitROSE₁ matchingPenniesReal = 1 := by
    unfold mixedInitROSE₁
    apply le_antisymm
    · refine (cMax_le_iff (continuous_mixedExtractSurp₁ matchingPenniesReal)).mpr fun ν => ?_
      unfold mixedExtractSurp₁
      have hν := ν.2.2
      rw [Fintype.sum_bool] at hν
      rw [finMax_bool_real, finMax_bool_real]
      simp only [Fintype.sum_bool, matchingPenniesReal]
      have hmax : (1 : ℝ) ≤ max (ν.1 true * 2) (ν.1 false * 2) := by
        rcases le_total (ν.1 true) (ν.1 false) with htf | hft
        · exact le_trans (by linarith) (le_max_right _ _)
        · exact le_trans (by linarith) (le_max_left _ _)
      norm_num
      linarith
    · have hle := le_cMax (continuous_mixedExtractSurp₁ matchingPenniesReal) half
      have hval : mixedExtractSurp₁ matchingPenniesReal half = 1 := by
        unfold mixedExtractSurp₁
        rw [finMax_bool_real, finMax_bool_real]
        simp only [Fintype.sum_bool, half, matchingPenniesReal]
        norm_num
      linarith
  have h2 : mixedInitROSE₂ matchingPenniesReal = 1 := by
    unfold mixedInitROSE₂
    apply le_antisymm
    · refine (cMax_le_iff (continuous_mixedExtractSurp₂ matchingPenniesReal)).mpr fun w => ?_
      unfold mixedExtractSurp₂
      have hw := w.2.2
      rw [Fintype.sum_bool] at hw
      rw [finMax_bool_real, finMax_bool_real]
      simp only [Fintype.sum_bool, matchingPenniesReal]
      have hmax : (1 : ℝ) ≤ max (w.1 false * 2) (w.1 true * 2) := by
        rcases le_total (w.1 true) (w.1 false) with htf | hft
        · exact le_trans (by linarith) (le_max_left _ _)
        · exact le_trans (by linarith) (le_max_right _ _)
      norm_num
      linarith
    · have hle := le_cMax (continuous_mixedExtractSurp₂ matchingPenniesReal) half
      have hval : mixedExtractSurp₂ matchingPenniesReal half = 1 := by
        unfold mixedExtractSurp₂
        rw [finMax_bool_real, finMax_bool_real]
        simp only [Fintype.sum_bool, half, matchingPenniesReal]
        norm_num
      linarith
  rw [h1, h2, hM]
  exact ⟨rfl, rfl, by norm_num⟩

end SeparationWitnesses

end Rati.Bargaining

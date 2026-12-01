/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Bargaining.MixedROSE
import Rati.Bargaining.NonProductive

/-!
# Mixed-Strategy Non-Productive Side-Actions & Single-Mover Collapse

This module extends the exact perturbation-invariance characterization of `NonProductive.lean`
to Diffractor's **mixed-strategy ROSE value** (`mixedRoseVal`):

1. **§1 Single-Mover Collapse Theorem (`mixedRoseVal_singleMover`)**:
   Whenever a finite `n`-player game `G : NPlayerGame n ℝ` has at most one active player `i₀`
   (`∀ j ≠ i₀, Subsingleton (G.A j)`), **mixed-strategy ROSE coincides identically with
   pure-strategy ROSE** for every commitment ordering `σ ∈ S_n`:
   `mixedInitVal G σ b = initVal G σ b` and `mixedRoseVal G i = roseVal G i`.
2. **§2 Exact Mixed-ROSE Perturbation Characterization**:
   `mixedRoseVal_singlePerturb_invariant_iff`: offering player `i₀` an optional side-action
   `{noop ↦ 0, act ↦ δ}` (even with correlated mixtures over `G.A i₀ × SinglePerturbAct i₀ i₀`)
   leaves `mixedRoseVal` invariant on all games **if and only if** `IsNonProductive i₀ δ`
   (`δ i₀ + ∑_{j ≠ i₀} max (δ j) 0 ≤ 0`).
3. **§3 Sharp `n = 3` Mixed-ROSE Witness (`coalitionalLooting_breaks_mixedRoseVal`)**:
   The globally destructive coalitional-looting perturbation `δ = (0, +10, -100)` breaks
   `mixedRoseVal` identically to `roseVal`.
-/

namespace Rati.Bargaining

open Rati.Math

/-! ### §1 Single-Mover Collapse: Mixed ROSE = Pure ROSE When Only One Player Moves -/

section SingleMoverCollapse

variable {n : ℕ}

/-- In a game where every player `j ≠ i₀` has a subsingleton action space, expected value under
any factorized mixed profile `μ` depends only on `μ i₀` as a linear combination over `G.A i₀`. -/
theorem expected_singleMover {A : Fin n → Type*} [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    (i₀ : Fin n) (hsub : ∀ j : Fin n, j ≠ i₀ → Subsingleton (A j))
    (μ : ∀ i, Simplex (A i)) (x₀ : ∀ i, A i) (f : (∀ i, A i) → ℝ) :
    ∑ x : ∀ i, A i, (∏ i : Fin n, (μ i).1 (x i)) * f x =
    ∑ a : A i₀, (μ i₀).1 a * f (Function.update x₀ i₀ a) := by
  let e : A i₀ ≃ (∀ i, A i) :=
    { toFun := fun a => Function.update x₀ i₀ a
      invFun := fun x => x i₀
      left_inv := fun a => by simp
      right_inv := fun x => funext fun j => by
        dsimp only
        by_cases hj : j = i₀
        · subst hj; simp
        · rw [Function.update_of_ne hj]
          have : Subsingleton (A j) := hsub j hj
          exact Subsingleton.elim _ _ }
  rw [← Equiv.sum_comp e]
  refine Finset.sum_congr rfl fun a _ => ?_
  congr 1
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i₀)]
  have hrest : ∏ j ∈ Finset.univ.erase i₀, (μ j).1 (e a j) = 1 := by
    refine Finset.prod_eq_one fun j hj => ?_
    have hne : j ≠ i₀ := (Finset.mem_erase.mp hj).1
    have : Subsingleton (A j) := hsub j hne
    have hu : (Finset.univ : Finset (A j)) = {e a j} := by
      ext b; simp [Subsingleton.elim b (e a j)]
    have hsum := (μ j).2.2
    rw [← Finset.sum_singleton (μ j).1 (e a j), ← hu]
    exact hsum
  rw [hrest, mul_one]
  simp [e]

/-- When all players at ranks `≥ n - 1 - r` are passive (`Subsingleton`), `compactContextValAux`
on `G.mixed` collapses to the plain sum of expected payoffs over `[a, n - 1 - r]`. -/
private theorem compactContextValAux_mixed_tailPassive (G : NPlayerGame n ℝ)
    (σ : Equiv.Perm (Fin n)) (m : ℕ)
    (hsub : ∀ k : Fin n, m < k.val → Subsingleton (G.A (σ k))) :
    ∀ (r : ℕ) (hr : r < n) (a : ℕ), a ≤ n - 1 - r → m < n - 1 - r →
      ∀ μ : ∀ i, G.mixed.S i,
        compactContextValAux G.mixed σ a r hr μ =
          ∑ j ∈ Finset.univ.filter (fun j : Fin n => a ≤ j.val ∧ j.val ≤ n - 1 - r),
            G.mixed.U μ (σ j)
  | 0, hr, a, ha, hgt, μ => by
    unfold compactContextValAux
    let b : Fin n := ⟨n - 1, by omega⟩
    have hsubA : Subsingleton (G.A (σ b)) := hsub b (by dsimp [b]; omega)
    have hsubS : Subsingleton (G.mixed.S (σ b)) :=
      inferInstanceAs (Subsingleton (Simplex (G.A (σ b))))
    have hupd : ∀ v : G.mixed.S (σ b), Function.update μ (σ b) v = μ := fun v => by
      funext j
      by_cases hj : j = σ b
      · subst hj; exact Subsingleton.elim _ _
      · exact Function.update_of_ne hj _ _
    change cMax (fun v : G.mixed.S (σ b) =>
        ∑ k ∈ Finset.univ.filter (fun k : Fin n => a ≤ k.val),
          G.mixed.U (Function.update μ (σ b) v) (σ k)) = _
    simp_rw [hupd, cMax_const]
    congr 1; ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
  | r + 1, hr, a, ha, hgt, μ => by
    unfold compactContextValAux
    let b : Fin n := ⟨n - 1 - (r + 1), by omega⟩
    have hsubA : Subsingleton (G.A (σ b)) := hsub b (by dsimp [b]; omega)
    have hsubS : Subsingleton (G.mixed.S (σ b)) :=
      inferInstanceAs (Subsingleton (Simplex (G.A (σ b))))
    have hupd : ∀ v : G.mixed.S (σ b), Function.update μ (σ b) v = μ := fun v => by
      funext j
      by_cases hj : j = σ b
      · subst hj; exact Subsingleton.elim _ _
      · exact Function.update_of_ne hj _ _
    change cMax (fun v : G.mixed.S (σ b) =>
        compactContextValAux G.mixed σ a r (by omega) (Function.update μ (σ b) v) -
        compactContextValAux G.mixed σ (n - 1 - r) r (by omega) (Function.update μ (σ b) v)) = _
    simp_rw [hupd, cMax_const]
    rw [compactContextValAux_mixed_tailPassive G σ m hsub r (by omega) a (by omega) (by omega) μ,
        compactContextValAux_mixed_tailPassive G σ m hsub r (by omega) (n - 1 - r) (by omega)
          (by omega) μ]
    let bnext : Fin n := ⟨n - 1 - r, by omega⟩
    have hS1 : Finset.univ.filter (fun j : Fin n => a ≤ j.val ∧ j.val ≤ n - 1 - r) =
        insert bnext
          (Finset.univ.filter (fun j : Fin n => a ≤ j.val ∧ j.val ≤ n - 1 - (r + 1))) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.ext_iff, bnext]
      omega
    have hS2 : Finset.univ.filter (fun j : Fin n => n - 1 - r ≤ j.val ∧ j.val ≤ n - 1 - r) =
        {bnext} := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
        Fin.ext_iff, bnext]
      omega
    have hnot :
        bnext ∉ Finset.univ.filter (fun j : Fin n => a ≤ j.val ∧ j.val ≤ n - 1 - (r + 1)) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, bnext]; omega
    rw [hS1, hS2, Finset.sum_insert hnot, Finset.sum_singleton]
    ring

/-- Pure analogue of `compactContextValAux_mixed_tailPassive`. -/
private theorem contextValAux_pure_tailPassive (G : NPlayerGame n ℝ)
    (σ : Equiv.Perm (Fin n)) (m : ℕ)
    (hsub : ∀ k : Fin n, m < k.val → Subsingleton (G.A (σ k))) :
    ∀ (r : ℕ) (hr : r < n) (a : ℕ), a ≤ n - 1 - r → m < n - 1 - r →
      ∀ x : ∀ i, G.A i,
        contextValAux G σ a r hr x =
          ∑ j ∈ Finset.univ.filter (fun j : Fin n => a ≤ j.val ∧ j.val ≤ n - 1 - r),
            G.U x (σ j)
  | 0, hr, a, ha, hgt, x => by
    unfold contextValAux
    let b : Fin n := ⟨n - 1, by omega⟩
    have hsubA : Subsingleton (G.A (σ b)) := hsub b (by dsimp [b]; omega)
    have hupd : ∀ v : G.A (σ b), Function.update x (σ b) v = x := fun v => by
      funext j
      by_cases hj : j = σ b
      · subst hj; exact Subsingleton.elim _ _
      · exact Function.update_of_ne hj _ _
    change finMax (fun v : G.A (σ b) =>
        ∑ k ∈ Finset.univ.filter (fun k : Fin n => a ≤ k.val),
          G.U (Function.update x (σ b) v) (σ k)) = _
    simp_rw [hupd, finMax_const]
    congr 1; ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
  | r + 1, hr, a, ha, hgt, x => by
    unfold contextValAux
    let b : Fin n := ⟨n - 1 - (r + 1), by omega⟩
    have hsubA : Subsingleton (G.A (σ b)) := hsub b (by dsimp [b]; omega)
    have hupd : ∀ v : G.A (σ b), Function.update x (σ b) v = x := fun v => by
      funext j
      by_cases hj : j = σ b
      · subst hj; exact Subsingleton.elim _ _
      · exact Function.update_of_ne hj _ _
    change finMax (fun v : G.A (σ b) =>
        contextValAux G σ a r (by omega) (Function.update x (σ b) v) -
        contextValAux G σ (n - 1 - r) r (by omega) (Function.update x (σ b) v)) = _
    simp_rw [hupd, finMax_const]
    rw [contextValAux_pure_tailPassive G σ m hsub r (by omega) a (by omega) (by omega) x,
        contextValAux_pure_tailPassive G σ m hsub r (by omega) (n - 1 - r) (by omega)
          (by omega) x]
    let bnext : Fin n := ⟨n - 1 - r, by omega⟩
    have hS1 : Finset.univ.filter (fun j : Fin n => a ≤ j.val ∧ j.val ≤ n - 1 - r) =
        insert bnext
          (Finset.univ.filter (fun j : Fin n => a ≤ j.val ∧ j.val ≤ n - 1 - (r + 1))) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.ext_iff, bnext]
      omega
    have hS2 : Finset.univ.filter (fun j : Fin n => n - 1 - r ≤ j.val ∧ j.val ≤ n - 1 - r) =
        {bnext} := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
        Fin.ext_iff, bnext]
      omega
    have hnot :
        bnext ∉ Finset.univ.filter (fun j : Fin n => a ≤ j.val ∧ j.val ≤ n - 1 - (r + 1)) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, bnext]; omega
    rw [hS1, hS2, Finset.sum_insert hnot, Finset.sum_singleton]
    ring

/-- At and above the unique active player's rank `m = (σ.symm i₀).val`, `compactContextValAux`
on `G.mixed` equals pure `contextValAux` (and is independent of the context profile). -/
private theorem compactContextValAux_mixed_eq_pure_le (G : NPlayerGame n ℝ)
    (i₀ : Fin n) (hsub : ∀ j : Fin n, j ≠ i₀ → Subsingleton (G.A j))
    (σ : Equiv.Perm (Fin n)) :
    ∀ (r : ℕ) (hr : r < n) (a : ℕ), a ≤ n - 1 - r → n - 1 - r ≤ (σ.symm i₀).val →
      ∀ (μ : ∀ i, G.mixed.S i) (x : ∀ i, G.A i),
        compactContextValAux G.mixed σ a r hr μ = contextValAux G σ a r hr x := by
  have htail : ∀ k : Fin n, (σ.symm i₀).val < k.val → Subsingleton (G.A (σ k)) := fun k hk => by
    refine hsub (σ k) fun heq => ?_
    have hk' : k = σ.symm i₀ := by apply σ.injective; simpa using heq
    rw [hk'] at hk; omega
  intro r
  induction r with
  | zero =>
    intro hr a ha hle μ x
    have hm_eq : (σ.symm i₀).val = n - 1 := by have := (σ.symm i₀).isLt; omega
    have hσb : σ ⟨n - 1, by omega⟩ = i₀ := by
      have : (⟨n - 1, by omega⟩ : Fin n) = σ.symm i₀ := Fin.ext hm_eq.symm
      rw [this]; simp
    unfold compactContextValAux contextValAux
    let μ' : ∀ i, Simplex (G.A i) := μ
    change cMax (fun ν : Simplex (G.A (σ ⟨n - 1, by omega⟩)) =>
        ∑ k ∈ Finset.univ.filter (fun k : Fin n => a ≤ k.val),
          expectedPayoff G (Function.update μ' (σ ⟨n - 1, by omega⟩) ν) (σ k)) =
      finMax (fun v : G.A (σ ⟨n - 1, by omega⟩) =>
        ∑ k ∈ Finset.univ.filter (fun k : Fin n => a ≤ k.val),
          G.U (Function.update x (σ ⟨n - 1, by omega⟩) v) (σ k))
    have hsub' : ∀ j : Fin n, j ≠ σ ⟨n - 1, by omega⟩ → Subsingleton (G.A j) := by
      simpa [hσb] using hsub
    have hlin : (fun ν : Simplex (G.A (σ ⟨n - 1, by omega⟩)) =>
        ∑ k ∈ Finset.univ.filter (fun k : Fin n => a ≤ k.val),
          expectedPayoff G (Function.update μ' (σ ⟨n - 1, by omega⟩) ν) (σ k)) =
        fun ν : Simplex (G.A (σ ⟨n - 1, by omega⟩)) =>
          ∑ v : G.A (σ ⟨n - 1, by omega⟩), ν.1 v *
            ∑ k ∈ Finset.univ.filter (fun k : Fin n => a ≤ k.val),
              G.U (Function.update x (σ ⟨n - 1, by omega⟩) v) (σ k) := by
      funext ν
      have hswap : ∑ k ∈ Finset.univ.filter (fun k : Fin n => a ≤ k.val),
          expectedPayoff G (Function.update μ' (σ ⟨n - 1, by omega⟩) ν) (σ k) =
          ∑ y : ∀ j, G.A j,
            (∏ j : Fin n, (Function.update μ' (σ ⟨n - 1, by omega⟩) ν j).1 (y j)) *
            ∑ k ∈ Finset.univ.filter (fun k : Fin n => a ≤ k.val), G.U y (σ k) := by
        unfold expectedPayoff
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun y _ => (Finset.mul_sum _ _ _).symm
      rw [hswap, expected_singleMover (σ ⟨n - 1, by omega⟩) hsub'
        (Function.update μ' (σ ⟨n - 1, by omega⟩) ν) x]
      refine Finset.sum_congr rfl fun v _ => by simp
    rw [hlin]
    exact cMax_simplex_linear _
  | succ r ih =>
    intro hr a ha hle μ x
    by_cases heq : n - 1 - (r + 1) = (σ.symm i₀).val
    · -- This step IS the unique active player `i₀`!
      have hσb : σ ⟨n - 1 - (r + 1), by omega⟩ = i₀ := by
        have : (⟨n - 1 - (r + 1), by omega⟩ : Fin n) = σ.symm i₀ := Fin.ext heq
        rw [this]; simp
      have hsub' : ∀ j : Fin n, j ≠ σ ⟨n - 1 - (r + 1), by omega⟩ → Subsingleton (G.A j) := by
        simpa [hσb] using hsub
      unfold compactContextValAux contextValAux
      let b : Fin n := ⟨n - 1 - (r + 1), by omega⟩
      let bnext : Fin n := ⟨n - 1 - r, by omega⟩
      have hS1 : Finset.univ.filter (fun j : Fin n => a ≤ j.val ∧ j.val ≤ n - 1 - r) =
          insert bnext
            (Finset.univ.filter (fun j : Fin n => a ≤ j.val ∧ j.val ≤ n - 1 - (r + 1))) := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.ext_iff, bnext]
        omega
      have hS2 : Finset.univ.filter (fun j : Fin n => n - 1 - r ≤ j.val ∧ j.val ≤ n - 1 - r) =
          {bnext} := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
          Fin.ext_iff, bnext]
        omega
      have hnot :
          bnext ∉ Finset.univ.filter (fun j : Fin n => a ≤ j.val ∧ j.val ≤ n - 1 - (r + 1)) := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, bnext]; omega
      let μ' : ∀ i, Simplex (G.A i) := μ
      have hL : (fun ν : Simplex (G.A (σ b)) =>
          compactContextValAux G.mixed σ a r (by omega)
            (Function.update (μ : ∀ i, G.mixed.S i) (σ b) ν) -
          compactContextValAux G.mixed σ (n - 1 - r) r (by omega)
            (Function.update (μ : ∀ i, G.mixed.S i) (σ b) ν)) =
          fun ν : Simplex (G.A (σ b)) =>
            ∑ v : G.A (σ b), ν.1 v *
              ∑ j ∈ Finset.univ.filter (fun j : Fin n => a ≤ j.val ∧ j.val ≤ n - 1 - (r + 1)),
                G.U (Function.update x (σ b) v) (σ j) := by
        funext ν
        rw [compactContextValAux_mixed_tailPassive G σ (σ.symm i₀).val htail r (by omega) a
              (by omega) (by omega),
            compactContextValAux_mixed_tailPassive G σ (σ.symm i₀).val htail r (by omega)
              (n - 1 - r) (by omega) (by omega),
            hS1, hS2, Finset.sum_insert hnot, Finset.sum_singleton]
        have hcancel : G.mixed.U (Function.update (μ : ∀ i, G.mixed.S i) (σ b) ν) (σ bnext) +
            (∑ j ∈ Finset.univ.filter (fun j : Fin n => a ≤ j.val ∧ j.val ≤ n - 1 - (r + 1)),
              G.mixed.U (Function.update (μ : ∀ i, G.mixed.S i) (σ b) ν) (σ j)) -
            G.mixed.U (Function.update (μ : ∀ i, G.mixed.S i) (σ b) ν) (σ bnext) =
            ∑ j ∈ Finset.univ.filter (fun j : Fin n => a ≤ j.val ∧ j.val ≤ n - 1 - (r + 1)),
              expectedPayoff G (Function.update μ' (σ b) ν) (σ j) := by
          ring_nf; rfl
        rw [hcancel]
        have hswap :
            ∑ j ∈ Finset.univ.filter (fun j : Fin n => a ≤ j.val ∧ j.val ≤ n - 1 - (r + 1)),
              expectedPayoff G (Function.update μ' (σ b) ν) (σ j) =
            ∑ y : ∀ j, G.A j,
              (∏ j : Fin n, (Function.update μ' (σ b) ν j).1 (y j)) *
              ∑ j ∈ Finset.univ.filter (fun j : Fin n => a ≤ j.val ∧ j.val ≤ n - 1 - (r + 1)),
                G.U y (σ j) := by
          unfold expectedPayoff
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun y _ => (Finset.mul_sum _ _ _).symm
        rw [hswap, expected_singleMover (σ b) hsub' (Function.update μ' (σ b) ν) x]
        refine Finset.sum_congr rfl fun v _ => by simp
      have hR : (fun v : G.A (σ b) =>
          contextValAux G σ a r (by omega) (Function.update x (σ b) v) -
          contextValAux G σ (n - 1 - r) r (by omega) (Function.update x (σ b) v)) =
          fun v : G.A (σ b) =>
            ∑ j ∈ Finset.univ.filter (fun j : Fin n => a ≤ j.val ∧ j.val ≤ n - 1 - (r + 1)),
              G.U (Function.update x (σ b) v) (σ j) := by
        funext v
        rw [contextValAux_pure_tailPassive G σ (σ.symm i₀).val htail r (by omega) a
              (by omega) (by omega),
            contextValAux_pure_tailPassive G σ (σ.symm i₀).val htail r (by omega) (n - 1 - r)
              (by omega) (by omega),
            hS1, hS2, Finset.sum_insert hnot, Finset.sum_singleton]
        ring
      change cMax (fun ν : Simplex (G.A (σ b)) =>
          compactContextValAux G.mixed σ a r (by omega)
            (Function.update (μ : ∀ i, G.mixed.S i) (σ b) ν) -
          compactContextValAux G.mixed σ (n - 1 - r) r (by omega)
            (Function.update (μ : ∀ i, G.mixed.S i) (σ b) ν)) =
        finMax (fun v : G.A (σ b) =>
          contextValAux G σ a r (by omega) (Function.update x (σ b) v) -
          contextValAux G σ (n - 1 - r) r (by omega) (Function.update x (σ b) v))
      rw [hL, hR]
      exact cMax_simplex_linear _
    · -- This step has `n - 1 - (r + 1) < (σ.symm i₀).val`, so `σ b ≠ i₀` is `Subsingleton`!
      let b : Fin n := ⟨n - 1 - (r + 1), by omega⟩
      have hne : σ b ≠ i₀ := fun h => by
        have : b = σ.symm i₀ := by apply σ.injective; simpa using h
        have hv := congrArg Fin.val this
        dsimp [b] at hv; omega
      have hsubA : Subsingleton (G.A (σ b)) := hsub (σ b) hne
      have hsubS : Subsingleton (G.mixed.S (σ b)) :=
        inferInstanceAs (Subsingleton (Simplex (G.A (σ b))))
      unfold compactContextValAux contextValAux
      have hupdM : ∀ ν : G.mixed.S (σ b), Function.update μ (σ b) ν = μ := fun ν => by
        funext j; by_cases hj : j = σ b
        · subst hj; exact Subsingleton.elim _ _
        · exact Function.update_of_ne hj _ _
      have hupdP : ∀ v : G.A (σ b), Function.update x (σ b) v = x := fun v => by
        funext j; by_cases hj : j = σ b
        · subst hj; exact Subsingleton.elim _ _
        · exact Function.update_of_ne hj _ _
      change cMax (fun ν : G.mixed.S (σ b) =>
          compactContextValAux G.mixed σ a r (by omega) (Function.update μ (σ b) ν) -
          compactContextValAux G.mixed σ (n - 1 - r) r (by omega) (Function.update μ (σ b) ν)) =
        finMax (fun v : G.A (σ b) =>
          contextValAux G σ a r (by omega) (Function.update x (σ b) v) -
          contextValAux G σ (n - 1 - r) r (by omega) (Function.update x (σ b) v))
      simp_rw [hupdM, hupdP, cMax_const, finMax_const]
      rw [ih (by omega) a (by omega) (by omega) μ x,
          ih (by omega) (n - 1 - r) (by omega) (by omega) μ x]

/-- **Single-Mover Collapse for Prefix Maxima**: When only player `i₀` has non-subsingleton actions,
`compactPrefixMax G.mixed σ k = prefixMax G σ k` for EVERY ordering `σ` and prefix length `k`. -/
theorem mixedPrefixMax_singleMover (G : NPlayerGame n ℝ)
    (i₀ : Fin n) (hsub : ∀ j : Fin n, j ≠ i₀ → Subsingleton (G.A j))
    (σ : Equiv.Perm (Fin n)) (k : ℕ) :
    compactPrefixMax G.mixed σ k = prefixMax G σ k := by
  by_cases hcond : 0 < k ∧ k ≤ n
  · unfold compactPrefixMax prefixMax
    simp only [hcond, and_self, ↓reduceDIte, compactContextVal, contextVal]
    by_cases hle : k - 1 ≤ (σ.symm i₀).val
    · let x₀ : ∀ i, G.A i := Classical.arbitrary _
      have hconstM : ∀ μ : ∀ i, G.mixed.S i,
          compactContextValAux G.mixed σ 0 (n - 1 - (k - 1)) (by omega) μ =
            contextValAux G σ 0 (n - 1 - (k - 1)) (by omega) x₀ := fun μ =>
        compactContextValAux_mixed_eq_pure_le G i₀ hsub σ (n - 1 - (k - 1)) (by omega) 0
          (by omega) (by omega) μ x₀
      have hconstP : ∀ x : ∀ i, G.A i,
          contextValAux G σ 0 (n - 1 - (k - 1)) (by omega) x =
            contextValAux G σ 0 (n - 1 - (k - 1)) (by omega) x₀ := fun x => by
        rw [← compactContextValAux_mixed_eq_pure_le G i₀ hsub σ (n - 1 - (k - 1)) (by omega) 0
          (by omega) (by omega) (Classical.arbitrary _) x]
        exact hconstM (Classical.arbitrary _)
      simp_rw [hconstM, hconstP, cMax_const, finMax_const]
    · have htail : ∀ j : Fin n, (σ.symm i₀).val < j.val → Subsingleton (G.A (σ j)) := fun j hj => by
        refine hsub (σ j) fun heq => ?_
        have hj' : j = σ.symm i₀ := by apply σ.injective; simpa using heq
        rw [hj'] at hj; omega
      have hM : (fun μ : ∀ i, Simplex (G.A i) =>
          compactContextValAux G.mixed σ 0 (n - 1 - (k - 1)) (by omega) μ) =
          fun μ : ∀ i, Simplex (G.A i) =>
            ∑ y : ∀ i, G.A i, (∏ i : Fin n, (μ i).1 (y i)) *
              ∑ j ∈ Finset.univ.filter
                  (fun j : Fin n => 0 ≤ j.val ∧ j.val ≤ n - 1 - (n - 1 - (k - 1))),
                G.U y (σ j) := by
        funext μ
        rw [compactContextValAux_mixed_tailPassive G σ (σ.symm i₀).val htail (n - 1 - (k - 1))
          (by omega) 0 (by omega) (by omega) μ]
        change ∑ j ∈ Finset.univ.filter _, expectedPayoff G μ (σ j) = _
        unfold expectedPayoff
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun y _ => (Finset.mul_sum _ _ _).symm
      have hP : (fun x : ∀ i, G.A i =>
          contextValAux G σ 0 (n - 1 - (k - 1)) (by omega) x) =
          fun x : ∀ i, G.A i =>
            ∑ j ∈ Finset.univ.filter
                (fun j : Fin n => 0 ≤ j.val ∧ j.val ≤ n - 1 - (n - 1 - (k - 1))),
              G.U x (σ j) := by
        funext x
        exact contextValAux_pure_tailPassive G σ (σ.symm i₀).val htail (n - 1 - (k - 1))
          (by omega) 0 (by omega) (by omega) x
      change cMax (fun μ : ∀ i, Simplex (G.A i) =>
          compactContextValAux G.mixed σ 0 (n - 1 - (k - 1)) (by omega) μ) = _
      rw [hM, hP]
      exact cMax_expected_eq_finMax _
  · simp [compactPrefixMax, prefixMax, hcond]

/-- **Single-Mover Collapse for Initiative Values**: When at most one player has non-subsingleton
actions, `mixedInitVal G σ b = initVal G σ b` for every ordering `σ` and rank `b`. -/
theorem mixedInitVal_singleMover (G : NPlayerGame n ℝ)
    (i₀ : Fin n) (hsub : ∀ j : Fin n, j ≠ i₀ → Subsingleton (G.A j))
    (σ : Equiv.Perm (Fin n)) (b : Fin n) :
    mixedInitVal G σ b = initVal G σ b := by
  unfold mixedInitVal compactInitVal initVal
  rw [mixedPrefixMax_singleMover G i₀ hsub σ (b.val + 1),
      mixedPrefixMax_singleMover G i₀ hsub σ b.val]

/-- **Single-Mover Collapse Theorem (`mixedRoseVal_singleMover`)**:
In any `n`-player game where at most one player has multiple actions, mixed-strategy ROSE
coincides identically with pure-strategy ROSE (`mixedRoseVal G i = roseVal G i`). -/
theorem mixedRoseVal_singleMover (G : NPlayerGame n ℝ)
    (i₀ : Fin n) (hsub : ∀ j : Fin n, j ≠ i₀ → Subsingleton (G.A j)) (i : Fin n) :
    mixedRoseVal G i = roseVal G i := by
  unfold mixedRoseVal compactRoseVal roseVal
  congr 1
  refine Finset.sum_congr rfl fun σ _ => ?_
  exact mixedInitVal_singleMover G i₀ hsub σ (σ.symm i)

end SingleMoverCollapse

/-! ### §2 Exact Mixed-ROSE Non-Productive Characterization -/

section MixedNonProductive

variable {n : ℕ}

/-- **Exact Mixed-ROSE Perturbation Invariance Characterization**:
Offering player `i₀` an optional side-action `{noop ↦ 0, act ↦ δ}` (with full correlated mixtures
over `G.A i₀ × SinglePerturbAct i₀ i₀`) leaves `mixedRoseVal` invariant on all `n`-player games
**if and only if** `IsNonProductive i₀ δ` (`δ i₀ + ∑_{j ≠ i₀} max (δ j) 0 ≤ 0`). -/
theorem mixedRoseVal_singlePerturb_invariant_iff.{u} (i₀ : Fin n) (δ : Fin n → ℝ) :
    (∀ (G : NPlayerGame.{_, u} n ℝ) (k : Fin n),
        mixedRoseVal (G.addPerturb (SinglePerturbAct i₀) (singlePerturbDelta i₀ δ)) k =
          mixedRoseVal G k) ↔
      IsNonProductive i₀ δ := by
  constructor
  · intro hinv
    refine isNonProductive_of_zeroGame_singlePerturb_eq_zero.{0, u} i₀ δ fun k => ?_
    let G0 : NPlayerGame.{_, u} n ℝ := zeroGame.{u} n ℝ
    let G' : NPlayerGame n ℝ :=
      G0.addPerturb (SinglePerturbAct i₀) (singlePerturbDelta i₀ δ)
    have hsub : ∀ j : Fin n, j ≠ i₀ → Subsingleton (G'.A j) := by
      intro j hj
      refine ⟨fun a b => Prod.ext (by cases a.1; cases b.1; rfl) ?_⟩
      cases ha : a.2 <;> cases hb : b.2
      · rfl
      · exact absurd (by assumption) hj
      · exact absurd (by assumption) hj
      · exact absurd (by assumption) hj
    rw [← mixedRoseVal_singleMover G' i₀ hsub k, hinv G0 k]
    exact mixedRoseVal_nullPlayer G0 k (fun _ => rfl)
  · intro hcone G k
    refine mixedRoseVal_perturb_invariance G (SinglePerturbAct i₀) (singlePerturbDelta i₀ δ)
      (fun j => ⟨.noop, fun _ => rfl⟩) (fun j d S hjS => ?_) k
    cases d with
    | noop => simp [singlePerturbDelta]
    | act h => exact hcone S (h ▸ hjS)

end MixedNonProductive

/-! ### §3 Sharp `n = 3` Mixed-ROSE Witness: Coalitional Looting -/

section MixedCoalitionalLooting

/-- **Coalitional Looting** perturbation over `ℝ` for `n = 3`:
actor `0` pays `0`, hands `+10` to ally `1`, and inflicts `-100` on victim `2`. -/
def coalitionalLootingDeltaReal : Fin 3 → ℝ
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => 10
  | ⟨2, _⟩ => -100

/-- **Coalitional Looting Breaks Mixed-Strategy ROSE (`n = 3`)**:
Even under full mixed-strategy ROSE with correlated mixtures, the globally destructive
side-action `δ = (0, +10, -100)` (`∑ δ = -90 < 0`, `δ 0 = 0`) fails `IsNonProductive` and
strictly alters `mixedRoseVal` on the 3-player zero game. -/
theorem coalitionalLooting_breaks_mixedRoseVal :
    (∑ j : Fin 3, coalitionalLootingDeltaReal j < 0) ∧
    coalitionalLootingDeltaReal 0 = 0 ∧
    ¬ IsNonProductive (0 : Fin 3) coalitionalLootingDeltaReal ∧
    ∃ (G : NPlayerGame.{0, 0} 3 ℝ) (k : Fin 3),
      mixedRoseVal (G.addPerturb (SinglePerturbAct 0)
        (singlePerturbDelta 0 coalitionalLootingDeltaReal)) k ≠ mixedRoseVal G k := by
  have hsum : ∑ j : Fin 3, coalitionalLootingDeltaReal j < 0 := by
    rw [Fin.sum_univ_three]
    norm_num [coalitionalLootingDeltaReal]
  have h0 : coalitionalLootingDeltaReal 0 = 0 := rfl
  have hnot : ¬ IsNonProductive (0 : Fin 3) coalitionalLootingDeltaReal := by
    intro hnp
    have h12 := hnp ({0, 1} : Finset (Fin 3)) (by decide)
    rw [Finset.sum_pair (by decide : (0 : Fin 3) ≠ 1)] at h12
    norm_num [coalitionalLootingDeltaReal] at h12
  have hex : ∃ (G : NPlayerGame.{0, 0} 3 ℝ) (k : Fin 3),
      mixedRoseVal (G.addPerturb (SinglePerturbAct 0)
        (singlePerturbDelta 0 coalitionalLootingDeltaReal)) k ≠ mixedRoseVal G k := by
    by_contra hall
    push Not at hall
    exact hnot
      ((mixedRoseVal_singlePerturb_invariant_iff.{0} 0 coalitionalLootingDeltaReal).mp hall)
  exact ⟨hsum, h0, hnot, hex⟩

end MixedCoalitionalLooting

/-! ### §4 Harm-Independent Quantitative Mixed-ROSE Side-Action Proportionality -/

section MixedProportionality

variable {n : ℕ}

/-- **Harm-Independent Side-Action Proportionality for Mixed-Strategy ROSE**:
Even with full correlated mixtures over `G.A i₀ × SinglePerturbAct i₀ i₀`, adding side-action `δ`
for player `i₀` shifts every player `k`'s mixed ROSE value by at most `2 ^ n * n * posExcess i₀ δ`,
completely independent of collateral victim harm (`δ j < 0`). -/
theorem mixedRoseVal_singlePerturb_proportional (G : NPlayerGame n ℝ) (i₀ : Fin n) (δ : Fin n → ℝ)
    (k : Fin n) :
    |mixedRoseVal (G.addPerturb (SinglePerturbAct i₀) (singlePerturbDelta i₀ δ)) k -
      mixedRoseVal G k| ≤
      (2 : ℝ) ^ n * (n : ℝ) * posExcess i₀ δ := by
  let δ' := Function.update δ i₀ (δ i₀ - posExcess i₀ δ)
  have hinv :
      mixedRoseVal (G.addPerturb (SinglePerturbAct i₀) (singlePerturbDelta i₀ δ')) k =
        mixedRoseVal G k :=
    (mixedRoseVal_singlePerturb_invariant_iff i₀ δ').mpr (isNonProductive_sub_posExcess i₀ δ) G k
  rw [← hinv]
  exact mixedRoseVal_lipschitz (fun j => G.A j × SinglePerturbAct i₀ j)
    (G.addPerturb (SinglePerturbAct i₀) (singlePerturbDelta i₀ δ)).U
    (G.addPerturb (SinglePerturbAct i₀) (singlePerturbDelta i₀ δ')).U
    k (posExcess_nonneg i₀ δ)
    (singlePerturb_sub_posExcess_diff_le G i₀ δ)

end MixedProportionality

end Rati.Bargaining

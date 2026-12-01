/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Bargaining.ROSE

/-!
# Non-Productive Side-Actions: Exact Characterization of ROSE Perturbation Invariance

This module characterizes the **exact** class of single-player side-actions that leave the
recursive `N`-player ROSE value invariant across all games, completely `ℝ`-free over any linearly
ordered field `R`:

* `IsNonProductive i₀ δ`: `∀ S : Finset (Fin n), i₀ ∈ S → ∑ j ∈ S, δ j ≤ 0` — no coalition
  containing actor `i₀` gains net positive surplus from `δ`.
* **`isNonProductive_iff_posPart_sum_le`**: Exact closed form
  `IsNonProductive i₀ δ ↔ δ i₀ + ∑_{j ≠ i₀} max (δ j) 0 ≤ 0` — the total positive gifts handed out
  to other players never exceed actor `i₀`'s own cost `-δ i₀` (while collateral harm drops out
  completely!). Pure destruction (Prop 7) and money transfers (Prop 8) are two faces of this
  single conservation law.
* **`roseVal_singlePerturb_invariant_iff`**: Exact `↔` characterization showing that adding an
  optional side-action `{noop ↦ 0, act ↦ δ}` for `i₀` leaves `roseVal` invariant on all games
  (even just the trivial zero game) **if and only if** `IsNonProductive i₀ δ`.
* **`coalitionalLooting_breaks_roseVal`**: Sharpness witness for `n = 3` — a globally destructive
  side-action `δ = (0, +10, -100)` with zero direct gain for actor `0` still lies outside
  `IsNonProductive` and strictly alters `roseVal` via coalitional looting.
-/

namespace Rati.Bargaining

open Rati.Math

/-! ### §1 Non-Productive Side-Actions & Exact Invariance Characterization -/

section NonProductive

variable {n : ℕ} {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

/-- The **non-productive side-action predicate** for player `i₀`: every coalition containing `i₀`
experiences non-positive net perturbation `∑_{j ∈ S} δ j ≤ 0`. -/
def IsNonProductive (i₀ : Fin n) (δ : Fin n → R) : Prop :=
  ∀ S : Finset (Fin n), i₀ ∈ S → ∑ j ∈ S, δ j ≤ 0

/-- **Exact Closed Form of the Non-Productive Side-Actions**:
`∀ S ∋ i₀, ∑_{j ∈ S} δ j ≤ 0` iff `δ i₀ + ∑_{j ≠ i₀} max (δ j) 0 ≤ 0` — i.e., the total
positive gifts given to other players never exceed player `i₀`'s own cost `-δ i₀`! -/
theorem isNonProductive_iff_posPart_sum_le (i₀ : Fin n) (δ : Fin n → R) :
    IsNonProductive i₀ δ ↔ δ i₀ + ∑ j ∈ Finset.univ.erase i₀, max (δ j) 0 ≤ 0 := by
  constructor
  · intro hcone
    let S : Finset (Fin n) := insert i₀ ((Finset.univ.erase i₀).filter (fun j => 0 < δ j))
    have hiS : i₀ ∈ S := Finset.mem_insert_self i₀ _
    have hnot : i₀ ∉ (Finset.univ.erase i₀).filter (fun j => 0 < δ j) := by
      simp
    have hsum : ∑ j ∈ S, δ j = δ i₀ + ∑ j ∈ Finset.univ.erase i₀, max (δ j) 0 := by
      rw [Finset.sum_insert hnot, Finset.sum_filter]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hpos : 0 < δ j
      · simp [hpos, max_eq_left hpos.le]
      · push Not at hpos
        simp [not_lt.mpr hpos, max_eq_right hpos]
    rw [← hsum]
    exact hcone S hiS
  · intro hle S hiS
    rw [← Finset.add_sum_erase _ _ hiS]
    have h1 : ∑ j ∈ S.erase i₀, δ j ≤ ∑ j ∈ S.erase i₀, max (δ j) 0 :=
      Finset.sum_le_sum fun j _ => le_max_left _ _
    have h2 : ∑ j ∈ S.erase i₀, max (δ j) 0 ≤ ∑ j ∈ Finset.univ.erase i₀, max (δ j) 0 :=
      Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.erase_subset_erase i₀ (Finset.subset_univ S))
        (fun j _ _ => le_max_right _ _)
    linarith

/-- Single-player optional perturbation action type: player `i₀` has `.noop` and `.act rfl`,
while all other players `j ≠ i₀` have only `.noop`. -/
inductive SinglePerturbAct (i₀ j : Fin n) : Type
  | noop : SinglePerturbAct i₀ j
  | act (h : j = i₀) : SinglePerturbAct i₀ j
  deriving DecidableEq

instance (i₀ j : Fin n) : Nonempty (SinglePerturbAct i₀ j) := ⟨.noop⟩

instance (i₀ j : Fin n) : Fintype (SinglePerturbAct i₀ j) :=
  if h : j = i₀ then
    ⟨{.noop, .act h}, fun x => by
      cases x with
      | noop => simp
      | act h' => simp⟩
  else
    ⟨{.noop}, fun x => by
      cases x with
      | noop => simp
      | act h' => exact absurd h' h⟩

/-- Payoff perturbation associated with `SinglePerturbAct i₀`: `.noop` gives `0` and
`.act _` gives `δ`. -/
def singlePerturbDelta (i₀ : Fin n) (δ : Fin n → R) (j : Fin n) :
    SinglePerturbAct i₀ j → Fin n → R
  | .noop => fun _ => 0
  | .act _ => δ

/-- The trivial zero game on `n` players (`PUnit` actions, identically zero payoffs). -/
def zeroGame.{u} (n : ℕ) (R : Type*) [Zero R] : NPlayerGame.{_, u} n R where
  A _ := PUnit.{u + 1}
  U _ _ := 0

omit [IsStrictOrderedRing R] in
/-- When all players after position `0` in `σ` have subsingleton action spaces, `contextValAux`
at every step `b ≥ 1` collapses to the plain sum over `[a, b]`. -/
theorem contextValAux_singleMover (G : NPlayerGame n R) (σ : Equiv.Perm (Fin n))
    (hsub : ∀ k : Fin n, 0 < k.val → Subsingleton (G.A (σ k))) :
    ∀ (r : ℕ) (hr : r < n) (a : ℕ), a ≤ n - 1 - r → 1 ≤ n - 1 - r →
      ∀ x : ∀ i, G.A i,
        contextValAux G σ a r hr x =
          ∑ j ∈ Finset.univ.filter (fun j : Fin n => a ≤ j.val ∧ j.val ≤ n - 1 - r),
            G.U x (σ j)
  | 0, hr, a, ha, hb1, x => by
    unfold contextValAux
    let b : Fin n := ⟨n - 1, by omega⟩
    have hsub_b : Subsingleton (G.A (σ b)) := hsub b (by dsimp [b]; omega)
    have hconst : ∀ v : G.A (σ b),
        (∑ k ∈ Finset.univ.filter (fun k : Fin n => a ≤ k.val),
          G.U (Function.update x (σ b) v) (σ k)) =
        ∑ k ∈ Finset.univ.filter (fun k : Fin n => a ≤ k.val), G.U x (σ k) := by
      intro v
      have hupd : Function.update x (σ b) v = x := by
        funext j
        by_cases hj : j = σ b
        · subst hj; exact Subsingleton.elim _ _
        · exact Function.update_of_ne hj _ _
      rw [hupd]
    change finMax (fun v : G.A (σ b) =>
        ∑ k ∈ Finset.univ.filter (fun k : Fin n => a ≤ k.val),
          G.U (Function.update x (σ b) v) (σ k)) = _
    rw [show (fun v : G.A (σ b) =>
        ∑ k ∈ Finset.univ.filter (fun k : Fin n => a ≤ k.val),
          G.U (Function.update x (σ b) v) (σ k)) = _ from funext hconst, finMax_const]
    congr 1; ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
  | r + 1, hr, a, ha, hb1, x => by
    unfold contextValAux
    let b : Fin n := ⟨n - 1 - (r + 1), by omega⟩
    have hsub_b : Subsingleton (G.A (σ b)) := hsub b (by dsimp [b]; omega)
    have hconst : ∀ v : G.A (σ b),
        contextValAux G σ a r (by omega) (Function.update x (σ b) v) -
        contextValAux G σ (n - 1 - r) r (by omega) (Function.update x (σ b) v) =
        contextValAux G σ a r (by omega) x - contextValAux G σ (n - 1 - r) r (by omega) x := by
      intro v
      have hupd : Function.update x (σ b) v = x := by
        funext j
        by_cases hj : j = σ b
        · subst hj; exact Subsingleton.elim _ _
        · exact Function.update_of_ne hj _ _
      rw [hupd]
    change finMax (fun v : G.A (σ b) =>
        contextValAux G σ a r (by omega) (Function.update x (σ b) v) -
        contextValAux G σ (n - 1 - r) r (by omega) (Function.update x (σ b) v)) = _
    rw [show (fun v : G.A (σ b) =>
        contextValAux G σ a r (by omega) (Function.update x (σ b) v) -
        contextValAux G σ (n - 1 - r) r (by omega) (Function.update x (σ b) v)) = _
        from funext hconst, finMax_const]
    rw [contextValAux_singleMover G σ hsub r (by omega) a (by omega) (by omega) x,
        contextValAux_singleMover G σ hsub r (by omega) (n - 1 - r) (by omega) (by omega) x]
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

omit [IsStrictOrderedRing R] in
/-- When only `σ 0` has non-subsingleton actions, `prefixMax G σ k` (for `1 ≤ k ≤ n`) is simply
the maximum over all profiles `x` of the first-`k` coalition payoff sum `∑_{j < k} U x (σ j)`. -/
theorem prefixMax_singleMover (G : NPlayerGame n R) (σ : Equiv.Perm (Fin n))
    (hsub : ∀ k : Fin n, 0 < k.val → Subsingleton (G.A (σ k)))
    {k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    prefixMax G σ k =
      finMax (fun x : ∀ i, G.A i =>
        ∑ j ∈ Finset.univ.filter (fun j : Fin n => j.val < k), G.U x (σ j)) := by
  by_cases hkn_eq : k = n
  · rw [hkn_eq, prefixMax_top G σ (by omega)]
    congr 1; funext x
    have hf : Finset.univ.filter (fun j : Fin n => j.val < n) = Finset.univ := by
      ext j; simp
    rw [hf]
    exact (Equiv.sum_comp σ (fun i => G.U x i)).symm
  · have hklt : k < n := by omega
    unfold prefixMax
    have hcond : 0 < k ∧ k ≤ n := ⟨by omega, hkn⟩
    simp only [hcond, and_self, ↓reduceDIte]
    by_cases hk1_eq : k = 1
    · subst hk1_eq
      have h0 : (1 : ℕ) - 1 = 0 := rfl
      have hsub1 : ∀ x : ∀ i, G.A i,
          contextVal G σ 0 ⟨0, by omega⟩ x =
            finMax (fun y : ∀ i, G.A i => G.U y (σ ⟨0, by omega⟩)) := by
        intro x
        unfold contextVal
        let r' := n - 2
        have hr' : n - 1 - 0 = r' + 1 := by omega
        have haux : contextValAux G σ 0 (n - 1 - 0) (by omega) x =
            finMax (fun v : G.A (σ ⟨0, by omega⟩) =>
              contextValAux G σ 0 r' (by omega) (Function.update x (σ ⟨0, by omega⟩) v) -
              contextValAux G σ (n - 1 - r') r' (by omega)
                (Function.update x (σ ⟨0, by omega⟩) v)) := by
          have h1 : ∀ (m : ℕ) (hm : m < n) (hm_eq : m = r' + 1)
              (p : Fin n) (hp : p = ⟨n - 1 - (r' + 1), by omega⟩),
              contextValAux G σ 0 m hm x =
              finMax (fun v : G.A (σ p) =>
                contextValAux G σ 0 r' (by omega) (Function.update x (σ p) v) -
                contextValAux G σ (n - 1 - r') r' (by omega) (Function.update x (σ p) v)) := by
            intro m hm hm_eq p hp; subst hm_eq; subst hp; rfl
          exact h1 (n - 1 - 0) (by omega) hr' ⟨0, by omega⟩ (by ext; dsimp [r']; omega)
        rw [haux]
        have hfn : (fun v : G.A (σ ⟨0, by omega⟩) =>
            contextValAux G σ 0 r' (by omega) (Function.update x (σ ⟨0, by omega⟩) v) -
            contextValAux G σ (n - 1 - r') r' (by omega)
              (Function.update x (σ ⟨0, by omega⟩) v)) =
            fun v : G.A (σ ⟨0, by omega⟩) =>
              G.U (Function.update x (σ ⟨0, by omega⟩) v) (σ ⟨0, by omega⟩) := by
          funext v
          rw [contextValAux_singleMover G σ hsub r' (by omega) 0 (by omega) (by omega),
              contextValAux_singleMover G σ hsub r' (by omega) (n - 1 - r') (by omega) (by omega)]
          have hS0 : Finset.univ.filter (fun j : Fin n => 0 ≤ j.val ∧ j.val ≤ n - 1 - r') =
              {⟨0, by omega⟩, ⟨1, by omega⟩} := by
            ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
              Finset.mem_singleton, Fin.ext_iff, r']; omega
          have hS1 : Finset.univ.filter
              (fun j : Fin n => n - 1 - r' ≤ j.val ∧ j.val ≤ n - 1 - r') = {⟨1, by omega⟩} := by
            ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
              Fin.ext_iff, r']; omega
          have hne01 : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := fun h =>
            Nat.zero_ne_one (congrArg Fin.val h)
          rw [hS0, hS1, Finset.sum_pair hne01, Finset.sum_singleton]
          ring
        rw [hfn]
        have hsurj : Function.Surjective (fun v : G.A (σ ⟨0, by omega⟩) =>
            Function.update x (σ ⟨0, by omega⟩) v) := by
          intro y
          refine ⟨y (σ ⟨0, by omega⟩), funext fun j => ?_⟩
          by_cases hj : j = σ ⟨0, by omega⟩
          · subst hj; simp
          · dsimp only
            rw [Function.update_of_ne hj]
            have hne0 : (σ.symm j).val > 0 := by
              by_contra hle
              have hz : σ.symm j = ⟨0, by omega⟩ := Fin.ext (Nat.eq_zero_of_not_pos hle)
              exact hj (by simpa [hz] using (Equiv.apply_symm_apply σ j).symm)
            have : Subsingleton (G.A j) := by
              have h := hsub (σ.symm j) hne0
              rwa [Equiv.apply_symm_apply] at h
            exact Subsingleton.elim _ _
        exact finMax_comp_surj (fun y => G.U y (σ ⟨0, by omega⟩)) hsurj
      have hconst : (fun x : ∀ i, G.A i => contextVal G σ 0 ⟨0, by omega⟩ x) =
          fun _ => finMax (fun y : ∀ i, G.A i => G.U y (σ ⟨0, by omega⟩)) :=
        funext hsub1
      rw [show (fun x : ∀ i, G.A i => contextVal G σ 0 ⟨1 - 1, by omega⟩ x) =
          fun x : ∀ i, G.A i => contextVal G σ 0 ⟨0, by omega⟩ x from rfl, hconst, finMax_const]
      congr 1; funext y
      have hf : Finset.univ.filter (fun j : Fin n => j.val < 1) = {⟨0, by omega⟩} := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
          Fin.ext_iff]; omega
      rw [hf, Finset.sum_singleton]
    · have hk2 : 2 ≤ k := by omega
      congr 1; funext x
      unfold contextVal
      rw [contextValAux_singleMover G σ hsub (n - 1 - (k - 1)) (by omega) 0 (by omega) (by omega) x]
      congr 1; ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega

/-- **Zero-Game Necessity (`isNonProductive_of_zeroGame_singlePerturb_eq_zero`)**:
If adding the optional side-action `{noop ↦ 0, act ↦ δ}` for player `i₀` to the trivial zero game
leaves every player's ROSE value equal to `0`, then `IsNonProductive i₀ δ`. -/
theorem isNonProductive_of_zeroGame_singlePerturb_eq_zero.{uR, uA}
    {R : Type uR} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    (i₀ : Fin n) (δ : Fin n → R)
    (hG'_zero : ∀ k : Fin n,
      roseVal ((zeroGame.{uA} n R).addPerturb (SinglePerturbAct i₀) (singlePerturbDelta i₀ δ)) k =
        0) :
    IsNonProductive i₀ δ := by
  by_contra hnot
  unfold IsNonProductive at hnot
  push Not at hnot
  rcases hnot with ⟨S₀, hi₀S₀, hS₀_pos⟩
  let G0 : NPlayerGame.{_, uA} n R := zeroGame.{uA} n R
  let G' : NPlayerGame n R :=
    G0.addPerturb (SinglePerturbAct i₀) (singlePerturbDelta i₀ δ)
  have hU'_val : ∀ (x : ∀ j, G'.A j) (k : Fin n),
      G'.U x k = singlePerturbDelta i₀ δ i₀ (x i₀).2 k := by
    intro x k
    change (0 : R) + ∑ j : Fin n, singlePerturbDelta i₀ δ j (x j).2 k = _
    rw [zero_add, ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
    have hrest : ∑ j ∈ Finset.univ.erase i₀, singlePerturbDelta i₀ δ j (x j).2 k = 0 := by
      refine Finset.sum_eq_zero fun j hj => ?_
      have hne : j ≠ i₀ := (Finset.mem_erase.mp hj).1
      cases hd : (x j).2 with
      | noop => rfl
      | act h => exact absurd h hne
    rw [hrest, add_zero]
  have hn_pos : 0 < n := Nat.pos_of_ne_zero fun h => Fin.elim0 (h ▸ i₀)
  -- Case 1: grand-coalition sum `∑_j δ j > 0` violates Pareto (`roseVal_pareto`).
  by_cases hgrand : 0 < ∑ j : Fin n, δ j
  · have hpar := roseVal_pareto G' hn_pos
    have hsum0 : ∑ k : Fin n, roseVal G' k = 0 :=
      Finset.sum_eq_zero fun k _ => hG'_zero k
    rw [hsum0] at hpar
    let x_act : ∀ j, G'.A j := fun j =>
      (PUnit.unit, if h : j = i₀ then .act h else .noop)
    have hle : ∑ k : Fin n, G'.U x_act k ≤
        finMax (fun x : ∀ j, G'.A j => ∑ k : Fin n, G'.U x k) :=
      le_finMax (fun x : ∀ j, G'.A j => ∑ k : Fin n, G'.U x k) x_act
    have hval : ∑ k : Fin n, G'.U x_act k = ∑ k : Fin n, δ k := by
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [hU'_val]
      simp [x_act, singlePerturbDelta]
    rw [← hpar, hval] at hle
    linarith
  · -- Case 2: `∑_j δ j ≤ 0`, so `S* = {i₀} ∪ {j | δ j > 0}` misses some `j₀` with `δ j₀ < 0`!
    push Not at hgrand
    let Sstar : Finset (Fin n) :=
      insert i₀ ((Finset.univ.erase i₀).filter (fun j => 0 < δ j))
    have hi₀Sstar : i₀ ∈ Sstar := Finset.mem_insert_self i₀ _
    have hSstar_pos : 0 < ∑ j ∈ Sstar, δ j := by
      have hle : ∑ j ∈ S₀, δ j ≤ ∑ j ∈ Sstar, δ j := by
        rw [← Finset.add_sum_erase _ _ hi₀S₀, ← Finset.add_sum_erase _ _ hi₀Sstar]
        have hSstar_er : Sstar.erase i₀ = (Finset.univ.erase i₀).filter (fun j => 0 < δ j) := by
          ext j; simp [Sstar]
        rw [hSstar_er]
        have h1 : ∑ j ∈ S₀.erase i₀, δ j ≤ ∑ j ∈ S₀.erase i₀, max (δ j) 0 :=
          Finset.sum_le_sum fun j _ => le_max_left _ _
        have h2 : ∑ j ∈ S₀.erase i₀, max (δ j) 0 ≤
            ∑ j ∈ Finset.univ.erase i₀, max (δ j) 0 :=
          Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.erase_subset_erase i₀ (Finset.subset_univ S₀))
            (fun j _ _ => le_max_right _ _)
        have h3 : ∑ j ∈ Finset.univ.erase i₀, max (δ j) 0 =
            ∑ j ∈ (Finset.univ.erase i₀).filter (fun j => 0 < δ j), δ j := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun j _ => ?_
          by_cases hp : 0 < δ j
          · simp [hp, max_eq_left hp.le]
          · push Not at hp; simp [not_lt.mpr hp, max_eq_right hp]
        linarith
      linarith
    have hex_neg : ∃ j₀ : Fin n, j₀ ∉ Sstar ∧ δ j₀ < 0 := by
      by_contra hall
      push Not at hall
      have hcompl : 0 ≤ ∑ j ∈ Finset.univ \ Sstar, δ j :=
        Finset.sum_nonneg fun j hj => hall j (Finset.mem_sdiff.mp hj).2
      have hsplit : ∑ j ∈ Sstar, δ j + ∑ j ∈ Finset.univ \ Sstar, δ j = ∑ j : Fin n, δ j := by
        rw [add_comm]
        exact Finset.sum_sdiff (Finset.subset_univ Sstar)
      linarith
    rcases hex_neg with ⟨j₀, hj₀_not, hj₀_neg⟩
    have hj₀_ne : j₀ ≠ i₀ := fun h => hj₀_not (h ▸ hi₀Sstar)
    -- Every ordering gives `j₀` at most `maxPayoff G' j₀ = 0`.
    have hmax_j0 : maxPayoff G' j₀ ≤ 0 := by
      unfold maxPayoff
      refine finMax_le_iff.mpr fun x => ?_
      rw [hU'_val]
      cases (x i₀).2 with
      | noop => simp [singlePerturbDelta]
      | act _ => exact hj₀_neg.le
    have hall_le0 : ∀ σ : Equiv.Perm (Fin n), initVal G' σ (σ.symm j₀) ≤ 0 := fun σ => by
      have h := initVal_le_max G' σ (σ.symm j₀)
      rw [Equiv.apply_symm_apply] at h
      exact le_trans h hmax_j0
    -- Construct an ordering `σ*` starting with `i₀`, then `Sstar.erase i₀`, then `j₀`, then rest.
    let A1 : Finset (Fin n) := Sstar.erase i₀
    let A2 : Finset (Fin n) := Finset.univ \ insert j₀ Sstar
    let m : ℕ := A1.card
    have hm_lt : m + 1 < n := by
      have hcard_ins : (insert j₀ Sstar).card = m + 2 := by
        rw [Finset.card_insert_of_notMem hj₀_not]
        have h1 := Finset.card_erase_add_one hi₀Sstar
        dsimp [m, A1]; omega
      have hle : (insert j₀ Sstar).card ≤ n := by
        simpa using Finset.card_le_univ (insert j₀ Sstar)
      omega
    have hA2_card : A2.card = n - (m + 2) := by
      have hcard_ins : (insert j₀ Sstar).card = m + 2 := by
        rw [Finset.card_insert_of_notMem hj₀_not]
        have h1 := Finset.card_erase_add_one hi₀Sstar
        dsimp [m, A1]; omega
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
        hcard_ins]
    let e1 : Fin m ≃ {x : Fin n // x ∈ A1} := (Fintype.equivFinOfCardEq (by simp [m])).symm
    let e2 : Fin (n - (m + 2)) ≃ {x : Fin n // x ∈ A2} :=
      (Fintype.equivFinOfCardEq (by simp [hA2_card])).symm
    let g : Fin n → Fin n := fun k =>
      if _h0 : k.val = 0 then i₀
      else if h1 : k.val - 1 < m then (e1 ⟨k.val - 1, h1⟩).1
      else if _h2 : k.val = m + 1 then j₀
      else (e2 ⟨k.val - (m + 2), by have := k.isLt; omega⟩).1
    have hg_inj : Function.Injective g := by
      intro a b hab
      have hmem_A1 : ∀ (k : Fin n) (h0 : k.val ≠ 0) (h1 : k.val - 1 < m), g k ∈ A1 := by
        intro k h0 h1; simp [g, h0, h1]
      have hmem_A2 : ∀ (k : Fin n) (h0 : k.val ≠ 0) (h1 : ¬ k.val - 1 < m) (h2 : k.val ≠ m + 1),
          g k ∈ A2 := by
        intro k h0 h1 h2; simp [g, h0, h1, h2]
      by_cases ha0 : a.val = 0 <;> by_cases hb0 : b.val = 0
      · exact Fin.ext (by omega)
      · exfalso
        have hga : g a = i₀ := by simp [g, ha0]
        by_cases hb1 : b.val - 1 < m
        · have := hmem_A1 b hb0 hb1
          rw [← hab, hga] at this; exact (Finset.mem_erase.mp this).1 rfl
        · by_cases hb2 : b.val = m + 1
          · have hgb : g b = j₀ := by simp [g, hb2]
            exact hj₀_ne (hgb ▸ hab ▸ hga)
          · have := hmem_A2 b hb0 hb1 hb2; rw [← hab, hga] at this
            exact (Finset.mem_sdiff.mp this).2 (Finset.mem_insert_of_mem hi₀Sstar)
      · exfalso
        have hgb : g b = i₀ := by simp [g, hb0]
        by_cases ha1 : a.val - 1 < m
        · have := hmem_A1 a ha0 ha1
          rw [hab, hgb] at this; exact (Finset.mem_erase.mp this).1 rfl
        · by_cases ha2 : a.val = m + 1
          · have hga : g a = j₀ := by simp [g, ha2]
            exact hj₀_ne (hga ▸ hab.symm ▸ hgb)
          · have := hmem_A2 a ha0 ha1 ha2; rw [hab, hgb] at this
            exact (Finset.mem_sdiff.mp this).2 (Finset.mem_insert_of_mem hi₀Sstar)
      · by_cases ha1 : a.val - 1 < m <;> by_cases hb1 : b.val - 1 < m
        · simp only [g, ha0, hb0, ha1, hb1, ↓reduceDIte] at hab
          have heq := e1.injective (Subtype.ext hab)
          exact Fin.ext (by have := congrArg Fin.val heq; dsimp at this; omega)
        · exfalso
          have hm1 := hmem_A1 a ha0 ha1
          by_cases hb2 : b.val = m + 1
          · have hgb : g b = j₀ := by simp [g, hb2]
            rw [hab, hgb] at hm1
            exact hj₀_not (Finset.mem_of_mem_erase hm1)
          · have hm2 := hmem_A2 b hb0 hb1 hb2
            rw [← hab] at hm2
            exact (Finset.mem_sdiff.mp hm2).2
              (Finset.mem_insert_of_mem (Finset.mem_of_mem_erase hm1))
        · exfalso
          have hm1 := hmem_A1 b hb0 hb1
          by_cases ha2 : a.val = m + 1
          · have hga : g a = j₀ := by simp [g, ha2]
            rw [← hab, hga] at hm1
            exact hj₀_not (Finset.mem_of_mem_erase hm1)
          · have hm2 := hmem_A2 a ha0 ha1 ha2
            rw [hab] at hm2
            exact (Finset.mem_sdiff.mp hm2).2
              (Finset.mem_insert_of_mem (Finset.mem_of_mem_erase hm1))
        · by_cases ha2 : a.val = m + 1 <;> by_cases hb2 : b.val = m + 1
          · exact Fin.ext (by omega)
          · exfalso
            have hga : g a = j₀ := by simp [g, ha2]
            have hm2 := hmem_A2 b hb0 hb1 hb2
            rw [← hab, hga] at hm2
            exact (Finset.mem_sdiff.mp hm2).2 (Finset.mem_insert_self j₀ Sstar)
          · exfalso
            have hgb : g b = j₀ := by simp [g, hb2]
            have hm2 := hmem_A2 a ha0 ha1 ha2
            rw [hab, hgb] at hm2
            exact (Finset.mem_sdiff.mp hm2).2 (Finset.mem_insert_self j₀ Sstar)
          · simp only [g, ha0, hb0, ha1, hb1, ha2, hb2, ↓reduceDIte] at hab
            have heq := e2.injective (Subtype.ext hab)
            exact Fin.ext (by have := congrArg Fin.val heq; dsimp at this; omega)
    let σstar : Equiv.Perm (Fin n) :=
      Equiv.ofBijective g (Finite.injective_iff_bijective.mp hg_inj)
    have hσ0 : σstar ⟨0, hn_pos⟩ = i₀ := by simp [σstar, g]
    have hσ_j0 : σstar ⟨m + 1, hm_lt⟩ = j₀ := by
      simp [σstar, g]
    have hsub_G' : ∀ k : Fin n, 0 < k.val → Subsingleton (G'.A (σstar k)) := by
      intro k hk
      have hne : σstar k ≠ i₀ := fun h => by
        have h1 := σstar.injective (h.trans hσ0.symm)
        have h2 : k.val = 0 := congrArg Fin.val h1
        omega
      refine ⟨fun a b => Prod.ext (by cases a.1; cases b.1; rfl) ?_⟩
      cases ha : a.2 <;> cases hb : b.2
      · rfl
      · exact absurd (by assumption) hne
      · exact absurd (by assumption) hne
      · exact absurd (by assumption) hne
    -- Image of `{k | k.val < m + 1}` under `σstar` is `Sstar`!
    have himg_Sstar : (Finset.univ.filter (fun k : Fin n => k.val < m + 1)).image σstar =
        Sstar := by
      ext y
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨k, hk, rfl⟩
        by_cases hk0 : k.val = 0
        · have : k = ⟨0, hn_pos⟩ := Fin.ext hk0
          rw [this, hσ0]; exact hi₀Sstar
        · have hk1 : k.val - 1 < m := by omega
          have hmem : g k ∈ A1 := by simp [g, hk0, hk1]
          exact Finset.mem_of_mem_erase hmem
      · intro hy
        by_cases hy0 : y = i₀
        · exact ⟨⟨0, hn_pos⟩, Nat.zero_lt_succ m, by rw [hσ0, hy0]⟩
        · have hyA1 : y ∈ A1 := Finset.mem_erase.mpr ⟨hy0, hy⟩
          let idx := e1.symm ⟨y, hyA1⟩
          have hidx_lt : idx.val < m := idx.isLt
          refine ⟨⟨idx.val + 1, by omega⟩, Nat.succ_lt_succ hidx_lt, ?_⟩
          change g ⟨idx.val + 1, by omega⟩ = y
          simp only [g, Nat.add_eq_zero_iff, one_ne_zero, and_false, Nat.add_sub_cancel,
            hidx_lt, ↓reduceDIte, Fin.eta]
          exact congrArg Subtype.val (e1.apply_symm_apply ⟨y, hyA1⟩)
    have hp1 : prefixMax G' σstar (m + 1) = ∑ j ∈ Sstar, δ j := by
      rw [prefixMax_singleMover G' σstar hsub_G' (by omega) (by omega)]
      have hfn : ∀ x : ∀ j, G'.A j,
          (∑ k ∈ Finset.univ.filter (fun k : Fin n => k.val < m + 1), G'.U x (σstar k)) =
            match (x i₀).2 with
            | .noop => 0
            | .act _ => ∑ j ∈ Sstar, δ j := by
        intro x
        have hsum_img :
            ∑ k ∈ Finset.univ.filter (fun k : Fin n => k.val < m + 1), G'.U x (σstar k) =
              ∑ j ∈ Sstar, G'.U x j := by
          rw [← himg_Sstar, Finset.sum_image (fun a _ b _ h => σstar.injective h)]
        rw [hsum_img]
        cases hd : (x i₀).2 with
        | noop =>
          refine Finset.sum_eq_zero fun j _ => ?_
          rw [hU'_val, hd]; rfl
        | act _ =>
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [hU'_val, hd]; rfl
      apply le_antisymm
      · refine finMax_le_iff.mpr fun x => ?_
        rw [hfn x]
        cases (x i₀).2 with
        | noop => exact hSstar_pos.le
        | act _ => exact le_rfl
      · let x_act : ∀ j, G'.A j := fun j => (PUnit.unit, if h : j = i₀ then .act h else .noop)
        have hle := le_finMax (fun x : ∀ j, G'.A j =>
          ∑ k ∈ Finset.univ.filter (fun k : Fin n => k.val < m + 1), G'.U x (σstar k)) x_act
        rw [hfn x_act] at hle
        simpa [x_act] using hle
    have hp2 : prefixMax G' σstar (m + 2) < ∑ j ∈ Sstar, δ j := by
      rw [prefixMax_singleMover G' σstar hsub_G' (by omega) (by omega)]
      have hfilt : Finset.univ.filter (fun k : Fin n => k.val < m + 2) =
          insert ⟨m + 1, hm_lt⟩ (Finset.univ.filter (fun k : Fin n => k.val < m + 1)) := by
        ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.ext_iff]; omega
      have hnot : (⟨m + 1, hm_lt⟩ : Fin n) ∉
          Finset.univ.filter (fun k : Fin n => k.val < m + 1) := by simp
      rcases finMax_exists (fun x : ∀ j, G'.A j =>
        ∑ k ∈ Finset.univ.filter (fun k : Fin n => k.val < m + 2), G'.U x (σstar k)) with ⟨x, hx⟩
      rw [hx, hfilt, Finset.sum_insert hnot, hσ_j0]
      have hsum_img :
          ∑ k ∈ Finset.univ.filter (fun k : Fin n => k.val < m + 1), G'.U x (σstar k) =
            ∑ j ∈ Sstar, G'.U x j := by
        rw [← himg_Sstar, Finset.sum_image (fun a _ b _ h => σstar.injective h)]
      rw [hsum_img]
      cases hd : (x i₀).2 with
      | noop =>
        have h1 : G'.U x j₀ = 0 := by rw [hU'_val, hd]; rfl
        have h2 : ∑ j ∈ Sstar, G'.U x j = 0 :=
          Finset.sum_eq_zero fun j _ => by rw [hU'_val, hd]; rfl
        rw [h1, h2, add_zero]; exact hSstar_pos
      | act _ =>
        have h1 : G'.U x j₀ = δ j₀ := by rw [hU'_val, hd]; rfl
        have h2 : ∑ j ∈ Sstar, G'.U x j = ∑ j ∈ Sstar, δ j :=
          Finset.sum_congr rfl fun j _ => by rw [hU'_val, hd]; rfl
        rw [h1, h2]; linarith
    have hstrict : initVal G' σstar (σstar.symm j₀) < 0 := by
      have hsymm : σstar.symm j₀ = ⟨m + 1, hm_lt⟩ := by
        apply σstar.injective; rw [Equiv.apply_symm_apply, hσ_j0]
      rw [hsymm]
      unfold initVal
      change prefixMax G' σstar (m + 2) - prefixMax G' σstar (m + 1) < 0
      linarith
    -- Average of nonpositive terms with one strictly negative term is `< 0`, contradicting `= 0`!
    have hsum_lt : ∑ σ : Equiv.Perm (Fin n), initVal G' σ (σ.symm j₀) < 0 := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ σstar)]
      have hrest : ∑ σ ∈ Finset.univ.erase σstar, initVal G' σ (σ.symm j₀) ≤ 0 :=
        Finset.sum_nonpos fun σ _ => hall_le0 σ
      linarith
    have hfact_pos : (0 : R) < (Nat.factorial n : R) := by
      exact_mod_cast Nat.factorial_pos n
    have hrose_lt : roseVal G' j₀ < 0 := by
      unfold roseVal
      exact div_neg_of_neg_of_pos hsum_lt hfact_pos
    linarith [hG'_zero j₀]

/-- **Exact Non-Productive Characterization (`roseVal_singlePerturb_invariant_iff`)**:
Offering player `i₀` a single optional side-action `{noop ↦ 0, act ↦ δ}` leaves the ROSE value
invariant across all `n`-player games **if and only if** `δ` lies in the non-productive class
`IsNonProductive i₀ δ` (`∀ S ∋ i₀, ∑_{j ∈ S} δ j ≤ 0`, equivalently
`δ i₀ + ∑_{j ≠ i₀} max (δ j) 0 ≤ 0`). -/
theorem roseVal_singlePerturb_invariant_iff.{u} (i₀ : Fin n) (δ : Fin n → R) :
    (∀ (G : NPlayerGame.{_, u} n R) (k : Fin n),
        roseVal (G.addPerturb (SinglePerturbAct i₀) (singlePerturbDelta i₀ δ)) k = roseVal G k) ↔
      IsNonProductive i₀ δ := by
  constructor
  · intro hinv
    refine isNonProductive_of_zeroGame_singlePerturb_eq_zero.{_, u} i₀ δ fun k => ?_
    rw [hinv (zeroGame.{u} n R) k]
    exact roseVal_nullPlayer (zeroGame.{u} n R) k (fun _ => rfl)
  · intro hcone G k
    refine roseVal_perturb_invariance G (SinglePerturbAct i₀) (singlePerturbDelta i₀ δ)
      (fun j => ⟨.noop, fun _ => rfl⟩) (fun j d S hjS => ?_) k
    cases d with
    | noop => simp [singlePerturbDelta]
    | act h =>
      exact hcone S (h ▸ hjS)

end NonProductive

/-! ### §2 Sharpness Witness: Coalitional Looting (`n = 3`) -/

section CoalitionalLooting

/-- **Coalitional Looting** perturbation for `n = 3`: actor `0` pays `0`, hands `+10` to ally `1`,
and inflicts `-100` on victim `2` (globally destructive `-90 < 0`, zero direct gain for `0`). -/
def coalitionalLootingDelta : Fin 3 → ℚ
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => 10
  | ⟨2, _⟩ => -100

/-- **Coalitional Looting Breaks ROSE Invariance (`n = 3`)**:
Although `coalitionalLootingDelta` is globally destructive (`∑ δ = -90 < 0`) and gives actor `0`
zero direct utility (`δ 0 = 0`), its positive gift (`+10`) exceeds actor `0`'s cost (`0`), so it
fails `IsNonProductive` and strictly changes `roseVal` on some 3-player game (the zero game). -/
theorem coalitionalLooting_breaks_roseVal :
    (∑ j : Fin 3, coalitionalLootingDelta j < 0) ∧
    coalitionalLootingDelta 0 = 0 ∧
    ¬ IsNonProductive (0 : Fin 3) coalitionalLootingDelta ∧
    ∃ (G : NPlayerGame.{0, 0} 3 ℚ) (k : Fin 3),
      roseVal (G.addPerturb (SinglePerturbAct 0)
        (singlePerturbDelta 0 coalitionalLootingDelta)) k ≠ roseVal G k := by
  have hsum : ∑ j : Fin 3, coalitionalLootingDelta j < 0 := by
    rw [Fin.sum_univ_three]
    norm_num [coalitionalLootingDelta]
  have h0 : coalitionalLootingDelta 0 = 0 := rfl
  have hnot : ¬ IsNonProductive (0 : Fin 3) coalitionalLootingDelta := by
    intro hnp
    have h12 := hnp ({0, 1} : Finset (Fin 3)) (by decide)
    rw [Finset.sum_pair (by decide : (0 : Fin 3) ≠ 1)] at h12
    norm_num [coalitionalLootingDelta] at h12
  have hex : ∃ (G : NPlayerGame.{0, 0} 3 ℚ) (k : Fin 3),
      roseVal (G.addPerturb (SinglePerturbAct 0)
        (singlePerturbDelta 0 coalitionalLootingDelta)) k ≠ roseVal G k := by
    by_contra hall
    push Not at hall
    exact hnot ((roseVal_singlePerturb_invariant_iff.{0} 0 coalitionalLootingDelta).mp hall)
  exact ⟨hsum, h0, hnot, hex⟩

end CoalitionalLooting

/-! ### §3 Harm-Independent Quantitative Side-Action Proportionality -/

section Proportionality

variable {n : ℕ} {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

/-- The **positive coalitional excess** of a single-player side-action `δ` by actor `i₀`:
`posExcess i₀ δ = max (δ i₀ + ∑_{j ≠ i₀} max (δ j) 0, 0)`.
Notice that arbitrarily large negative collateral harms (`δ j < 0` for `j ≠ i₀`) drop out
completely. -/
def posExcess (i₀ : Fin n) (δ : Fin n → R) : R :=
  max (δ i₀ + ∑ j ∈ Finset.univ.erase i₀, max (δ j) 0) 0

omit [IsStrictOrderedRing R] in
theorem posExcess_nonneg (i₀ : Fin n) (δ : Fin n → R) : 0 ≤ posExcess i₀ δ :=
  le_max_right _ _

/-- `posExcess` vanishes **if and only if** `δ` lies in `IsNonProductive`. -/
theorem posExcess_eq_zero_iff (i₀ : Fin n) (δ : Fin n → R) :
    posExcess i₀ δ = 0 ↔ IsNonProductive i₀ δ := by
  unfold posExcess
  rw [max_eq_right_iff, isNonProductive_iff_posPart_sum_le]

/-- Projecting `δ` onto the non-productive cone by lowering only actor `i₀`'s own payoff by
`posExcess i₀ δ` leaves all collateral harms `δ j` (`j ≠ i₀`) untouched while landing inside
`IsNonProductive i₀`. -/
theorem isNonProductive_sub_posExcess (i₀ : Fin n) (δ : Fin n → R) :
    IsNonProductive i₀ (Function.update δ i₀ (δ i₀ - posExcess i₀ δ)) := by
  rw [isNonProductive_iff_posPart_sum_le]
  rw [Function.update_self]
  have hsum : ∑ j ∈ Finset.univ.erase i₀,
      max (Function.update δ i₀ (δ i₀ - posExcess i₀ δ) j) 0 =
      ∑ j ∈ Finset.univ.erase i₀, max (δ j) 0 := by
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]
  rw [hsum]
  have hle : δ i₀ + ∑ j ∈ Finset.univ.erase i₀, max (δ j) 0 ≤ posExcess i₀ δ :=
    le_max_left _ _
  linarith

/-- Pointwise payoff distance between `G + δ` and its non-productive projection `G + δ̃` is at most
`posExcess i₀ δ`, completely independent of all negative collateral harms `δ j` (`j ≠ i₀`). -/
theorem singlePerturb_sub_posExcess_diff_le (G : NPlayerGame n R) (i₀ : Fin n) (δ : Fin n → R)
    (x : ∀ j, G.A j × SinglePerturbAct i₀ j) (j : Fin n) :
    |(G.addPerturb (SinglePerturbAct i₀) (singlePerturbDelta i₀ δ)).U x j -
      (G.addPerturb (SinglePerturbAct i₀)
        (singlePerturbDelta i₀ (Function.update δ i₀ (δ i₀ - posExcess i₀ δ)))).U x j| ≤
      posExcess i₀ δ := by
  set p := posExcess i₀ δ
  set δ' := Function.update δ i₀ (δ i₀ - p)
  have hp : 0 ≤ p := posExcess_nonneg i₀ δ
  have hUdiff :
      (G.addPerturb (SinglePerturbAct i₀) (singlePerturbDelta i₀ δ)).U x j -
      (G.addPerturb (SinglePerturbAct i₀) (singlePerturbDelta i₀ δ')).U x j =
      singlePerturbDelta i₀ δ i₀ (x i₀).2 j - singlePerturbDelta i₀ δ' i₀ (x i₀).2 j := by
    change (G.U (fun m => (x m).1) j + ∑ k : Fin n, singlePerturbDelta i₀ δ k (x k).2 j) -
      (G.U (fun m => (x m).1) j + ∑ k : Fin n, singlePerturbDelta i₀ δ' k (x k).2 j) = _
    rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib,
      ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
    have hrest : ∑ k ∈ Finset.univ.erase i₀,
        (singlePerturbDelta i₀ δ k (x k).2 j - singlePerturbDelta i₀ δ' k (x k).2 j) = 0 := by
      refine Finset.sum_eq_zero fun k hk => ?_
      have hne : k ≠ i₀ := (Finset.mem_erase.mp hk).1
      cases hd : (x k).2 with
      | noop => simp [singlePerturbDelta]
      | act h => exact absurd h hne
    rw [hrest, add_zero]
  rw [hUdiff]
  cases (x i₀).2 with
  | noop =>
    simp [singlePerturbDelta, hp]
  | act _ =>
    simp only [singlePerturbDelta]
    by_cases hj : j = i₀
    · subst hj
      simp only [δ', Function.update_self, sub_sub_cancel, abs_of_nonneg hp, le_rfl]
    · simp only [δ', Function.update_of_ne hj, sub_self, abs_zero, hp]

/-- **Per-Ordering Harm-Independent Side-Action Proportionality**:
For any ordering `σ` and player `k`, adding side-action `{noop ↦ 0, act ↦ δ}` for `i₀` shifts
`initVal G σ (σ.symm k)` by at most `2 ^ n * n * posExcess i₀ δ` — completely independent of
collateral harm inflicted on victims (`δ j < 0`). -/
theorem initVal_singlePerturb_proportional (G : NPlayerGame n R) (i₀ : Fin n) (δ : Fin n → R)
    (σ : Equiv.Perm (Fin n)) (k : Fin n) :
    |initVal (G.addPerturb (SinglePerturbAct i₀) (singlePerturbDelta i₀ δ)) σ (σ.symm k) -
      initVal G σ (σ.symm k)| ≤
      (2 : R) ^ n * (n : R) * posExcess i₀ δ := by
  let δ' := Function.update δ i₀ (δ i₀ - posExcess i₀ δ)
  have hnp : IsNonProductive i₀ δ' := isNonProductive_sub_posExcess i₀ δ
  have hinv :
      initVal (G.addPerturb (SinglePerturbAct i₀) (singlePerturbDelta i₀ δ')) σ (σ.symm k) =
        initVal G σ (σ.symm k) := by
    refine initVal_perturb_invariance G (SinglePerturbAct i₀) (singlePerturbDelta i₀ δ')
      (fun j => ⟨.noop, fun _ => rfl⟩) (fun j d S hjS => ?_) σ (σ.symm k)
    cases d with
    | noop => simp [singlePerturbDelta]
    | act h => exact hnp S (h ▸ hjS)
  rw [← hinv]
  exact initVal_lipschitz (fun j => G.A j × SinglePerturbAct i₀ j)
    (G.addPerturb (SinglePerturbAct i₀) (singlePerturbDelta i₀ δ)).U
    (G.addPerturb (SinglePerturbAct i₀) (singlePerturbDelta i₀ δ')).U
    σ (σ.symm k) (posExcess_nonneg i₀ δ)
    (singlePerturb_sub_posExcess_diff_le G i₀ δ)

/-- **Harm-Independent Side-Action Proportionality for ROSE**:
Quantitative generalization of `roseVal_singlePerturb_invariant_iff`: adding side-action `δ` for
player `i₀` changes every player `k`'s ROSE value by at most `2 ^ n * n * posExcess i₀ δ`, where
`posExcess i₀ δ = max (δ i₀ + ∑_{j ≠ i₀} max (δ j) 0, 0)`. Arbitrarily severe collateral damage
drops out completely! -/
theorem roseVal_singlePerturb_proportional (G : NPlayerGame n R) (i₀ : Fin n) (δ : Fin n → R)
    (k : Fin n) :
    |roseVal (G.addPerturb (SinglePerturbAct i₀) (singlePerturbDelta i₀ δ)) k - roseVal G k| ≤
      (2 : R) ^ n * (n : R) * posExcess i₀ δ := by
  let δ' := Function.update δ i₀ (δ i₀ - posExcess i₀ δ)
  have hinv :
      roseVal (G.addPerturb (SinglePerturbAct i₀) (singlePerturbDelta i₀ δ')) k = roseVal G k :=
    (roseVal_singlePerturb_invariant_iff i₀ δ').mpr (isNonProductive_sub_posExcess i₀ δ) G k
  rw [← hinv]
  exact roseVal_lipschitz (fun j => G.A j × SinglePerturbAct i₀ j)
    (G.addPerturb (SinglePerturbAct i₀) (singlePerturbDelta i₀ δ)).U
    (G.addPerturb (SinglePerturbAct i₀) (singlePerturbDelta i₀ δ')).U
    k (posExcess_nonneg i₀ δ)
    (singlePerturb_sub_posExcess_diff_le G i₀ δ)

/-- **Coalitional Looting Harm-Independence Corollary**:
For any `M ≥ 0` (even arbitrarily huge victim damage `-M`), the 3-player looting perturbation
`δ_M = (0, +10, -M)` has `posExcess 0 δ_M = 10` and can shift any player's ROSE value by at most
`240` on *every* 3-player game — completely independent of `M`! -/
theorem coalitionalLooting_harm_independent (G : NPlayerGame 3 ℚ) (M : ℚ) (hM : 0 ≤ M) (k : Fin 3) :
    let δM : Fin 3 → ℚ := fun j => match j with | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 10 | ⟨2, _⟩ => -M
    posExcess (0 : Fin 3) δM = 10 ∧
    |roseVal (G.addPerturb (SinglePerturbAct 0) (singlePerturbDelta 0 δM)) k - roseVal G k| ≤
      240 := by
  intro δM
  have hp : posExcess (0 : Fin 3) δM = 10 := by
    unfold posExcess
    have her : (Finset.univ.erase (0 : Fin 3)) = {1, 2} := by decide
    rw [her, Finset.sum_pair (by decide : (1 : Fin 3) ≠ 2)]
    have h0 : δM 0 = 0 := rfl
    have h1 : δM 1 = 10 := rfl
    have h2 : δM 2 = -M := rfl
    have hmax1 : max (10 : ℚ) 0 = 10 := max_eq_left (by norm_num)
    have hmax2 : max (-M) 0 = 0 := max_eq_right (by linarith)
    rw [h0, h1, h2, hmax1, hmax2]
    norm_num
  refine ⟨hp, ?_⟩
  have hprop := roseVal_singlePerturb_proportional G 0 δM k
  rw [hp] at hprop
  norm_num at hprop
  exact hprop

end Proportionality

end Rati.Bargaining

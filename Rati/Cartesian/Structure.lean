import Rati.Cartesian.Decision
import Rati.Cartesian.Examples
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Structural Theorems on Cartesian Frames and Policy-Level Decision Theory

This module establishes three deep structural results connecting Branch A (`Chu(W)`) and
Branch B (Policy-Level UDT/FDT/TDT/CDT/EDT):

## 1. Structure Theorem for Rectangular Frames (`IsRectangular`) — Garrabrant's Open Problem
- `isRectangular_iff_fiber_product`: `C.IsRectangular` iff every world fiber `C.eval ⁻¹' {w}` is
  a combinatorial rectangle `A_w × E_w`.
- `isRectangular_iff_of_equiv`: `IsRectangular` is a **homotopy invariant** (`C ≃ᶜ D`).
- `isRectangular_tensor`, `isRectangular_par`, `isRectangular_lollipop`: **rectangular frames
  are closed under `dual`, `⊗ᶜ`, `⅋ᶜ`, and `⊸ᶜ`** (forming a full `*-autonomous` subcategory of
  `Chu(W)`!).
- `isRectangular_coarse_of_injOn` & `jackFrame_rectangular_but_majority_not`: injective
  coarsenings preserve rectangularity, whereas majority-vote coarsening of `jackFrame` destroys it!

## 2. Exact `Obs(C)` ↔ Lossless Bayesian Updating Characterization
- `lossless_updating_of_mem_Obs`: if `S ∈ C.Obs`, then additive updating on `S` and `Sᶜ` is
  lossless for *every* prior `μ` and *every* utility function `U` (zero cross-branch trade-off!).
- `obs_iff_lossless_updating_stateUtil` & `obs_iff_lossless_updating_of_worldEnv`: for
  **state-dependent utilities** `U : C.Env → W → ℚ` (equivalently, when complete world histories
  `W` record `e`), **`S ∈ C.Obs` holds IF AND ONLY IF additive updating on `(S, Sᶜ)` is
  universally lossless**!
- `lossless_updating_strictly_weaker_than_obs_coarse`: on **coarse worlds** (forgetting `e`),
  universal lossless linear expected-utility updating is **strictly weaker** than `S ∈ C.Obs`,
  witnessed by an explicit 5-row counterexample where the missing conditional row lies in the
  convex hull of the extreme rows!

## 3. Parametric Exploitation & Multi-Agent Games in `Chu(W)`
- `xorBlackmail_param_exploits_edt_and_tdt`: **Parametric Collider-Bias Money Pump** — for *any*
  uncertain bad event `0 < q < 1` of cost `D > 0` and *any* fee `0 < fee < D`, both **TDT** and
  **EDT** (at any interior prior `0 < p < 1`) pay the XOR blackmailer, while **UDT 1.1** and
  **CDT** refuse!
- `retrocausal_param_exploits_cdt_and_tdt`: **Parametric Retrocausal Exploitation** — whenever
  predictor error `0 < err < 1` satisfies `err * D < (1 - err) * fee`, **UDT 1.1** refuses
  mechanical blackmail while both **CDT** and **TDT** pay!
- `twoPlayerTensorIsoBot`: 2-player normal-form games factor cleanly as `C_A ⊗ᶜ C_B ≅ ⊥_{A × B}`.
- `twoTDT_oneCDT_paradox`: **Wei Dai's `2TDT-1CDT` Population Paradox** (2023) — in an opaque
  mixed population (`0 < α < 1`) playing Prisoner's Dilemma `(R, S, T, P)` (`T > R > P > S`),
  whenever `α > (P - S) / (R - S)`, UDT cooperates and beats universal defection (`P`),
  **yet CDT strictly outperforms UDT for every `0 < α < 1`**!
-/

namespace Rati.Cartesian.Structure

open scoped BigOperators
open scoped Rati.Cartesian
open scoped Rati.Cartesian.CartesianFrame
open Rati.Cartesian

/-! ## Part 1: Structure Theorem & `*-Autonomous` Closure of Rectangular Frames -/

section Rectangular

variable {W V : Type}

/-- **Fiber-Product Characterization of Rectangular Frames**:
`C` is rectangular iff for every world `w : W`, the preimage `{(a, e) | C.eval a e = w}` is a
combinatorial rectangle `A_w × E_w`. -/
theorem isRectangular_iff_fiber_product (C : CartesianFrame W) :
    C.IsRectangular ↔
      ∀ (w : W) (a : C.Agent) (e : C.Env),
        (∃ e' : C.Env, C.eval a e' = w) →
        (∃ a' : C.Agent, C.eval a' e = w) →
        C.eval a e = w := by
  constructor
  · intro hrect w a e ⟨e', he'⟩ ⟨a', ha'⟩
    have heq : C.eval a e' = C.eval a' e := he'.trans ha'.symm
    exact (hrect a a' e' e heq).symm.trans he'
  · intro hfib a₀ a₁ e₀ e₁ heq
    exact (hfib (C.eval a₀ e₀) a₀ e₁ ⟨e₀, rfl⟩ ⟨a₁, heq.symm⟩).symm

/-- **Homotopy Invariance of Rectangularity**:
if `C ≃ᶜ D`, then `C.IsRectangular ↔ D.IsRectangular`. -/
theorem isRectangular_iff_of_equiv {C D : CartesianFrame W} (h : C ≃ᶜ D) :
    C.IsRectangular ↔ D.IsRectangular := by
  have forward : ∀ {X Y : CartesianFrame W}, (X ≃ᶜ Y) → X.IsRectangular → Y.IsRectangular := by
    intro X Y ⟨e⟩ hX b₀ b₁ f₀ f₁ heq
    have hval : ∀ b f, Y.eval b f = X.eval (e.invHom.g b) (e.toHom.h f) := fun b f => by
      have hr := ChuHom.homotopic_id_iff_g.mp e.right_homotopy b f
      change Y.eval (e.toHom.g (e.invHom.g b)) f = Y.eval b f at hr
      rw [← hr, ← e.toHom.comm]
    rw [hval b₀ f₀, hval b₁ f₁] at heq
    rw [hval b₀ f₀, hval b₀ f₁]
    exact hX _ _ _ _ heq
  exact ⟨forward h, forward h.symm⟩

/-- **Tensor Closure of Rectangular Frames**: the tensor product `C ⊗ᶜ D` of two rectangular
frames is ALWAYS rectangular! -/
theorem isRectangular_tensor {C D : CartesianFrame W}
    (hC : C.IsRectangular) (hD : D.IsRectangular) :
    (C ⊗ᶜ D).IsRectangular := by
  intro ⟨a₀, b₀⟩ ⟨a₁, b₁⟩ φ₀ φ₁ heq
  change C.eval a₀ (φ₀.h b₀) = C.eval a₁ (φ₁.h b₁) at heq
  change C.eval a₀ (φ₀.h b₀) = C.eval a₀ (φ₁.h b₀)
  have h1 : C.eval a₀ (φ₀.h b₀) = C.eval a₀ (φ₁.h b₁) := hC a₀ a₁ (φ₀.h b₀) (φ₁.h b₁) heq
  have hD_eq : D.eval b₀ (φ₀.g a₀) = D.eval b₁ (φ₁.g a₁) :=
    (φ₀.comm a₀ b₀).symm.trans (heq.trans (φ₁.comm a₁ b₁))
  have h2 : D.eval b₀ (φ₀.g a₀) = D.eval b₀ (φ₁.g a₁) := hD b₀ b₁ (φ₀.g a₀) (φ₁.g a₁) hD_eq
  have h3 : C.eval a₀ (φ₁.h b₁) = C.eval a₁ (φ₁.h b₀) :=
    h1.symm.trans ((φ₀.comm a₀ b₀).trans (h2.trans (φ₁.comm a₁ b₀).symm))
  exact h1.trans (hC a₀ a₁ (φ₁.h b₁) (φ₁.h b₀) h3)

/-- **Par Closure of Rectangular Frames**: `C ⅋ᶜ D` is rectangular whenever `C` and `D` are. -/
theorem isRectangular_par {C D : CartesianFrame W}
    (hC : C.IsRectangular) (hD : D.IsRectangular) :
    (C ⅋ᶜ D).IsRectangular :=
  CartesianFrame.isRectangular_dual
    (isRectangular_tensor (CartesianFrame.isRectangular_dual hC)
      (CartesianFrame.isRectangular_dual hD))

/-- **Lollipop Closure of Rectangular Frames**: `C ⊸ᶜ D` is rectangular whenever `C` and `D` are. -/
theorem isRectangular_lollipop {C D : CartesianFrame W}
    (hC : C.IsRectangular) (hD : D.IsRectangular) :
    (C ⊸ᶜ D).IsRectangular :=
  (isRectangular_iff_of_equiv (FrameEquiv.ofIso (CartesianFrame.lollipopIsoPar C D))).mpr
    (isRectangular_par (CartesianFrame.isRectangular_dual hC) hD)

/-- Any coarsening map `p : W → V` that is injective on `C.image` preserves rectangularity. -/
theorem isRectangular_coarse_of_injOn {C : CartesianFrame W} (hC : C.IsRectangular)
    {p : W → V} (hinj : Set.InjOn p C.image) :
    (CartesianFrame.coarse p C).IsRectangular := by
  intro a₀ a₁ e₀ e₁ heq
  have hW : C.eval a₀ e₀ = C.eval a₁ e₁ :=
    hinj ⟨a₀, e₀, rfl⟩ ⟨a₁, e₁, rfl⟩ heq
  exact congrArg p (hC a₀ a₁ e₀ e₁ hW)

/-- **Coarsening Can Destroy Rectangularity**: `jackFrame` is rectangular (its evaluation map is
injective), yet `coarse majorityVote jackFrame` is NOT rectangular! -/
theorem jackFrame_rectangular_but_majority_not :
    Examples.jackFrame.IsRectangular ∧
    ¬(CartesianFrame.coarse Examples.majorityVote Examples.jackFrame).IsRectangular := by
  constructor
  · intro a₀ a₁ e₀ e₁ heq
    have h1 : a₀ = a₁ := congrArg Prod.fst heq
    have h2 : e₀.1 = e₁.1 := congrArg (fun x => x.2.1) heq
    have h3 : e₀.2 = e₁.2 := congrArg (fun x => x.2.2) heq
    subst h1
    have he : e₀ = e₁ := Prod.ext h2 h3
    subst he
    rfl
  · intro hrect
    have heq :
        (CartesianFrame.coarse Examples.majorityVote Examples.jackFrame).eval
          true (false, false) =
        (CartesianFrame.coarse Examples.majorityVote Examples.jackFrame).eval
          false (false, true) := rfl
    have hbad := hrect true false (false, false) (false, true) heq
    exact Bool.noConfusion hbad

end Rectangular

/-! ## Part 2: Exact `Obs(C)` ↔ Lossless Bayesian Updating Characterization -/

section ObsUpdatingBridge

variable {W : Type}

/-- An event `S : Set W` is **column-pure** in `C` if every environment column lies entirely
inside `S` or entirely outside `S`. -/
def ColPure (C : CartesianFrame W) (S : Set W) : Prop :=
  ∀ e : C.Env, (∀ a : C.Agent, C.eval a e ∈ S) ∨ (∀ a : C.Agent, C.eval a e ∉ S)

/-- Unnormalized expected utility of agent `a` restricted to environments satisfying `P`,
under state-dependent utility `U : C.Env → W → ℚ`. -/
def stateEUOn (C : CartesianFrame W) [Fintype C.Env]
    (P : C.Env → Prop) [DecidablePred P]
    (μ : C.Env → ℚ) (U : C.Env → W → ℚ) (a : C.Agent) : ℚ :=
  ∑ e : C.Env, if P e then μ e * U e (C.eval a e) else 0

/-- **Direction 1 (`S ∈ Obs(C)` → Universal Lossless Updating)**:
If `S ∈ C.Obs`, then for *every* prior `μ`, *every* (even state-dependent) utility `U`, and
*every* pair of branch policies `a₀, a₁`, there exists a single global policy `a` simultaneously
matching `a₀` on `E_S` and `a₁` on `E_{Sᶜ}` — zero cross-branch updating loss! -/
theorem lossless_updating_of_mem_Obs (C : CartesianFrame W) [Fintype C.Env]
    {S : Set W} (hObs : S ∈ C.Obs) :
    ColPure C S ∧
    ∀ (μ : C.Env → ℚ) (U : C.Env → W → ℚ) (a₀ a₁ : C.Agent),
      ∃ a : C.Agent,
        (∀ e : C.Env, (∀ x, C.eval x e ∈ S) → C.eval a e = C.eval a₀ e) ∧
        (∀ e : C.Env, (∀ x, C.eval x e ∉ S) → C.eval a e = C.eval a₁ e) ∧
        (letI := Classical.decPred (fun e : C.Env => ∀ x, C.eval x e ∈ S)
         stateEUOn C (fun e => ∀ x, C.eval x e ∈ S) μ U a =
           stateEUOn C (fun e => ∀ x, C.eval x e ∈ S) μ U a₀ ∧
         stateEUOn C (fun e => ¬∀ x, C.eval x e ∈ S) μ U a =
           stateEUOn C (fun e => ¬∀ x, C.eval x e ∈ S) μ U a₁) := by
  classical
  have hMat : S ∈ C.ObsMatrix := (Set.ext_iff.mp C.obs_eq_obsMatrix S).mp hObs
  have hpure : ColPure C S := fun e => CartesianFrame.obsMatrix_col_pure hMat e
  refine ⟨hpure, fun μ U a₀ a₁ => ?_⟩
  rcases hMat a₀ a₁ with ⟨a, ha⟩
  have hS : ∀ e : C.Env, (∀ x, C.eval x e ∈ S) → C.eval a e = C.eval a₀ e :=
    fun e he => (ha e).1 (he a)
  have hSc : ∀ e : C.Env, (∀ x, C.eval x e ∉ S) → C.eval a e = C.eval a₁ e :=
    fun e he => (ha e).2 (he a)
  refine ⟨a, hS, hSc, ?_, ?_⟩
  · unfold stateEUOn
    refine Finset.sum_congr rfl fun e _ => ?_
    split_ifs with he
    · rw [hS e he]
    · rfl
  · unfold stateEUOn
    refine Finset.sum_congr rfl fun e _ => ?_
    split_ifs with he
    · rw [hSc e ((hpure e).resolve_left he)]
    · rfl

/-- **Exact If-and-Only-If Characterization of `Obs(C)` via Lossless Updating**:
On any finite Cartesian frame `C`, an event `S : Set W` belongs to `C.Obs` **if and only if**
`S` is column-pure AND additive updating on `(E_S, E_{Sᶜ})` is universally lossless for every
state-dependent utility `U : C.Env → W → ℚ`! -/
theorem obs_iff_lossless_updating_stateUtil (C : CartesianFrame W) [Fintype C.Env] (S : Set W) :
    S ∈ C.Obs ↔
      ColPure C S ∧
      ∀ (U : C.Env → W → ℚ) (a₀ a₁ : C.Agent),
        ∃ a : C.Agent,
          letI := Classical.decPred (fun e : C.Env => ∀ x, C.eval x e ∈ S)
          stateEUOn C (fun e => ∀ x, C.eval x e ∈ S) (fun _ => 1) U a₀ ≤
            stateEUOn C (fun e => ∀ x, C.eval x e ∈ S) (fun _ => 1) U a ∧
          stateEUOn C (fun e => ¬∀ x, C.eval x e ∈ S) (fun _ => 1) U a₁ ≤
            stateEUOn C (fun e => ¬∀ x, C.eval x e ∈ S) (fun _ => 1) U a := by
  classical
  constructor
  · intro hObs
    rcases lossless_updating_of_mem_Obs C hObs with ⟨hpure, hloss⟩
    refine ⟨hpure, fun U a₀ a₁ => ?_⟩
    rcases hloss (fun _ => 1) U a₀ a₁ with ⟨a, _, _, heqS, heqSc⟩
    exact ⟨a, le_of_eq heqS.symm, le_of_eq heqSc.symm⟩
  · rintro ⟨hpure, hloss⟩
    rw [CartesianFrame.obs_eq_obsMatrix]
    intro a₀ a₁
    let inS : C.Env → Prop := fun e => ∀ x, C.eval x e ∈ S
    let U : C.Env → W → ℚ := fun e w =>
      if inS e then (if w = C.eval a₀ e then 1 else 0)
      else (if w = C.eval a₁ e then 1 else 0)
    rcases hloss U a₀ a₁ with ⟨a, hleS, hleSc⟩
    have hmatchS : ∀ e : C.Env, inS e → C.eval a e = C.eval a₀ e := by
      intro e he
      by_contra hne
      have hterm : ∀ e' ∈ Finset.univ,
          (if inS e' then (1 : ℚ) * U e' (C.eval a e') else 0) ≤
          (if inS e' then (1 : ℚ) * U e' (C.eval a₀ e') else 0) := fun e' _ => by
        by_cases h1 : inS e'
        · simp only [U, h1, ↓reduceIte, one_mul]
          split_ifs <;> norm_num
        · simp only [h1, ↓reduceIte, le_rfl]
      have hstrict :
          (if inS e then (1 : ℚ) * U e (C.eval a e) else 0) <
          (if inS e then (1 : ℚ) * U e (C.eval a₀ e) else 0) := by
        simp only [he, ↓reduceIte, U, hne, one_mul]; norm_num
      have hlt : stateEUOn C inS (fun _ => 1) U a < stateEUOn C inS (fun _ => 1) U a₀ :=
        Finset.sum_lt_sum hterm ⟨e, Finset.mem_univ e, hstrict⟩
      linarith
    have hmatchSc : ∀ e : C.Env, ¬inS e → C.eval a e = C.eval a₁ e := by
      intro e he
      by_contra hne
      have hterm : ∀ e' ∈ Finset.univ,
          (if ¬inS e' then (1 : ℚ) * U e' (C.eval a e') else 0) ≤
          (if ¬inS e' then (1 : ℚ) * U e' (C.eval a₁ e') else 0) := fun e' _ => by
        by_cases h1 : inS e'
        · simp only [h1, not_true_eq_false, ↓reduceIte, le_rfl]
        · simp only [U, h1, not_false_eq_true, ↓reduceIte, one_mul]
          split_ifs <;> norm_num
      have hstrict :
          (if ¬inS e then (1 : ℚ) * U e (C.eval a e) else 0) <
          (if ¬inS e then (1 : ℚ) * U e (C.eval a₁ e) else 0) := by
        simp only [U, he, not_false_eq_true, ↓reduceIte, hne, one_mul]; norm_num
      have hlt : stateEUOn C (fun e => ¬inS e) (fun _ => 1) U a <
          stateEUOn C (fun e => ¬inS e) (fun _ => 1) U a₁ :=
        Finset.sum_lt_sum hterm ⟨e, Finset.mem_univ e, hstrict⟩
      linarith
    refine ⟨a, fun e => ?_⟩
    rcases hpure e with hin | hout
    · exact ⟨fun _ => hmatchS e hin, fun hnot => (hnot (hin a)).elim⟩
    · have hnotIn : ¬inS e := fun h => hout a (h a)
      exact ⟨fun hin => (hout a hin).elim, fun _ => hmatchSc e hnotIn⟩

/-- **Corollary (Complete World Histories Recording `e`)**:
Whenever the world space `W` records the environment (`worldEnv (C.eval a e) = e`), pure
world-utilities `U : W → ℚ` suffice: **`S ∈ C.Obs` iff additive updating on `(S, Sᶜ)` is lossless
for every utility `U : W → ℚ`**! -/
theorem obs_iff_lossless_updating_of_worldEnv (C : CartesianFrame W) [Fintype C.Env]
    (worldEnv : W → C.Env) (hrec : ∀ a e, worldEnv (C.eval a e) = e) (S : Set W) :
    S ∈ C.Obs ↔
      ColPure C S ∧
      ∀ (U : W → ℚ) (a₀ a₁ : C.Agent),
        ∃ a : C.Agent,
          letI := Classical.decPred (fun e : C.Env => ∀ x, C.eval x e ∈ S)
          stateEUOn C (fun e => ∀ x, C.eval x e ∈ S) (fun _ => 1) (fun _ => U) a₀ ≤
            stateEUOn C (fun e => ∀ x, C.eval x e ∈ S) (fun _ => 1) (fun _ => U) a ∧
          stateEUOn C (fun e => ¬∀ x, C.eval x e ∈ S) (fun _ => 1) (fun _ => U) a₁ ≤
            stateEUOn C (fun e => ¬∀ x, C.eval x e ∈ S) (fun _ => 1) (fun _ => U) a := by
  classical
  rw [obs_iff_lossless_updating_stateUtil]
  constructor
  · rintro ⟨hpure, h⟩
    exact ⟨hpure, fun U => h (fun _ => U)⟩
  · rintro ⟨hpure, h⟩
    refine ⟨hpure, fun U a₀ a₁ => ?_⟩
    let U' : W → ℚ := fun w => U (worldEnv w) w
    rcases h U' a₀ a₁ with ⟨a, h1, h2⟩
    have heq : ∀ (P : C.Env → Prop) [DecidablePred P] (x : C.Agent),
        stateEUOn C P (fun _ => 1) (fun _ => U') x = stateEUOn C P (fun _ => 1) U x := by
      intro P _ x
      unfold stateEUOn
      refine Finset.sum_congr rfl fun e _ => ?_
      split_ifs
      · simp only [U', hrec x e]
      · rfl
    rw [heq, heq] at h1
    rw [heq, heq] at h2
    exact ⟨a, h1, h2⟩

/-- Worlds for the 5-row coarse-world counterexample separating `Obs(C)` from linear-EU lossless
updating (`S = {w0, w1}`, `Sᶜ = {w2, w2'}`). -/
inductive CoarseWorld where
  | w0 | w1 | w2 | w2'
  deriving DecidableEq

/-- The 5×3 coarse-world frame:
- row 0: `(w0, w1 | w2)` — interior on `E_S`!
- row 1: `(w0, w0 | w2)`
- row 2: `(w1, w1 | w2)`
- row 3: `(w0, w0 | w2')`
- row 4: `(w1, w1 | w2')`
All 4 extreme combinations `{(w0, w0), (w1, w1)} × {w2, w2'}` are present, so NO linear-EU
maximizer ever loses from updating on `S = {w0, w1}`, yet `if(S, row 0, row 3) = (w0, w1 | w2')`
is missing! -/
@[reducible]
def coarseCounterexampleFrame : CartesianFrame CoarseWorld :=
  CartesianFrame.ofMatrix (m := 5) (n := 3) fun i j =>
    match i.1, j.1 with
    | 0, 0 => .w0
    | 0, 1 => .w1
    | 0, _ => .w2
    | 1, 0 => .w0
    | 1, 1 => .w0
    | 1, _ => .w2
    | 2, 0 => .w1
    | 2, 1 => .w1
    | 2, _ => .w2
    | 3, 0 => .w0
    | 3, 1 => .w0
    | 3, _ => .w2'
    | _, 0 => .w1
    | _, 1 => .w1
    | _, _ => .w2'

/-- **Coarse-World Separation Theorem**:
On coarse worlds (forgetting `e`), **universal lossless linear-EU updating is STRICTLY WEAKER
than Cartesian Observability `S ∈ Obs(C)`**!
In `coarseCounterexampleFrame` with `S = {w0, w1}`:
1. `S` is column-pure,
2. For EVERY nonnegative prior `μ` and EVERY world utility `U : CoarseWorld → ℚ`, there is a
   single global policy `a` simultaneously maximizing BOTH `E_S` AND `E_{Sᶜ}` (zero updating loss!),
3. **YET `S ∉ coarseCounterexampleFrame.Obs`**! -/
theorem lossless_updating_strictly_weaker_than_obs_coarse :
    let S : Set CoarseWorld := {.w0, .w1}
    ColPure coarseCounterexampleFrame S ∧
    (∀ (μ : Fin 3 → ℚ), (∀ j, 0 ≤ μ j) → ∀ (U : CoarseWorld → ℚ),
      ∃ a : Fin 5,
        (∀ a₀ : Fin 5,
          (μ 0 * U (coarseCounterexampleFrame.eval a₀ 0) +
           μ 1 * U (coarseCounterexampleFrame.eval a₀ 1)) ≤
          (μ 0 * U (coarseCounterexampleFrame.eval a 0) +
           μ 1 * U (coarseCounterexampleFrame.eval a 1))) ∧
        (∀ a₁ : Fin 5,
          μ 2 * U (coarseCounterexampleFrame.eval a₁ 2) ≤
          μ 2 * U (coarseCounterexampleFrame.eval a 2))) ∧
    S ∉ coarseCounterexampleFrame.Obs := by
  intro S
  refine ⟨?_, ?_, ?_⟩
  · intro j
    match j with
    | ⟨0, _⟩ | ⟨1, _⟩ =>
      left; intro i
      match i with | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ | ⟨4, _⟩ => simp [S]
    | ⟨2, _⟩ =>
      right; intro i
      match i with | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ | ⟨4, _⟩ => simp [S]
  · intro μ hμ U
    have h0 := hμ 0
    have h1 := hμ 1
    have h2 := hμ 2
    by_cases hU2 : U .w2' ≤ U .w2
    · by_cases hU01 : U .w1 ≤ U .w0
      · refine ⟨1, fun a₀ => ?_, fun a₁ => ?_⟩
        · match a₀ with
          | ⟨1, _⟩ | ⟨3, _⟩ => simp
          | ⟨0, _⟩ | ⟨2, _⟩ | ⟨4, _⟩ => simp; nlinarith
        · match a₁ with
          | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ => simp
          | ⟨3, _⟩ | ⟨4, _⟩ => simp; nlinarith
      · refine ⟨2, fun a₀ => ?_, fun a₁ => ?_⟩
        · match a₀ with
          | ⟨2, _⟩ | ⟨4, _⟩ => simp
          | ⟨0, _⟩ | ⟨1, _⟩ | ⟨3, _⟩ => simp; nlinarith
        · match a₁ with
          | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ => simp
          | ⟨3, _⟩ | ⟨4, _⟩ => simp; nlinarith
    · by_cases hU01 : U .w1 ≤ U .w0
      · refine ⟨3, fun a₀ => ?_, fun a₁ => ?_⟩
        · match a₀ with
          | ⟨1, _⟩ | ⟨3, _⟩ => simp
          | ⟨0, _⟩ | ⟨2, _⟩ | ⟨4, _⟩ => simp; nlinarith
        · match a₁ with
          | ⟨3, _⟩ | ⟨4, _⟩ => simp
          | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ => simp; nlinarith
      · refine ⟨4, fun a₀ => ?_, fun a₁ => ?_⟩
        · match a₀ with
          | ⟨2, _⟩ | ⟨4, _⟩ => simp
          | ⟨0, _⟩ | ⟨1, _⟩ | ⟨3, _⟩ => simp; nlinarith
        · match a₁ with
          | ⟨3, _⟩ | ⟨4, _⟩ => simp
          | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ => simp; nlinarith
  · rw [CartesianFrame.obs_eq_obsMatrix]
    intro hobs
    rcases hobs 0 3 with ⟨a, ha⟩
    have h0 := (ha 0).1 (by match a with | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ | ⟨4, _⟩ => simp [S])
    have h1 := (ha 1).1 (by match a with | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ | ⟨4, _⟩ => simp [S])
    have h2 := (ha 2).2 (by match a with | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ | ⟨4, _⟩ => simp [S])
    match a with
    | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ => simp at h2
    | ⟨3, _⟩ => simp at h1
    | ⟨4, _⟩ => simp at h0

end ObsUpdatingBridge

/-! ## Part 3: Parametric Collider-Bias Exploitation & Multi-Agent Games in `Chu(W)` -/

section ExploitationAndGames

private theorem sum_bool (f : Bool → ℚ) : (∑ b : Bool, f b) = f true + f false :=
  Fintype.sum_bool f

private theorem bool_bool_cases (π : Bool → Bool) :
    (π = fun _ => true) ∨ (π = fun b => b) ∨ (π = fun b => !b) ∨ (π = fun _ => false) := by
  cases ht : π true <;> cases hf : π false
  · right; right; right; funext b; cases b <;> assumption
  · right; right; left; funext b; cases b <;> assumption
  · right; left; funext b; cases b <;> assumption
  · left; funext b; cases b <;> assumption

/-- **Parametric XOR Blackmail SCM**: any uncertain bad event (`termites` with prior `0 < q < 1`,
severity `D > 0`) and any blackmail fee `0 < fee < D`. -/
def xorBlackmailParamSCM (q fee D : ℚ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    StructuralModel Bool Bool Bool Bool ℚ where
  pred π termites := termites != π true
  obsOf gotLetter _ := gotLetter
  outcome termites gotLetter a :=
    (if termites then -D else 0) + (if gotLetter && a then -fee else 0)
  prior termites := if termites then q else 1 - q
  prior_nonneg termites := by cases termites <;> simp <;> linarith
  prior_sum := by rw [sum_bool]; simp
  util w := w

/-- **General Collider-Bias Money Pump Theorem**:
For *every* uncertain bad event `0 < q < 1` of severity `D > 0` and *every* fee `0 < fee < D`:
1. **UDT 1.1** and **CDT** strictly refuse (`-q * D > -q * D - (1 - q) * fee`),
2. **TDT** strictly pays (`tdtEU refuse = -D < -fee = tdtEU pay` due to Berkson collider bias!),
3. **EDT** strictly pays at *every* interior prior `0 < p < 1` (`edtEU refuse = -D < -fee`)! -/
theorem xorBlackmail_param_exploits_edt_and_tdt
    (q fee D p : ℚ) (hq0 : 0 < q) (hq1 : q < 1) (hfee0 : 0 < fee) (hfeeD : fee < D)
    (hp0 : 0 < p) (hp1 : p < 1) :
    let P := (xorBlackmailParamSCM q fee D (le_of_lt hq0) (le_of_lt hq1)).toPolicyProblem
    let ρ : (Bool → Bool) → Bool → ℚ := fun π termites =>
      (if π = (fun _ => true) then p else if π = (fun _ => false) then 1 - p else 0) *
        P.prior termites
    P.IsUDT11 (fun _ => false) ∧
    P.policyEU (fun _ => true) < P.policyEU (fun _ => false) ∧
    P.IsCDT (fun _ => false) ∧
    P.tdtEU (fun _ => false) true false < P.tdtEU (fun _ => false) true true ∧
    P.edtEU ρ true false < P.edtEU ρ true true := by
  intro P ρ
  have h1q : 0 < 1 - q := sub_pos.mpr hq1
  have h1p : 0 < 1 - p := sub_pos.mpr hp1
  have heuF : P.policyEU (fun _ => false) = -(q * D) := by
    simp only [P, PolicyProblem.policyEU, StructuralModel.toPolicyProblem,
      xorBlackmailParamSCM, sum_bool]
    simp
  have heuT : P.policyEU (fun _ => true) = -(q * D) - (1 - q) * fee := by
    simp only [P, PolicyProblem.policyEU, StructuralModel.toPolicyProblem,
      xorBlackmailParamSCM, sum_bool]
    simp; ring
  have hlt : P.policyEU (fun _ => true) < P.policyEU (fun _ => false) := by
    rw [heuT, heuF]; nlinarith
  refine ⟨?_, hlt, ?_, ?_, ?_⟩
  · intro π
    rcases bool_bool_cases π with rfl | rfl | rfl | rfl
    · exact le_of_lt hlt
    · have : P.policyEU (fun b => b) = P.policyEU (fun _ => true) := by
        simp only [P, PolicyProblem.policyEU, StructuralModel.toPolicyProblem,
          xorBlackmailParamSCM, sum_bool]; simp
      rw [this]; exact le_of_lt hlt
    · have : P.policyEU (fun b => !b) = P.policyEU (fun _ => false) := by
        simp only [P, PolicyProblem.policyEU, StructuralModel.toPolicyProblem,
          xorBlackmailParamSCM, sum_bool]; simp
      rw [this]
    · exact le_rfl
  · intro o a _
    cases o <;> cases a
    · exact le_rfl
    · simp only [P, PolicyProblem.cdtEU, PolicyProblem.cdtNum, PolicyProblem.obsProb,
        StructuralModel.toPolicyProblem, xorBlackmailParamSCM, sum_bool]
      simp
    · exact le_rfl
    · simp only [P, PolicyProblem.cdtEU, PolicyProblem.cdtNum, PolicyProblem.obsProb,
        StructuralModel.toPolicyProblem, xorBlackmailParamSCM, sum_bool]
      simp only [Bool.bne_false, ↓reduceIte, Bool.true_and, Bool.false_eq_true, Bool.and_false,
        add_zero]
      have hdiv1 : q * (-D + -fee) / q = -D - fee := by
        rw [mul_div_cancel_left₀ _ (ne_of_gt hq0)]; ring
      have hdiv2 : q * -D / q = -D := mul_div_cancel_left₀ _ (ne_of_gt hq0)
      rw [hdiv1, hdiv2]; linarith
  · simp only [P, PolicyProblem.tdtEU, PolicyProblem.tdtNum, PolicyProblem.obsProb,
      StructuralModel.toPolicyProblem, xorBlackmailParamSCM, sum_bool]
    simp only [Function.update_self, Bool.bne_false, ↓reduceIte, Bool.and_false, add_zero,
      Bool.false_eq_true, zero_add, Bool.bne_true, Bool.not_true, Bool.not_false, Bool.true_and]
    rw [mul_div_cancel_left₀ _ (ne_of_gt hq0), mul_div_cancel_left₀ _ (ne_of_gt h1q)]
    linarith
  · have hsum_pol : ∀ f : (Bool → Bool) → ℚ,
        (∑ π : Bool → Bool, f π) =
          f (fun _ => true) + f (fun b => b) + f (fun b => !b) + f (fun _ => false) := by
      intro f
      have h1 : (fun _ : Bool => true) ≠ (fun b : Bool => b) := by
        intro h; have := congrFun h false; simp at this
      have h2 : (fun _ : Bool => true) ≠ (fun b : Bool => !b) := by
        intro h; have := congrFun h true; simp at this
      have h3 : (fun _ : Bool => true) ≠ (fun _ : Bool => false) := by
        intro h; have := congrFun h true; simp at this
      have h4 : (fun b : Bool => b) ≠ (fun b : Bool => !b) := by
        intro h; have := congrFun h true; simp at this
      have h5 : (fun b : Bool => b) ≠ (fun _ : Bool => false) := by
        intro h; have := congrFun h true; simp at this
      have h6 : (fun b : Bool => !b) ≠ (fun _ : Bool => false) := by
        intro h; have := congrFun h false; simp at this
      have heq : (Finset.univ : Finset (Bool → Bool)) =
          {(fun _ => true), (fun b => b), (fun b => !b), (fun _ => false)} := by
        ext π
        simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
        exact bool_bool_cases π
      rw [heq, Finset.sum_insert (by simp [h1, h2, h3]),
          Finset.sum_insert (by simp [h4, h5]), Finset.sum_pair h6]
      ring
    have hne1 : (fun b : Bool => b) ≠ (fun _ : Bool => true) := by
      intro h; have := congrFun h false; simp at this
    have hne2 : (fun b : Bool => b) ≠ (fun _ : Bool => false) := by
      intro h; have := congrFun h true; simp at this
    have hne3 : (fun b : Bool => !b) ≠ (fun _ : Bool => true) := by
      intro h; have := congrFun h true; simp at this
    have hne4 : (fun b : Bool => !b) ≠ (fun _ : Bool => false) := by
      intro h; have := congrFun h false; simp at this
    have hne5 : (fun _ : Bool => false) ≠ (fun _ : Bool => true) := by
      intro h; have := congrFun h true; simp at this
    have hprobT : P.edtProb ρ true true = p * (1 - q) := by
      unfold PolicyProblem.edtProb; rw [hsum_pol]
      simp only [sum_bool, ρ, P, StructuralModel.toPolicyProblem, xorBlackmailParamSCM]
      simp [hne1, hne2]
    have hprobF : P.edtProb ρ true false = (1 - p) * q := by
      unfold PolicyProblem.edtProb; rw [hsum_pol]
      simp only [sum_bool, ρ, P, StructuralModel.toPolicyProblem, xorBlackmailParamSCM]
      simp [hne3, hne4, hne5]
    have hnumT : P.edtNum ρ true true = p * (1 - q) * (-fee) := by
      unfold PolicyProblem.edtNum; rw [hsum_pol]
      simp only [sum_bool, ρ, P, StructuralModel.toPolicyProblem, xorBlackmailParamSCM]
      simp [hne1, hne2]
    have hnumF : P.edtNum ρ true false = (1 - p) * q * (-D) := by
      unfold PolicyProblem.edtNum; rw [hsum_pol]
      simp only [sum_bool, ρ, P, StructuralModel.toPolicyProblem, xorBlackmailParamSCM]
      simp [hne3, hne4, hne5]
    unfold PolicyProblem.edtEU
    rw [hnumT, hprobT, hnumF, hprobF]
    have hpos1 : p * (1 - q) ≠ 0 := ne_of_gt (mul_pos hp0 h1q)
    have hpos2 : (1 - p) * q ≠ 0 := ne_of_gt (mul_pos h1p hq0)
    rw [mul_div_cancel_left₀ _ hpos1, mul_div_cancel_left₀ _ hpos2]
    linarith

/-- **Parametric Retrocausal / Mechanical Blackmail SCM**:
Predictor error rate `0 < err < 1`, blackmail demand `fee > 0`, threat damage `D > fee`. -/
def retrocausalParamSCM (err fee D : ℚ) (he0 : 0 ≤ err) (he1 : err ≤ 1) :
    StructuralModel Bool Bool Bool Bool ℚ where
  pred π acc := if acc then π true else !π true
  obsOf blackmailed _ := blackmailed
  outcome _ blackmailed a := if blackmailed then (if a then -fee else -D) else 0
  prior acc := if acc then 1 - err else err
  prior_nonneg acc := by cases acc <;> simp <;> linarith
  prior_sum := by rw [sum_bool]; simp
  util w := w

/-- **General Retrocausal Exploitation Theorem**:
Whenever `0 < err < 1`, `0 < fee < D`, and `err * D < (1 - err) * fee`:
- **UDT 1.1** refuses (`-err * D > -(1 - err) * fee`),
- **CDT** and **TDT** BOTH pay (`-fee > -D`)! -/
theorem retrocausal_param_exploits_cdt_and_tdt
    (err fee D : ℚ) (he0 : 0 < err) (he1 : err < 1) (hfeeD : fee < D)
    (hthresh : err * D < (1 - err) * fee) :
    let P := (retrocausalParamSCM err fee D (le_of_lt he0) (le_of_lt he1)).toPolicyProblem
    P.IsUDT11 (fun _ => false) ∧
    P.policyEU (fun _ => true) < P.policyEU (fun _ => false) ∧
    P.IsCDT (fun _ => true) ∧
    ¬P.IsCDT (fun _ => false) ∧
    ¬P.IsTDT (fun _ => false) := by
  intro P
  have h1e : 0 < 1 - err := sub_pos.mpr he1
  have heuF : P.policyEU (fun _ => false) = -(err * D) := by
    simp only [P, PolicyProblem.policyEU, StructuralModel.toPolicyProblem,
      retrocausalParamSCM, sum_bool]; simp
  have heuT : P.policyEU (fun _ => true) = -((1 - err) * fee) := by
    simp only [P, PolicyProblem.policyEU, StructuralModel.toPolicyProblem,
      retrocausalParamSCM, sum_bool]; simp
  have hlt : P.policyEU (fun _ => true) < P.policyEU (fun _ => false) := by
    rw [heuT, heuF]; linarith
  refine ⟨?_, hlt, ?_, ?_, ?_⟩
  · intro π
    rcases bool_bool_cases π with rfl | rfl | rfl | rfl
    · exact le_of_lt hlt
    · have : P.policyEU (fun b => b) = P.policyEU (fun _ => true) := by
        simp only [P, PolicyProblem.policyEU, StructuralModel.toPolicyProblem,
          retrocausalParamSCM, sum_bool]; simp
      rw [this]; exact le_of_lt hlt
    · have : P.policyEU (fun b => !b) = P.policyEU (fun _ => false) := by
        simp only [P, PolicyProblem.policyEU, StructuralModel.toPolicyProblem,
          retrocausalParamSCM, sum_bool]; simp
      rw [this]
    · exact le_rfl
  · intro o a _
    cases o <;> cases a
    · simp only [P, PolicyProblem.cdtEU, PolicyProblem.cdtNum, PolicyProblem.obsProb,
        StructuralModel.toPolicyProblem, retrocausalParamSCM, sum_bool]; simp
    · exact le_rfl
    · simp only [P, PolicyProblem.cdtEU, PolicyProblem.cdtNum, PolicyProblem.obsProb,
        StructuralModel.toPolicyProblem, retrocausalParamSCM, sum_bool]
      simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true, add_zero]
      rw [mul_div_cancel_left₀ _ (ne_of_gt h1e), mul_div_cancel_left₀ _ (ne_of_gt h1e)]
      linarith
    · exact le_rfl
  · intro hcdt
    have hpos : 0 < P.obsProb (fun _ => false) true := by
      simp only [P, PolicyProblem.obsProb, StructuralModel.toPolicyProblem,
        retrocausalParamSCM, sum_bool]; simp [he0]
    have h1 := hcdt true true hpos
    simp only [P, PolicyProblem.cdtEU, PolicyProblem.cdtNum, PolicyProblem.obsProb,
      StructuralModel.toPolicyProblem, retrocausalParamSCM, sum_bool] at h1
    simp only [Bool.not_false, Bool.false_eq_true, ↓reduceIte, zero_add] at h1
    rw [mul_div_cancel_left₀ _ (ne_of_gt he0), mul_div_cancel_left₀ _ (ne_of_gt he0)] at h1
    linarith
  · intro htdt
    have hpos1 : 0 < P.obsProb (Function.update (fun _ => false) true true) true := by
      simp only [P, PolicyProblem.obsProb, StructuralModel.toPolicyProblem,
        retrocausalParamSCM, sum_bool]; simp [h1e]
    have hpos2 : 0 < P.obsProb (fun _ => false) true := by
      simp only [P, PolicyProblem.obsProb, StructuralModel.toPolicyProblem,
        retrocausalParamSCM, sum_bool]; simp [he0]
    have h1 := htdt true true hpos1 hpos2
    simp only [P, PolicyProblem.tdtEU, PolicyProblem.tdtNum, PolicyProblem.obsProb,
      StructuralModel.toPolicyProblem, retrocausalParamSCM, sum_bool] at h1
    simp only [Function.update_self, Bool.not_true, Bool.not_false, Bool.false_eq_true,
      ↓reduceIte, add_zero, zero_add] at h1
    rw [mul_div_cancel_left₀ _ (ne_of_gt h1e), mul_div_cancel_left₀ _ (ne_of_gt he0)] at h1
    linarith

/-! ### 2-Player Normal-Form Games in `Chu(W)` & Wei Dai's `2TDT-1CDT` Paradox -/

/-- Player 1's Cartesian frame in a 2-player normal-form game over outcome space `A × B`. -/
def player1Frame (A B : Type) : CartesianFrame (A × B) where
  Agent := A
  Env := B
  eval a b := (a, b)

/-- Player 2's Cartesian frame in a 2-player normal-form game over outcome space `A × B`. -/
def player2Frame (A B : Type) : CartesianFrame (A × B) where
  Agent := B
  Env := A
  eval b a := (a, b)

/-- Player 2's frame is literally the Chu dual of Player 1's frame! -/
theorem player1Frame_dual (A B : Type) :
    (player1Frame A B).dual = player2Frame A B := rfl

/-- Both players' frames in a 2-player normal-form game are rectangular. -/
theorem player1Frame_isRectangular (A B : Type) :
    (player1Frame A B).IsRectangular := by
  intro a₁ a₂ b₁ b₂ h
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  dsimp [player1Frame] at h1 h2
  subst h1; subst h2; rfl

/-- **2-Player Tensor Factorization**: combining Player 1 and Player 2 (`player1Frame A B` and its
dual `player2Frame A B`) via `⊗ᶜ` yields the complete joint-control frame `⊥_{A × B}` whenever both
players have at least one available action. -/
def twoPlayerTensorIsoBot (A B : Type) [Nonempty A] [Nonempty B] :
    ChuIso (player1Frame A B ⊗ᶜ player2Frame A B) (CartesianFrame.botFrame (A × B)) :=
  ChuIso.ofEquivs (Equiv.refl (A × B))
    ⟨fun _ => ⟨id, id, fun _ _ => rfl⟩,
     fun _ => PUnit.unit,
     fun u => by cases u; rfl,
     fun φ => by
       apply ChuHom.ext
       · funext a
         obtain ⟨b₀⟩ := ‹Nonempty B›
         exact congrArg Prod.fst (φ.comm a b₀)
       · funext b
         obtain ⟨a₀⟩ := ‹Nonempty A›
         exact (congrArg Prod.snd (φ.comm a₀ b)).symm⟩
    fun _ _ => rfl

/-- **Wei Dai's `2TDT-1CDT` Population Paradox** (Wei Dai, *UDT shows that decision theory is
more puzzling than ever*, 2023):

Consider a symmetric Prisoner's Dilemma with payoffs `T > R > P > S` (e.g., `(3, 0, 5, 1)`) played
in an opaque mixed population where fraction `α ∈ (0, 1)` are UDT/TDT agents and `1 - α` are CDT
agents (neither can observe the opponent's decision theory before playing):
- UDT vs UDT cooperates (`R`); UDT vs CDT gets sucker payoff (`S`),
- CDT always defects (`T` vs UDT, `P` vs CDT).

Then:
1. Whenever `α > (P - S) / (R - S)` (equivalently `α * R + (1 - α) * S > P`), **UDT chooses to
   cooperate** and achieves strictly higher payoff than universal defection (`P`),
2. **YET for EVERY `0 < α < 1`, the CDT agents STRICTLY OUTPERFORM the UDT agents**
   (`udtEU < cdtEU`),
3. **AND YET replacing all UDT agents with CDT agents leaves EVERY agent strictly worse off**
   (`P < udtEU`)! -/
theorem twoTDT_oneCDT_paradox (R S T P α : ℚ)
    (hSR : S < R) (hSP : S < P) (hRT : R < T)
    (hα0 : 0 < α) (hα1 : α < 1)
    (hcoop : P < α * R + (1 - α) * S) :
    let udtEU : ℚ := α * R + (1 - α) * S
    let cdtEU : ℚ := α * T + (1 - α) * P
    let allCDT_EU : ℚ := P
    -- 1. CDT strictly outperforms UDT in the mixed population
    udtEU < cdtEU ∧
    -- 2. Yet UDT strictly outperforms universal CDT (defection)
    allCDT_EU < udtEU ∧
    -- 3. Concrete threshold check: `α > (P - S) / (R - S)`
    (P - S) / (R - S) < α := by
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  have hRS : 0 < R - S := sub_pos.mpr hSR
  refine ⟨?_, hcoop, ?_⟩
  · nlinarith
  · rw [div_lt_iff₀ hRS]
    linarith

end ExploitationAndGames

end Rati.Cartesian.Structure

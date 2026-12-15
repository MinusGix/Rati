/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Modal.PolymodalGLP
import Rati.Modal.MultiFixedPoint

/-!
# Beklemishev's Worm Calculus & Polymodal Fixed-Point Theory for `GLP`

This module deepens `Rati.Modal.PolymodalGLP` and generalizes `Rati.Modal.MultiFixedPoint` from
unimodal `GL` to Japaridze's polymodal provability logic `GLP`:

## Architecture & Main Results

1. **§1 Consistency Modalities `⟨n⟩` & Beklemishev's Fundamental `GLP` Absorption Laws**:
   * `gdiam n a := (gbox n aᶜ)ᶜ` (consistency / diamond dual of `[n]`).
   * `gdiam_bot`, `gdiam_mono`, `gdiam_mono_level` (`m ≤ n → ⟨n⟩ a ≤ ⟨m⟩ a`), `gdiam_gdiam_le`
     (`⟨n⟩ ⟨n⟩ a ≤ ⟨n⟩ a`), and `gdiam_inf_gbox_le` (`⟨n⟩ a ⊓ [n] b ≤ ⟨n⟩ (a ⊓ b)`).
   * **`gdiam_inter_gdiam_of_lt`** (Beklemishev's fundamental absorption identity):
     In any classical `GLPAlgebra` (`∀ a, a ⊔ aᶜ = ⊤`), for EVERY `m < n` and ALL `a, b : α`:
     **`⟨n⟩ a ⊓ ⟨m⟩ b = ⟨n⟩ (a ⊓ ⟨m⟩ b)`**!

2. **§2 Beklemishev's Worm Calculus (`Worm := List ℕ`) & Hydra Soundness**:
   * `Worm.evalAt w c`: evaluates a worm `w = [n₁, …, nₖ]` at base formula `c`, i.e.,
     `⟨n₁⟩ (⟨n₂⟩ (… ⟨nₖ⟩ c))`, with `Worm.eval w := Worm.evalAt w ⊤`.
   * **`worm_evalAt_inter_of_lt`**: If every level in `u` is strictly greater than `m`, then
     `u.eval ⊓ ⟨m⟩ b = u.evalAt (⟨m⟩ b)` — pushing lower-level consistency cleanly past an
     entire higher-level worm!
   * **`worm_hydra_sound`** (Beklemishev's Hydra/Worm Soundness Theorem):
     Defining `iterWorm n u k` (`k` repeated copies of `n :: u`), for EVERY `n : ℕ`, EVERY worm
     `u` with all entries `≥ n + 1`, and EVERY `k : ℕ`:
     **`((n + 1) :: u).eval ≤ (iterWorm n u k).eval`**!
     In particular, `⟨n + 1⟩ ⊤` implies arbitrarily deep iterated `⟨n⟩`-towers
     (`gdiam_succ_le_iter`), and any worm strictly dominates its sub-towers in every consistent
     classical `GLPAlgebra` (`worm_replicate_strict_desc`).

3. **§3 Polymodal Fixed-Point Engine & Automatic Graded Agent Realizability**:
   * **General Mixed-Level Uniqueness (`glp_modalizedSys_unique_fix`)**: Every modality `gbox n`
     (`n : ℕ`) is `Modalized` (contractive) with respect to `GLPAlgebra.atLevel 0`, so ANY
     simultaneous finite mixed-level polymodal system has **at most ONE** fixed point!
   * **Simultaneous Level-`n` Existence (`glp_levelSys_exists_unique`)**: Solves arbitrary finite
     systems `x i = gbox n (H x i)` (where `H` may freely use Heyting connectives and any higher
     modalities `gbox k`, `k ≥ n`) uniquely via `boxedSysFix` at `GLPAlgebra.atLevel n`.
   * **Beklemishev's Mixed-Level Classical Fixed-Point Reduction (`glp_twoLevel_fix_exists`)**:
     Solves genuinely mixed-level equations `x = gbox n (H x (gbox m x))` (`m < n`) in ANY
     classical `GLPAlgebra` by case-splitting on the `[n]`-invariant lower modality `gbox m x`
     (`glp_pos_intro` + `gbox_neg_intro`) and closing the outer loop at level `m`!
   * **Concrete Graded Arena Realizability (`gradedCanonicalCoop`,
     `gradedCanonicalCoop_spec_and_unique`)**: Realizes a heterogeneous multi-level arena
     containing `DefectBot`, `CooperateBot`, a level-`m` `GradedFairBot`, and a level-`n`
     `GradedPrudentBot` (`m < n`) in ANY classical `GLPAlgebra`, uniquely proving every pairwise
     interaction: `coop P F = ⊤`, `coop F P = ⊤`, `coop P D = [n] ⊥`, `coop P C = [n] ⊥`,
     `coop F D = [m] ⊥`, **and** Gödel II self-blindness `coop P P = [n] ⊥` (`P` proves `F`'s
     non-gullibility via Japaridze reflection, but cannot prove its own non-gullibility at level
     `n`!).
-/

namespace Rati.Modal.GLPWorms

open Rati.Modal Rati.Modal.ProvabilityAlgebra Rati.Modal.PolymodalGLP
open scoped Provability

/-! ## §1 Consistency Modalities `⟨n⟩` & Beklemishev's Fundamental Absorption Law -/

section Diamonds

variable {α : Type*} [GLPAlgebra α]

/-- Level-`n` consistency / diamond modality: `⟨n⟩ a := ([n] (aᶜ))ᶜ`. -/
def gdiam (n : ℕ) (a : α) : α :=
  (GLPAlgebra.gbox n aᶜ)ᶜ

theorem gdiam_bot (n : ℕ) : gdiam n (⊥ : α) = ⊥ := by
  unfold gdiam
  rw [compl_bot, GLPAlgebra.gbox_top, compl_top]

theorem gdiam_top (n : ℕ) : gdiam n (⊤ : α) = (GLPAlgebra.gbox n ⊥)ᶜ := by
  unfold gdiam
  rw [compl_top]

theorem gdiam_mono (n : ℕ) : Monotone (gdiam (α := α) n) := by
  intro a b hab
  unfold gdiam
  exact compl_le_compl (GLPAlgebra.gbox_mono n (compl_le_compl hab))

/-- Higher-level consistency implies lower-level consistency: `m ≤ n → ⟨n⟩ a ≤ ⟨m⟩ a`. -/
theorem gdiam_mono_level {m n : ℕ} (h : m ≤ n) (a : α) :
    gdiam n a ≤ gdiam m a := by
  unfold gdiam
  exact compl_le_compl (GLPAlgebra.gbox_mono_level h aᶜ)

/-- Classical double-negation elimination from `∀ x, x ⊔ xᶜ = ⊤`. -/
theorem compl_compl_of_classical (hcompl : ∀ x : α, x ⊔ xᶜ = ⊤) (a : α) : aᶜᶜ = a := by
  apply le_antisymm
  · calc aᶜᶜ = aᶜᶜ ⊓ ⊤ := (inf_top_eq _).symm
      _ = aᶜᶜ ⊓ (a ⊔ aᶜ) := by rw [hcompl a]
      _ = (aᶜᶜ ⊓ a) ⊔ (aᶜᶜ ⊓ aᶜ) := inf_sup_left _ _ _
      _ ≤ a ⊔ ⊥ := sup_le (inf_le_right.trans le_sup_left)
          (by rw [inf_comm, inf_compl_eq_bot]; exact bot_le)
      _ = a := sup_bot_eq a
  · exact le_compl_compl

/-- Classical contraposition `a ≤ b ↔ bᶜ ≤ aᶜ`. -/
theorem le_of_compl_le_compl (hcompl : ∀ x : α, x ⊔ xᶜ = ⊤) {a b : α} (h : bᶜ ≤ aᶜ) : a ≤ b := by
  rw [← compl_compl_of_classical hcompl a, ← compl_compl_of_classical hcompl b]
  exact compl_le_compl h

/-- Classical de Morgan law `(a ⊓ b)ᶜ = aᶜ ⊔ bᶜ`. -/
theorem compl_inf_of_classical (hcompl : ∀ x : α, x ⊔ xᶜ = ⊤) (a b : α) :
    (a ⊓ b)ᶜ = aᶜ ⊔ bᶜ := by
  apply le_antisymm
  · apply le_of_compl_le_compl hcompl
    rw [compl_sup, compl_compl_of_classical hcompl, compl_compl_of_classical hcompl,
      compl_compl_of_classical hcompl]
  · exact sup_le (compl_le_compl inf_le_left) (compl_le_compl inf_le_right)

/-- Classical material implication `a ⇨ b = aᶜ ⊔ b`. -/
theorem himp_eq_compl_sup (hcompl : ∀ x : α, x ⊔ xᶜ = ⊤) (a b : α) :
    a ⇨ b = aᶜ ⊔ b := by
  apply le_antisymm
  · calc a ⇨ b = (a ⇨ b) ⊓ (a ⊔ aᶜ) := by rw [hcompl a, inf_top_eq]
      _ = ((a ⇨ b) ⊓ a) ⊔ ((a ⇨ b) ⊓ aᶜ) := inf_sup_left _ _ _
      _ ≤ b ⊔ aᶜ := sup_le (himp_inf_le.trans le_sup_left) (inf_le_right.trans le_sup_right)
      _ = aᶜ ⊔ b := sup_comm _ _
  · rw [le_himp_iff, inf_sup_right]
    exact sup_le (by rw [compl_inf_eq_bot]; exact bot_le) inf_le_left

/-- Modal K dual: `⟨n⟩ a ⊓ [n] b ≤ ⟨n⟩ (a ⊓ b)` in any classical `GLPAlgebra`. -/
theorem gdiam_inf_gbox_le (hcompl : ∀ x : α, x ⊔ xᶜ = ⊤) (n : ℕ) (a b : α) :
    gdiam n a ⊓ GLPAlgebra.gbox n b ≤ gdiam n (a ⊓ b) := by
  unfold gdiam
  have hdisj : (GLPAlgebra.gbox n aᶜ)ᶜ ⊓ GLPAlgebra.gbox n b ⊓ GLPAlgebra.gbox n (a ⊓ b)ᶜ ≤ ⊥ := by
    have h1 : GLPAlgebra.gbox n b ⊓ GLPAlgebra.gbox n (a ⊓ b)ᶜ ≤ GLPAlgebra.gbox n aᶜ := by
      rw [← GLPAlgebra.gbox_inf]
      refine GLPAlgebra.gbox_mono n ?_
      rw [compl_inf_of_classical hcompl, inf_sup_left]
      exact sup_le inf_le_right (by rw [inf_compl_eq_bot]; exact bot_le)
    calc (GLPAlgebra.gbox n aᶜ)ᶜ ⊓ GLPAlgebra.gbox n b ⊓ GLPAlgebra.gbox n (a ⊓ b)ᶜ
        = (GLPAlgebra.gbox n aᶜ)ᶜ ⊓ (GLPAlgebra.gbox n b ⊓ GLPAlgebra.gbox n (a ⊓ b)ᶜ) :=
          inf_assoc _ _ _
      _ ≤ (GLPAlgebra.gbox n aᶜ)ᶜ ⊓ GLPAlgebra.gbox n aᶜ := inf_le_inf_left _ h1
      _ = ⊥ := compl_inf_eq_bot
  rw [le_compl_iff_disjoint_right]
  exact disjoint_iff.mpr (le_antisymm hdisj bot_le)

/-- Transitivity dual: `⟨n⟩ (⟨n⟩ a) ≤ ⟨n⟩ a` in any classical `GLPAlgebra`. -/
theorem gdiam_gdiam_le (hcompl : ∀ x : α, x ⊔ xᶜ = ⊤) (n : ℕ) (a : α) :
    gdiam n (gdiam n a) ≤ gdiam n a := by
  unfold gdiam
  rw [compl_compl_of_classical hcompl]
  exact compl_le_compl (GLPAlgebra.gbox_box n aᶜ)

/-- **Beklemishev's Fundamental `GLP` Absorption Identity (`gdiam_inter_gdiam_of_lt`)**:
In any classical `GLPAlgebra`, for EVERY `m < n` and ALL `a, b : α`:
**`⟨n⟩ a ⊓ ⟨m⟩ b = ⟨n⟩ (a ⊓ ⟨m⟩ b)`**! -/
theorem gdiam_inter_gdiam_of_lt (hcompl : ∀ x : α, x ⊔ xᶜ = ⊤)
    {m n : ℕ} (h : m < n) (a b : α) :
    gdiam n a ⊓ gdiam m b = gdiam n (a ⊓ gdiam m b) := by
  apply le_antisymm
  · have hneg : gdiam m b ≤ GLPAlgebra.gbox n (gdiam m b) := GLPAlgebra.gbox_neg_intro h bᶜ
    calc gdiam n a ⊓ gdiam m b
        ≤ gdiam n a ⊓ GLPAlgebra.gbox n (gdiam m b) := inf_le_inf_left _ hneg
      _ ≤ gdiam n (a ⊓ gdiam m b) := gdiam_inf_gbox_le hcompl n a (gdiam m b)
  · refine le_inf (gdiam_mono n inf_le_left) ?_
    calc gdiam n (a ⊓ gdiam m b)
        ≤ gdiam n (gdiam m b) := gdiam_mono n inf_le_right
      _ ≤ gdiam m (gdiam m b) := gdiam_mono_level h.le _
      _ ≤ gdiam m b := gdiam_gdiam_le hcompl m b

end Diamonds

/-! ## §2 Beklemishev's Worm Calculus & Hydra Soundness -/

section WormCalculus

/-- A **Beklemishev Worm**: a finite list `[n₁, …, nₖ]` of modality levels encoding the iterated
consistency formula `⟨n₁⟩ ⟨n₂⟩ ⋯ ⟨nₖ⟩ ⊤`. -/
abbrev Worm := List ℕ

namespace Worm

variable {α : Type*} [GLPAlgebra α]

/-- Evaluate a worm `w` at base proposition `c`: `[n₁, …, nₖ].evalAt c = ⟨n₁⟩(… ⟨nₖ⟩ c)`. -/
def evalAt : Worm → α → α
  | [], c => c
  | n :: w, c => gdiam n (evalAt w c)

/-- Standard closed worm evaluation: `w.eval := w.evalAt ⊤`. -/
def eval (w : Worm) : α :=
  evalAt w ⊤

@[simp]
theorem evalAt_nil (c : α) : evalAt ([] : Worm) c = c := rfl

@[simp]
theorem evalAt_cons (n : ℕ) (w : Worm) (c : α) : evalAt (n :: w) c = gdiam n (evalAt w c) := rfl

@[simp]
theorem eval_nil : eval (α := α) [] = ⊤ := rfl

@[simp]
theorem eval_cons (n : ℕ) (w : Worm) : eval (α := α) (n :: w) = gdiam n (eval w) := rfl

theorem evalAt_append (u v : Worm) (c : α) :
    evalAt (u ++ v) c = evalAt u (evalAt v c) := by
  induction u with
  | nil => rfl
  | cons n u ih => simp [ih]

theorem eval_append (u v : Worm) :
    eval (α := α) (u ++ v) = evalAt u (eval v) :=
  evalAt_append u v ⊤

theorem evalAt_mono (w : Worm) : Monotone (evalAt (α := α) w) := by
  induction w with
  | nil => exact fun _ _ h => h
  | cons n w ih => exact fun _ _ h => gdiam_mono n (ih h)

/-- **Worm Pushing Lemma (`worm_evalAt_inter_of_lt`)**:
In any classical `GLPAlgebra`, if every entry of worm `u` is strictly greater than `m`, then
`u.eval ⊓ ⟨m⟩ b = u.evalAt (⟨m⟩ b)`! -/
theorem eval_inter_gdiam_of_lt (hcompl : ∀ x : α, x ⊔ xᶜ = ⊤)
    {m : ℕ} {u : Worm} (hu : ∀ j ∈ u, m < j) (b : α) :
    eval u ⊓ gdiam m b = evalAt u (gdiam m b) := by
  induction u with
  | nil => simp
  | cons n u ih =>
    have hmn : m < n := hu n (by simp)
    have hu' : ∀ j ∈ u, m < j := fun j hj => hu j (by simp [hj])
    simp only [eval_cons, evalAt_cons]
    rw [gdiam_inter_gdiam_of_lt hcompl hmn (eval u) b, ih hu']

/-- Iterated Hydra worm `iterWorm n u k`: `k` copies of `n :: u` (`[]`, `n :: u`,
`n :: (u ++ n :: u)`, …). -/
def iterWorm (n : ℕ) (u : Worm) : ℕ → Worm
  | 0 => []
  | k + 1 => n :: (u ++ iterWorm n u k)

/-- **FLAGSHIP BEKLEMISHEV HYDRA / WORM SOUNDNESS THEOREM (`worm_hydra_sound`)**:
In ANY classical `GLPAlgebra`, for EVERY `n : ℕ`, EVERY worm `u` whose entries are all `≥ n + 1`,
and EVERY iteration depth `k : ℕ`:
**`((n + 1) :: u).eval ≤ (iterWorm n u k).eval`**!
Thus a single higher-level consistency statement `⟨n + 1⟩ u` algebraically implies arbitrarily
long iterated level-`n` consistency towers `⟨n⟩(u ++ ⟨n⟩(u ++ …))`! -/
theorem worm_hydra_sound (hcompl : ∀ x : α, x ⊔ xᶜ = ⊤)
    (n : ℕ) {u : Worm} (hu : ∀ j ∈ u, n < j) (k : ℕ) :
    eval (α := α) ((n + 1) :: u) ≤ eval (α := α) (iterWorm n u k) := by
  induction k with
  | zero => simp [iterWorm]
  | succ k ih =>
    cases k with
    | zero =>
      simp only [iterWorm, List.append_nil, eval_cons]
      exact gdiam_mono_level (Nat.le_succ n) (eval u)
    | succ k =>
      set w := iterWorm n u (k + 1)
      have hw_eq : eval (α := α) w = gdiam n (eval (u ++ iterWorm n u k)) := rfl
      have habsorb : eval (α := α) ((n + 1) :: u) = eval (α := α) ((n + 1) :: (u ++ w)) := by
        calc eval (α := α) ((n + 1) :: u)
            = eval ((n + 1) :: u) ⊓ eval w := (inf_eq_left.mpr ih).symm
          _ = gdiam (n + 1) (eval u) ⊓ gdiam n (eval (u ++ iterWorm n u k)) := by
              rw [eval_cons, hw_eq]
          _ = gdiam (n + 1) (eval u ⊓ gdiam n (eval (u ++ iterWorm n u k))) :=
              gdiam_inter_gdiam_of_lt hcompl (Nat.lt_succ_self n) _ _
          _ = gdiam (n + 1) (evalAt u (gdiam n (eval (u ++ iterWorm n u k)))) := by
              rw [eval_inter_gdiam_of_lt hcompl hu]
          _ = eval ((n + 1) :: (u ++ w)) := by
              conv_rhs => rw [eval_cons, eval_append, hw_eq]
      calc eval (α := α) ((n + 1) :: u)
          = eval ((n + 1) :: (u ++ w)) := habsorb
        _ = gdiam (n + 1) (eval (u ++ w)) := eval_cons _ _
        _ ≤ gdiam n (eval (u ++ w)) := gdiam_mono_level (Nat.le_succ n) _
        _ = eval (iterWorm n u (k + 2)) := rfl

/-- Corollary: `⟨n + 1⟩ ⊤` implies `k`-fold iterated `⟨n⟩^k ⊤` for EVERY `k : ℕ`! -/
theorem gdiam_succ_le_iter (hcompl : ∀ x : α, x ⊔ xᶜ = ⊤) (n k : ℕ) :
    eval (α := α) [n + 1] ≤ eval (α := α) (List.replicate k n) := by
  have hrep : iterWorm n [] k = List.replicate k n := by
    induction k with
    | zero => rfl
    | succ k ih => simp [iterWorm, List.replicate_succ, ih]
  rw [← hrep]
  exact worm_hydra_sound hcompl n (by simp) k

/-- Strict Worm Separation: whenever `⟨n⟩ a` is non-bottom (`⟨n⟩ a ≠ ⊥`), appending `n` strictly
strengthens any proposition `a` (strictly decreases its truth set): `⟨n⟩ a < a` whenever `a ≠ ⊥`
is guarded by `⟨n⟩`! Specifically, if `eval (n :: w) ≠ ⊥`, then `eval (n :: w) < eval w`?
Even sharper: `⟨n⟩ (eval (n :: w)) < eval (n :: w)` — no, by Gödel II, `⟨n⟩ ⊤` cannot prove
`⟨n⟩ ⊤`, so `⟨n⟩ (⟨n⟩ a) < ⟨n⟩ a` whenever `⟨n⟩ a ≠ ⊥`! -/
theorem gdiam_strict_lt_of_ne_bot (hcompl : ∀ x : α, x ⊔ xᶜ = ⊤)
    (n : ℕ) {a : α} (hne : gdiam n a ≠ ⊥) :
    gdiam n (gdiam n a) < gdiam n a := by
  refine lt_of_le_of_ne (gdiam_gdiam_le hcompl n a) ?_
  intro heq
  -- `⟨n⟩ (⟨n⟩ a) = ⟨n⟩ a` ⇒ `[n] (([n] aᶜ)ᶜᶜ) = [n] aᶜ` ⇒ `[n]([n] aᶜ) = [n] aᶜ`!
  have hbox_eq : GLPAlgebra.gbox n (GLPAlgebra.gbox n aᶜ) = GLPAlgebra.gbox n aᶜ := by
    refine le_antisymm (le_of_compl_le_compl hcompl ?_) (GLPAlgebra.gbox_box n aᶜ)
    have h1 : gdiam n a ≤ gdiam n (gdiam n a) := heq.ge
    unfold gdiam at h1
    rwa [compl_compl_of_classical hcompl] at h1
  have htop : GLPAlgebra.gbox n aᶜ = ⊤ := GLPAlgebra.gbox_lob_rule n hbox_eq.le
  have hbot : gdiam n a = ⊥ := by unfold gdiam; rw [htop, compl_top]
  exact hne hbot

/-- Strict finite-tower separation in any consistent classical `GLPAlgebra`:
whenever `eval (List.replicate (k + 1) n) ≠ ⊥`,
`eval (List.replicate (k + 2) n) < eval (List.replicate (k + 1) n)`! -/
theorem worm_replicate_strict_desc (hcompl : ∀ x : α, x ⊔ xᶜ = ⊤)
    (n k : ℕ) (hne : eval (α := α) (List.replicate (k + 1) n) ≠ ⊥) :
    eval (α := α) (List.replicate (k + 2) n) < eval (α := α) (List.replicate (k + 1) n) := by
  simp only [List.replicate_succ, eval_cons] at hne ⊢
  exact gdiam_strict_lt_of_ne_bot hcompl n hne

end Worm

end WormCalculus

/-! ## §3 Polymodal Fixed-Point Engine & Automatic Graded Agent Realizability -/

section PolymodalFixedPoints

variable {α : Type*} [GLPAlgebra α]

/-- Every level-`n` modality `gbox n` is `Modalized` (strictly contractive) with respect to the
base `ProvabilityAlgebra` `GLPAlgebra.atLevel 0`! -/
theorem gbox_modalized_at_zero (n : ℕ) :
    @Modalized α (GLPAlgebra.atLevel 0) (GLPAlgebra.gbox n) := by
  intro a b
  calc GLPAlgebra.gbox 0 (a ⇔ b)
      ≤ GLPAlgebra.gbox n (a ⇔ b) := GLPAlgebra.gbox_mono_level (Nat.zero_le n) _
    _ = GLPAlgebra.gbox n (a ⇨ b) ⊓ GLPAlgebra.gbox n (b ⇨ a) := GLPAlgebra.gbox_inf n _ _
    _ ≤ (GLPAlgebra.gbox n a ⇨ GLPAlgebra.gbox n b) ⊓
        (GLPAlgebra.gbox n b ⇨ GLPAlgebra.gbox n a) :=
        inf_le_inf (GLPAlgebra.gbox_himp n a b) (GLPAlgebra.gbox_himp n b a)

/-- **General Polymodal Simultaneous Bernardi Uniqueness (`glp_modalizedSys_unique_fix`)**:
Any finite simultaneous mixed-level polymodal system `F : (ι → α) → (ι → α)` that is `Modalized`
with respect to `GLPAlgebra.atLevel 0` (covering arbitrary mixtures of `gbox n` across ALL levels
`n : ℕ`!) has **at most ONE** fixed point in every `GLPAlgebra α`! -/
theorem glp_modalizedSys_unique_fix {ι : Type*} [Fintype ι]
    {F : (ι → α) → (ι → α)}
    (hF : @ModalizedSys α (GLPAlgebra.atLevel 0) ι ι _ _ F)
    {x y : ι → α} (hx : F x = x) (hy : F y = y) :
    x = y :=
  @modalizedSys_unique_fix α (GLPAlgebra.atLevel 0) ι _ F hF x y hx hy

/-- **Simultaneous Level-`n` Boxed-System Existence & Uniqueness (`glp_levelSys_exists_unique`)**:
For any level `n : ℕ`, any finite system `u i = gbox n (H u i)` where `H` is `BoxdotLipSys` with
respect to `GLPAlgebra.atLevel n` (which automatically includes all Heyting connectives AND all
modalities `gbox k` for `k ≥ n`!) admits a **unique** constructive fixed point! -/
theorem glp_levelSys_exists_unique {ι : Type*} [Fintype ι] (n : ℕ)
    (H : (ι → α) → (ι → α))
    (hH : @BoxdotLipSys α (GLPAlgebra.atLevel n) ι ι _ _ H) :
    ∃! u : ι → α, ∀ i, u i = GLPAlgebra.gbox n (H u i) := by
  let pn : ProvabilityAlgebra α := GLPAlgebra.atLevel n
  refine ⟨@boxedSysFix α pn ι _ H, @boxedSysFix_eq α pn ι _ H hH, fun y hy => ?_⟩
  have hF : @ModalizedSys α pn ι ι _ _ (fun z i => GLPAlgebra.gbox n (H z i)) := by
    rw [@modalizedSys_iff α pn ι ι _ _]
    intro i x₁ x₂
    have hbd : GLPAlgebra.gbox n (tupEq x₁ x₂) ≤
        GLPAlgebra.gbox n (@boxdot α pn (tupEq x₁ x₂)) :=
      @box_le_box_boxdot α pn (tupEq x₁ x₂)
    calc GLPAlgebra.gbox n (tupEq x₁ x₂)
        ≤ GLPAlgebra.gbox n (@boxdot α pn (tupEq x₁ x₂)) := hbd
      _ ≤ GLPAlgebra.gbox n (H x₁ i ⇔ H x₂ i) :=
          GLPAlgebra.gbox_mono n ((@boxdotLipSys_iff α pn ι ι _ _ H).mp hH i x₁ x₂)
      _ = GLPAlgebra.gbox n (H x₁ i ⇨ H x₂ i) ⊓ GLPAlgebra.gbox n (H x₂ i ⇨ H x₁ i) :=
          GLPAlgebra.gbox_inf n _ _
      _ ≤ GLPAlgebra.gbox n (H x₁ i) ⇔ GLPAlgebra.gbox n (H x₂ i) :=
          inf_le_inf (GLPAlgebra.gbox_himp n _ _) (GLPAlgebra.gbox_himp n _ _)
  have hy' : (fun z i => GLPAlgebra.gbox n (H z i)) y = y := funext fun i => (hy i).symm
  have hx' : (fun z i => GLPAlgebra.gbox n (H z i)) (@boxedSysFix α pn ι _ H) =
      @boxedSysFix α pn ι _ H :=
    funext fun i => (@boxedSysFix_eq α pn ι _ H hH i).symm
  exact @modalizedSys_unique_fix α pn ι _ _ hF _ _ hy' hx'

/-- **Beklemishev's Mixed-Level Classical Fixed-Point Theorem (`glp_twoLevel_fix_exists`)**:
In ANY classical `GLPAlgebra` (`∀ a, a ⊔ aᶜ = ⊤`), given levels `m < n` and ANY two-argument
operator `H : α → α → α` that is `BoxdotLip` (at level `n`) in its first argument and
`NonExpansive` in its second argument, the genuinely mixed-level self-referential equation
**`x = [n] (H x ([m] x))`**
admits a **UNIQUE** explicit solution `x*`!
*(Proof: Because `[m] x` is invariant inside `[n]` via `glp_pos_intro` and `gbox_neg_intro`, we
solve the two level-`n` branches `x₁ = [n](H x₁ ⊤)` and `x₀ = [n](H x₀ ⊥)`, then close the
outer `[m]`-guarded equation `x = ([m] x ⊓ x₁) ⊔ (([m] x)ᶜ ⊓ x₀)` at level `m`!)* -/
theorem glp_twoLevel_fix_exists (hcompl : ∀ a : α, a ⊔ aᶜ = ⊤)
    {m n : ℕ} (hmn : m < n) (H : α → α → α)
    (hH₁ : ∀ y, @BoxdotLip α (GLPAlgebra.atLevel n) (fun x => H x y))
    (hH₂ : ∀ x a b, (a ⇔ b) ≤ H x a ⇔ H x b) :
    ∃! x : α, x = GLPAlgebra.gbox n (H x (GLPAlgebra.gbox m x)) := by
  let pn : ProvabilityAlgebra α := GLPAlgebra.atLevel n
  let pm : ProvabilityAlgebra α := GLPAlgebra.atLevel m
  let p0 : ProvabilityAlgebra α := GLPAlgebra.atLevel 0
  let x₁ : α := GLPAlgebra.gbox n (H ⊤ ⊤)
  have hx₁ : x₁ = GLPAlgebra.gbox n (H x₁ ⊤) :=
    (@box_comp_fix_boxdotLip α pn _ (hH₁ ⊤)).symm
  let x₀ : α := GLPAlgebra.gbox n (H ⊤ ⊥)
  have hx₀ : x₀ = GLPAlgebra.gbox n (H x₀ ⊥) :=
    (@box_comp_fix_boxdotLip α pn _ (hH₁ ⊥)).symm
  let G : α → α := fun y => (y ⊓ x₁) ⊔ (yᶜ ⊓ x₀)
  have hG_ne : @NonExpansive α pm G := by
    intro a b
    have h1 : (a ⇔ b) ≤ (a ⊓ x₁) ⇔ (b ⊓ x₁) :=
      (le_inf le_rfl (le_top.trans (biHimp_refl x₁).ge)).trans (@biHimp_inf_biHimp α pm a b x₁ x₁)
    have h2 : (a ⇔ b) ≤ (aᶜ ⊓ x₀) ⇔ (bᶜ ⊓ x₀) :=
      (le_inf (@nonExpansive_compl α pm a b) (le_top.trans (biHimp_refl x₀).ge)).trans
        (@biHimp_inf_biHimp α pm aᶜ bᶜ x₀ x₀)
    exact (le_inf h1 h2).trans (@biHimp_sup_biHimp α pm _ _ _ _)
  let xStar : α := G (GLPAlgebra.gbox m (G ⊤))
  have hxStar : xStar = G (GLPAlgebra.gbox m xStar) :=
    (@comp_box_fix α pm G hG_ne).symm
  have hsol : xStar = GLPAlgebra.gbox n (H xStar (GLPAlgebra.gbox m xStar)) := by
    set y := GLPAlgebra.gbox m xStar
    have hy_box : y ≤ GLPAlgebra.gbox n y := GLPAlgebra.glp_pos_intro hmn.le xStar
    have hyc_box : yᶜ ≤ GLPAlgebra.gbox n yᶜ := GLPAlgebra.gbox_neg_intro hmn xStar
    have hy_x : y ≤ xStar ⇔ x₁ := by
      rw [hxStar]
      refine le_inf ?_ ?_
      · rw [le_himp_iff, inf_sup_left]
        exact sup_le (inf_le_right.trans inf_le_right)
          ((inf_le_inf_left _ inf_le_left).trans (by rw [inf_compl_eq_bot]; exact bot_le))
      · rw [le_himp_iff]
        exact le_sup_left
    have hyc_x : yᶜ ≤ xStar ⇔ x₀ := by
      rw [hxStar]
      refine le_inf ?_ ?_
      · rw [le_himp_iff, inf_sup_left]
        exact sup_le
          ((inf_le_inf_left _ inf_le_left).trans (by rw [compl_inf_eq_bot]; exact bot_le))
          (inf_le_right.trans inf_le_right)
      · rw [le_himp_iff]
        exact le_sup_right
    have hbranch : ∀ (c b v : α),
        c ≤ GLPAlgebra.gbox n c →
        c ≤ xStar ⇔ b →
        c ≤ y ⇔ v →
        c ≤ GLPAlgebra.gbox n (H xStar y) ⇔ GLPAlgebra.gbox n (H b v) := by
      intro c b v hcbox hcx hcy
      have h1 : c ≤ GLPAlgebra.gbox n (H xStar y ⇔ H xStar v) := by
        calc c ≤ GLPAlgebra.gbox n c := hcbox
          _ ≤ GLPAlgebra.gbox n (y ⇔ v) := GLPAlgebra.gbox_mono n hcy
          _ ≤ GLPAlgebra.gbox n (H xStar y ⇔ H xStar v) :=
              GLPAlgebra.gbox_mono n (hH₂ xStar y v)
      have h2 : c ≤ GLPAlgebra.gbox n (H xStar v ⇔ H b v) := by
        have hboxdot : c ≤ GLPAlgebra.gbox n ((xStar ⇔ b) ⊓ GLPAlgebra.gbox n (xStar ⇔ b)) := by
          rw [GLPAlgebra.gbox_inf]
          exact le_inf (hcbox.trans (GLPAlgebra.gbox_mono n hcx))
            (hcbox.trans ((GLPAlgebra.gbox_box n c).trans
              (GLPAlgebra.gbox_mono n (GLPAlgebra.gbox_mono n hcx))))
        exact hboxdot.trans (GLPAlgebra.gbox_mono n (hH₁ v xStar b))
      have h3 : c ≤ GLPAlgebra.gbox n (H xStar y ⇔ H b v) := by
        calc c ≤ GLPAlgebra.gbox n (H xStar y ⇔ H xStar v) ⊓
                GLPAlgebra.gbox n (H xStar v ⇔ H b v) := le_inf h1 h2
          _ = GLPAlgebra.gbox n ((H xStar y ⇔ H xStar v) ⊓ (H xStar v ⇔ H b v)) :=
              (GLPAlgebra.gbox_inf n _ _).symm
          _ ≤ GLPAlgebra.gbox n (H xStar y ⇔ H b v) :=
              GLPAlgebra.gbox_mono n (@biHimp_trans α pn _ _ _)
      calc c ≤ GLPAlgebra.gbox n (H xStar y ⇔ H b v) := h3
        _ = GLPAlgebra.gbox n (H xStar y ⇨ H b v) ⊓ GLPAlgebra.gbox n (H b v ⇨ H xStar y) :=
            GLPAlgebra.gbox_inf n _ _
        _ ≤ GLPAlgebra.gbox n (H xStar y) ⇔ GLPAlgebra.gbox n (H b v) :=
            inf_le_inf (GLPAlgebra.gbox_himp n _ _) (GLPAlgebra.gbox_himp n _ _)
    have hy_top : y ≤ y ⇔ ⊤ := le_inf (le_himp_iff.mpr le_top) (le_himp_iff.mpr inf_le_left)
    have hyc_bot : yᶜ ≤ y ⇔ ⊥ :=
      le_inf (le_himp_iff.mpr (by rw [compl_inf_eq_bot]))
        (le_himp_iff.mpr (inf_le_right.trans bot_le))
    have hEq1 : y ≤ GLPAlgebra.gbox n (H xStar y) ⇔ x₁ := by
      have h := hbranch y x₁ ⊤ hy_box hy_x hy_top
      rwa [← hx₁] at h
    have hEq0 : yᶜ ≤ GLPAlgebra.gbox n (H xStar y) ⇔ x₀ := by
      have h := hbranch yᶜ x₀ ⊥ hyc_box hyc_x hyc_bot
      rwa [← hx₀] at h
    have hAll1 : y ≤ xStar ⇔ GLPAlgebra.gbox n (H xStar y) := by
      rw [biHimp_comm] at hEq1
      exact (le_inf hy_x hEq1).trans (@biHimp_trans α pn _ _ _)
    have hAll0 : yᶜ ≤ xStar ⇔ GLPAlgebra.gbox n (H xStar y) := by
      rw [biHimp_comm] at hEq0
      exact (le_inf hyc_x hEq0).trans (@biHimp_trans α pn _ _ _)
    have hTop : (⊤ : α) ≤ xStar ⇔ GLPAlgebra.gbox n (H xStar y) := by
      rw [← hcompl y]
      exact sup_le hAll1 hAll0
    exact biHimp_eq_top_iff.mp (eq_top_iff.mpr hTop)
  refine ⟨xStar, hsol, fun z hz => ?_⟩
  have hF_mod : @Modalized α p0 (fun u => GLPAlgebra.gbox n (H u (GLPAlgebra.gbox m u))) := by
    intro a b
    have h1 : GLPAlgebra.gbox 0 (a ⇔ b) ≤ GLPAlgebra.gbox n (H a (GLPAlgebra.gbox m a) ⇔
        H a (GLPAlgebra.gbox m b)) := by
      have hm : GLPAlgebra.gbox 0 (a ⇔ b) ≤ GLPAlgebra.gbox m a ⇔ GLPAlgebra.gbox m b :=
        gbox_modalized_at_zero m a b
      calc GLPAlgebra.gbox 0 (a ⇔ b)
          ≤ GLPAlgebra.gbox 0 (GLPAlgebra.gbox 0 (a ⇔ b)) := GLPAlgebra.gbox_box 0 _
        _ ≤ GLPAlgebra.gbox n (GLPAlgebra.gbox 0 (a ⇔ b)) :=
            GLPAlgebra.gbox_mono_level (Nat.zero_le n) _
        _ ≤ GLPAlgebra.gbox n (GLPAlgebra.gbox m a ⇔ GLPAlgebra.gbox m b) :=
            GLPAlgebra.gbox_mono n hm
        _ ≤ GLPAlgebra.gbox n (H a (GLPAlgebra.gbox m a) ⇔ H a (GLPAlgebra.gbox m b)) :=
            GLPAlgebra.gbox_mono n (hH₂ a _ _)
    have h2 : GLPAlgebra.gbox 0 (a ⇔ b) ≤ GLPAlgebra.gbox n (H a (GLPAlgebra.gbox m b) ⇔
        H b (GLPAlgebra.gbox m b)) := by
      have hbd : GLPAlgebra.gbox 0 (a ⇔ b) ≤
          GLPAlgebra.gbox n ((a ⇔ b) ⊓ GLPAlgebra.gbox n (a ⇔ b)) := by
        rw [GLPAlgebra.gbox_inf]
        refine le_inf (GLPAlgebra.gbox_mono_level (Nat.zero_le n) _) ?_
        calc GLPAlgebra.gbox 0 (a ⇔ b)
            ≤ GLPAlgebra.gbox n (a ⇔ b) := GLPAlgebra.gbox_mono_level (Nat.zero_le n) _
          _ ≤ GLPAlgebra.gbox n (GLPAlgebra.gbox n (a ⇔ b)) := GLPAlgebra.gbox_box n _
      exact hbd.trans (GLPAlgebra.gbox_mono n (hH₁ (GLPAlgebra.gbox m b) a b))
    have h3 : GLPAlgebra.gbox 0 (a ⇔ b) ≤
        GLPAlgebra.gbox n (H a (GLPAlgebra.gbox m a) ⇔ H b (GLPAlgebra.gbox m b)) := by
      calc GLPAlgebra.gbox 0 (a ⇔ b)
          ≤ GLPAlgebra.gbox n (H a (GLPAlgebra.gbox m a) ⇔ H a (GLPAlgebra.gbox m b)) ⊓
            GLPAlgebra.gbox n (H a (GLPAlgebra.gbox m b) ⇔ H b (GLPAlgebra.gbox m b)) :=
            le_inf h1 h2
        _ = GLPAlgebra.gbox n ((H a (GLPAlgebra.gbox m a) ⇔ H a (GLPAlgebra.gbox m b)) ⊓
              (H a (GLPAlgebra.gbox m b) ⇔ H b (GLPAlgebra.gbox m b))) :=
            (GLPAlgebra.gbox_inf n _ _).symm
        _ ≤ GLPAlgebra.gbox n (H a (GLPAlgebra.gbox m a) ⇔ H b (GLPAlgebra.gbox m b)) :=
            GLPAlgebra.gbox_mono n (@biHimp_trans α pn _ _ _)
    calc GLPAlgebra.gbox 0 (a ⇔ b)
        ≤ GLPAlgebra.gbox n (H a (GLPAlgebra.gbox m a) ⇔ H b (GLPAlgebra.gbox m b)) := h3
      _ = GLPAlgebra.gbox n (H a (GLPAlgebra.gbox m a) ⇨ H b (GLPAlgebra.gbox m b)) ⊓
          GLPAlgebra.gbox n (H b (GLPAlgebra.gbox m b) ⇨ H a (GLPAlgebra.gbox m a)) :=
          GLPAlgebra.gbox_inf n _ _
      _ ≤ GLPAlgebra.gbox n (H a (GLPAlgebra.gbox m a)) ⇔
          GLPAlgebra.gbox n (H b (GLPAlgebra.gbox m b)) :=
          inf_le_inf (GLPAlgebra.gbox_himp n _ _) (GLPAlgebra.gbox_himp n _ _)
  exact @modalized_unique_fix α p0 _ hF_mod z xStar hz.symm hsol.symm

/-! ### Concrete 4-Bot Multi-Level `GLP` Arena Realization -/

/-- Canonical 4-bot polymodal arena: `defect`, `cooperate`, level-`m` `fair`, and level-`n`
`prudent` (`m < n`). -/
inductive GradedBot
  | defect
  | cooperate
  | fair
  | prudent
  deriving DecidableEq

/-- Explicit cooperation matrix realizing `GradedBot` for any levels `m < n` in ANY classical
`GLPAlgebra`! Notice the striking Gödel–Japaridze asymmetry: `prudent` cooperates with the
strictly weaker `fair` (`⊤`) via Japaridze reflection `[n]([m] ⊥)ᶜ = ⊤`, yet defects against
itself (`[n] ⊥`) by Gödel's Second Incompleteness at level `n`! -/
def gradedCanonicalCoop (m n : ℕ) : GradedBot → GradedBot → α
  | .cooperate, _ => ⊤
  | .defect, _ => ⊥
  | .fair, .defect => GLPAlgebra.gbox m ⊥
  | .fair, _ => ⊤
  | .prudent, .defect => GLPAlgebra.gbox n ⊥
  | .prudent, .cooperate => GLPAlgebra.gbox n ⊥
  | .prudent, .fair => ⊤
  | .prudent, .prudent => GLPAlgebra.gbox n ⊥

/-- **Realizability & Uniqueness of the Multi-Level `GradedBot` Arena**:
In ANY classical `GLPAlgebra` (`∀ a, a ⊔ aᶜ = ⊤`), for ANY `m < n`, `gradedCanonicalCoop m n`
is the **UNIQUE** cooperation matrix realizing `DefectBot`, `CooperateBot`, level-`m`
`GradedFairBot`, and level-`n` `GradedPrudentBot` simultaneously! -/
theorem gradedCanonicalCoop_spec_and_unique (hcompl : ∀ a : α, a ⊔ aᶜ = ⊤)
    {m n : ℕ} (hmn : m < n) :
    (∀ B, gradedCanonicalCoop (α := α) m n .defect B = ⊥) ∧
    (∀ B, gradedCanonicalCoop (α := α) m n .cooperate B = ⊤) ∧
    IsGradedFairBot (gradedCanonicalCoop (α := α) m n) m .fair ∧
    IsGradedPrudentBot (gradedCanonicalCoop (α := α) m n) n .defect .prudent ∧
    (∀ coop : GradedBot → GradedBot → α,
      (∀ B, coop .defect B = ⊥) →
      (∀ B, coop .cooperate B = ⊤) →
      IsGradedFairBot coop m .fair →
      IsGradedPrudentBot coop n .defect .prudent →
      coop = gradedCanonicalCoop m n) := by
  have hD : ∀ B, gradedCanonicalCoop (α := α) m n .defect B = ⊥ := fun _ => rfl
  have hC : ∀ B, gradedCanonicalCoop (α := α) m n .cooperate B = ⊤ := fun _ => rfl
  have hF : IsGradedFairBot (gradedCanonicalCoop (α := α) m n) m .fair := fun B => by
    cases B <;> simp [gradedCanonicalCoop, GLPAlgebra.gbox_top, GLPAlgebra.glp_godel_second]
  have hP : IsGradedPrudentBot (gradedCanonicalCoop (α := α) m n) n .defect .prudent := fun B => by
    cases B
    · simp [gradedCanonicalCoop, GLPAlgebra.gbox_top]
    · simp [gradedCanonicalCoop, GLPAlgebra.gbox_top]
    · simp [gradedCanonicalCoop, GLPAlgebra.gbox_top,
        GLPAlgebra.glp_higher_unconditionally_proves_lower_con hcompl hmn]
    · simp only [gradedCanonicalCoop, GLPAlgebra.glp_godel_second]
      exact (inf_eq_right.mpr (GLPAlgebra.gbox_box n ⊥)).symm
  refine ⟨hD, hC, hF, hP, fun coop hDc hCc hFc hPc => ?_⟩
  -- Uniqueness: apply `gradedPrudentBot_cooperates_with_lower_fair` and Bernardi at level `0`!
  have hmain := gradedPrudentBot_cooperates_with_lower_fair hcompl hmn hDc hCc hFc hPc
  funext A B
  cases A with
  | defect => exact hDc B
  | cooperate => exact hCc B
  | fair =>
    cases B with
    | defect => exact hmain.2.2.1
    | cooperate =>
      rw [gradedFairBot_eq_gbox hFc .cooperate, hCc .fair, GLPAlgebra.gbox_top]; rfl
    | fair => exact (gradedFairBot_mutual_coop hFc hFc).1
    | prudent => exact hmain.2.2.2.2.2
  | prudent =>
    cases B with
    | defect => exact hmain.1
    | cooperate => exact hmain.2.1
    | fair => exact hmain.2.2.2.2.1
    | prudent =>
      rw [hPc .prudent, hmain.1, GLPAlgebra.glp_godel_second]
      exact inf_eq_right.mpr (GLPAlgebra.gbox_mono n bot_le)

end PolymodalFixedPoints

end Rati.Modal.GLPWorms

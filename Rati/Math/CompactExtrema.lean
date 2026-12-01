/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.Compact
import Rati.Math.FinExtrema

/-!
# Compact Extrema and Finite Probability Simplices

Domain-independent helpers for maxima (`cMax`) and minima (`cMin`) of continuous real-valued
functions on compact nonempty topological spaces, together with finite probability simplices
`Simplex α` equipped with compactness, pushforwards, marginals, and product distributions.

## Main definitions & results

1. **§1 Compact Extrema (`cMax`, `cMin`)**:
   * `cMax f := ⨆ x, f x`, `cMin f := ⨅ x, f x`.
   * Existence & characterizations: `le_cMax`, `cMax_le_iff`, `cMax_exists`, `cMin_le`,
     `le_cMin_iff`, `cMin_exists`, `cMin_le_cMax`.
   * Algebraic & structural laws: `cMax_mono`, `cMin_mono`, `cMax_const`, `cMin_const`,
     `cMax_comp_surj`, `cMin_comp_surj`, `cMax_add_const`, `cMax_const_add`, `cMin_add_const`,
     `cMin_const_add`, `cMax_mul_nonneg`, `cMin_mul_nonneg`, `cMax_prod_add`, `cMin_prod_add`,
     `cMax_sub_cMax_bounds`, `abs_cMax_sub_le`.
   * **Berge's Maximum Theorem (`continuous_cMax`, `continuous_cMin`)**: If `F : Z × X → ℝ` is
     jointly continuous and `X` is compact nonempty, then `z ↦ cMax (fun x => F (z, x))` and
     `z ↦ cMin (fun x => F (z, y))` are continuous.

2. **§2 Finite Probability Simplices (`Simplex α`)**:
   * `Simplex α := { p : α → ℝ // (∀ a, 0 ≤ p a) ∧ ∑ a : α, p a = 1 }`.
   * `pureStrat`, `CompactSpace (Simplex α)`, `Nonempty (Simplex α)`, `Subsingleton (Simplex α)`
     (when `[Subsingleton α]`).
   * `Simplex.pushforward`, `Simplex.prodDist`, `Simplex.marg₁`, `Simplex.marg₂`, and
     surjectivity of `(marg₁, marg₂)` onto `Simplex α × Simplex β`.
-/

namespace Rati.Math

open scoped Topology

/-! ### §1 Compact Extrema (`cMax`, `cMin`) and Berge Continuity -/

section CompactExtrema

/-- Maximum of a real-valued function, defined via `iSup`. -/
noncomputable def cMax {X : Type*} (f : X → ℝ) : ℝ := ⨆ x : X, f x

/-- Minimum of a real-valued function, defined via `iInf`. -/
noncomputable def cMin {X : Type*} (f : X → ℝ) : ℝ := ⨅ x : X, f x

theorem cMax_const {X : Type*} [Nonempty X] (c : ℝ) : cMax (fun _ : X => c) = c := by
  unfold cMax
  exact ciSup_const

theorem cMin_const {X : Type*} [Nonempty X] (c : ℝ) : cMin (fun _ : X => c) = c := by
  unfold cMin
  exact ciInf_const

theorem cMax_comp_surj {X Y : Type*} (f : X → ℝ) {g : Y → X} (hg : Function.Surjective g) :
    cMax (fun y => f (g y)) = cMax f := by
  unfold cMax
  exact hg.iSup_comp f

theorem cMin_comp_surj {X Y : Type*} (f : X → ℝ) {g : Y → X} (hg : Function.Surjective g) :
    cMin (fun y => f (g y)) = cMin f := by
  unfold cMin
  exact hg.iInf_comp f

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [Nonempty X]

omit [Nonempty X] in
theorem bddAbove_range_of_continuous {f : X → ℝ} (hf : Continuous f) :
    BddAbove (Set.range f) :=
  (isCompact_univ.image hf).bddAbove.mono (by simp)

omit [Nonempty X] in
theorem bddBelow_range_of_continuous {f : X → ℝ} (hf : Continuous f) :
    BddBelow (Set.range f) :=
  (isCompact_univ.image hf).bddBelow.mono (by simp)

omit [Nonempty X] in
theorem le_cMax {f : X → ℝ} (hf : Continuous f) (x : X) : f x ≤ cMax f :=
  le_ciSup (bddAbove_range_of_continuous hf) x

theorem cMax_le_iff {f : X → ℝ} (hf : Continuous f) {c : ℝ} :
    cMax f ≤ c ↔ ∀ x : X, f x ≤ c :=
  ciSup_le_iff (bddAbove_range_of_continuous hf)

theorem cMax_exists {f : X → ℝ} (hf : Continuous f) : ∃ x : X, cMax f = f x := by
  obtain ⟨x, _, hx⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hf.continuousOn
  refine ⟨x, le_antisymm ?_ (le_cMax hf x)⟩
  exact (cMax_le_iff hf).mpr fun y => hx (Set.mem_univ y)

omit [Nonempty X] in
theorem cMin_le {f : X → ℝ} (hf : Continuous f) (x : X) : cMin f ≤ f x :=
  ciInf_le (bddBelow_range_of_continuous hf) x

theorem le_cMin_iff {f : X → ℝ} (hf : Continuous f) {c : ℝ} :
    c ≤ cMin f ↔ ∀ x : X, c ≤ f x :=
  le_ciInf_iff (bddBelow_range_of_continuous hf)

theorem cMin_exists {f : X → ℝ} (hf : Continuous f) : ∃ x : X, cMin f = f x := by
  obtain ⟨x, _, hx⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hf.continuousOn
  refine ⟨x, le_antisymm (cMin_le hf x) ?_⟩
  exact (le_cMin_iff hf).mpr fun y => hx (Set.mem_univ y)

theorem cMin_le_cMax {f : X → ℝ} (hf : Continuous f) : cMin f ≤ cMax f :=
  le_trans (cMin_le hf (Classical.arbitrary X)) (le_cMax hf (Classical.arbitrary X))

theorem cMax_mono {f g : X → ℝ} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ x, f x ≤ g x) : cMax f ≤ cMax g :=
  (cMax_le_iff hf).mpr fun x => le_trans (h x) (le_cMax hg x)

theorem cMin_mono {f g : X → ℝ} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ x, f x ≤ g x) : cMin f ≤ cMin g :=
  (le_cMin_iff hg).mpr fun x => le_trans (cMin_le hf x) (h x)

theorem cMax_add_const {f : X → ℝ} (hf : Continuous f) (c : ℝ) :
    cMax (fun x => f x + c) = cMax f + c := by
  have hfc : Continuous (fun x => f x + c) := hf.add continuous_const
  apply le_antisymm
  · exact (cMax_le_iff hfc).mpr fun x => add_le_add (le_cMax hf x) le_rfl
  · rcases cMax_exists hf with ⟨x, hx⟩
    rw [hx]
    exact le_cMax hfc x

theorem cMax_const_add {f : X → ℝ} (hf : Continuous f) (c : ℝ) :
    cMax (fun x => c + f x) = c + cMax f := by
  have h : (fun x => c + f x) = (fun x => f x + c) := funext fun x => add_comm c (f x)
  rw [h, cMax_add_const hf c, add_comm]

theorem cMin_add_const {f : X → ℝ} (hf : Continuous f) (c : ℝ) :
    cMin (fun x => f x + c) = cMin f + c := by
  have hfc : Continuous (fun x => f x + c) := hf.add continuous_const
  apply le_antisymm
  · rcases cMin_exists hf with ⟨x, hx⟩
    rw [hx]
    exact cMin_le hfc x
  · exact (le_cMin_iff hfc).mpr fun x => add_le_add (cMin_le hf x) le_rfl

theorem cMin_const_add {f : X → ℝ} (hf : Continuous f) (c : ℝ) :
    cMin (fun x => c + f x) = c + cMin f := by
  have h : (fun x => c + f x) = (fun x => f x + c) := funext fun x => add_comm c (f x)
  rw [h, cMin_add_const hf c, add_comm]

theorem cMax_mul_nonneg {f : X → ℝ} (hf : Continuous f) {d : ℝ} (hd : 0 ≤ d) :
    cMax (fun x => d * f x) = d * cMax f := by
  have hfd : Continuous (fun x => d * f x) := continuous_const.mul hf
  apply le_antisymm
  · exact (cMax_le_iff hfd).mpr fun x => mul_le_mul_of_nonneg_left (le_cMax hf x) hd
  · rcases cMax_exists hf with ⟨x, hx⟩
    rw [hx]
    exact le_cMax hfd x

theorem cMin_mul_nonneg {f : X → ℝ} (hf : Continuous f) {d : ℝ} (hd : 0 ≤ d) :
    cMin (fun x => d * f x) = d * cMin f := by
  have hfd : Continuous (fun x => d * f x) := continuous_const.mul hf
  apply le_antisymm
  · rcases cMin_exists hf with ⟨x, hx⟩
    rw [hx]
    exact cMin_le hfd x
  · exact (le_cMin_iff hfd).mpr fun x => mul_le_mul_of_nonneg_left (cMin_le hf x) hd

theorem cMax_prod_add {Y : Type*} [TopologicalSpace Y] [CompactSpace Y] [Nonempty Y]
    {f : X → ℝ} {g : Y → ℝ} (hf : Continuous f) (hg : Continuous g) :
    cMax (fun p : X × Y => f p.1 + g p.2) = cMax f + cMax g := by
  have hfg : Continuous (fun p : X × Y => f p.1 + g p.2) :=
    (hf.comp continuous_fst).add (hg.comp continuous_snd)
  apply le_antisymm
  · exact (cMax_le_iff hfg).mpr fun p => add_le_add (le_cMax hf p.1) (le_cMax hg p.2)
  · rcases cMax_exists hf with ⟨x, hx⟩
    rcases cMax_exists hg with ⟨y, hy⟩
    rw [hx, hy]
    exact le_cMax hfg (x, y)

theorem cMin_prod_add {Y : Type*} [TopologicalSpace Y] [CompactSpace Y] [Nonempty Y]
    {f : X → ℝ} {g : Y → ℝ} (hf : Continuous f) (hg : Continuous g) :
    cMin (fun p : X × Y => f p.1 + g p.2) = cMin f + cMin g := by
  have hfg : Continuous (fun p : X × Y => f p.1 + g p.2) :=
    (hf.comp continuous_fst).add (hg.comp continuous_snd)
  apply le_antisymm
  · rcases cMin_exists hf with ⟨x, hx⟩
    rcases cMin_exists hg with ⟨y, hy⟩
    rw [hx, hy]
    exact cMin_le hfg (x, y)
  · exact (le_cMin_iff hfg).mpr fun p => add_le_add (cMin_le hf p.1) (cMin_le hg p.2)

theorem cMax_sub_cMax_bounds {f g : X → ℝ} (hf : Continuous f) (hg : Continuous g) :
    cMin (fun x => f x - g x) ≤ cMax f - cMax g ∧
    cMax f - cMax g ≤ cMax (fun x => f x - g x) := by
  have hfg : Continuous (fun x => f x - g x) := hf.sub hg
  constructor
  · rcases cMax_exists hg with ⟨x, hx⟩
    rw [hx]
    have h1 : f x - g x ≤ cMax f - g x := sub_le_sub_right (le_cMax hf x) (g x)
    exact le_trans (cMin_le hfg x) h1
  · rcases cMax_exists hf with ⟨x, hx⟩
    rw [hx]
    have h1 : f x - cMax g ≤ f x - g x := sub_le_sub_left (le_cMax hg x) (f x)
    exact le_trans h1 (le_cMax hfg x)

theorem abs_cMax_sub_le {f g : X → ℝ} (hf : Continuous f) (hg : Continuous g)
    {ε : ℝ} (h : ∀ x, |f x - g x| ≤ ε) :
    |cMax f - cMax g| ≤ ε := by
  have hfg : Continuous (fun x => f x - g x) := hf.sub hg
  rw [abs_le]
  have hb := cMax_sub_cMax_bounds hf hg
  constructor
  · have hmin : -ε ≤ cMin (fun x => f x - g x) :=
      (le_cMin_iff hfg).mpr fun x => (abs_le.mp (h x)).1
    exact le_trans hmin hb.1
  · have hmax : cMax (fun x => f x - g x) ≤ ε :=
      (cMax_le_iff hfg).mpr fun x => (abs_le.mp (h x)).2
    exact le_trans hb.2 hmax

theorem cMax_neg {f : X → ℝ} (hf : Continuous f) :
    cMax (fun x => -f x) = -cMin f := by
  have hneg : Continuous (fun x => -f x) := hf.neg
  apply le_antisymm
  · exact (cMax_le_iff hneg).mpr fun x => neg_le_neg (cMin_le hf x)
  · rcases cMin_exists hf with ⟨x, hx⟩
    rw [hx]
    exact le_cMax hneg x

/-- **Berge's Maximum Theorem (Continuity of `cMax`)**:
If `F : Z × X → ℝ` is jointly continuous and `X` is compact nonempty, then
`z ↦ cMax (fun x => F (z, x))` is continuous. -/
theorem continuous_cMax {Z : Type*} [TopologicalSpace Z]
    {F : Z × X → ℝ} (hF : Continuous F) :
    Continuous (fun z : Z => cMax (fun x : X => F (z, x))) := by
  rw [continuous_iff_continuousAt]
  intro z₀
  rw [Metric.continuousAt_iff']
  intro ε hε
  set g : Z → ℝ := fun z => cMax (fun x : X => F (z, x))
  have hFz : ∀ z : Z, Continuous (fun x : X => F (z, x)) := fun z =>
    hF.comp (continuous_const.prodMk continuous_id)
  -- Upper bound via the generalized tube lemma on `{z₀} × univ`:
  have hopen : IsOpen {p : Z × X | F p < g z₀ + ε / 2} :=
    isOpen_lt hF continuous_const
  have hsub : ({z₀} : Set Z) ×ˢ (Set.univ : Set X) ⊆ {p : Z × X | F p < g z₀ + ε / 2} := by
    rintro ⟨z, x⟩ ⟨hz, _⟩
    rw [Set.mem_singleton_iff] at hz
    dsimp at hz
    have hle : F (z₀, x) ≤ g z₀ := le_cMax (hFz z₀) x
    change F (z, x) < g z₀ + ε / 2
    rw [hz]
    linarith
  obtain ⟨U₁, V₁, hU₁_open, _, hz₀U₁, hV₁_univ, hUV⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_univ hopen hsub
  have hz₀U₁' : z₀ ∈ U₁ := hz₀U₁ (Set.mem_singleton z₀)
  -- Lower bound via attaining maximizer `x₀` at `z₀`:
  obtain ⟨x₀, hx₀⟩ := cMax_exists (hFz z₀)
  have hcont_x₀ : Continuous (fun z : Z => F (z, x₀)) :=
    hF.comp (continuous_id.prodMk continuous_const)
  have hU₂_open : IsOpen {z : Z | g z₀ - ε / 2 < F (z, x₀)} :=
    isOpen_lt continuous_const hcont_x₀
  have hz₀U₂ : z₀ ∈ {z : Z | g z₀ - ε / 2 < F (z, x₀)} := by
    change g z₀ - ε / 2 < F (z₀, x₀)
    have : F (z₀, x₀) = g z₀ := hx₀.symm
    linarith
  have hnhds : U₁ ∩ {z : Z | g z₀ - ε / 2 < F (z, x₀)} ∈ 𝓝 z₀ :=
    (hU₁_open.inter hU₂_open).mem_nhds ⟨hz₀U₁', hz₀U₂⟩
  filter_upwards [hnhds] with z ⟨hz1, hz2⟩
  rw [Real.dist_eq, abs_lt]
  have hhi : g z ≤ g z₀ + ε / 2 := by
    refine (cMax_le_iff (hFz z)).mpr fun x => ?_
    have hmem : (z, x) ∈ U₁ ×ˢ V₁ := ⟨hz1, hV₁_univ (Set.mem_univ x)⟩
    exact (hUV hmem).le
  have hlo : g z₀ - ε / 2 < g z := lt_of_lt_of_le hz2 (le_cMax (hFz z) x₀)
  exact ⟨by linarith, by linarith⟩

/-- **Berge's Minimum Theorem (Continuity of `cMin`)**:
If `F : Z × X → ℝ` is jointly continuous and `X` is compact nonempty, then
`z ↦ cMin (fun x => F (z, x))` is continuous. -/
theorem continuous_cMin {Z : Type*} [TopologicalSpace Z]
    {F : Z × X → ℝ} (hF : Continuous F) :
    Continuous (fun z : Z => cMin (fun x : X => F (z, x))) := by
  have heq : (fun z : Z => cMin (fun x : X => F (z, x))) =
      fun z : Z => -cMax (fun x : X => -F (z, x)) := by
    funext z
    have hFz : Continuous (fun x : X => F (z, x)) :=
      hF.comp (continuous_const.prodMk continuous_id)
    rw [cMax_neg hFz, neg_neg]
  rw [heq]
  exact (continuous_cMax hF.neg).neg

end CompactExtrema

/-! ### §2 Finite Probability Simplices (`Simplex α`) -/

section ProbabilitySimplex

/-- The finite probability simplex `Δ α = { p : α → ℝ | ∀ a, 0 ≤ p a ∧ ∑ a, p a = 1 }`,
equipped with the subspace topology inherited from `α → ℝ`. -/
abbrev Simplex (α : Type*) [Fintype α] : Type _ :=
  { p : α → ℝ // (∀ a : α, 0 ≤ p a) ∧ ∑ a : α, p a = 1 }

/-- Dirac (pure-action) probability distribution concentrated at `a₀ : α`. -/
noncomputable def pureStrat {α : Type*} [Fintype α] [DecidableEq α] (a₀ : α) : Simplex α :=
  ⟨fun a => if a = a₀ then 1 else 0, by
    refine ⟨fun a => by dsimp; split_ifs <;> norm_num, ?_⟩
    simp⟩

@[simp]
theorem pureStrat_apply {α : Type*} [Fintype α] [DecidableEq α] (a₀ a : α) :
    (pureStrat a₀).1 a = if a = a₀ then 1 else 0 := rfl

instance simplexNonempty {α : Type*} [Fintype α] [Nonempty α] : Nonempty (Simplex α) := by
  classical
  exact ⟨pureStrat (Classical.arbitrary α)⟩

instance simplexSubsingleton {α : Type*} [Fintype α] [Subsingleton α] :
    Subsingleton (Simplex α) := by
  refine ⟨fun p q => Subtype.ext (funext fun a => ?_)⟩
  have hu : (Finset.univ : Finset α) = {a} := by
    ext b; simp [Subsingleton.elim b a]
  have hp : p.1 a = 1 := by
    rw [← Finset.sum_singleton p.1 a, ← hu]; exact p.2.2
  have hq : q.1 a = 1 := by
    rw [← Finset.sum_singleton q.1 a, ← hu]; exact q.2.2
  linarith

theorem simplex_mem_Icc {α : Type*} [Fintype α] (p : Simplex α) (a : α) :
    p.1 a ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨p.2.1 a, ?_⟩
  have hle : p.1 a ≤ ∑ b : α, p.1 b :=
    Finset.single_le_sum (fun b _ => p.2.1 b) (Finset.mem_univ a)
  linarith [p.2.2]

instance simplexCompactSpace {α : Type*} [Fintype α] : CompactSpace (Simplex α) := by
  let S : Set (α → ℝ) := { p | (∀ a : α, 0 ≤ p a) ∧ ∑ a : α, p a = 1 }
  change CompactSpace S
  rw [← isCompact_iff_compactSpace]
  have hbox : IsCompact (Set.univ.pi (fun _ : α => Set.Icc (0 : ℝ) 1)) :=
    isCompact_univ_pi fun _ => isCompact_Icc
  have hclosed_nonneg : IsClosed { p : α → ℝ | ∀ a : α, 0 ≤ p a } := by
    have heq : { p : α → ℝ | ∀ a : α, 0 ≤ p a } = ⋂ a : α, { p : α → ℝ | 0 ≤ p a } := by
      ext p; simp
    rw [heq]
    exact isClosed_iInter fun a => isClosed_le continuous_const (continuous_apply a)
  have hclosed_sum : IsClosed { p : α → ℝ | ∑ a : α, p a = 1 } :=
    isClosed_eq (continuous_finsetSum Finset.univ fun a _ => continuous_apply a) continuous_const
  have hclosed : IsClosed S := hclosed_nonneg.inter hclosed_sum
  have hsub : S ⊆ Set.univ.pi (fun _ : α => Set.Icc (0 : ℝ) 1) := by
    intro p hp a _
    exact simplex_mem_Icc ⟨p, hp⟩ a
  exact hbox.of_isClosed_subset hclosed hsub

/-- Coordinate evaluation `p ↦ p.1 a` on `Simplex α` is continuous. -/
theorem continuous_simplex_apply {α : Type*} [Fintype α] (a : α) :
    Continuous (fun p : Simplex α => p.1 a) :=
  (continuous_apply a).comp continuous_subtype_val

/-- Pushforward of a distribution `p : Simplex β` along a stochastic kernel `K : β → Simplex α`. -/
def Simplex.pushforward {α β : Type*} [Fintype α] [Fintype β]
    (K : β → Simplex α) (p : Simplex β) : Simplex α :=
  ⟨fun a => ∑ b : β, p.1 b * (K b).1 a, by
    constructor
    · intro a
      exact Finset.sum_nonneg fun b _ => mul_nonneg (p.2.1 b) ((K b).2.1 a)
    · rw [Finset.sum_comm]
      have hinner : ∀ b : β, ∑ a : α, p.1 b * (K b).1 a = p.1 b := fun b => by
        rw [← Finset.mul_sum, (K b).2.2, mul_one]
      rw [Finset.sum_congr rfl fun b _ => hinner b, p.2.2]⟩

/-- Pushforward along a pure function `f : β → α` (using Dirac kernels). -/
noncomputable def Simplex.map {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α]
    (f : β → α) (p : Simplex β) : Simplex α :=
  Simplex.pushforward (fun b => pureStrat (f b)) p

/-- First marginal of a joint distribution on `α × β`. -/
def Simplex.marg₁ {α β : Type*} [Fintype α] [Fintype β]
    (p : Simplex (α × β)) : Simplex α :=
  ⟨fun a => ∑ b : β, p.1 (a, b), by
    constructor
    · intro a; exact Finset.sum_nonneg fun b _ => p.2.1 (a, b)
    · rw [← Fintype.sum_prod_type', p.2.2]⟩

/-- Second marginal of a joint distribution on `α × β`. -/
def Simplex.marg₂ {α β : Type*} [Fintype α] [Fintype β]
    (p : Simplex (α × β)) : Simplex β :=
  ⟨fun b => ∑ a : α, p.1 (a, b), by
    constructor
    · intro b; exact Finset.sum_nonneg fun a _ => p.2.1 (a, b)
    · rw [Finset.sum_comm, ← Fintype.sum_prod_type', p.2.2]⟩

/-- Independent product distribution `p ⊗ q` on `α × β`. -/
def Simplex.prodDist {α β : Type*} [Fintype α] [Fintype β]
    (p : Simplex α) (q : Simplex β) : Simplex (α × β) :=
  ⟨fun ab => p.1 ab.1 * q.1 ab.2, by
    constructor
    · intro ab; exact mul_nonneg (p.2.1 ab.1) (q.2.1 ab.2)
    · rw [Fintype.sum_prod_type]
      simp_rw [← Finset.mul_sum, q.2.2, mul_one, p.2.2]⟩

theorem Simplex.marg₁_prodDist {α β : Type*} [Fintype α] [Fintype β]
    (p : Simplex α) (q : Simplex β) :
    (Simplex.prodDist p q).marg₁ = p := by
  refine Subtype.ext (funext fun a => ?_)
  change ∑ b : β, p.1 a * q.1 b = p.1 a
  rw [← Finset.mul_sum, q.2.2, mul_one]

theorem Simplex.marg₂_prodDist {α β : Type*} [Fintype α] [Fintype β]
    (p : Simplex α) (q : Simplex β) :
    (Simplex.prodDist p q).marg₂ = q := by
  refine Subtype.ext (funext fun b => ?_)
  change ∑ a : α, p.1 a * q.1 b = q.1 b
  rw [← Finset.sum_mul, p.2.2, one_mul]

/-- The pair-of-marginals map `p ↦ (p.marg₁, p.marg₂)` is surjective onto
`Simplex α × Simplex β`, with right inverse `prodDist`. -/
theorem Simplex.margPair_surjective {α β : Type*} [Fintype α] [Fintype β] :
    Function.Surjective (fun p : Simplex (α × β) => (p.marg₁, p.marg₂)) :=
  fun ⟨p, q⟩ => ⟨Simplex.prodDist p q, Prod.ext (Simplex.marg₁_prodDist p q)
    (Simplex.marg₂_prodDist p q)⟩

/-- Product of sums over a `Fin n`-indexed family of probability simplices equals `1`. -/
theorem prod_simplex_sum_eq_one {n : ℕ} {A : Fin n → Type*} [∀ i, Fintype (A i)]
    (μ : ∀ i, Simplex (A i)) :
    ∑ x : ∀ i, A i, ∏ i : Fin n, (μ i).1 (x i) = 1 := by
  rw [← Fintype.prod_sum]
  exact Finset.prod_eq_one fun i _ => (μ i).2.2

/-- Expectation over a `Fin n` product of simplices is bounded between `finMin` and `finMax`. -/
theorem sum_prod_simplex_le_finMax {n : ℕ} {A : Fin n → Type*}
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    (μ : ∀ i, Simplex (A i)) (f : (∀ i, A i) → ℝ) :
    ∑ x : ∀ i, A i, (∏ i : Fin n, (μ i).1 (x i)) * f x ≤ finMax f := by
  have hle : ∑ x : ∀ i, A i, (∏ i : Fin n, (μ i).1 (x i)) * f x ≤
      ∑ x : ∀ i, A i, (∏ i : Fin n, (μ i).1 (x i)) * finMax f := by
    refine Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (le_finMax f x) ?_
    exact Finset.prod_nonneg fun i _ => (μ i).2.1 (x i)
  rw [← Finset.sum_mul, prod_simplex_sum_eq_one μ, one_mul] at hle
  exact hle

theorem finMin_le_sum_prod_simplex {n : ℕ} {A : Fin n → Type*}
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    (μ : ∀ i, Simplex (A i)) (f : (∀ i, A i) → ℝ) :
    finMin f ≤ ∑ x : ∀ i, A i, (∏ i : Fin n, (μ i).1 (x i)) * f x := by
  have hle : ∑ x : ∀ i, A i, (∏ i : Fin n, (μ i).1 (x i)) * finMin f ≤
      ∑ x : ∀ i, A i, (∏ i : Fin n, (μ i).1 (x i)) * f x := by
    refine Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (finMin_le f x) ?_
    exact Finset.prod_nonneg fun i _ => (μ i).2.1 (x i)
  rw [← Finset.sum_mul, prod_simplex_sum_eq_one μ, one_mul] at hle
  exact hle

/-- Expectation at a pure profile `fun i => pureStrat (x₀ i)` evaluates `f x₀` exactly. -/
theorem sum_prod_pureStrat {n : ℕ} {A : Fin n → Type*}
    [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]
    (x₀ : ∀ i, A i) (f : (∀ i, A i) → ℝ) :
    ∑ x : ∀ i, A i, (∏ i : Fin n, (pureStrat (x₀ i)).1 (x i)) * f x = f x₀ := by
  rw [Finset.sum_eq_single x₀]
  · simp
  · intro x _ hx
    have hex : ∃ i, x i ≠ x₀ i := by
      by_contra hall
      push Not at hall
      exact hx (funext hall)
    rcases hex with ⟨i, hi⟩
    have hprod : (∏ j : Fin n, (pureStrat (x₀ j)).1 (x j)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])
    rw [hprod, zero_mul]
  · intro h; exact absurd (Finset.mem_univ x₀) h

/-- Maximum of a multilinear expectation over `∀ i, Simplex (A i)` equals `finMax f`. -/
theorem cMax_expected_eq_finMax {n : ℕ} {A : Fin n → Type*}
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] (f : (∀ i, A i) → ℝ) :
    cMax (fun μ : ∀ i, Simplex (A i) =>
      ∑ x : ∀ i, A i, (∏ i : Fin n, (μ i).1 (x i)) * f x) = finMax f := by
  classical
  have hcont : Continuous (fun μ : ∀ i, Simplex (A i) =>
      ∑ x : ∀ i, A i, (∏ i : Fin n, (μ i).1 (x i)) * f x) :=
    continuous_finsetSum Finset.univ fun x _ =>
      (continuous_finsetProd Finset.univ fun i _ =>
        (continuous_simplex_apply (x i)).comp (continuous_apply i)).mul continuous_const
  apply le_antisymm
  · exact (cMax_le_iff hcont).mpr fun μ => sum_prod_simplex_le_finMax μ f
  · rcases finMax_exists f with ⟨x₀, hx₀⟩
    rw [hx₀, ← sum_prod_pureStrat x₀ f]
    exact le_cMax hcont (fun i => pureStrat (x₀ i))

end ProbabilitySimplex

end Rati.Math

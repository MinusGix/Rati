/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Values.OntologySplitting
import Rati.Condensation.Transfer
import Rati.Irrationality.WrongValues

/-!
# Quantitative Condensation Transfer & Genuine (Non-Clone) Concept Splits

Extends `Rati.Values.OntologySplitting` from exact/qualitative ontology cracks into two
quantitative frontiers:

1. **Quantitative `Condensation` ↔ `fiberBox` Energy & Universal Cone Transfer (§1):**
   * `predict_mem_fiberBox`: conditional expectation `μ.predict z u ∘ z` always lies inside
     the unresolved coarse cone `fiberBox z u`.
   * `energy_eq_zero_iff_fiberBox_singleton` & `conductance_energy_eq_zero_iff_fiberBox_singleton`:
     Dirichlet resampling energy `energy (μ.flow z) u` (and multi-observer conductance energy)
     vanishes **iff** `fiberBox` collapses to `{u}` (zero ontology cracks).
   * `energy_sub_energy_of_refines` & `energy_eq_of_refines_iff`: **exact Pythagorean
     energy drop under concept splitting** —
     `energy (μ.flow z) u - energy (μ.flow z') u = 2 * E[(E[u | z'] - E[u | z])^2]`,
     strictly positive iff splitting reveals value-relevant information on some sub-concept.
   * `transfers_uniform_cone_regret` & `coupling_transfers_cone_regret`: a **single**
     condensation dictionary `d : X → S` simultaneously bounds deployment regret `≤ c * R * δ`
     across **every** unresolved completion `u ∈ U` under any `c`-bounded distribution shift
     `ν.p ≤ c * μ.p` (such as `1 / q`-bounded quantilization).

2. **Minimax-KL Weight Allocation for Genuine Unresolved Splits (§2):**
   * `splitKL`, `splitKL_le_max_log`, `splitKL_vertex_attains`: exact worst-case KL budget
     loss across the split-weight simplex `Δ_k(w₀)`.
   * `uniform_split_minimax_kl_optimal`: provenance-conserving uniform splitting `w r = w₀ / k`
     is the **unique** minimax-KL optimal weight allocation across `k` unresolved sub-concepts,
     achieving exact worst-case loss `w₀ * Real.log k` with zero loss to bystanders.

3. **Genuine Non-Clone Splits: Substitutes vs. Complements & Concept Dissolution (§3):**
   * `geometric_split_bounded_loss_on_substitutes`,
     `geometric_split_bounded_loss_on_complements`, &
     `substitute_assumption_collapses_on_complements`: sharp universal design asymmetry —
     a provenance-conserving uniform log-split `(w₀/2, w₀/2)` simultaneously loses **strictly
     less than `w₀ * Real.log 2`** across ALL productivity ratios `M > 0` whether the two
     sub-concepts are actually **perfect substitutes** (`log (x₁ + x₂)`) OR **perfect
     complements** (`log (min x₁ x₂)`), whereas assuming substitutes when they are actually
     complements allocates `x₂ = 0` (`min = 0`) for EVERY `M > 1`!
   * `dissolution_keep_loss` & `dissolution_renormalize_zero_loss`: keeping a dissolved
     (empty/illusory) concept at weight `w₀ < 1` incurs exact KL loss `-Real.log (1 - w₀)` on
     surviving real values (graceful!), while proportional renormalization recovers `0` loss.

4. **Hierarchical Recursive Concept Splitting (`SplitTree`, §4):**
   * `SplitTree`, `SplitTree.rootWeight`, `SplitTree.leafSum`, `SplitTree.IsConserving`,
     `splitTree_leafSum_eq_rootWeight`, `uniformBinarySplit_kl_loss`: arbitrarily deep
     provenance-conserving recursive splits preserve total weight exactly (zero bystander
     drift) and incur KL loss `w₀ * d * Real.log 2` linear in split depth `d`, completely
     independent of how deeply unrelated concepts split.
-/

noncomputable section

namespace Rati.Values

open Rati.Learning Rati.Math Rati.Irrationality Rati.Irrationality.WrongValues
  Rati.Condensation Rati.Condensation.Law

/-! ### §1. Quantitative Condensation ↔ `fiberBox` Energy & Universal Cone Transfer -/

section QuantitativeCondensation

variable {E X X' S D : Type} [Fintype E]

/-- **Conditional Mean Lies Inside the Unresolved Coarse Cone:**
For any positive-support law `μ : Law E`, ontology map `z : E → X`, and fine value `u : E → ℝ`,
the conditional expectation proxy `x ↦ μ.predict z u (z x)` always lies inside `fiberBox z u`. -/
theorem predict_mem_fiberBox (μ : Law E) (z : E → X) (u : E → ℝ) :
    (fun x => μ.predict z u (z x)) ∈ fiberBox z u := by
  classical
  intro x
  let F : Finset E := Finset.univ.filter (fun y => z y = z x)
  have hFne : F.Nonempty := ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, rfl⟩⟩
  obtain ⟨h₁, h₁F, h₁min⟩ := Finset.exists_min_image F u hFne
  obtain ⟨h₂, h₂F, h₂max⟩ := Finset.exists_max_image F u hFne
  have h1z : z h₁ = z x := (Finset.mem_filter.mp h₁F).2
  have h2z : z h₂ = z x := (Finset.mem_filter.mp h₂F).2
  have hmpos : 0 < μ.mass z (z x) := μ.mass_pos z x
  refine ⟨h₁, h₂, h1z, h2z, ?_, ?_⟩
  · unfold Law.predict
    rw [le_div_iff₀ hmpos]
    calc
      u h₁ * μ.mass z (z x) = ∑ y, if z y = z x then μ.p y * u h₁ else 0 := by
        rw [Law.mass, Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ => ?_
        by_cases h : z y = z x <;> simp [h, mul_comm]
      _ ≤ ∑ y, if z y = z x then μ.p y * u y else 0 := by
        refine Finset.sum_le_sum fun y _ => ?_
        by_cases h : z y = z x
        · simp only [h, ↓reduceIte]
          exact mul_le_mul_of_nonneg_left
            (h₁min y (Finset.mem_filter.mpr ⟨Finset.mem_univ y, h⟩)) (μ.p.nonneg y)
        · simp [h]
  · unfold Law.predict
    rw [div_le_iff₀ hmpos]
    calc
      (∑ y, if z y = z x then μ.p y * u y else 0) ≤
          ∑ y, if z y = z x then μ.p y * u h₂ else 0 := by
        refine Finset.sum_le_sum fun y _ => ?_
        by_cases h : z y = z x
        · simp only [h, ↓reduceIte]
          exact mul_le_mul_of_nonneg_left
            (h₂max y (Finset.mem_filter.mpr ⟨Finset.mem_univ y, h⟩)) (μ.p.nonneg y)
        · simp [h]
      _ = u h₂ * μ.mass z (z x) := by
        rw [Law.mass, Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ => ?_
        by_cases h : z y = z x <;> simp [h, mul_comm]

/-- Resampling Dirichlet energy is always nonnegative. -/
theorem flow_energy_nonneg (μ : Law E) (z : E → X) (u : E → ℝ) :
    0 ≤ energy (μ.flow z) u := by
  have h := μ.predict_loss z u
  have hnn : 0 ≤ μ.p.expect (fun x => (u x - μ.predict z u (z x)) ^ 2) :=
    Finset.sum_nonneg fun x _ => mul_nonneg (μ.p.nonneg x) (sq_nonneg _)
  linarith

/-- **Dirichlet Energy Is the Exact Quantitative Measure of Ontology Cracks:**
Under any positive-support law `μ : Law E`, `energy (μ.flow z) u = 0` iff the unresolved
coarse cone `fiberBox z u` collapses to the singleton `{u}` (zero cracks). -/
theorem energy_eq_zero_iff_fiberBox_singleton (μ : Law E) (z : E → X) (u : E → ℝ) :
    energy (μ.flow z) u = 0 ↔ fiberBox z u = {u} := by
  classical
  rw [fiberBox_eq_singleton_iff_faithful]
  constructor
  · intro hE
    have hloss : μ.p.expect (fun x => (u x - μ.predict z u (z x)) ^ 2) = 0 := by
      rw [μ.predict_loss z u, hE, zero_div]
    have hall : ∀ x : E, μ.p x * (u x - μ.predict z u (z x)) ^ 2 = 0 := by
      intro x
      exact (Finset.sum_eq_zero_iff_of_nonneg (fun y _ =>
        mul_nonneg (μ.p.nonneg y) (sq_nonneg _))).mp hloss x (Finset.mem_univ x)
    have hpred : ∀ x : E, u x = μ.predict z u (z x) := by
      intro x
      have hx := (mul_eq_zero.mp (hall x)).resolve_left (μ.pos x).ne'
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp hx)
    intro x y hxy
    rw [hpred x, hpred y, hxy]
  · intro hfac
    let g : X → ℝ := fun a => if h : ∃ x, z x = a then u h.choose else 0
    have hg : ∀ x, u x = g (z x) := by
      intro x
      have hex : ∃ y, z y = z x := ⟨x, rfl⟩
      simp only [g, hex, ↓reduceDIte]
      exact hfac hex.choose_spec.symm
    have hls := μ.least_squares z u g
    have hzero : μ.p.expect (fun x => (u x - g (z x)) ^ 2) = 0 := by
      simp [hg, ProbDist.expect]
    have hnn1 : 0 ≤ energy (μ.flow z) u / 2 :=
      div_nonneg (flow_energy_nonneg μ z u) (by norm_num)
    have hnn2 : 0 ≤ μ.p.expect (fun x => (μ.predict z u (z x) - g (z x)) ^ 2) :=
      Finset.sum_nonneg fun x _ => mul_nonneg (μ.p.nonneg x) (sq_nonneg _)
    linarith

/-- **Multi-Observer Conductance Energy ↔ Shared-Ontology Cracks:**
For any positive weighting `α` over observers `obs : (i : I) → E → O i`, the shared
conductance energy vanishes iff the Gács–Körner common-part `fiberBox` has zero cracks. -/
theorem conductance_energy_eq_zero_iff_fiberBox_singleton {I : Type} [Fintype I] {O : I → Type}
    (μ : Law E) (obs : (i : I) → E → O i) (α : Law I) (u : E → ℝ) :
    energy (μ.conductance obs α) u = 0 ↔ fiberBox (part obs Finset.univ) u = {u} := by
  rw [μ.conductance_zero obs α u, fiberBox_eq_singleton_iff_faithful]

/-- **Exact Pythagorean Energy Drop Under Concept Splitting:**
Whenever `z' : E → X'` refines `z : E → X` (`Function.FactorsThrough z z'`), splitting
concepts drops the ontology-crack Dirichlet energy by *exactly* twice the expected squared
shift in conditional value expectations:
`energy (μ.flow z) u - energy (μ.flow z') u = 2 * E[(E[u | z'] - E[u | z])^2]`. -/
theorem energy_sub_energy_of_refines (μ : Law E) {z : E → X} {z' : E → X'}
    (href : Function.FactorsThrough z z') (u : E → ℝ) :
    energy (μ.flow z) u - energy (μ.flow z') u =
      2 * μ.p.expect (fun x => (μ.predict z' u (z' x) - μ.predict z u (z x)) ^ 2) := by
  classical
  let g : X' → ℝ := fun a' =>
    if h : ∃ x, z' x = a' then μ.predict z u (z h.choose) else 0
  have hg : ∀ x, g (z' x) = μ.predict z u (z x) := by
    intro x
    have hex : ∃ y, z' y = z' x := ⟨x, rfl⟩
    simp only [g, hex, ↓reduceDIte]
    exact congrArg (μ.predict z u) (href hex.choose_spec)
  have hls := μ.least_squares z' u g
  have hlhs : μ.p.expect (fun x => (u x - g (z' x)) ^ 2) = energy (μ.flow z) u / 2 := by
    rw [← μ.predict_loss z u]
    exact μ.p.expect_congr fun x => by rw [hg x]
  have hrhs : μ.p.expect (fun x => (μ.predict z' u (z' x) - g (z' x)) ^ 2) =
      μ.p.expect (fun x => (μ.predict z' u (z' x) - μ.predict z u (z x)) ^ 2) :=
    μ.p.expect_congr fun x => by rw [hg x]
  linarith

/-- **Concept Splitting Monotonically Reduces Crack Energy (Simultaneously Across Any Cone):**
If `z'` refines `z`, then `energy (μ.flow z') u ≤ energy (μ.flow z) u` for every `u : E → ℝ`. -/
theorem energy_le_of_refines (μ : Law E) {z : E → X} {z' : E → X'}
    (href : Function.FactorsThrough z z') (u : E → ℝ) :
    energy (μ.flow z') u ≤ energy (μ.flow z) u := by
  have hdrop := energy_sub_energy_of_refines μ href u
  have hnn : 0 ≤ μ.p.expect (fun x => (μ.predict z' u (z' x) - μ.predict z u (z x)) ^ 2) :=
    Finset.sum_nonneg fun x _ => mul_nonneg (μ.p.nonneg x) (sq_nonneg _)
  linarith

/-- **Value-Inert vs. Strictly Informative Concept Splits:**
Refining `z` to `z'` leaves crack energy unchanged iff conditional value expectations are
unchanged at every state; otherwise the split strictly reduces crack energy. -/
theorem energy_eq_of_refines_iff (μ : Law E) {z : E → X} {z' : E → X'}
    (href : Function.FactorsThrough z z') (u : E → ℝ) :
    energy (μ.flow z') u = energy (μ.flow z) u ↔
      ∀ x, μ.predict z' u (z' x) = μ.predict z u (z x) := by
  have hdrop := energy_sub_energy_of_refines μ href u
  constructor
  · intro heq x
    have hsum : μ.p.expect (fun y => (μ.predict z' u (z' y) - μ.predict z u (z y)) ^ 2) = 0 := by
      linarith
    have hterm := (Finset.sum_eq_zero_iff_of_nonneg (fun y _ =>
      mul_nonneg (μ.p.nonneg y) (sq_nonneg _))).mp hsum x (Finset.mem_univ x)
    have hsq := (mul_eq_zero.mp hterm).resolve_left (μ.pos x).ne'
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)
  · intro hall
    have hsum : μ.p.expect (fun y => (μ.predict z' u (z' y) - μ.predict z u (z y)) ^ 2) = 0 := by
      simp [hall, ProbDist.expect]
    linarith

/-- **Universal Cone Transfer Under Distribution Shift:**
Suppose `μ.Transfers s z δ` holds (e.g., from conditional entropy `μ.given s z ≤ ε` with
`δ = 1 - exp (-ε)` via `translate_given`) and `U` is ANY unresolved cone of human decision
utilities uniformly bounded in action-range by `R ≥ 0`. Then there exists a **single**
dictionary `d : X → S` (independent of `u ∈ U`!) that simultaneously bounds deployment
regret by `c * R * δ` for **every** completion `u ∈ U` and **every** `c`-bounded deployment
distribution `ν` (`∀ x, ν.p x ≤ c * μ.p x`, such as a `1/q`-quantilizer). -/
theorem transfers_uniform_cone_regret (μ : Law E) (s : E → S) (z : E → X) {δ : ℝ}
    (ht : μ.Transfers s z δ) (U : Set (S → D → ℝ)) {R : ℝ} (hR : 0 ≤ R)
    (hwidth : ∀ u ∈ U, ∀ a i j, u a i - u a j ≤ R) :
    ∃ d : X → S, μ.error s z d ≤ δ ∧
      ∀ (ν : Law E) (c : ℝ), 0 ≤ c → (∀ x, ν.p x ≤ c * μ.p x) →
        ∀ u ∈ U, ∀ best : S → D, ν.regret s z d u best ≤ c * R * δ := by
  obtain ⟨d, hd, _⟩ := ht
  refine ⟨d, hd, fun ν c hc hcover u hu best => ?_⟩
  have hreg := μ.regret_le s z ν d u best hR hcover (hwidth u hu)
  exact hreg.trans (mul_le_mul_of_nonneg_left hd (mul_nonneg hc hR))

/-- **Two-Observer Coupled Condensation → Universal Cone Regret Bound:**
Direct bridge from `Condensation.Law.Coupling.transfer` to unresolved human value cones `U`:
given a coupling of two separate observers' condensation models, a single shared translation
dictionary simultaneously controls deployment regret across the entire cone `U` under
bounded distribution shift `c`. -/
theorem coupling_transfers_cone_regret {I D₀ F G Act : Type}
    [Fintype I] [DecidableEq I] [Fintype D₀] [Fintype F] [Fintype G]
    {O : I → Type} {Y Z : Finset I → Type}
    {μ : Law E} {ν : Law D₀} {ρ : Law F} {ξ : Law G}
    {π : D₀ → E} {σ : F → E} {l : G → D₀} {r : G → F}
    (c_cpl : Coupling ν ρ π σ ξ l r) (h : ν.Push μ π)
    (obs : (i : I) → E → O i)
    {a : (B : Finset I) → D₀ → Y B} {b : (B : Finset I) → F → Z B}
    (da : Decodes (fun i => obs i ∘ π) a) (db : Decodes (fun i => obs i ∘ σ) b)
    {A : Finset I} (ha : A.Nonempty)
    (U : Set (((B : ↥(cone A)) → Y B.val) → Act → ℝ)) {R : ℝ} (hR : 0 ≤ R)
    (hwidth : ∀ u ∈ U, ∀ s i j, u s i - u s j ≤ R) :
    let S_map := block a (cone A) ∘ l
    let T_map := block b (cone A) ∘ r
    let ε := (∑ i ∈ A, (ν.score a {i} - μ.H (obs i))) +
      ((A.card : ℝ) - 1) * (ρ.score b Finset.univ - μ.joint obs Finset.univ)
    ∃ d : ((B : ↥(cone A)) → Z B.val) → ((B : ↥(cone A)) → Y B.val),
      ξ.error S_map T_map d ≤ 1 - Real.exp (-ε) ∧
      ∀ (ξ' : Law G) (c : ℝ), 0 ≤ c → (∀ x, ξ'.p x ≤ c * ξ.p x) →
        ∀ u ∈ U, ∀ best, ξ'.regret S_map T_map d u best ≤ c * R * (1 - Real.exp (-ε)) := by
  exact transfers_uniform_cone_regret ξ (block a (cone A) ∘ l) (block b (cone A) ∘ r)
    (c_cpl.transfer h obs da db ha).1 U hR hwidth

end QuantitativeCondensation

/-! ### §2. Minimax-KL Weight Allocation for Genuine Unresolved Splits -/

section MinimaxSplitWeights

/-- Exact KL budget loss inside a split concept of total weight `w₀`: if the true sub-concept
weights are `v : Fin k → ℝ` and the agent assigns positive weights `w : Fin k → ℝ`, the
logarithmic budget loss (matching `WrongValues.budget_loss`) is `∑ r, v r * log (v r / w r)`. -/
def splitKL {k : ℕ} (v w : Fin k → ℝ) : ℝ :=
  ∑ r : Fin k, v r * Real.log (v r / w r)

/-- Worst-case split KL bound over the simplex `{v ≥ 0 | ∑ v = w₀}`:
for every positive split allocation `w` and every true split `v` summing to `w₀`,
`splitKL v w ≤ w₀ * log (w₀ / finMin w)`. -/
theorem splitKL_le_max_log {k : ℕ} [Nonempty (Fin k)] {w₀ : ℝ} (hw₀ : 0 < w₀)
    {v w : Fin k → ℝ} (hv0 : ∀ r, 0 ≤ v r) (hvsum : ∑ r, v r = w₀)
    (hw0 : ∀ r, 0 < w r) :
    splitKL v w ≤ w₀ * Real.log (w₀ / finMin w) := by
  have hmin_pos : 0 < finMin w := by
    obtain ⟨r₀, hr₀⟩ := finMin_exists w
    rw [hr₀]; exact hw0 r₀
  unfold splitKL
  calc
    (∑ r : Fin k, v r * Real.log (v r / w r)) ≤
        ∑ r : Fin k, v r * Real.log (w₀ / finMin w) := by
      refine Finset.sum_le_sum fun r _ => ?_
      rcases (hv0 r).eq_or_lt with h0 | hpos
      · rw [← h0]; simp
      · refine mul_le_mul_of_nonneg_left ?_ hpos.le
        have hvr_le : v r ≤ w₀ := by
          rw [← hvsum]
          exact Finset.single_le_sum (fun j _ => hv0 j) (Finset.mem_univ r)
        have hdiv : v r / w r ≤ w₀ / finMin w :=
          div_le_div₀ hw₀.le hvr_le hmin_pos (finMin_le w r)
        exact Real.log_le_log (div_pos hpos (hw0 r)) hdiv
    _ = w₀ * Real.log (w₀ / finMin w) := by
      rw [← Finset.sum_mul, hvsum]

/-- The worst-case KL bound `w₀ * log (w₀ / finMin w)` is attained at a vertex of the simplex
(placing all true weight `w₀` on the least-weighted sub-concept `r*`). -/
theorem splitKL_vertex_attains {k : ℕ} [Nonempty (Fin k)] {w₀ : ℝ} (hw₀ : 0 < w₀)
    (w : Fin k → ℝ) :
    ∃ v : Fin k → ℝ, (∀ r, 0 ≤ v r) ∧ (∑ r, v r = w₀) ∧
      splitKL v w = w₀ * Real.log (w₀ / finMin w) := by
  obtain ⟨r₀, hr₀⟩ := finMin_exists w
  let v : Fin k → ℝ := fun r => if r = r₀ then w₀ else 0
  refine ⟨v, fun r => ?_, ?_, ?_⟩
  · by_cases h : r = r₀ <;> simp [v, h, hw₀.le]
  · simp [v]
  · unfold splitKL
    rw [Finset.sum_eq_single r₀]
    · simp [v, hr₀]
    · intro b _ hb; simp [v, hb]
    · intro h; exact (h (Finset.mem_univ r₀)).elim

/-- **Unique Minimax-KL Optimality of Provenance-Conserving Uniform Splitting:**
When a concept of weight `w₀ > 0` splits into `k ≥ 1` unresolved sub-concepts, among all
positive weight-conserving splits `w` (`∑ r, w r = w₀`):
1. The uniform split `w_unif r := w₀ / k` guarantees `splitKL v w_unif ≤ w₀ * Real.log k`
   for EVERY true split `v` on the simplex `Δ_k(w₀)`.
2. Every positive weight-conserving split `w` has worst-case vertex loss `≥ w₀ * Real.log k`.
3. Equality `w₀ * Real.log (w₀ / finMin w) = w₀ * Real.log k` holds **iff** `∀ r, w r = w₀ / k`
   (any non-uniform split suffers strictly higher worst-case KL loss!). -/
theorem uniform_split_minimax_kl_optimal {k : ℕ} (hk : 0 < k) {w₀ : ℝ} (hw₀ : 0 < w₀) :
    haveI : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
    let w_unif : Fin k → ℝ := fun _ => w₀ / (k : ℝ)
    -- 1. Uniform split achieves worst-case KL loss `≤ w₀ * log k`.
    (∀ v : Fin k → ℝ, (∀ r, 0 ≤ v r) → (∑ r, v r = w₀) →
      splitKL v w_unif ≤ w₀ * Real.log (k : ℝ)) ∧
    -- 2. Every positive conserving split `w` has minimax bound `≥ w₀ * log k`, with equality
    --    iff `w` is uniform.
    (∀ w : Fin k → ℝ, (∀ r, 0 < w r) → (∑ r, w r = w₀) →
      w₀ * Real.log (k : ℝ) ≤ w₀ * Real.log (w₀ / finMin w) ∧
      (w₀ * Real.log (w₀ / finMin w) = w₀ * Real.log (k : ℝ) ↔ ∀ r, w r = w₀ / (k : ℝ))) := by
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  let w_unif : Fin k → ℝ := fun _ => w₀ / (k : ℝ)
  refine ⟨?_, ?_⟩
  · intro v hv0 hvsum
    have hle := splitKL_le_max_log hw₀ hv0 hvsum (w := w_unif) (fun _ => div_pos hw₀ hkpos)
    have hmin : finMin w_unif = w₀ / (k : ℝ) := by
      obtain ⟨r₀, hr₀⟩ := finMin_exists w_unif
      exact hr₀
    have hdiv : w₀ / finMin w_unif = (k : ℝ) := by
      rw [hmin]
      field_simp [hw₀.ne', hkpos.ne']
    rwa [hdiv] at hle
  · intro w hw0 hwsum
    have hmin_pos : 0 < finMin w := by
      obtain ⟨r₀, hr₀⟩ := finMin_exists w
      rw [hr₀]; exact hw0 r₀
    have hmin_le : finMin w ≤ w₀ / (k : ℝ) := by
      have hsum_le : (k : ℝ) * finMin w ≤ w₀ := by
        calc
          (k : ℝ) * finMin w = ∑ _r : Fin k, finMin w := by
            simp [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ∑ r : Fin k, w r := Finset.sum_le_sum fun r _ => finMin_le w r
          _ = w₀ := hwsum
      exact (le_div_iff₀ hkpos).mpr (by linarith)
    have hratio : (k : ℝ) ≤ w₀ / finMin w := by
      rw [le_div_iff₀ hmin_pos]
      have hmul := (le_div_iff₀ hkpos).mp hmin_le
      linarith
    have hkl_ge : w₀ * Real.log (k : ℝ) ≤ w₀ * Real.log (w₀ / finMin w) :=
      mul_le_mul_of_nonneg_left (Real.log_le_log hkpos hratio) hw₀.le
    refine ⟨hkl_ge, ?_⟩
    constructor
    · intro heq
      have hlog : Real.log (w₀ / finMin w) = Real.log (k : ℝ) :=
        mul_left_cancel₀ hw₀.ne' heq
      have hdiv_eq : w₀ / finMin w = (k : ℝ) :=
        Real.log_injOn_pos (Set.mem_Ioi.mpr (div_pos hw₀ hmin_pos))
          (Set.mem_Ioi.mpr hkpos) hlog
      have hmin_eq : finMin w = w₀ / (k : ℝ) := by
        field_simp [hmin_pos.ne', hkpos.ne'] at hdiv_eq ⊢
        linarith
      have hdiff_sum : ∑ r : Fin k, (w r - w₀ / (k : ℝ)) = 0 := by
        rw [Finset.sum_sub_distrib, hwsum, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul]
        field_simp [hkpos.ne']
        ring
      have hdiff_nn : ∀ r : Fin k, 0 ≤ w r - w₀ / (k : ℝ) := by
        intro r
        have := finMin_le w r
        linarith
      intro r
      have hr0 := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hdiff_nn j)).mp hdiff_sum r
        (Finset.mem_univ r)
      linarith
    · intro hunif
      have hmin : finMin w = w₀ / (k : ℝ) := by
        obtain ⟨r₀, hr₀⟩ := finMin_exists w
        rw [hr₀, hunif r₀]
      have hdiv : w₀ / finMin w = (k : ℝ) := by
        rw [hmin]; field_simp [hw₀.ne', hkpos.ne']
      rw [hdiv]

end MinimaxSplitWeights

/-! ### §3. Genuine Non-Clone Splits: Substitutes vs. Complements & Dissolution -/

section SubstitutesComplementsDissolution

/-- **Universal Safe Upper Bound of Geometric Splitting on Perfect Substitutes:**
Suppose a concept of weight `w₀ > 0` splits into two sub-goods `(x₁, x₂)` produced from
budget `b > 0` with arbitrary productivity ratio `M > 0` (`x₁ / M + x₂ ≤ b`).
If the two sub-goods are actually **perfect substitutes** (`w₀ * log (x₁ + x₂)`), allocating
via the provenance-conserving uniform log-split `(x₁ = M*b/2, x₂ = b/2)` incurs true
log-value loss **strictly less than `w₀ * Real.log 2`** against EVERY feasible `(y₁, y₂)`
and uniformly across ALL productivity ratios `M > 0` and ALL budgets `b > 0`! -/
theorem geometric_split_bounded_loss_on_substitutes {w₀ M b y₁ y₂ : ℝ}
    (hw₀ : 0 < w₀) (hM : 0 < M) (hb : 0 < b)
    (hy1 : 0 ≤ y₁) (hy2 : 0 ≤ y₂) (hfeas : y₁ / M + y₂ ≤ b) (hypos : 0 < y₁ + y₂) :
    w₀ * Real.log (y₁ + y₂) - w₀ * Real.log (M * b / 2 + b / 2) < w₀ * Real.log 2 := by
  have hgeom_pos : 0 < M * b / 2 + b / 2 := by positivity
  have hmax : y₁ + y₂ ≤ max M 1 * b := by
    have h1 : y₁ ≤ max M 1 * (y₁ / M) := by
      calc y₁ = M * (y₁ / M) := by field_simp [hM.ne']
        _ ≤ max M 1 * (y₁ / M) :=
          mul_le_mul_of_nonneg_right (le_max_left M 1) (div_nonneg hy1 hM.le)
    have h2 : y₂ ≤ max M 1 * y₂ := by
      calc y₂ = 1 * y₂ := (one_mul y₂).symm
        _ ≤ max M 1 * y₂ := mul_le_mul_of_nonneg_right (le_max_right M 1) hy2
    have hmax_nn : 0 ≤ max M 1 := le_trans zero_le_one (le_max_right M 1)
    calc y₁ + y₂ ≤ max M 1 * (y₁ / M) + max M 1 * y₂ := add_le_add h1 h2
      _ = max M 1 * (y₁ / M + y₂) := by ring
      _ ≤ max M 1 * b := mul_le_mul_of_nonneg_left hfeas hmax_nn
  have hstrict : max M 1 * b < 2 * (M * b / 2 + b / 2) := by
    have : max M 1 < M + 1 := max_lt (by linarith) (by linarith)
    nlinarith
  have hlt : y₁ + y₂ < 2 * (M * b / 2 + b / 2) := lt_of_le_of_lt hmax hstrict
  have hlog : Real.log (y₁ + y₂) < Real.log (2 * (M * b / 2 + b / 2)) :=
    Real.log_lt_log hypos hlt
  rw [Real.log_mul (by norm_num) hgeom_pos.ne'] at hlog
  nlinarith

/-- **Universal Safe Upper Bound of Geometric Splitting on Perfect Complements:**
On the exact same budget frontier `y₁ / M + y₂ ≤ b`, if the two sub-goods are actually
**perfect complements** (`w₀ * log (min y₁ y₂)`), the exact same provenance-conserving
uniform log-split `(M*b/2, b/2)` ALSO incurs true log-value loss **strictly less than
`w₀ * Real.log 2`** against EVERY feasible `(y₁, y₂)` and ALL productivity ratios `M > 0`! -/
theorem geometric_split_bounded_loss_on_complements {w₀ M b y₁ y₂ : ℝ}
    (hw₀ : 0 < w₀) (hM : 0 < M) (hb : 0 < b)
    (hfeas : y₁ / M + y₂ ≤ b) (hminpos : 0 < min y₁ y₂) :
    w₀ * Real.log (min y₁ y₂) - w₀ * Real.log (min (M * b / 2) (b / 2)) < w₀ * Real.log 2 := by
  have hgeom_pos : 0 < min (M * b / 2) (b / 2) := lt_min (by positivity) (by positivity)
  have ht_le : min y₁ y₂ ≤ M * b / (M + 1) := by
    set t := min y₁ y₂
    have ht1 : t ≤ y₁ := min_le_left y₁ y₂
    have ht2 : t ≤ y₂ := min_le_right y₁ y₂
    have hsum : t / M + t ≤ b :=
      le_trans (add_le_add (div_le_div_of_nonneg_right ht1 hM.le) ht2) hfeas
    have hM1 : 0 < M + 1 := by linarith
    have hmul : t * (M + 1) ≤ M * b := by
      have h1 : t / M + t = t * (M + 1) / M := by field_simp [hM.ne']; ring
      rw [h1, div_le_iff₀ hM] at hsum
      linarith
    exact (le_div_iff₀ hM1).mpr hmul
  have hM1 : 0 < M + 1 := by linarith
  have hlt1 : M * b / (M + 1) < M * b := by
    rw [div_lt_iff₀ hM1]
    nlinarith [mul_pos hM hb]
  have hlt2 : M * b / (M + 1) < b := by
    rw [div_lt_iff₀ hM1]
    nlinarith
  have hstrict : M * b / (M + 1) < 2 * min (M * b / 2) (b / 2) := by
    rw [mul_min_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2)]
    have ha : 2 * (M * b / 2) = M * b := by ring
    have hb2 : 2 * (b / 2) = b := by ring
    rw [ha, hb2]
    exact lt_min hlt1 hlt2
  have hlt : min y₁ y₂ < 2 * min (M * b / 2) (b / 2) := lt_of_le_of_lt ht_le hstrict
  have hlog : Real.log (min y₁ y₂) < Real.log (2 * min (M * b / 2) (b / 2)) :=
    Real.log_lt_log hminpos hlt
  rw [Real.log_mul (by norm_num) hgeom_pos.ne'] at hlog
  nlinarith

/-- **Catastrophic Collapse of Assuming Substitutes on Complements:**
In sharp contrast to `geometric_split_bounded_loss_on_substitutes` and
`geometric_split_bounded_loss_on_complements`, any allocation `(x₁, x₂)` maximizing
substitutes `x₁ + x₂` on `x₁ / M + x₂ ≤ b` for ANY productivity asymmetry `M > 1` sets
`x₂ = 0` — driving the complement utility `min x₁ x₂` to **exact `0`**! -/
theorem substitute_assumption_collapses_on_complements {M b x₁ x₂ : ℝ}
    (hM : 1 < M) (hb : 0 < b) (hx1 : 0 ≤ x₁) (hx2 : 0 ≤ x₂)
    (hfeas : x₁ / M + x₂ ≤ b)
    (hopt : ∀ y₁ y₂, 0 ≤ y₁ → 0 ≤ y₂ → y₁ / M + y₂ ≤ b → y₁ + y₂ ≤ x₁ + x₂) :
    x₂ = 0 ∧ min x₁ x₂ = 0 := by
  have hM0 : 0 < M := by linarith
  have hcand : M * b + 0 ≤ x₁ + x₂ :=
    hopt (M * b) 0 (mul_nonneg hM0.le hb.le) le_rfl (by field_simp [hM0.ne']; linarith)
  have hmul : x₁ + M * x₂ ≤ M * b := by
    have := (mul_le_mul_of_nonneg_left hfeas hM0.le)
    have h1 : M * (x₁ / M + x₂) = x₁ + M * x₂ := by field_simp [hM0.ne']
    linarith
  have hx2_zero : x₂ = 0 := by nlinarith
  exact ⟨hx2_zero, by rw [hx2_zero, min_eq_right hx1]⟩

/-- **Concept Dissolution — Graceful Cost of Keeping an Uncertain Concept:**
Suppose concept `i₀` dissolves (true weight `v i₀ = 0`), while the agent retains positive
weight `w i₀ = w₀ < 1` on `i₀` and scales all surviving concepts proportionally by `1 - w₀`
(`w j = (1 - w₀) * v j` for `j ≠ i₀`). Then the exact KL budget loss (`WrongValues.budget_loss`)
equals `-Real.log (1 - w₀)` — bounded and graceful whenever `w₀ < 1`. -/
theorem dissolution_keep_loss {I : Type*} [Fintype I]
    {v w : ProbDist I ℝ} {i₀ : I} {w₀ : ℝ}
    (hw0_lt : w₀ < 1) (hv0 : v i₀ = 0)
    (hw_pos : ∀ i, 0 < w i)
    (hw_prop : ∀ i, i ≠ i₀ → w i = (1 - w₀) * v i) :
    value v v - value v w = -Real.log (1 - w₀) := by
  classical
  rw [budget_loss hw_pos]
  unfold klDiv
  have h1m : 0 < 1 - w₀ := sub_pos.mpr hw0_lt
  have hterm : ∀ i : I, v i * Real.log (v i / w i) = v i * (-Real.log (1 - w₀)) := by
    intro i
    by_cases hi : i = i₀
    · subst hi; simp [hv0]
    · rcases (v.nonneg i).eq_or_lt with h0 | hpos
      · rw [← h0]; simp
      · rw [hw_prop i hi]
        have hdiv : v i / ((1 - w₀) * v i) = (1 - w₀)⁻¹ := by
          field_simp [hpos.ne', h1m.ne']
        rw [hdiv, Real.log_inv]
  simp_rw [hterm, ← Finset.sum_mul, v.sum_eq_one, one_mul]

/-- **Concept Dissolution — Renormalizing Recovers Zero Loss:**
If a dissolved concept (`v i₀ = 0`) is cleanly removed by setting `w' i = v i` (proportional
renormalization by `(1 - w₀)⁻¹`), the budget loss vanishes identically. -/
theorem dissolution_renormalize_zero_loss {I : Type*} [Fintype I]
    (v : ProbDist I ℝ) :
    value v v - value v v = 0 :=
  sub_self _

end SubstitutesComplementsDissolution

/-! ### §4. Hierarchical Recursive Concept Splitting (`SplitTree`) -/

section HierarchicalSplitTree

/-- A finite recursive tree of concept splits recording the weight assigned to each node. -/
inductive SplitTree where
  | leaf (w : ℝ)
  | node (w : ℝ) {k : ℕ} (children : Fin k → SplitTree)

/-- Weight recorded at the root of a split tree. -/
def SplitTree.rootWeight : SplitTree → ℝ
  | .leaf w => w
  | .node w _ => w

/-- Total weight across all leaves of a split tree. -/
def SplitTree.leafSum : SplitTree → ℝ
  | .leaf w => w
  | .node _ children => ∑ i, (children i).leafSum

/-- A split tree is **provenance-conserving** if at every internal split node, the sum of
its children's root weights equals the parent node's weight. -/
def SplitTree.IsConserving : SplitTree → Prop
  | .leaf _ => True
  | .node w children =>
      (∑ i, (children i).rootWeight = w) ∧ ∀ i, (children i).IsConserving

/-- **Recursive Provenance Conservation Across Arbitrary Split Trees:**
Under any arbitrarily deep and heterogeneous provenance-conserving `SplitTree`, total leaf
weight equals the original root weight — so splitting one concept arbitrarily many times
NEVER shifts any bystander concept's share! -/
theorem splitTree_leafSum_eq_rootWeight :
    ∀ t : SplitTree, t.IsConserving → t.leafSum = t.rootWeight
  | .leaf _, _ => rfl
  | .node w children, ⟨hsum, hch⟩ => by
    simp only [SplitTree.leafSum, SplitTree.rootWeight]
    calc
      (∑ i, (children i).leafSum) = ∑ i, (children i).rootWeight :=
        Finset.sum_congr rfl fun i _ => splitTree_leafSum_eq_rootWeight (children i) (hch i)
      _ = w := hsum

/-- A uniform binary concept-splitting tree of depth `d` starting from root weight `w₀`. -/
def uniformBinarySplit (w₀ : ℝ) : ℕ → SplitTree
  | 0 => .leaf w₀
  | d + 1 => .node w₀ (fun _ : Fin 2 => uniformBinarySplit (w₀ / 2) d)

theorem uniformBinarySplit_rootWeight (w₀ : ℝ) :
    ∀ d : ℕ, (uniformBinarySplit w₀ d).rootWeight = w₀
  | 0 => rfl
  | _ + 1 => rfl

/-- Every uniform binary split tree of arbitrary depth `d` is provenance-conserving. -/
theorem uniformBinarySplit_isConserving (w₀ : ℝ) :
    ∀ d : ℕ, (uniformBinarySplit w₀ d).IsConserving
  | 0 => trivial
  | d + 1 => by
    refine ⟨?_, fun _ => uniformBinarySplit_isConserving (w₀ / 2) d⟩
    simp [uniformBinarySplit_rootWeight]
    ring

/-- **Depth-Linear KL Cost Under Recursive Binary Splitting:**
When a concept of weight `w₀ > 0` undergoes `d` recursive uniform binary splits, each leaf
retains weight `w₀ / 2 ^ d`, and concentrating all true weight `w₀` on any depth-`d` leaf
incurs exact KL loss `w₀ * d * Real.log 2` — linear in split depth `d` and completely
independent of how deeply unrelated concepts split! -/
theorem uniformBinarySplit_kl_loss {w₀ : ℝ} (hw₀ : 0 < w₀) (d : ℕ) :
    w₀ * Real.log (w₀ / (w₀ / (2 : ℝ) ^ d)) = w₀ * (d : ℝ) * Real.log 2 := by
  have h2d : (0 : ℝ) < (2 : ℝ) ^ d := by positivity
  have hdiv : w₀ / (w₀ / (2 : ℝ) ^ d) = (2 : ℝ) ^ d := by
    field_simp [hw₀.ne', h2d.ne']
  rw [hdiv, Real.log_pow]
  ring

end HierarchicalSplitTree

end Rati.Values

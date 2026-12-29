/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Bridge.ActivationAlternatives

/-!
# A single lottery minimizing all activation probabilities

The lottery is drawn once, then used for every signal. Given the marginal
probabilities of Expand and Buy, take the two plans from opposite ends of
one common threshold interval. Each plan's trigger sets form a chain.
On every possible block its activation probability is the largest signal
marginal in that block, the smallest possible value.

The construction does not use the block population or payoffs. It improves
expected value simultaneously for every table of signed gains and
nonnegative per-plan fees, with no claim about nonlinear risk criteria.
-/

namespace Rati.Bridge.ActivationLottery

open Finset Activation Rati.Learning

variable {S I J B : Type}

/-- Maximum with a zero default, including for an empty block. -/
def peak (W : Finset S) (f : S → ℚ) : ℚ :=
  (insert 0 (W.image f)).max' (by simp)

theorem peak_le {W : Finset S} {f : S → ℚ} {x : ℚ}
    (hx : 0 ≤ x) (h : ∀ s ∈ W, f s ≤ x) : peak W f ≤ x := by
  refine max'_le _ _ _ ?_
  intro y hy
  rcases mem_insert.mp hy with rfl | hy
  · exact hx
  obtain ⟨s, hs, rfl⟩ := mem_image.mp hy
  exact h s hs

theorem le_peak {W : Finset S} (f : S → ℚ) {s : S} (hs : s ∈ W) : f s ≤ peak W f :=
  le_max' _ _ (mem_insert_of_mem (mem_image_of_mem f hs))

theorem peak_nonneg (W : Finset S) (f : S → ℚ) : 0 ≤ peak W f :=
  le_max' _ _ (mem_insert_self _ _)

section Grid

/-- Probability assigned to a breakpoint by right-closed intervals. -/
private def width (D : Finset ℚ) (t : ℚ) := t - peak (D.filter (· < t)) id

private theorem widths (D : Finset ℚ) (pos : ∀ t ∈ D, 0 < t) :
    ∑ t ∈ D, width D t = peak D id := by
  induction D using Finset.induction_on_max with
  | empty => simp [peak]
  | insert t D lt ih =>
    have below : ∀ s ∈ D, 0 < s := fun s h => pos s (mem_insert_of_mem h)
    have top : peak (insert t D) id = t := by
      refine le_antisymm (peak_le (pos t (mem_insert_self _ _)).le ?_)
        (le_peak id (mem_insert_self _ _))
      intro s hs
      rcases mem_insert.mp hs with rfl | hs
      · exact le_rfl
      · exact (lt s hs).le
    have same (s) (hs : s ≤ t) : (insert t D).filter (· < s) = D.filter (· < s) := by
      rw [filter_insert, ite_eq_right (not_lt.mpr hs)]
    have first : width (insert t D) t = t - peak D id := by
      rw [width, same _ le_rfl, filter_true_of_mem lt]
    rw [sum_insert (fun h => (lt t h).false), first, top,
      sum_congr (s₁ := D) (s₂ := D) (f := width (insert t D)) (g := width D) rfl
        (fun s hs => by rw [width, same s (lt s hs).le, width]), ih below]
    exact sub_add_cancel _ _

private theorem cdf (D : Finset ℚ) (pos : ∀ t ∈ D, 0 < t)
    (x : ℚ) (hx : x ∈ insert 0 D) :
    (∑ t ∈ D, if t ≤ x then width D t else 0) = x := by
  let A := D.filter (· ≤ x)
  have eq : peak A id = x := by
    have hx0 : 0 ≤ x := by
      rcases mem_insert.mp hx with rfl | h
      · exact le_rfl
      · exact (pos x h).le
    refine le_antisymm (peak_le hx0 fun _ h => (mem_filter.mp h).2) ?_
    rcases mem_insert.mp hx with rfl | h
    · exact peak_nonneg _ _
    · exact le_peak id (mem_filter.mpr ⟨h, le_rfl⟩)
  rw [← sum_filter]
  refine Eq.trans ?_ ((widths A fun t h => pos t (mem_filter.mp h).1).trans eq)
  refine sum_congr rfl fun t ht => ?_
  have tx := (mem_filter.mp ht).2
  have same : A.filter (· < t) = D.filter (· < t) := by
    ext u
    simp only [A, mem_filter]
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2.le.trans tx⟩, h.2⟩⟩
  rw [width, width, same]

/-- A rational threshold with finite support and the uniform CDF at all
breakpoints. Storing the CDF makes the endpoint conventions explicit. -/
structure Threshold where
  points : Finset ℚ
  range : ∀ t ∈ points, 0 < t ∧ t ≤ 1
  dist : ProbDist ↥points ℚ
  cdf : ∀ x ∈ insert 0 points,
    dist.expect (fun t => if t.val ≤ x then 1 else 0) = x

private def makeThreshold (D : Finset ℚ) (one : 1 ∈ D)
    (range : ∀ t ∈ D, 0 < t ∧ t ≤ 1) : Threshold where
  points := D
  range := range
  dist := {
    prob := fun t => width D t
    nonneg := fun t => sub_nonneg.mpr
      (peak_le (range t t.property).1.le (fun _ h => (mem_filter.mp h).2.le))
    sum_eq_one := by
      rw [sum_coe_sort D (width D), widths D (fun t h => (range t h).1)]
      exact le_antisymm (peak_le zero_le_one (fun t h => (range t h).2)) (le_peak id one)
  }
  cdf := by
    intro x hx
    simp only [ProbDist.expect, mul_ite, mul_one, mul_zero]
    rw [sum_coe_sort D (fun t => if t ≤ x then width D t else 0)]
    exact cdf D (fun t h => (range t h).1) x hx

end Grid

section Lottery

variable [Fintype I] [Fintype J] [DecidableEq S] (μ : ProbDist I ℚ) (T : I → Finset S)

/-- Probability that a given signal selects this resource. -/
def marginal (s : S) := μ.expect fun i => if s ∈ T i then 1 else 0

/-- Probability that at least one signal in the block selects this resource. -/
def hit (W : Finset S) := μ.expect fun i => if ∃ s ∈ T i, s ∈ W then 1 else 0

theorem marginal_nonneg (s : S) : 0 ≤ marginal μ T s := by
  rw [← μ.expect_const 0]
  exact μ.expect_mono fun i => by split <;> norm_num

theorem peak_le_hit (W : Finset S) : peak W (marginal μ T) ≤ hit μ T W := by
  apply peak_le
  · rw [← μ.expect_const 0]
    exact μ.expect_mono fun i => by split <;> norm_num
  intro s hs
  refine μ.expect_mono fun i => ?_
  by_cases h : s ∈ T i
  · simp [h, show ∃ t ∈ T i, t ∈ W from ⟨s, h, hs⟩]
  · simp only [ite_eq_right h]
    split <;> norm_num

/-- If the triggers are nested, the smallest trigger hitting a block
contains a signal present in every trigger that hits the block. -/
theorem hit_eq_peak (nested : ∀ i j, T i ⊆ T j ∨ T j ⊆ T i) (W : Finset S) :
    hit μ T W = peak W (marginal μ T) := by
  refine le_antisymm ?_ (peak_le_hit μ T W)
  let A := univ.filter fun i => ∃ s ∈ T i, s ∈ W
  by_cases h : A.Nonempty
  · obtain ⟨i, hi, small⟩ := A.exists_min_image (fun i => (T i).card) h
    obtain ⟨s, hs, hw⟩ := (mem_filter.mp hi).2
    refine le_trans ?_ (le_peak (marginal μ T) hw)
    refine μ.expect_mono fun j => ?_
    by_cases hitj : ∃ t ∈ T j, t ∈ W
    · have sub : T i ⊆ T j := by
        rcases nested i j with sub | sub
        · exact sub
        · exact (eq_of_subset_of_card_le sub (small j (mem_filter.mpr
            ⟨mem_univ _, hitj⟩))).symm.subset
      simp [hitj, sub hs]
    · simp only [ite_eq_right hitj]
      split <;> norm_num
  · have miss (i : I) : ¬ ∃ s ∈ T i, s ∈ W :=
      fun hit => h ⟨i, mem_filter.mpr ⟨mem_univ _, hit⟩⟩
    simpa [hit, miss] using peak_nonneg W (marginal μ T)

/-- A nested replacement preserving every signal's marginal. -/
structure Improves (ν : ProbDist J ℚ) (U : J → Finset S) : Prop where
  nested : ∀ i j, U i ⊆ U j ∨ U j ⊆ U i
  preserves : marginal ν U = marginal μ T

variable {μ T} {ν : ProbDist J ℚ} {U : J → Finset S}

theorem Improves.hit_eq (h : Improves μ T ν U) (W : Finset S) :
    hit ν U W = peak W (marginal μ T) := by
  rw [hit_eq_peak ν U h.nested, h.preserves]

theorem Improves.hit_le (h : Improves μ T ν U) (W : Finset S) :
    hit ν U W ≤ hit μ T W :=
  (h.hit_eq W).trans_le (peak_le_hit _ _ _)

private theorem expect_pay {X : Type} [Fintype X] [DecidableEq X]
    (μ : ProbDist I ℚ) (A : I → Finset X) (p : X → ℚ) :
    μ.expect (fun i => ∑ x ∈ A i, p x) = ∑ x, marginal μ A x * p x := by
  unfold marginal ProbDist.expect
  simp only [sum_mul, mul_ite, mul_one, mul_zero, ite_mul, zero_mul]
  rw [sum_comm (s := (univ : Finset X))]
  simp [mul_sum]

variable [Fintype B]
    (seen : B → Finset S) (p : S → ℚ) (cost : B → ℚ)

/-- Expected payoff separates into signal marginals and activation
probabilities. All plans in the lottery face the same table. -/
theorem expect_net [Fintype S] (μ : ProbDist I ℚ) (T : I → Finset S) :
    μ.expect (fun i => net seen p cost (T i)) =
      (∑ s, marginal μ T s * p s) - ∑ b, hit μ T (seen b) * cost b := by
  classical
  unfold net
  rw [ProbDist.expect_sub, expect_pay, expect_pay]
  simp only [marginal, hit, mem_active]

theorem Improves.net_le [Finite S] (h : Improves μ T ν U) (hc : ∀ b, 0 ≤ cost b) :
    μ.expect (fun i => net seen p cost (T i)) ≤ ν.expect (fun j => net seen p cost (U j)) := by
  let := Fintype.ofFinite S
  rw [expect_net, expect_net, h.preserves]
  exact sub_le_sub_left (sum_le_sum fun b _ =>
    mul_le_mul_of_nonneg_right (h.hit_le (seen b)) (hc b)) _

/-- One joint replacement works for every gain and nonnegative fee table. -/
theorem value_le [Finite S] {E : I → Finset S} {F : J → Finset S}
    (hE : Improves μ E ν F) (hT : Improves μ T ν U) (pE pB : S → ℚ) (cE cB : B → ℚ)
    (he : ∀ b, 0 ≤ cE b) (hb : ∀ b, 0 ≤ cB b) :
    μ.expect (fun i => ActivationAlternatives.value seen pE pB cE cB (E i) (T i)) ≤
    ν.expect (fun j => ActivationAlternatives.value seen pE pB cE cB (F j) (U j)) := by
  unfold ActivationAlternatives.value
  rw [ProbDist.expect_add, ProbDist.expect_add]
  exact add_le_add (hE.net_le seen pE cE he) (hT.net_le seen pB cB hb)

end Lottery

section Construction

variable [Fintype S] (d : Threshold) (e b : S → ℚ)

/-- The lower part of the threshold interval, including its upper endpoint. -/
def Threshold.expand (t : ↥d.points) := univ.filter fun s => t.val ≤ e s

/-- The upper part, excluding its lower endpoint to avoid overlap at ties. -/
def Threshold.buy (t : ↥d.points) := univ.filter fun s => 1 - t.val < b s

theorem Threshold.expand_anti {t u : ↥d.points} (h : t ≤ u) :
    d.expand e u ⊆ d.expand e t :=
  fun _ hs => mem_filter.mpr ⟨mem_univ _, le_trans (show t.val ≤ u.val from h)
    (mem_filter.mp hs).2⟩

theorem Threshold.buy_mono {t u : ↥d.points} (h : t ≤ u) :
    d.buy b t ⊆ d.buy b u :=
  fun _ hs => mem_filter.mpr ⟨mem_univ _, lt_of_le_of_lt
    (sub_le_sub_left (show t.val ≤ u.val from h) _) (mem_filter.mp hs).2⟩

theorem Threshold.disjoint (fits : ∀ s, e s + b s ≤ 1) (t : ↥d.points) :
    Disjoint (d.expand e t) (d.buy b t) := by
  refine disjoint_left.mpr fun {s} he hb => ?_
  linarith only [fits s, (mem_filter.mp he).2, (mem_filter.mp hb).2]

variable [DecidableEq S]

/-- Every feasible pair of marginal vectors can be implemented with at
most twice the number of signals plus one threshold, regardless of the
denominators of the probabilities. -/
theorem realize (he : ∀ s, 0 ≤ e s) (hb : ∀ s, 0 ≤ b s) (fits : ∀ s, e s + b s ≤ 1) :
    ∃ d : Threshold, d.points.card ≤ 2 * Fintype.card S + 1 ∧
      (∀ t, Disjoint (d.expand e t) (d.buy b t)) ∧
      marginal d.dist (d.expand e) = e ∧ marginal d.dist (d.buy b) = b := by
  let X := univ.image e
  let Y := univ.image fun s => 1 - b s
  let D := (insert 1 (X ∪ Y)).erase 0
  have one : 1 ∈ D := by simp [D]
  have range : ∀ t ∈ D, 0 < t ∧ t ≤ 1 := by
    intro t ht
    obtain ⟨ne, mem⟩ := mem_erase.mp ht
    rcases mem_insert.mp mem with rfl | mem
    · norm_num
    rcases mem_union.mp mem with mem | mem
    · obtain ⟨s, _, rfl⟩ := mem_image.mp mem
      exact ⟨(he s).lt_of_ne ne.symm, (le_add_of_nonneg_right (hb s)).trans (fits s)⟩
    · obtain ⟨s, _, rfl⟩ := mem_image.mp mem
      exact ⟨(le_trans (he s) (le_sub_iff_add_le.mpr (fits s))).lt_of_ne ne.symm,
        sub_le_self _ (hb s)⟩
  let d := makeThreshold D one range
  have point {x : ℚ} (h : x ∈ X ∪ Y) : x ∈ insert 0 d.points := by
    by_cases hz : x = 0
    · exact mem_insert.mpr (.inl hz)
    · exact mem_insert_of_mem (mem_erase.mpr ⟨hz, mem_insert_of_mem h⟩)
  refine ⟨d, ?_, d.disjoint e b fits, ?_, ?_⟩
  · have x : X.card ≤ Fintype.card S := card_image_le.trans (card_univ.le)
    have y : Y.card ≤ Fintype.card S := card_image_le.trans (card_univ.le)
    change D.card ≤ _
    apply card_erase_le.trans
    apply (card_insert_le _ _).trans
    have := card_union_le X Y
    omega
  · funext s
    have cdf := d.cdf (e s) (point (mem_union_left _ (mem_image_of_mem e (mem_univ s))))
    simpa only [marginal, Threshold.expand, mem_filter, mem_univ, true_and] using cdf
  · funext s
    have cdf := d.cdf (1 - b s)
      (point (mem_union_right _ (mem_image_of_mem (fun s => 1 - b s) (mem_univ s))))
    calc
      _ = d.dist.expect (fun t => 1 - if t.val ≤ 1 - b s then 1 else 0) := by
        apply d.dist.expect_congr
        intro t
        simp only [Threshold.buy, mem_filter, mem_univ, true_and]
        split_ifs <;> linarith
      _ = b s := by rw [ProbDist.expect_sub, ProbDist.expect_const, cdf, sub_sub_cancel]

end Construction

variable [Fintype I] [DecidableEq S] (μ : ProbDist I ℚ) (E T : I → Finset S)

theorem marginal_fit (hd : ∀ i, Disjoint (E i) (T i)) (s : S) :
    marginal μ E s + marginal μ T s ≤ 1 := by
  unfold marginal
  rw [← ProbDist.expect_add, ← μ.expect_const 1]
  refine μ.expect_mono fun i => ?_
  by_cases h : s ∈ E i
  · simp [h, disjoint_left.mp (hd i) h]
  · simp only [ite_eq_right h, zero_add]
    split <;> norm_num

variable [Fintype S]

/-- Replace a lottery by a common threshold lottery. The same finite law
preserves both sets of marginals and simultaneously minimizes activation
probabilities on *all* blocks. Apply `Improves.hit_eq`, `Improves.hit_le`
and `value_le` to the last two conclusions. -/
theorem rearrange (hd : ∀ i, Disjoint (E i) (T i)) :
    ∃ d : Threshold, d.points.card ≤ 2 * Fintype.card S + 1 ∧
      (∀ t, Disjoint (d.expand (marginal μ E) t) (d.buy (marginal μ T) t)) ∧
      Improves μ E d.dist (d.expand (marginal μ E)) ∧
      Improves μ T d.dist (d.buy (marginal μ T)) := by
  obtain ⟨d, size, disj, he, hb⟩ := realize _ _ (marginal_nonneg μ E) (marginal_nonneg μ T)
    (marginal_fit μ E T hd)
  refine ⟨d, size, disj, ⟨?_, he⟩, ⟨?_, hb⟩⟩
  · exact fun i j => (le_total j i).imp (d.expand_anti _) (d.expand_anti _)
  · exact fun i j => (le_total i j).imp (d.buy_mono _) (d.buy_mono _)

/-- With one resource, the same conclusion follows by leaving the
second resource unused. Apply `Improves.net_le` for the payoff guarantee. -/
theorem rearrange_single :
    ∃ d : Threshold, Improves μ T d.dist (d.expand (marginal μ T)) := by
  obtain ⟨d, _, _, h, _⟩ := rearrange μ T (fun _ => ∅) (by simp)
  exact ⟨d, h⟩

/-! ## Simultaneous guarantees across workloads -/

variable [Fintype B]

/-- Best expected value at fixed marginals for one resource, when
fees are nonnegative. -/
def fractionalNet (seen : B → Finset S) (p : S → ℚ) (cost : B → ℚ) (e : S → ℚ) :=
  (∑ s, e s * p s) - ∑ b, peak (seen b) e * cost b

theorem expect_net_le (seen : B → Finset S) (p : S → ℚ) (cost : B → ℚ)
    (hc : ∀ b, 0 ≤ cost b) :
    μ.expect (fun i => net seen p cost (T i)) ≤ fractionalNet seen p cost (marginal μ T) := by
  rw [expect_net, fractionalNet]
  exact sub_le_sub_left (sum_le_sum fun b _ =>
    mul_le_mul_of_nonneg_right (peak_le_hit μ T (seen b)) (hc b)) _

theorem expect_net_of_nested (seen : B → Finset S) (p : S → ℚ) (cost : B → ℚ)
    (nested : ∀ i j, T i ⊆ T j ∨ T j ⊆ T i) :
    μ.expect (fun i => net seen p cost (T i)) = fractionalNet seen p cost (marginal μ T) := by
  rw [expect_net]
  simp only [fractionalNet, hit_eq_peak μ T nested]

/-- A single finite lottery can meet all the given expected-value floors
iff two marginal vectors suffice. The workload index can be infinite.
The realizing lottery in the reverse direction has at most 2|S|+1 atoms. -/
theorem guarantee_iff {W : Type*} (seen : W → B → Finset S)
    (pE pB : W → S → ℚ) (cE cB : W → B → ℚ)
    (he : ∀ w k, 0 ≤ cE w k) (hb : ∀ w k, 0 ≤ cB w k) (floor : W → ℚ) :
    (∃ (A : Type) (_ : Fintype A) (ν : ProbDist A ℚ) (F U : A → Finset S),
      (∀ j, Disjoint (F j) (U j)) ∧ ∀ w, floor w ≤ ν.expect (fun j =>
        ActivationAlternatives.value (seen w) (pE w) (pB w) (cE w) (cB w) (F j) (U j))) ↔
    (∃ e b : S → ℚ, (∀ s, 0 ≤ e s) ∧ (∀ s, 0 ≤ b s) ∧ (∀ s, e s + b s ≤ 1) ∧
      ∀ w, floor w ≤ fractionalNet (seen w) (pE w) (cE w) e +
        fractionalNet (seen w) (pB w) (cB w) b) := by
  constructor
  · rintro ⟨A, inst, ν, F, U, hd, h⟩
    refine ⟨_, _, marginal_nonneg ν F, marginal_nonneg ν U, marginal_fit ν F U hd, ?_⟩
    intro w
    refine (h w).trans ?_
    unfold ActivationAlternatives.value
    rw [ProbDist.expect_add]
    exact add_le_add (expect_net_le ν F _ _ _ (he w)) (expect_net_le ν U _ _ _ (hb w))
  · rintro ⟨e, b, h₁, h₂, fits, h⟩
    obtain ⟨d, _, hd, fe, fb⟩ := realize e b h₁ h₂ fits
    refine ⟨↥d.points, inferInstance, d.dist, d.expand e, d.buy b, hd, ?_⟩
    intro w
    unfold ActivationAlternatives.value
    rw [ProbDist.expect_add, expect_net_of_nested _ _ _ _ _
      (fun i j => (le_total j i).imp (d.expand_anti _) (d.expand_anti _)),
      expect_net_of_nested _ _ _ _ _
      (fun i j => (le_total i j).imp (d.buy_mono _) (d.buy_mono _)), fe, fb]
    exact h w

end Rati.Bridge.ActivationLottery

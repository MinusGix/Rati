/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.EffectiveSpreadGrid
import Rati.LogicalInduction.EffectiveSpreadMatch

/-!
# A continuous decision that is exact on finitely many answers

Approximate each current quote by a continuous expression taking
only finitely many values on the selected answer classes. Place the
transition between sale and purchase in a gap of their differences.
Away from the prescribed transition interval the decision is exact
even on the other answers.
-/

namespace Rati.LogicalInduction.Universal.Effective.Spread

open Adaptive

variable {σ Φ World : Type*} {W : WorldStream World} {eval : World → Φ → ℚ}
  {s : ℕ → ℚ → σ} {claim : ℕ → Φ} {pin : ℕ → Bool}

open Finset Reader

variable {τ : Type*} {f : ℚ → σ} {g : ℚ → τ}
  {P Q : Market (Option Φ) ℚ} {v : World} {j : ℕ → Option Φ}

namespace Threshold

private theorem avoids {S : Set ℚ} (finite : S.Finite) {l u : ℚ} (lt : l < u) :
    ∃ x y, l < x ∧ x < y ∧ y < u ∧ ∀ d ∈ S, d ≤ x ∨ y ≤ d := by
  induction S, finite using Set.Finite.induction_on with
  | empty =>
    obtain ⟨x, a, b⟩ := exists_between lt
    obtain ⟨y, c, d⟩ := exists_between b
    exact ⟨x, y, a, c, d, by simp⟩
  | @insert z S _ _ ih =>
    obtain ⟨x, y, lx, xy, yu, miss⟩ := ih
    by_cases zx : z ≤ x
    · exact ⟨x, y, lx, xy, yu, fun d hd => (Set.mem_insert_iff.mp hd).elim
        (fun eq => .inl (eq.trans_le zx)) (miss d)⟩
    obtain ⟨t, xt, ty⟩ := exists_between (lt_min (lt_of_not_ge zx) xy)
    obtain ⟨tz, ty⟩ := lt_min_iff.mp ty
    refine ⟨x, t, lx, xt, ty.trans yu, fun d hd => ?_⟩
    rcases Set.mem_insert_iff.mp hd with rfl | h
    · exact .inr tz.le
    exact (miss d h).imp_right (ty.le.trans ·)

structure Decision (claim : ℕ → Φ) (f : ℚ → σ) (g : ℚ → τ)
    (S : Set σ) (T : Set τ) (n k : ℕ) (l u : ℚ) where
  feature : ExpressibleFeature (Option Φ) ℚ
  rank : feature.rank ≤ n
  bounds : ∀ P, UnitPrices P →
    -((k : ℚ) + 1) ≤ feature.eval P ∧ feature.eval P ≤ 1
  sell : ∀ P, UnitPrices P → priceGap claim P n ≤ l → feature.eval P = -((k : ℚ) + 1)
  buy : ∀ P, UnitPrices P → u ≤ priceGap claim P n → feature.eval P = 1
  precise : ∀ P, UnitPrices P → f (P n none) ∈ S → g (P n (some (claim n))) ∈ T →
    feature.eval P = -((k : ℚ) + 1) ∨ feature.eval P = 1

/-- The two selected price sets need only admit gaps on a sufficiently fine mesh.
They may depend on the resolution. -/
theorem decision_of_gaps (claim : ℕ → Φ) {S : Set σ} {T : Set τ}
    {N : ℕ} (pos : 0 < N) (first : MeshGaps (f ⁻¹' S) (1 / N) N)
    (second : MeshGaps (g ⁻¹' T) (1 / N) N)
    (n k : ℕ) {l u : ℚ} (lt : l < u) (small : 1 / (N : ℚ) ≤ (u - l) / 8) :
    Nonempty (Decision claim f g S T n k l u) := by
  let ε := (u - l) / 8
  obtain ⟨b, A, rb, fa, hb⟩ := first.grid pos (ε := ε) small n (none : Option Φ)
  obtain ⟨q, B, rq, fb, hq⟩ := second.grid pos (ε := ε) small n (some (claim n))
  have finite := (fa.prod fb).image (fun p => p.1 - p.2)
  have room : l + 2 * ε < u - 2 * ε := by unfold ε; linarith
  obtain ⟨x, y, lx, xy, yu, miss⟩ := avoids finite room
  let feature : ExpressibleFeature (Option Φ) ℚ :=
    .add (.const (-((k : ℚ) + 1))) (.mul (.const ((k : ℚ) + 2))
      (.ctsIndGtFeature (y - x) (.sub b q) (.const x)))
  have ev (P) : feature.eval P =
      -((k : ℚ) + 1) + ((k : ℚ) + 2) * ctsIndGt (y - x) (b.eval P - q.eval P) x := by
    simp [feature, ExpressibleFeature.eval]
  have left (P) (le : b.eval P - q.eval P ≤ x) : feature.eval P = -((k : ℚ) + 1) := by
    rw [ev, ctsIndGt_eq_zero_of_le (sub_pos.mpr xy) le, mul_zero, add_zero]
  have right (P) (le : y ≤ b.eval P - q.eval P) : feature.eval P = 1 := by
    rw [ev, ctsIndGt_eq_one_of_ge (sub_pos.mpr xy) (by linarith only [le])]
    ring
  refine ⟨⟨feature, ?_, fun P _ => ?_, fun P unit h => ?_, fun P unit h => ?_,
    fun P unit a c => ?_⟩⟩
  · simp [feature, ExpressibleFeature.rank, ExpressibleFeature.rank_ctsIndGtFeature, rb, rq]
  · rw [ev]
    have nn : 0 ≤ (k : ℚ) + 2 := by positivity
    have max := mul_le_of_le_one_right nn (ctsIndGt_le_one (y - x) (b.eval P - q.eval P) x)
    exact ⟨le_add_of_nonneg_right (mul_nonneg nn (ctsIndGt_nonneg ..)),
      by linarith only [max]⟩
  · apply left
    unfold priceGap at h
    linarith only [h, lx, (abs_le.mp (hb P unit).1).2, (abs_le.mp (hq P unit).1).1]
  · apply right
    unfold priceGap at h
    linarith only [h, yu, (abs_le.mp (hb P unit).1).1, (abs_le.mp (hq P unit).1).2]
  exact (miss _ ⟨(b.eval P, q.eval P), ⟨(hb P unit).2 a, (hq P unit).2 c⟩, rfl⟩).imp
    (left P) (right P)

theorem exists_decision (claim : ℕ → Φ) (thin : ¬ Somewhere f) (other : ¬ Somewhere g)
    {S : Set σ} {T : Set τ} (fs : S.Finite) (ft : T.Finite)
    (n k : ℕ) {l u : ℚ} (lt : l < u) :
    Nonempty (Decision claim f g S T n k l u) := by
  obtain ⟨N, pos, small⟩ := resolution (show 0 < (u - l) / 8 by linarith)
  exact decision_of_gaps claim pos (mesh_gaps thin S fs pos) (mesh_gaps other T ft pos)
    n k lt small

/- Enumerate the values that actually occur. No countability
assumption on the codomain of either signal is needed. -/
private noncomputable def answers (f : ℚ → σ) : ℕ → σ :=
  Set.enumerateCountable (Set.countable_range f) (f 0)

private noncomputable def index (f : ℚ → σ) : σ → ℕ :=
  Function.invFun (answers f)

private noncomputable def labels (f : ℚ → σ) (m : ℕ) : Set σ :=
  answers f '' Set.Iic m

private theorem finite (f : ℚ → σ) (m : ℕ) : (labels f m).Finite :=
  (Set.finite_Iic m).image (answers f)

private theorem covered (f : ℚ → σ) {x : ℚ} {m : ℕ} (le : index f (f x) ≤ m) :
    f x ∈ labels f m := by
  have ok : f x ∈ Set.range (answers f) :=
    Set.subset_range_enumerate (Set.countable_range f) (f 0) (Set.mem_range_self x)
  exact ⟨_, le, Function.invFun_eq ok⟩

/-- A larger answer index puts the entire transition above that of
a smaller index. Every transition lies in the same permitted band. -/
def edge (k m : ℕ) := Signal.limit k * (1 - (1 / 2 : ℚ) ^ (m + 1))

theorem edge_strict (k : ℕ) : StrictMono (edge k) := by
  apply strictMono_nat_of_lt_succ
  intro m
  apply mul_lt_mul_of_pos_left _ (Moving.Gate.limit_unit k).1
  rw [pow_succ _ (m + 1)]
  linarith only [show 0 < (1 / 2 : ℚ) ^ (m + 1) by positivity]

theorem edge_low (k m : ℕ) : Signal.limit k / 2 ≤ edge k m := by
  apply le_trans _ ((edge_strict k).monotone (Nat.zero_le m))
  unfold edge
  norm_num
  exact le_of_eq (by ring)

theorem edge_high (k m : ℕ) : edge k m ≤ Signal.limit k :=
  mul_le_of_le_one_right (Moving.Gate.limit_unit k).1.le (sub_le_self _ (by positivity))

variable (claim : ℕ → Φ) (thin : ¬ Somewhere f) (other : ¬ Somewhere g)

private noncomputable def pick (n k m : ℕ) :
    Decision claim f g (labels f m) (labels g m) n k (edge k m) (edge k (m + 1)) :=
  Classical.choice (exists_decision claim thin other (finite f m) (finite g m) n k
    (edge_strict k (Nat.lt_succ_self m)))

noncomputable def left : Orders σ Φ :=
  ⟨fun n k a => (pick claim thin other n k (index f a)).feature,
    fun n k a => (pick claim thin other n k (index f a)).rank⟩

noncomputable def right : Orders τ Φ :=
  ⟨fun n k b => (pick claim thin other n k (index g b)).feature,
    fun n k b => (pick claim thin other n k (index g b)).rank⟩

/-- Of the two indices, the larger one covers both answers. Its
expression must give one of the extreme orders. If it buys, the lower
transition must already have completed as well. -/
theorem compatible (unit : UnitPrices P) :
    Team.Compatible claim f g (left claim thin other) (right claim thin other) P := by
  intro n k
  let i := index f (f (P n none))
  let j := index g (g (P n (some (claim n))))
  let z := pick claim thin other n k
  let a (m : ℕ) := (z m).feature.eval P
  let d := priceGap claim P n
  have sell (m) (le : d ≤ edge k m) : a m = -((k : ℚ) + 1) := (z m).sell P unit le
  have buy (m) (le : edge k (m + 1) ≤ d) : a m = 1 := (z m).buy P unit le
  have precise : a (max i j) = -((k : ℚ) + 1) ∨ a (max i j) = 1 :=
    (z _).precise P unit (covered f (le_max_left i j)) (covered g (le_max_right i j))
  have opposite : -((k : ℚ) + 1) ≠ (1 : ℚ) := by linarith [Nat.cast_nonneg (α := ℚ) k]
  change Match k d (a i) (a j)
  refine ⟨(z i).bounds P unit, (z j).bounds P unit, fun neg => ?_, ?_⟩
  · have bound (m) : a m ≤ 0 := by
      rw [sell m (neg.le.trans ((half_pos (Moving.Gate.limit_unit k).1).le.trans (edge_low k m)))]
      exact neg_nonpos.mpr (by positivity)
    exact ⟨bound i, bound j⟩
  rcases precise with full | take
  · left
    have high : d ≤ Signal.limit k := le_of_not_gt fun lt =>
      opposite (full.symm.trans (buy _ ((edge_high ..).trans lt.le)))
    refine ⟨high, ?_⟩
    rcases le_total i j with le | le
    · exact .inr (by rwa [max_eq_right le] at full)
    exact .inl (by rwa [max_eq_left le] at full)
  right
  have above : edge k (max i j) < d :=
    lt_of_not_ge fun le => opposite ((sell _ le).symm.trans take)
  have smaller (m : ℕ) (le : m ≤ max i j) : a m = 1 := by
    rcases le.eq_or_lt with eq | lt
    · exact eq ▸ take
    exact buy m (((edge_strict k).monotone lt).trans above.le)
  exact ⟨(edge_low ..).trans above.le, smaller i (le_max_left ..), smaller j (le_max_right ..)⟩

end Threshold

end Rati.LogicalInduction.Universal.Effective.Spread

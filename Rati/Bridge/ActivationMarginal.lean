/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Bridge.Activation

/-!
# What can be decided without a full distribution of demand?

Suppose a trigger already covers blocks with total setup K. We know the
setup A for one further signal in isolation and the full setup mass M.
The extra fee lies in [max(0,A-K), min(A,M-K)]. Every point is attainable
by splitting blocks and varying just the incidence of the new signal.
All trigger prices that avoid that signal stay fixed.
-/

namespace Rati.Bridge.ActivationMarginal

open Finset Rati.Bridge.Activation

variable {B S : Type} [Fintype B] [DecidableEq B] [DecidableEq S]
    (seen : B → Finset S) (p : S → ℚ) (c : B → ℚ)

def fee (T : Finset S) := ∑ b ∈ active seen T, c b

def outside (U : Finset B) (w : B → ℚ) := ∑ b ∈ univ \ U, w b

theorem outside_eq (U : Finset B) (w : B → ℚ) :
    outside U w = (∑ b, w b) - ∑ b ∈ U, w b :=
  sum_sdiff_eq_sub (subset_univ U)

/-- Splitting a fee between copies of a block preserves the fee of that
block. The portion `w` is assigned to the copy containing the new signal. -/
def Share (A : ℚ) (w : B → ℚ) : Prop :=
  (∀ b, 0 ≤ w b ∧ w b ≤ c b) ∧ ∑ b, w b = A

omit [Fintype B] [DecidableEq B] in
private theorem portion (hc : ∀ b, 0 ≤ c b) (D : Finset B) {z : ℚ}
    (lo : 0 ≤ z) (hi : z ≤ ∑ b ∈ D, c b) :
    ∃ w : B → ℚ, (∀ b, 0 ≤ w b ∧ w b ≤ c b) ∧ ∑ b ∈ D, w b = z := by
  rcases lo.eq_or_lt with h | h
  · exact ⟨fun _ => 0, fun b => ⟨le_rfl, hc b⟩, by simp [← h]⟩
  let d := ∑ b ∈ D, c b
  have hd : 0 < d := h.trans_le hi
  refine ⟨fun b => z / d * c b, fun b => ⟨mul_nonneg (div_nonneg lo hd.le) (hc b), ?_⟩, ?_⟩
  · exact mul_le_of_le_one_left (hc b) ((div_le_one hd).mpr hi)
  · rw [← mul_sum]
    exact div_mul_cancel₀ z hd.ne'

theorem range_iff (hc : ∀ b, 0 ≤ c b) (U : Finset B) (A t : ℚ) :
    (∃ w, Share c A w ∧ outside U w = t) ↔
      max 0 (A - ∑ b ∈ U, c b) ≤ t ∧ t ≤ min A (outside U c) := by
  constructor
  · rintro ⟨w, ⟨hw, ht⟩, rfl⟩
    have on := sum_le_sum (s := U) (fun b _ => (hw b).2)
    refine ⟨max_le (sum_nonneg fun b _ => (hw b).1) ?_,
      le_min ?_ (sum_le_sum fun b _ => (hw b).2)⟩
    · rw [outside_eq, ht]
      exact sub_le_sub_left on _
    · rw [outside_eq, ht]
      exact sub_le_self _ (sum_nonneg fun b _ => (hw b).1)
  · simp only [max_le_iff, le_min_iff]
    rintro ⟨⟨ht, hk⟩, ha, hM⟩
    obtain ⟨w, bw, hw⟩ := portion c hc U (sub_nonneg.mpr ha)
      (show A-t ≤ ∑ b ∈ U, c b by linarith)
    obtain ⟨v, bv, hv⟩ := portion c hc (univ \ U) ht hM
    let u := fun b => if b ∈ U then w b else v b
    have inside : ∑ b ∈ U, u b = A-t := by
      refine Eq.trans (sum_congr rfl fun b hb => ?_) hw
      simp [u, hb]
    have rest : outside U u = t := by
      refine Eq.trans (sum_congr rfl fun b hb => ?_) hv
      simp [u, (mem_sdiff.mp hb).2]
    refine ⟨u, ⟨?_, ?_⟩, rest⟩
    · intro b
      unfold u
      split
      · exact bw b
      · exact bv b
    · rw [outside_eq, inside] at rest
      linarith

omit [DecidableEq B] in
theorem insertion (T : Finset S) (x : S) (hx : x ∉ T) :
    net seen p c (insert x T) - net seen p c T =
      p x - (fee seen c (insert x T) - fee seen c T) := by
  unfold net fee
  rw [sum_insert hx]
  ring

/-- The whole fee when the signal occurs, zero otherwise. -/
theorem realized (hc : ∀ b, 0 ≤ c b) (T : Finset S) (x : S) :
    ∃ w, Share c (fee seen c {x}) w ∧
      outside (active seen T) w = fee seen c (insert x T) - fee seen c T := by
  let w := fun b => if x ∈ seen b then c b else 0
  refine ⟨w, ⟨?_, ?_⟩, ?_⟩
  · intro b
    simp only [w]
    split <;> simp [hc]
  · simp [w, fee, active, sum_filter]
  · rw [outside_eq]
    unfold fee active
    simp only [sum_filter, ← sum_sub_distrib]
    refine sum_congr rfl fun b _ => ?_
    simp only [w, mem_insert]
    split_ifs <;> first | ring1 | grind

omit [DecidableEq B] in
/-- The original ledger lies between the two extreme refinements. -/
theorem interval (hc : ∀ b, 0 ≤ c b) (T : Finset S) (x : S) (hx : x ∉ T) :
    p x - min (fee seen c {x}) ((∑ b, c b) - fee seen c T) ≤
      net seen p c (insert x T) - net seen p c T ∧
    net seen p c (insert x T) - net seen p c T ≤
      p x - max 0 (fee seen c {x} - fee seen c T) := by
  classical
  have r := (range_iff c hc (active seen T) _ _).mp (realized seen c hc T x)
  rw [outside_eq] at r
  rw [insertion seen p c T x hx]
  exact ⟨sub_le_sub_left r.2 _, sub_le_sub_left r.1 _⟩

def splitSeen (x : S) (u : B × Bool) : Finset S :=
  if u.2 then insert x (seen u.1) else (seen u.1).erase x

def splitFee (w : B → ℚ) (u : B × Bool) : ℚ :=
  if u.2 then w u.1 else c u.1 - w u.1

omit [DecidableEq B] in
theorem preserved (w : B → ℚ) (x : S) (T : Finset S) (hx : x ∉ T) :
    fee (splitSeen seen x) (splitFee c w) T = fee seen c T := by
  unfold fee active
  simp only [sum_filter]
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, splitSeen,
    splitFee, Bool.false_eq_true, ↓reduceIte, mem_insert, mem_erase]
  refine sum_congr rfl fun b _ => ?_
  split_ifs <;> first | ring1 | grind

omit [DecidableEq B] in
theorem split_single (w : B → ℚ) (x : S) :
    fee (splitSeen seen x) (splitFee c w) {x} = ∑ b, w b := by
  simp [fee, active, sum_filter, Fintype.sum_prod_type, splitSeen, splitFee]

theorem split_increment (w : B → ℚ) (x : S) (T : Finset S) (hx : x ∉ T) :
    fee (splitSeen seen x) (splitFee c w) (insert x T) - fee seen c T =
      outside (active seen T) w := by
  rw [outside_eq]
  unfold fee active
  simp only [sum_filter]
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, splitSeen,
    splitFee, Bool.false_eq_true, ↓reduceIte, mem_insert, mem_erase, ← sum_sub_distrib]
  refine sum_congr rfl fun b _ => ?_
  have hit : ∃ s ∈ insert x T, s ∈ insert x (seen b) :=
    ⟨x, mem_insert_self .., mem_insert_self ..⟩
  have erased : (∃ s ∈ insert x T, s ∈ (seen b).erase x) ↔ ∃ s ∈ T, s ∈ seen b := by
    simp only [mem_insert, mem_erase]
    grind
  simp only [hit, ↓reduceIte]
  split_ifs <;> first | ring1 | grind

omit [DecidableEq B] in
/-- Endpoints and every interior point are attainable over rational
refinements, holding fixed all fees of triggers that avoid x. -/
theorem sharp (hc : ∀ b, 0 ≤ c b) (T : Finset S) (x : S) (hx : x ∉ T) (A v : ℚ) :
    (∃ w, Share c A w ∧
      net (splitSeen seen x) p (splitFee c w) (insert x T) -
        net (splitSeen seen x) p (splitFee c w) T = v) ↔
    p x - min A ((∑ b, c b) - fee seen c T) ≤ v ∧
      v ≤ p x - max 0 (A - fee seen c T) := by
  classical
  have h := range_iff c hc (active seen T) A (p x - v)
  rw [outside_eq (active seen T) c] at h
  have eq (w) : net (splitSeen seen x) p (splitFee c w) (insert x T) -
      net (splitSeen seen x) p (splitFee c w) T =
      p x - outside (active seen T) w := by
    rw [insertion _ _ _ _ _ hx, preserved seen c w x T hx, split_increment seen c w x T hx]
  constructor
  · rintro ⟨w, ok, value⟩
    rw [eq] at value
    obtain ⟨lo, hi⟩ := h.mp ⟨w, ok, by linarith⟩
    unfold fee
    constructor <;> linarith
  · rintro ⟨lo, hi⟩
    unfold fee at lo hi
    obtain ⟨w, ok, exactFee⟩ := h.mpr (by constructor <;> linarith)
    exact ⟨w, ok, by rw [eq, exactFee]; ring⟩

omit [Fintype B] [DecidableEq B] in
theorem split_nonneg (w : B → ℚ) (hw : ∀ b, 0 ≤ w b ∧ w b ≤ c b) (b : B × Bool) :
    0 ≤ splitFee c w b := by
  unfold splitFee
  split
  · exact (hw _).1
  · exact sub_nonneg.mpr (hw _).2

omit [DecidableEq B] in
/-- Exact test for a strict purchase across all such refinements. -/
theorem robust_iff (hc : ∀ b, 0 ≤ c b) (T : Finset S) (x : S) (hx : x ∉ T) :
    (∀ w, Share c (fee seen c {x}) w →
      net (splitSeen seen x) p (splitFee c w) T <
      net (splitSeen seen x) p (splitFee c w) (insert x T)) ↔
    min (fee seen c {x}) ((∑ b, c b) - fee seen c T) < p x := by
  have bounds := sharp seen p c hc T x hx (fee seen c {x})
  constructor
  · intro h
    obtain ⟨lo, hi⟩ := interval seen p c hc T x hx
    obtain ⟨w, hw, eq⟩ := (bounds _).mpr ⟨le_rfl, lo.trans hi⟩
    exact sub_pos.mp (eq ▸ sub_pos.mpr (h w hw))
  · intro cond w hw
    exact sub_pos.mp <| (sub_pos.mpr cond).trans_le ((bounds _).mp ⟨w, hw, rfl⟩).1

omit [DecidableEq B] in
/-- One additional co-occurrence price computes the covered fee of a pair. -/
theorem pair (x y : S) :
    fee seen c {x, y} =
      fee seen c {x} + fee seen c {y} - ∑ b with x ∈ seen b ∧ y ∈ seen b, c b := by
  classical
  have h : active seen {x, y} = active seen {x} ∪ active seen {y} := by
    ext b
    simp
  have k : active seen {x} ∩ active seen {y} =
      univ.filter fun b => x ∈ seen b ∧ y ∈ seen b := by
    ext b
    simp
  unfold fee
  rw [h, ← k, eq_sub_iff_add_eq]
  exact sum_union_inter

end Rati.Bridge.ActivationMarginal

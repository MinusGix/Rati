/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Bridge.LemmaReuse
import Rati.Condensation.MatchCounts

/-!
# Learning a trigger with setup charged on first use

Fix one assisted plan. On every request with a signal in T, use it in place
of the baseline. Per-request differences include use costs and any changes
in proof credit. Pay setup once per block with at least one such request.
Prices and gross gains may vary by block. The trigger sees just the signal,
even after setup. Replaying a different trigger must preserve the trace and
the two potential outcomes for each request.

A fractional assignment of expected block costs to incident signals gives
an upper bound on *all* trigger values. A tight assignment always exists.
The executable checker only verifies the assignment and equality of values.
The completeness proof uses finite Hall matching on scaled integer weights.
-/

namespace Rati.Bridge.Activation

open Finset Rati.Learning

variable {B S : Type} [Fintype B] [DecidableEq S]
    (seen : B → Finset S) (p : S → ℚ) (cost : B → ℚ)

/-- Blocks activated by a trigger. A repeated signal pays setup only once. -/
def active (T : Finset S) : Finset B :=
  univ.filter fun b => ∃ s ∈ T, s ∈ seen b

@[simp] theorem mem_active (T : Finset S) (b : B) :
    b ∈ active seen T ↔ ∃ s ∈ T, s ∈ seen b := by simp [active]

/-- Each p is a signed expected gross gain and each cost a weighted fee. -/
def net (T : Finset S) := (∑ s ∈ T, p s) - ∑ b ∈ active seen T, cost b

@[simp] theorem net_empty : net seen p cost ∅ = 0 := by simp [net, active]

/-- Exactly the fees shared by two triggers but missed by their common
signals. This is nonnegative whenever the fees are nonnegative. -/
theorem complementarity [DecidableEq B] (T U : Finset S) :
    net seen p cost (T ∪ U) + net seen p cost (T ∩ U) -
        (net seen p cost T + net seen p cost U) =
    ∑ b ∈ (active seen T ∩ active seen U) \ active seen (T ∩ U), cost b := by
  have join : active seen (T ∪ U) = active seen T ∪ active seen U := by
    ext b
    simp only [mem_active, mem_union]
    grind
  have sub : active seen (T ∩ U) ⊆ active seen T ∩ active seen U := by
    intro b hb
    obtain ⟨s, hs, hit⟩ := (mem_active _ _ _).mp hb
    exact mem_inter.mpr ⟨(mem_active _ _ _).mpr ⟨s, (mem_inter.mp hs).1, hit⟩,
      (mem_active _ _ _).mpr ⟨s, (mem_inter.mp hs).2, hit⟩⟩
  unfold net
  rw [join, sum_sdiff_eq_sub sub]
  linarith [sum_union_inter (s₁ := T) (s₂ := U) (f := p),
    sum_union_inter (s₁ := active seen T) (s₂ := active seen U) (f := cost)]

theorem supermodular (hc : ∀ b, 0 ≤ cost b) (T U : Finset S) :
    net seen p cost T + net seen p cost U ≤
    net seen p cost (T ∪ U) + net seen p cost (T ∩ U) := by
  classical
  rw [← sub_nonneg, complementarity]
  exact sum_nonneg fun b _ => hc b

variable [Fintype S]

/-- Allocate at most each block's setup fee to signals present in it. -/
def Feasible (x : B → S → ℚ) : Prop :=
  (∀ b s, 0 ≤ x b s) ∧ (∀ b s, s ∉ seen b → x b s = 0) ∧ (∀ b, ∑ s, x b s ≤ cost b)

instance (x : B → S → ℚ) : Decidable (Feasible seen cost x) := by
  unfold Feasible
  infer_instance

/-- Best total remaining margin with each signal free to accept or pass. -/
def dual (x : B → S → ℚ) := ∑ s, max 0 (p s - ∑ b, x b s)

def check (T : Finset S) (x : B → S → ℚ) : Bool :=
  decide (Feasible seen cost x ∧ dual p x = net seen p cost T)

theorem weak_duality {x : B → S → ℚ} (ok : Feasible seen cost x) (T : Finset S) :
    net seen p cost T ≤ dual p x := by
  have paid : ∑ s ∈ T, ∑ b, x b s ≤ ∑ b ∈ active seen T, cost b := by
    rw [sum_comm, active, sum_filter]
    refine sum_le_sum fun b _ => ?_
    split
    · exact le_trans (sum_le_sum_of_subset_of_nonneg (subset_univ _)
        fun s _ _ => ok.1 b s) (ok.2.2 b)
    · rename_i h
      exact le_of_eq (sum_eq_zero fun s hs => ok.2.1 b s fun hit => h ⟨s, hs, hit⟩)
  unfold net dual
  refine le_trans (sub_le_sub_left paid _) ?_
  rw [← sum_sub_distrib]
  exact le_trans (sum_le_sum fun _ _ => le_max_right _ _)
    (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => le_max_left _ _)

/-- A successful check certifies global optimality, including all changes
of several signals at once. No assumptions on the optimizer. -/
theorem check_sound (T : Finset S) (x : B → S → ℚ) (ok : check seen p cost T x = true) :
    ∀ U, net seen p cost U ≤ net seen p cost T := by
  obtain ⟨hx, eq⟩ := of_decide_eq_true ok
  exact fun U => (weak_duality seen p cost hx U).trans_eq eq

section Trace

omit [Fintype S]

variable {I : B → Type} [∀ b, Fintype (I b)]
    (μ : ProbDist B ℚ) (signal : ∀ b, I b → S) (gain : ∀ b, I b → ℚ) (fee : B → ℚ)

def signals (b : B) := univ.image (signal b)

def gross (s : S) := μ.expect fun b => ∑ i with signal b i = s, gain b i

/-- Every matching request contributes its own gain, including repeats.
For a matched proof replay one may take gain to be LemmaReuse.Ledger.gross. -/
theorem aggregate (T : Finset S) :
    (μ.expect fun b => (∑ i with signal b i ∈ T, gain b i) -
      if ∃ i, signal b i ∈ T then fee b else 0) =
    net (signals signal) (gross μ signal gain) (fun b => μ b * fee b) T := by
  rw [ProbDist.expect_sub, net]
  congr 1
  · unfold gross ProbDist.expect
    rw [sum_comm (s := T)]
    refine sum_congr rfl fun b _ => ?_
    rw [← mul_sum]
    congr 1
    have h := sum_fiberwise_of_maps_to
      (s := univ.filter fun i => signal b i ∈ T) (t := T) (g := signal b)
      (fun _ hi => (mem_filter.mp hi).2) (gain b)
    dsimp only
    rw [← h]
    apply sum_congr rfl
    intro s hs
    apply sum_congr _ fun _ _ => rfl
    ext i
    simp only [mem_filter, mem_univ, true_and]
    exact and_iff_right_of_imp fun eq => eq.symm ▸ hs
  · unfold ProbDist.expect active
    rw [sum_filter]
    apply sum_congr rfl
    intro b _
    have eq : (∃ s ∈ T, s ∈ signals signal b) ↔ ∃ i, signal b i ∈ T := by
      simp [signals]
    simp only [eq, mul_ite, mul_zero]

end Trace

/-- Clear all denominators simultaneously, including zero weights. -/
private theorem scale {I : Type} [Finite I] (w : I → ℚ) (hw : ∀ i, 0 ≤ w i) :
    ∃ (q : ℚ) (k : I → ℕ), 0 < q ∧ ∀ i, (k i : ℚ) = q * w i := by
  let := Fintype.ofFinite I
  let D := ∏ i, (w i).den
  choose m hm using fun i => dvd_prod_of_mem (fun j => (w j).den) (mem_univ i)
  refine ⟨D, fun i => m i * (w i).num.natAbs,
    Nat.cast_pos.mpr (prod_pos fun i _ => (w i).den_pos), fun i => ?_⟩
  have hn : ((w i).num.natAbs : ℚ) = (w i).num := by
    rw [← Int.cast_natCast, Int.natCast_natAbs, abs_of_nonneg (Rat.num_nonneg.mpr (hw i))]
  simp only [D, hm i, Nat.cast_mul, hn, mul_comm ((w i).den : ℚ), mul_assoc, Rat.mul_den_eq_num]

/-- One copy per unit of demand, one slot per unit of available fee.
Hall gives an assignment because every set of copies can use all slots
available to the signals it represents. -/
private theorem integer_cover (d : S → ℕ) (k : B → ℕ)
    (budget : ∀ T, ∑ s ∈ T, d s ≤ ∑ b ∈ active seen T, k b) :
    ∃ a : B → S → ℕ, (∀ b s, s ∉ seen b → a b s = 0) ∧
      (∀ b, ∑ s, a b s ≤ k b) ∧ (∀ s, ∑ b, a b s = d s) := by
  classical
  let D := Σ s, Fin (d s)
  let K := Σ b, Fin (k b)
  let adj (i : D) : Finset K := univ.filter fun j => i.1 ∈ seen j.1
  have hall (C : Finset D) : C.card ≤ (C.biUnion adj).card := by
    let T := C.image Sigma.fst
    calc
      C.card ≤ (T.sigma fun s => (univ : Finset (Fin (d s)))).card := by
        apply card_le_card
        exact fun i hi => mem_sigma.mpr ⟨mem_image_of_mem _ hi, mem_univ _⟩
      _ = ∑ s ∈ T, d s := by simp
      _ ≤ ∑ b ∈ active seen T, k b := budget T
      _ = ((active seen T).sigma fun b => (univ : Finset (Fin (k b)))).card := by simp
      _ ≤ (C.biUnion adj).card := by
        apply card_le_card
        intro j hj
        obtain ⟨s, hs, hit⟩ := (mem_active _ _ _).mp (mem_sigma.mp hj).1
        obtain ⟨i, hi, rfl⟩ := mem_image.mp hs
        exact mem_biUnion.mpr ⟨i, hi, mem_filter.mpr ⟨mem_univ _, hit⟩⟩
  obtain ⟨f, inj, edge⟩ := (all_card_le_biUnion_card_iff_existsInjective' adj).mp hall
  let atBlock (b : B) (j : K) : ℕ := if j.1 = b then 1 else 0
  refine ⟨fun b s => ∑ i : Fin (d s), atBlock b (f ⟨s, i⟩), ?_, ?_, ?_⟩
  · intro b s no
    apply sum_eq_zero
    intro i _
    have hit : s ∈ seen (f ⟨s, i⟩).1 := (mem_filter.mp (edge ⟨s, i⟩)).2
    unfold atBlock
    split
    · rename_i h; exact (no (h ▸ hit)).elim
    · rfl
  · intro b
    calc
      _ = ∑ i : D, atBlock b (f i) := (Fintype.sum_sigma _).symm
      _ = ∑ j ∈ univ.image f, atBlock b j := (sum_image inj.injOn).symm
      _ ≤ ∑ j, atBlock b j := sum_le_sum_of_subset (subset_univ _)
      _ = k b := by
        rw [Fintype.sum_sigma, sum_eq_single b]
        · simp [atBlock]
        · intro j _ hj
          simp [atBlock, hj]
        · simp
  · intro s
    rw [sum_comm]
    simp [atBlock]

private theorem rational_cover (hp : ∀ s, 0 ≤ p s) (hc : ∀ b, 0 ≤ cost b)
    (budget : ∀ T, ∑ s ∈ T, p s ≤ ∑ b ∈ active seen T, cost b) :
    ∃ x, Feasible seen cost x ∧ ∀ s, ∑ b, x b s = p s := by
  obtain ⟨q, w, hq, hw⟩ := scale (Sum.elim p cost) (by
    rintro (s | b)
    · exact hp s
    · exact hc b)
  let d s := w (.inl s)
  let k b := w (.inr b)
  have hd (s) : (d s : ℚ) = q * p s := hw (.inl s)
  have hk (b) : (k b : ℚ) = q * cost b := hw (.inr b)
  have lifted (T) : ∑ s ∈ T, d s ≤ ∑ b ∈ active seen T, k b := by
    apply (Nat.cast_le (α := ℚ)).mp
    simp only [Nat.cast_sum, hd, hk, ← mul_sum]
    exact mul_le_mul_of_nonneg_left (budget T) hq.le
  obtain ⟨a, edge, cap, full⟩ := integer_cover seen d k lifted
  refine ⟨fun b s => a b s / q, ⟨fun _ _ => div_nonneg (Nat.cast_nonneg _) hq.le,
    fun b s miss => by simp [edge b s miss], ?_⟩, ?_⟩
  · intro b
    rw [← sum_div, div_le_iff₀ hq, mul_comm, ← hk, ← Nat.cast_sum]
    exact_mod_cast cap b
  · intro s
    rw [← sum_div, ← Nat.cast_sum, full, hd, mul_div_cancel_left₀ _ hq.ne']

/-- A target z bounds the payoff of *every* trigger iff there is a
fractional allocation with at most z positive residual margin. Think of
z as a dummy block available to all signals. -/
theorem upper_iff (hc : ∀ b, 0 ≤ cost b) (z : ℚ) :
    (∀ T, net seen p cost T ≤ z) ↔ ∃ x, Feasible seen cost x ∧ dual p x ≤ z := by
  constructor
  · intro upper
    have hz : 0 ≤ z := by simpa using upper ∅
    let N : Option B → Finset S := fun b => b.elim univ seen
    let k : Option B → ℚ := fun b => b.elim z cost
    let d (s : S) := max 0 (p s)
    have hk : ∀ b, 0 ≤ k b := by
      rintro (_ | b)
      · exact hz
      · exact hc b
    have budget (T : Finset S) : ∑ s ∈ T, d s ≤ ∑ b ∈ active N T, k b := by
      rcases T.eq_empty_or_nonempty with rfl | live
      · simp [active]
      have full : ∑ b ∈ active N T, k b = z + ∑ b ∈ active seen T, cost b := by
        rw [active, active, sum_filter, Fintype.sum_option, sum_filter]
        have hit : ∃ s ∈ T, s ∈ N none := live.imp fun s hs => ⟨hs, mem_univ s⟩
        rw [ite_eq_left hit]
        rfl
      let U := T.filter fun s => 0 ≤ p s
      have sub : active seen U ⊆ active seen T := by
        intro b hb
        obtain ⟨s, hs, hit⟩ := (mem_active _ _ _).mp hb
        exact (mem_active _ _ _).mpr ⟨s, (mem_filter.mp hs).1, hit⟩
      rw [full]
      calc
        _ = ∑ s ∈ U, p s := by
          unfold U
          rw [sum_filter]
          exact sum_congr rfl fun s _ => by simp [d, max_def]
        _ ≤ z + ∑ b ∈ active seen U, cost b := sub_le_iff_le_add.mp (upper U)
        _ ≤ _ := add_le_add le_rfl (sum_le_sum_of_subset_of_nonneg sub fun b _ _ => hc b)
    obtain ⟨y, hy, eq⟩ := rational_cover N d k (fun _ => le_max_left _ _) hk budget
    refine ⟨fun b => y (some b), ⟨fun b => hy.1 (some b), fun b => hy.2.1 (some b),
      fun b => hy.2.2 (some b)⟩, ?_⟩
    refine le_trans ?_ (hy.2.2 none)
    apply sum_le_sum
    intro s _
    refine max_le (hy.1 none s) (sub_le_iff_le_add.mpr ?_)
    rw [← Fintype.sum_option (fun b => y b s), eq]
    exact le_max_right _ _
  · rintro ⟨x, hx, h⟩ T
    exact (weak_duality seen p cost hx T).trans h

/-- Global optimality has an exact certificate of size blocks × signals. -/
theorem optimal_iff (hc : ∀ b, 0 ≤ cost b) (T : Finset S) :
    (∀ U, net seen p cost U ≤ net seen p cost T) ↔
      ∃ x, Feasible seen cost x ∧ dual p x = net seen p cost T := by
  rw [upper_iff seen p cost hc]
  exact ⟨fun ⟨x, hx, h⟩ => ⟨x, hx, le_antisymm h (weak_duality seen p cost hx T)⟩,
    fun ⟨x, hx, h⟩ => ⟨x, hx, h.le⟩⟩

theorem check_complete (hc : ∀ b, 0 ≤ cost b) (T : Finset S)
    (opt : ∀ U, net seen p cost U ≤ net seen p cost T) :
    ∃ x, check seen p cost T x = true := by
  simpa only [check, decide_eq_true_eq] using (optimal_iff seen p cost hc T).mp opt

end Rati.Bridge.Activation

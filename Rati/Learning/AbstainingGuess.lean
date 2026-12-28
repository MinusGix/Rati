/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Learning.DenseLabels

/-!
# Sharp answer probability under a uniform error budget

At a common limit the upper bound is attained by answering a
uniform guess only a fraction of the time. For infinitely many
dense labels one can spend the budget by naming a fixed label
with exactly that probability.
-/

noncomputable section
namespace Rati.Learning.Classification
open Function Set Filter Topology

variable {Θ E A : Type*} [Fintype E] {K : Channel Θ E ℝ} {f : Θ → A}
  {δ b : ℝ} {s : Finset A}

def Rule.thin {X : Type*} (C : Rule X A) (hb : b ∈ Icc (0 : ℝ) 1) : Rule X A where
  prob x a := b * C.prob x a
  nonneg x a := mul_nonneg hb.1 (C.nonneg x a)
  total x t := by
    rw [← Finset.mul_sum]
    exact (mul_le_of_le_one_right hb.1 (C.total x t)).trans hb.2

def lottery (E : Type*) (s : Finset A) (hb : b ∈ Icc (0 : ℝ) 1) : Procedure E A :=
  fun _ => (Rule.guess (fun _ => s)).thin hb

open Classical in
theorem lottery_response (p : ProbDist E ℝ) (s : Finset A) (hb : b ∈ Icc (0 : ℝ) 1)
    (n : ℕ) (a : A) :
    (lottery E s hb n).response p.prob a = if a ∈ s then b / s.card else 0 := by
  rw [Rule.response_eq]
  by_cases h : a ∈ s <;> simp [lottery,Rule.thin,Rule.guess,h,ProbDist.expect_const,div_eq_mul_inv]

theorem lottery_sum (p : ProbDist E ℝ) (s t : Finset A) (hb : b ∈ Icc (0 : ℝ) 1) (n : ℕ) :
    (∑ a ∈ t, (lottery E s hb n).response p.prob a) ≤ t.card * (b / s.card) := by
  classical
  rw [← nsmul_eq_mul,← Finset.sum_const]
  refine Finset.sum_le_sum fun a _ => ?_
  rw [lottery_response]
  split
  · exact le_rfl
  exact div_nonneg hb.1 (Nat.cast_nonneg _)

private theorem lottery_restrict (p : ProbDist E ℝ) (s t : Finset A)
    (hb : b ∈ Icc (0 : ℝ) 1) (n : ℕ) (u : Finset A)
    (h : ∀ a ∈ t, a ∈ s → a ∈ u) :
    (∑ a ∈ t, (lottery E s hb n).response p.prob a) ≤
      ∑ a ∈ u, (lottery E s hb n).response p.prob a := by
  classical
  rw [← Finset.sum_subset (show t ∩ s ⊆ t from Finset.inter_subset_left)
    (fun a ha hn => by
      rw [lottery_response,ite_eq_right (fun h' => hn (Finset.mem_inter.mpr ⟨ha,h'⟩))])]
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (fun a ha => h a (Finset.mem_inter.mp ha).1 (Finset.mem_inter.mp ha).2)
    fun a _ _ => Rule.response_nonneg _ _ a

theorem lottery_definite (p : ProbDist E ℝ) (hs : s.Nonempty)
    (hb : b ∈ Icc (0 : ℝ) 1) : definite (lottery E s hb) p = b := by
  have hp : (0 : ℝ) < s.card := Nat.cast_pos.mpr (Finset.card_pos.mpr hs)
  apply le_antisymm
  · apply definite_le
    intro n t
    exact (lottery_restrict p s t hb n s (fun _ _ h => h)).trans
      ((lottery_sum p s s hb n).trans_eq (mul_div_cancel₀ b hp.ne'))
  apply le_trans _ (le_definite _ _ 0 s)
  classical
  simp only [lottery_response]
  rw [Finset.sum_congr rfl (g := fun _ => b / s.card)
    (fun a ha => ite_eq_left ha),Finset.sum_const,nsmul_eq_mul,mul_div_cancel₀ _ hp.ne']

theorem lottery_reliable (hf : ∀ θ, f θ ∈ s) (hs : s.Nonempty)
    (hb : b ∈ Icc (0 : ℝ) 1) (hl : ((s.card : ℝ) - 1) * b ≤ s.card * δ) (n : ℕ) :
    Reliable K f (lottery E s hb n) δ := by
  classical
  intro θ t ht
  have hp := Finset.card_pos.mpr hs
  refine (lottery_restrict _ s t hb n (s.erase (f θ))
    (fun a ha h => Finset.mem_erase.mpr ⟨fun e => ht (e ▸ ha),h⟩)).trans
    ((lottery_sum _ _ _ _ _).trans ?_)
  rw [Finset.card_erase_of_mem (hf θ),Nat.cast_sub hp,Nat.cast_one,← mul_div_assoc]
  exact (div_le_iff₀' (Nat.cast_pos.mpr hp)).mpr hl

/-- Exact maximum definite-answer probability for reliable rules on
a finite dense menu. A data-independent rule attains it. -/
theorem DenseLabels.coverage (h : DenseLabels K f) (θ : Θ)
    (hs : ↑s = range f) (hm : 1 < s.card) :
    (∃ D : Procedure E A, (∀ n, Reliable K f (D n) δ) ∧ definite D (K θ) = b) ↔
      b ∈ Icc 0 (min 1 (s.card * δ / ((s.card : ℝ) - 1))) := by
  have hp : 0 < (s.card : ℝ) - 1 := sub_pos.mpr (by exact_mod_cast hm)
  have hn : s.Nonempty := Finset.card_pos.mp (lt_trans Nat.zero_lt_one hm)
  constructor
  · rintro ⟨D,hr,rfl⟩
    exact ⟨by simpa using le_definite D (K θ) 0 ∅,
      le_min (definite_le fun n => (D n).response_total _)
        (h.answer_bound θ hs.subset hm hr)⟩
  intro hb
  have hmem (u : Θ) : f u ∈ s := by
    change f u ∈ (s : Set A)
    rw [hs]
    exact mem_range_self _
  have hunit : b ∈ Icc (0 : ℝ) 1 := ⟨hb.1,hb.2.trans (min_le_left _ _)⟩
  exact ⟨lottery E s hunit,lottery_reliable hmem hn hunit
    ((le_div_iff₀' hp).mp (hb.2.trans (min_le_right _ _))),lottery_definite _ hn hunit⟩

theorem DenseLabels.infinite_coverage (h : DenseLabels K f) (θ : Θ)
    (hi : (range f).Infinite) (hd : δ ∈ Icc (0 : ℝ) 1) :
    (∃ D : Procedure E A, (∀ n, Reliable K f (D n) δ) ∧ definite D (K θ) = b) ↔
      b ∈ Icc 0 δ := by
  constructor
  · rintro ⟨D,hr,rfl⟩
    exact ⟨by simpa using le_definite D (K θ) 0 ∅,h.infinite_bound θ hi hr⟩
  intro hb
  have hu : b ∈ Icc (0 : ℝ) 1 := ⟨hb.1,hb.2.trans hd.2⟩
  have eq (p : ProbDist E ℝ) : definite (lottery E {f θ} hu) p = b :=
    lottery_definite _ (Finset.singleton_nonempty _) _
  refine ⟨_,fun n u s _ => ?_,eq (K θ)⟩
  exact (le_definite _ _ _ s).trans ((eq (K u)).le.trans hb.2)

end Rati.Learning.Classification

/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.EffectiveSpreadQuery

/-!
# Choosing a spread order by finite questions

At a fixed resolution, take the union of the questions witnessing one
gap per cell for a given tape. A countable subcover lets the reader
choose such a neighborhood locally on each tape. The two chosen
neighborhoods suffice to fix an expression whose value at the actual
prices is exactly a full sale or a purchase.
-/

namespace Rati.LogicalInduction.Universal.Effective.Spread.Query

open Adaptive

variable {ι κ Φ World : Type*} {W : WorldStream World} {eval : World → Φ → ℚ}
  {f : ι → ℚ → Bool} {g : κ → ℚ → Bool} {A : Set (ι → Bool)} {B : Set (κ → Bool)}
  {claim : ℕ → Φ}

/-- Every permitted tape has a finite neighborhood whose prices leave
a gap in every cell of the chosen mesh. -/
theorem neighborhood (no : ¬ Room f A) {N : ℕ} (pos : 0 < N) (v : A) :
    ∃ S : Finset ι, MeshGaps (Reader.answers f ⁻¹' {w | Reader.Match S w v}) (1 / N) N := by
  classical
  have holes (i : Fin N) :
      ¬ Reader.Center f (i.val * (1 / N)) (↑(i.val + 1) * (1 / N)) v := by
    obtain ⟨lo, inc, hi⟩ := mesh_cell pos i.isLt
    exact fun yes => no ⟨_, _, lo, inc, hi, v, v.property, yes⟩
  unfold Reader.Center at holes
  push Not at holes
  choose ask l u lo width hi miss using holes
  refine ⟨Finset.univ.biUnion ask, fun i lt => ?_⟩
  let j : Fin N := ⟨i, lt⟩
  refine ⟨l j, u j, lo j, width j, hi j, fun d left right mem => miss j d left right ?_⟩
  exact fun a ha => mem a (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, ha⟩)

/-- The two tapes read on date `n` in market `P`. -/
def tapes (f : ι → ℚ → Bool) (g : κ → ℚ → Bool) (claim : ℕ → Φ)
    (P : Market (Option Φ) ℚ) (n : ℕ) : (ι → Bool) × (κ → Bool) :=
  (Reader.answers f (P n none), Reader.answers g (P n (some (claim n))))

/-- A choice of spread quantity at a particular date and stage. The two
copies in `exact` let the same quantity fill both roles in the team bound. -/
structure Decision (f : ι → ℚ → Bool) (g : κ → ℚ → Bool)
    (A : Set (ι → Bool)) (B : Set (κ → Bool)) (claim : ℕ → Φ) (n k : ℕ) where
  size : (ι → Bool) × (κ → Bool) → ExpressibleFeature (Option Φ) ℚ
  rank : ∀ z, (size z).rank ≤ n
  local_choice : ∀ a ∈ A, ∀ b ∈ B, ∃ S : Finset ι, ∃ T : Finset κ,
    ∀ x ∈ A, ∀ y ∈ B, Reader.Match S x a → Reader.Match T y b → size (x,y) = size (a,b)
  exact : ∀ P, Reader.UnitPrices P →
    let z := (size (tapes f g claim P n)).eval P
    Match k (priceGap claim P n) z z

theorem matched {σ τ : Type*} {p : ℚ → σ} {q : ℚ → τ}
    {S : Set σ} {T : Set τ} {n k : ℕ}
    (z : Threshold.Decision claim p q S T n k (Signal.limit k / 2) (Signal.limit k))
    {P : Market (Option Φ) ℚ} (prices : Reader.UnitPrices P)
    (left : p (P n none) ∈ S) (right : q (P n (some (claim n))) ∈ T) :
    Match k (priceGap claim P n) (z.feature.eval P) (z.feature.eval P) := by
  have diff : -((k : ℚ) + 1) ≠ (1 : ℚ) := by linarith [Nat.cast_nonneg (α := ℚ) k]
  refine ⟨z.bounds P prices, z.bounds P prices, fun neg => ?_, ?_⟩
  · rw [z.sell P prices (neg.le.trans (half_pos (Moving.Gate.limit_unit k).1).le)]
    exact ⟨neg_nonpos.mpr (by positivity), neg_nonpos.mpr (by positivity)⟩
  rcases z.precise P prices left right with sell | buy
  · exact .inl ⟨le_of_not_gt fun lt => diff (sell.symm.trans (z.buy P prices lt.le)), .inl sell⟩
  exact .inr ⟨le_of_not_gt fun lt => diff ((z.sell P prices lt.le).symm.trans buy), buy, buy⟩

theorem decision (claim : ℕ → Φ) (subA : Dialogue.truthful f ⊆ A)
    (subB : Dialogue.truthful g ⊆ B) (coverA : Dialogue.CountableSubcover A)
    (coverB : Dialogue.CountableSubcover B) (noA : ¬ Room f A) (noB : ¬ Room g B)
    (n k : ℕ) : Nonempty (Decision f g A B claim n k) := by
  have width := half_lt_self (Moving.Gate.limit_unit k).1
  obtain ⟨N, pos, small⟩ := resolution (div_pos (sub_pos.mpr width) (by norm_num : (0 : ℚ) < 8))
  choose ask gaps using neighborhood noA pos
  choose ask' gaps' using neighborhood noB pos
  obtain ⟨a, first⟩ := coverA.choose ask
  obtain ⟨b, second⟩ := coverB.choose ask'
  let order (x : A) (y : B) :=
    Classical.choice (Threshold.decision_of_gaps claim pos (gaps x) (gaps' y) n k width small)
  refine ⟨⟨fun z => (order (a z.1) (b z.2)).feature, fun _ => (order _ _).rank,
    fun x hx y hy => ?_, fun P prices => ?_⟩⟩
  · obtain ⟨S, sa⟩ := (first x hx).2
    obtain ⟨T, sb⟩ := (second y hy).2
    refine ⟨S, T, fun u hu v hv au bv => ?_⟩
    exact congrArg₂ (fun i j => (order i j).feature) (sa _ hu au) (sb _ hv bv)
  have l := subA (Dialogue.truthful_mem (prices n none).1 (prices n none).2)
  have r := subB (Dialogue.truthful_mem (prices n (some (claim n))).1
    (prices n (some (claim n))).2)
  exact matched (order _ _) prices (first _ l).1 (second _ r).1

end Rati.LogicalInduction.Universal.Effective.Spread.Query

/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityFlagLift
import Rati.Condensation.ParityFlagCover

/-!
# Four reports suffice even for a tie

The strengthened table condition only concerns the original four by
four grid. Equality in the untouched singleton forces the joint law
needed to put all deleted reports back.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks
open Real Set Priority TwoReader

open Weak

/-- The strict checker boundary. A table that spends at most the pin
score with a frequent label has to be a pinned priority partition.
Below the crossing no such table can exist. -/
def TiesOnFour (n : Noise) : Prop :=
  ∀ {I J : Type} [Fintype I] [Fintype J] (x : Axis I) (y : Axis J) (s : I × J → Fin 16),
    Fintype.card I ≤ 4 → Fintype.card J ≤ 4 → Axis.cost n x y s ≤ pinScore n →
    Frequent n (Axis.table n x y) s → star.p ≤ n.p ∧ PinnedTable n x y s

namespace TiesOnFour

variable {n : Noise} {I J S : Type} [Fintype I] [Fintype J]
    {x : Axis I} {y : Axis J} {s : I × J → S}

theorem of_low (low : binEntropy n.p ≤ log 2 / 2) : TiesOnFour n := by
  intro I J _ _ x y s _ _ cheap freq
  obtain ⟨U,V,_,_,μ,ν,t,le,mass,_⟩ := Axis.to_masks n x y s
  exact (no_frequent_low (law n μ ν).push_id low (le.trans cheap)
    (freq.same (Law.SameLaw.symm mass))).elim

/-- The sharp rate on a square extends the low-noise converse
and all its equality cases past the half-bit budget. -/
theorem of_small (low : n.p ≤ 0.115) : TiesOnFour n := by
  rintro I J _ _ x y s _ _ cheap ⟨z,pos,freq⟩
  exact (low.not_gt (GainWindow.table (by linarith) cheap pos freq).2).elim

/-- The same classification through 0.157. Lean verifies a cover
of the two flag probabilities for every possible table. -/
theorem of_cover (low : n.p ≤ 0.157) : TiesOnFour n := by
  rcases le_total n.p 0.115 with small|lo
  · exact of_small small
  intro I J _ _ x y s _ _ cheap freq
  exact (FlagBound.Check.low_cover.exclude ⟨lo,low⟩ (by linarith)
    (by constructor <;> linarith) cheap freq).elim

theorem of_high (high : 3 / 10 ≤ n.p) : TiesOnFour n := by
  intro I J _ _ x y s _ _ cheap _
  have h : High n := by unfold High corr; linarith
  exact ⟨by linarith only [star.hp.2,high],(h.classify cheap).form⟩

private def Covered (n : Noise) (x : Axis I) (y : Axis J) (s : I × J → S) : Prop :=
  Axis.cost n x y s ≤ pinScore n → Frequent n (Axis.table n x y) s →
    star.p ≤ n.p ∧ AtPin n x y s

private theorem small (h : TiesOnFour n) (a : Fintype.card I ≤ 4) (b : Fintype.card J ≤ 4) :
    Covered n x y s := by
  classical
  intro cheap freq
  have size : Fintype.card (Set.range s) ≤ Fintype.card (Fin 16) := by
    apply (Fintype.card_range_le s).trans
    rw [Fintype.card_prod,Fintype.card_fin]
    exact Nat.mul_le_mul a b
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le size
  let t := f ∘ Set.rangeFactorization s
  have same (i j) : s i = s j ↔ t i = t j := by
    symm
    exact f.injective.eq_iff.trans Subtype.ext_iff
  obtain ⟨high,form⟩ := h x y t a b ((cost_congr same).symm.trans_le cheap) (freq.rename same)
  exact ⟨high,(form.transfer (fun i j => (same i j).symm)).tight (pinScore_pinned n high)⟩

private theorem lift (step : ∀ {K : Type} [Fintype K] (z : Axis K) (t : K × J → S),
    Fintype.card K ≤ 4 → Covered n z y t) : Covered n x y s := by
  intro cheap freq
  obtain ⟨K,_,z,t,k,le,col,agree⟩ := Axis.reduce_rows n x y s
  have tight : (Axis.table n z y).given t Prod.snd = pinScore n := by
    by_cases common : Frequent n (Axis.table n z y) t
    · exact (step z t k (le.trans cheap) common).2.second
    exact (Axis.saturate_of_infrequent common (le.trans cheap)).2
  have bound := cheap
  rw [Axis.cost,max_le_iff,max_le_iff] at bound
  have same : ColumnLaw n x y s z t := agree (col.antisymm (bound.1.2.trans_eq tight.symm))
  obtain ⟨hi,pin⟩ := step z t k (le.trans cheap) (freq.same same.labels)
  exact ⟨hi,same.lift (pinScore_pinned n hi) cheap pin.form⟩

private theorem turn (a : Covered n y x (s ∘ Prod.swap)) : Covered n x y s := by
  intro cheap freq
  have h : (Axis.table n y x).SameLaw (s ∘ Prod.swap) (Axis.table n x y) s :=
    (Axis.swap n y x).mass s
  obtain ⟨hi,pin⟩ := a ((Axis.cost_swap n y x s).trans_le cheap) (freq.same h.symm)
  exact ⟨hi,pin.swap⟩

/-- No restriction on report or label cardinalities remains. -/
theorem classify (h : TiesOnFour n) (cheap : Axis.cost n x y s ≤ pinScore n)
    (freq : Frequent n (Axis.table n x y) s) : star.p ≤ n.p ∧ AtPin n x y s := by
  refine lift (fun {_} _ z t a => turn (lift (fun {_} _ w r b => ?_))) cheap freq
  exact small h b a

theorem value (h : TiesOnFour n) : optimum n = pinScore n := by
  apply (pinScore_table_iff n).mpr
  rintro I J _ _ x y s a b ⟨l,p,q⟩
  by_contra! lt
  have freq : Frequent n (Axis.table n x y) s := ⟨l,p,q.le⟩
  obtain ⟨hi,form⟩ := h x y s a b lt.le freq
  exact lt.ne (form.tight (pinScore_pinned n hi)).cost

end TiesOnFour

section
variable {n : Noise} {I J S : Type} [Fintype I] [Fintype J]
    {x : Axis I} {y : Axis J} {s : I × J → S}

/-- Only the pattern of repeated labels matters here. The reader
tests are arbitrary and need not be aligned in advance. -/
def LocalTable (s : I × J → S) : Prop :=
  ∃ (u : I → Bool) (v : J → Bool), ∀ a b, s a = s b ↔ Local.flags u v a = Local.flags u v b

theorem LocalTable.pinned (shape : LocalTable s) (cheap : Axis.cost n x y s ≤ pinScore n) :
    star.p ≤ n.p ∧ InOrder n x y s := by
  obtain ⟨u,v,same⟩ := shape
  have hi : star.p ≤ n.p := by
    by_contra! lo
    rw [cost_congr same,Local.axis_eq,pinScore_before n lo.le] at cheap
    exact (Local.before n lo (Local.rate_mem _ _ _) (Local.rate_mem _ _ _)
      (Local.rate_mem _ _ _) (Local.rate_mem _ _ _)).not_ge cheap
  exact ⟨hi,in_order_of_flags (pinScore_pinned n hi) cheap u v same⟩

/-- To classify the cheap frequent tables it suffices to recognize
the shape. Lean determines the noise range and all four rates. -/
def FlagsOnFour (n : Noise) : Prop :=
  ∀ {I J : Type} [Fintype I] [Fintype J] (x : Axis I) (y : Axis J) (s : I × J → Fin 16),
    Fintype.card I ≤ 4 → Fintype.card J ≤ 4 → Axis.cost n x y s ≤ pinScore n →
    Frequent n (Axis.table n x y) s → LocalTable s ∨ LocalTable (s ∘ Prod.swap)

theorem tiesOnFour_iff : TiesOnFour n ↔ FlagsOnFour n := by
  constructor
  · intro h I J _ _ x y s a b cheap freq
    rcases (h x y s a b cheap freq).2 with ⟨u,v,_,e⟩|⟨u,v,_,e⟩
    · exact Or.inl ⟨u,v,e⟩
    exact Or.inr ⟨u,v,e⟩
  intro h I J _ _ x y s a b cheap freq
  rcases h x y s a b cheap freq with l|r
  · obtain ⟨hi,ord⟩ := l.pinned cheap
    exact ⟨hi,Or.inl ord⟩
  obtain ⟨hi,ord⟩ := r.pinned ((Axis.cost_swap n y x s).trans_le cheap)
  exact ⟨hi,Or.inr ord⟩

/-- Value alone needs only non-strict comparisons on the shorter window. -/
theorem pinScore_window_iff :
    (∀ n : Noise, optimum n = pinScore n) ↔
    ∀ n : Noise, 0.157 < n.p → n.p < 3 / 10 → PinnedTableBound n (pinScore n) := by
  refine ⟨fun all n _ _ => (pinScore_table_iff n).mp (all n),?_⟩
  intro cover n
  rcases le_or_gt n.p 0.157 with lo|a
  · exact TiesOnFour.value (TiesOnFour.of_cover lo)
  rcases lt_or_ge n.p (3 / 10) with b|hi
  · exact (pinScore_table_iff n).mpr (cover n a b)
  exact TiesOnFour.value (TiesOnFour.of_high hi)

/-- The middle label condition used to prove all equality cases.
`Masks.middleFlags` in ParitySolution supplies the proof. -/
def MiddleFlags := ∀ n : Noise, 0.157 < n.p → n.p < 3 / 10 → FlagsOnFour n

theorem MiddleFlags.all (check : MiddleFlags) (n : Noise) : TiesOnFour n := by
  rcases le_or_gt n.p 0.157 with lo|a
  · exact TiesOnFour.of_cover lo
  rcases lt_or_ge n.p (3 / 10) with b|hi
  · exact tiesOnFour_iff.mpr (check n a b)
  exact TiesOnFour.of_high hi

end

end Rati.Condensation.NoisyParity.Masks

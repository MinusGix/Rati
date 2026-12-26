/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityEquality

/-!
# Hardest noise and fixed finite masks

The sharp threshold gives the largest unrestricted value. Above it,
even fixing just one law limits the noise levels at which optimality is
possible. The two rates are injective along the decreasing branch.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks
open Real Set Priority TwoReader

open Weak

variable {n m : Noise}

/-- The unique candidate for the hardest noise follows just from
attainability. Only equality at the crossing needs a lower bound. -/
theorem optimum_peak (n : Noise) :
    optimum n ≤ binEntropy star.p / 2 ∧
      (optimum n = binEntropy star.p / 2 ↔ n.p = star.p ∧ PinnedTableBound n (pinScore n)) := by
  have l := optimum_le_pinScore n
  obtain ⟨le,eq⟩ := pinScore_peak n
  refine ⟨l.trans le,?_⟩
  rw [← pinScore_table_iff,← eq]
  constructor
  · intro h
    exact ⟨le.antisymm (h.ge.trans l),l.antisymm (le.trans h.ge)⟩
  exact fun a => a.2.trans a.1

/-- The threshold check by itself suffices for the global peak.
The moving-score checks beyond the threshold are unnecessary here. -/
theorem peak_of_four (check : FourReportBound) (n : Noise) :
    optimum n = binEntropy star.p / 2 ↔ n.p = star.p := by
  refine ⟨fun h => ((optimum_peak n).2.mp h).1,fun eq => ?_⟩
  rw [(optimum_eq_iff n check).mpr eq.le,target_eq n (eq.le.trans star.hp.2),eq]

theorem optimum_falls (lo : star.p ≤ n.p) (up : n.p < m.p)
    (check : PinnedTableBound n (pinScore n)) : optimum m < optimum n := by
  rw [(pinScore_table_iff n).mpr check]
  exact (optimum_le_pinScore m).trans_lt (pinScore_falls lo up)

variable {U : Type} [Fintype U] {μ : Law U}

/-- The other law and the priority order may be chosen after seeing
the noise level. The first law is fixed. -/
def CanPartner (n : Noise) (μ : Law U) : Prop :=
  ∃ (V : Type) (_ : Fintype V) (ν : Law V), Attains n μ ν

theorem TiesOnFour.partner_iff (h : TiesOnFour n) (hi : star.p < n.p) :
    CanPartner n μ ↔ HasEvent μ (firstMark n (pinScore n)) ∨
      HasEvent μ (secondMark n (pinScore n)) := by
  constructor
  · rintro ⟨_,_,ν,att⟩
    rcases (h.mask_iff.mp att).resolve_left hi.not_ge with ⟨a,_⟩|⟨_,b⟩
    · exact Or.inl a
    exact Or.inr b
  obtain ⟨q,lt,r⟩ := (pinScore_pinned n hi.le).biases
  rintro (a|b)
  · let ν := coin _ (q.trans lt) r
    exact ⟨_,_,ν,h.mask_iff.mpr (Or.inr (Or.inl ⟨a,id,by simp [Law.mass,ν,coin]⟩))⟩
  let ν := coin _ q (lt.trans r)
  exact ⟨_,_,ν,h.mask_iff.mpr (Or.inr (Or.inr ⟨⟨id,by simp [Law.mass,ν,coin]⟩,b⟩))⟩

/-- Above the crossing the rates lie strictly below the second mark
at the crossing. Count distinct probabilities, ignoring multiplicity. -/
def smallEvents (μ : Law U) : Set ℝ :=
  {x | HasEvent μ x ∧ x ∈ Ioo 0 star.r}

theorem smallEvents_finite (μ : Law U) : (smallEvents μ).Finite := by
  classical
  exact (finite_range fun u : U → Bool => μ.mass u true).subset fun _ h => h.1

private theorem count_by_mark {s : Set Noise} (μ : Law U) (f : Noise → ℝ)
    (down : ∀ {n m : Noise}, star.p ≤ n.p → n.p < m.p → f m < f n)
    (above : ∀ n ∈ s, star.p < n.p) :
    let a := {n ∈ s | f n ∈ smallEvents μ}
    a.Finite ∧ a.ncard ≤ (smallEvents μ).ncard := by
  let a := {n ∈ s | f n ∈ smallEvents μ}
  have inj : InjOn f a := by
    intro n hn m hm eq
    rcases lt_trichotomy n.p m.p with h|h|h
    · exact ((down (above n hn.1).le h).ne eq.symm).elim
    · cases n; cases m; congr
    exact ((down (above m hm.1).le h).ne eq).elim
  have fin := smallEvents_finite μ
  have img : f '' a ⊆ smallEvents μ := image_subset_iff.mpr fun _ h => h.2
  exact ⟨(fin.subset img).of_finite_image inj,ncard_le_ncard_of_injOn f (fun _ h => h.2) inj fin⟩

/-- In any range where the table condition holds, fixing just one
mask law leaves at most two noise levels per small event probability. -/
theorem finite_partners (μ : Law U) {s : Set Noise}
    (above : ∀ n ∈ s, star.p < n.p) (checked : ∀ n ∈ s, TiesOnFour n) :
    {n ∈ s | CanPartner n μ}.Finite ∧
      {n ∈ s | CanPartner n μ}.ncard ≤ 2 * (smallEvents μ).ncard := by
  let q := fun n : Noise => firstMark n (pinScore n)
  let r := fun n : Noise => secondMark n (pinScore n)
  have a := count_by_mark μ q (fun h l => (marks_fall h l).1) above
  have b := count_by_mark μ r (fun h l => (marks_fall h l).2) above
  have sub : {n ∈ s | CanPartner n μ} ⊆
      {n ∈ s | q n ∈ smallEvents μ} ∪ {n ∈ s | r n ∈ smallEvents μ} := by
    rintro n ⟨mem,hit⟩
    have hi := above n mem
    have top : r n < star.r :=
      (marks_fall (n := crossingNoise) le_rfl hi).2.trans_eq crossing_marks.2
    obtain ⟨pos,lt,_⟩ := (pinScore_pinned n hi.le).biases
    have test : TiesOnFour n := checked n mem
    rcases (test.partner_iff hi).mp hit with l|l
    · exact Or.inl ⟨mem,l,pos,lt.trans top⟩
    exact Or.inr ⟨mem,l,pos.trans lt,top⟩
  have finite := a.1.union b.1
  refine ⟨finite.subset sub,(ncard_le_ncard sub finite).trans ((ncard_union_le _ _).trans ?_)⟩
  rw [two_mul]
  exact add_le_add a.2 b.2

theorem MiddleFlags.finite_partners (check : MiddleFlags) (μ : Law U) :
    {n : Noise | star.p < n.p ∧ CanPartner n μ}.Finite ∧
      {n : Noise | star.p < n.p ∧ CanPartner n μ}.ncard ≤ 2 * (smallEvents μ).ncard :=
  Masks.finite_partners μ (s := {n : Noise | star.p < n.p}) (fun _ h => h)
    (fun n _ => check.all n)

/-- The same finiteness result near independence is unconditional. -/
theorem high_finite_partners (μ : Law U) :
    {n : Noise | 3 / 10 ≤ n.p ∧ CanPartner n μ}.Finite ∧
      {n : Noise | 3 / 10 ≤ n.p ∧ CanPartner n μ}.ncard ≤ 2 * (smallEvents μ).ncard :=
  finite_partners μ (s := {n : Noise | 3 / 10 ≤ n.p})
    (fun _ h => lt_of_lt_of_le (by linarith only [star.hp.2]) h)
    (fun _ h => TiesOnFour.of_high h)

end Rati.Condensation.NoisyParity.Masks

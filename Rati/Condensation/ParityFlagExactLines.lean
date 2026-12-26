/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityFlagExactArea

/-!
# Recovering the labels along every line

Tightness of the axis bound gives an exact identity in every row.
An unmarked row can encode only silence versus announcement. At a
full row the budget reduces to the entropy of its assigned fraction.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Weak.FlagBound
open Real Set Rati.Learning

namespace Marked

open Cells

variable {n : Noise} {I J S : Type} [Fintype I] [Fintype J] {θ c : ℝ}
    (F : Marked n I J S θ c)

variable {τ δ K : ℝ} {A B : Side}

def due (K τ δ : ℝ) (A B : Side) (i : I) :=
  mark F.E θ i * A.lower +
    mark F.E θ i * (F.y * (τ * F.share i + 2 * δ * (F.share i * (1 - F.share i)))) +
    (F.E.cond i).expect (fun j => paid F.E θ K A B (i,j))

/-- The marked price agrees with the credit for a completely full
row. For a tight axis, the remaining row entropy is pinned down. -/
structure Tight (K τ δ : ℝ) (A B : Side) : Prop where
  threshold : θ ∈ Icc n.p (1 - n.p)
  quiet : QuietSide n.p θ K F.y A B
  rate : 0 < A.rate
  price : A.lower = n.p * A.off + (1 - n.p) * A.on
  exact_row (i : I) : F.due K τ δ A B i =
    negMulLog (1 - F.E.freq i) + A.rate * (F.T.cond i).H (F.T.label i)

theorem tight [Finite S] (ht : θ ∈ Icc n.p (1 - n.p)) (hc : c ∈ Icc (1 / 2 : ℝ) 1)
    (hd : 0 ≤ δ) (quiet : QuietSide n.p θ K F.y A B) (h : Rebate n.p θ c F.y τ δ A)
    (pos : 0 < A.rate) (price : A.lower = n.p * A.off + (1 - n.p) * A.on)
    (zero : F.gap K τ δ A B ≤ 0) : F.Tight K τ δ A B := by
  refine ⟨ht,quiet,pos,price,fun i => expect_tight F.T.x.marginal.p
    (f := F.due K τ δ A B) (F.row ht hc hd quiet h) ?_ (F.T.x.marginal.pos i)⟩
  rw [gap,F.T.given_eq,RareEvent.mean_row] at zero
  unfold due
  simp only [ProbDist.expect_add,ProbDist.expect_mul_const,ProbDist.expect_const_mul]
  rw [← F.restrict_mean]
  simp only [ProbDist.expect_add,ProbDist.expect_const_mul,
    show F.T.x.marginal.p.expect (mark F.E θ) = F.x from rfl]
  unfold billed spread RareEvent.rowEntropy at zero
  rw [show F.E.x = F.T.x from rfl] at zero
  linarith only [zero]

theorem silent_line (q : F.Tight K τ δ A B) (i : I) (hi : F.E.freq i < θ) :
    (F.T.cond i).H (F.T.label i) ≤ binEntropy (F.E.freq i) := by
  have a := q.exact_row i
  rw [due,mark,ite_eq_right (not_le.mpr hi),zero_mul,zero_mul,zero_add,zero_add] at a
  have b := QuietSide.credit_bound F.E i hi
    ⟨n.pos.le.trans q.threshold.1,by linarith only [q.threshold.2,n.pos]⟩ q.quiet
  rw [payment] at b
  apply le_of_mul_le_mul_left _ q.rate
  linarith only [a,b]

theorem full_line (q : F.Tight K τ δ A B) (i : I) (hi : θ ≤ F.E.freq i)
    (one : F.E.freq i = 1) :
    A.rate * (F.T.cond i).H (F.T.label i) =
      F.y * (τ * F.share i + 2 * δ * (F.share i * (1 - F.share i))) := by
  obtain ⟨u,hu,v,hv,e,h⟩ := split_credit F.E i A
  have off : u = n.p := by linarith only [hu.2,hv.2,e,one]
  have on : v = 1-n.p := by linarith only [e,one,off]
  rw [off,on,← q.price] at h
  have a := q.exact_row i
  simp only [due,mark,paid,hi,↓reduceIte,one_mul,ProbDist.expect,mul_neg,Finset.sum_neg_distrib]
    at a h
  rw [one,sub_self,negMulLog_zero] at a
  linarith only [a,h]

def Exact := ∀ i j, F.E.d (i, j) = if F.active i j then 1 else 0

theorem quiet_partition (q : F.Tight K τ δ A B) (e : F.Exact)
    (i : I) (hi : F.E.freq i < θ) (j l : J) :
    F.T.label i j = F.T.label i l ↔ F.swap.flag j = F.swap.flag l := by
  have eq (k : J) : F.T.label i k = F.T.z ↔ F.swap.flag k = false := by
    have h := e i k
    have no : F.flag i = false := Bool.eq_false_iff.mpr
      ((F.flag_true _).not.mpr (not_le.mpr hi))
    rw [active,no,Bool.false_or] at h
    unfold Labeling.label
    by_cases r : F.T.s (i,k) = F.T.z <;> cases d : F.swap.flag k <;>
      simp [E,Labeling.E,RareEvent.away,r,d] at h ⊢
  have f : Function.FactorsThrough F.swap.flag (F.T.label i) := by
    intro a b same
    have h : F.swap.flag a = false ↔ F.swap.flag b = false := by rw [← eq,← eq,same]
    cases ha : F.swap.flag a <;> cases hb : F.swap.flag b <;> simp [ha,hb] at h ⊢
  have r : (F.T.cond i).mass F.swap.flag true = F.E.freq i := by
    rw [Law.mass,RareEvent.freq,ProbDist.expect]
    apply Finset.sum_congr rfl
    intro k _
    rw [e,active,show F.flag i = false from Bool.eq_false_iff.mpr
      ((F.flag_true _).not.mpr (not_le.mpr hi)),Bool.false_or]
    cases F.swap.flag k <;> simp [Labeling.cond]
  have b := F.silent_line q i hi
  rw [← r,← Law.H_binary] at b
  have g := ((F.T.cond i).H_eq_iff f).mp (((F.T.cond i).H_mono f).antisymm b)
  exact ⟨fun a => f a,fun a => g a⟩

theorem share_eq (i : I) {r : ℝ} (h : ∀ j, θ ≤ F.E.swap.freq j → F.asks i j = r) :
    F.share i = r := by
  rw [share,← F.swap.restrict.expect_const r]
  apply Finset.sum_congr rfl
  intro j _
  by_cases b : θ ≤ F.E.swap.freq j
  · rw [h j b]
  change _ * mark F.E.swap θ j / F.y * _ = _ * mark F.E.swap θ j / F.y * _
  simp [mark,b]

theorem first (q : F.Tight K τ δ A B) (e : F.Exact) (bill : F.billed = 0)
    (miss : F.missed = 0) (i : I) (j l : J) :
    F.T.label i j = F.T.label i l ↔ F.active i j = F.active i l := by
  rcases le_or_gt θ (F.E.freq i) with hi|hi
  · have share := F.share_eq i (r := 0) (fun _ a => (F.together bill miss hi a).1)
    have a := F.full_line q i hi (F.full e i hi)
    rw [share] at a
    have z : (F.T.cond i).H (F.T.label i) = 0 :=
      (mul_eq_zero.mp (a.trans (by ring))).resolve_left q.rate.ne'
    have f : Function.FactorsThrough (fun _ => true) (F.T.label i) := fun _ _ _ => rfl
    have g := ((F.T.cond i).H_eq_iff f).mp (by rw [Law.H_const,z])
    simp [active,(F.flag_true i).mpr hi,show F.T.label i j = F.T.label i l from g rfl]
  have no : F.flag i = false := Bool.eq_false_iff.mpr
    ((F.flag_true _).not.mpr (not_le.mpr hi))
  simpa only [active,no,Bool.false_or] using F.quiet_partition q e i hi j l

theorem second (q : F.Tight K τ δ A B) (e : F.Exact)
    (fee : F.y * τ = A.rate * binEntropy (2 * (1 - n.p) * F.y))
    (bound : c < 1 - 2 * (1 - n.p) * F.y) (hc : 1 / 2 ≤ c)
    (all : ∀ i j, θ ≤ F.E.freq i → θ ≤ F.E.swap.freq j → F.asks i j = 1)
    (i : I) (j l : J) : F.T.label i j = F.T.label i l ↔ F.swap.flag j = F.swap.flag l := by
  rcases le_or_gt θ (F.E.freq i) with hi|hi
  · have share := F.share_eq i (r := 1) (fun k a => all i k hi a)
    have a := F.full_line q i hi (F.full e i hi)
    rw [share] at a
    have cost : (F.T.cond i).H (F.T.label i) = binEntropy (2 * (1-n.p) * F.y) := by
      apply mul_left_cancel₀ q.rate.ne'
      linarith only [a,fee]
    have m : (F.T.cond i).mass F.swap.flag true = 2 * (1-n.p) * F.y := by
      have eq := F.mass i
      rw [share,mul_one] at eq
      rw [← eq,Law.mass,ProbDist.expect]
      apply Finset.sum_congr rfl
      intro k _
      have b : F.swap.flag k = true ↔ θ ≤ F.E.swap.freq k := F.swap.flag_true k
      by_cases r : θ ≤ F.E.swap.freq k
      · simp [mark,b,r,all _ _ hi r,Labeling.cond]
      simp [mark,b,r]
    refine paid_partition_of_lt (F.T.cond i) (F.T.label i) F.swap.flag
      (by rw [m]; linarith only [hc,bound]) ?_ (by rw [cost,m]) j l
    intro k hk
    rw [m]
    exact (((F.asks_one _ _).mp (all i k hi ((F.swap.flag_true k).mp hk))).2).trans_lt bound
  exact F.quiet_partition q e i hi j l

end Marked

end Rati.Condensation.NoisyParity.Masks.Weak.FlagBound

/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.IsolatedLabel
import Rati.Condensation.TwoReaderOpening
import Rati.Condensation.ParityBinaryMessageCosts
import Rati.Condensation.ParityInteractiveCopiesMinimum

/-!
# The first question in an optimal conversation on equal binary laws
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Interactive.Copies
open Real Set Priority Priority.Diagonal TwoReader

open Parallel Function

variable {n : Noise} {μ : Law Bool} {i : Binary.Report} {u : Binary.Report → Bool}

theorem face (e : Weak.HasEvent μ (rate n)) :
    min (μ.p true) (μ.p false) = rate n := by
  obtain ⟨f,h⟩ := e
  exact (((atom μ f).2.1 (h.trans_le (rate_mem n).2.le)).resolve_left
    (h.trans_gt (rate_mem n).1).ne').symm.trans h

theorem face_unique {a b : Bool} (h : μ.p a = rate n) (k : μ.p b = rate n) : a = b := by
  have c : μ.p true + μ.p false = 1 := by simpa using μ.p.sum_eq_one
  cases a <;> cases b <;> first | rfl | linarith only [c,h,k,(rate_mem n).2]

theorem weight (μ : Law Bool) (i : Binary.Report) :
    (Axis.ofMask μ).marginal.p i = μ.p i.2 / 2 := by
  change (coin (1/2) (by norm_num) (by norm_num)).p i.1 * μ.p i.2 = _
  cases i.1 <;> norm_num [coin] <;> ring

/-- The opening mark uses the entire small face on exactly one bit.
Positivity rules out hiding even one more report under its label. -/
theorem singleton (e : Weak.HasEvent μ (rate n)) (w : width (Axis.ofMask μ) u ≤ rate n)
    (a : 0 < width (Axis.ofMask μ) u) :
    ∃ i, μ.p i.2 = rate n ∧ u = Binary.event i := by
  rw [width_eq] at a w
  let x := (Axis.ofMask μ).marginal
  obtain ⟨i,h⟩ := (x.mass_pos_iff u true).mp (by linarith only [a])
  have l : rate n ≤ μ.p i.2 := by
    rw [← face e]
    cases i.2 <;> [exact min_le_right _ _;exact min_le_left _ _]
  change 2 * x.mass u true ≤ _ at w
  rw [← h] at w
  have r : x.p i = μ.p i.2 / 2 := weight μ i
  refine ⟨i,by linarith only [l,w,r,x.atom_le_mass u i],?_⟩
  have f := (x.isolated_iff u i).mp (by linarith only [l,w,r])
  funext j
  by_cases b : j = i
  · simp [Binary.event,b,h]
  simp [Binary.event,b,show u j = false from Bool.eq_false_iff.mpr (fun k =>
    b (f j (k.trans h.symm)))]

theorem affordable (k : width (Axis.ofMask μ) u ≤ 1)
    (h : charge n (Axis.ofMask μ) (Axis.ofMask μ) u ≤ value n) :
    width (Axis.ofMask μ) u ≤ rate n := by
  rw [charge_flag] at h
  have g := (Local.single_floor n (Local.rate_mem _ _ _).1 (Local.rate_mem _ _ _).1 k).trans h
  have a := width_nonneg (Axis.ofMask μ) u
  have b := (Dialogue.full_forces n ⟨a,k⟩ (g.trans (below_full n))).trans_lt (Dialogue.full_mem n).2
  exact le_of_not_gt fun l => g.not_gt (side_rises n (Ioo_subset_Icc_self (rate_mem n)) ⟨a,b.le⟩ l)

theorem event_width (μ : Law Bool) (i : Binary.Report) :
    width (Axis.ofMask μ) (Binary.event i) = μ.p i.2 := by
  simp only [width,Local.rate_ofMask,Binary.event_rate]
  cases i.1 <;> simp

theorem event_charge (n : Noise) (μ : Law Bool) (i : Binary.Report) :
    charge n (Axis.ofMask μ) (Axis.ofMask μ) (Binary.event i) = side n.p (μ.p i.2) := by
  rw [charge_flag]
  simp only [Local.rate_ofMask,Binary.event_rate]
  cases i.1 <;> simp [Local.single,Local.mix,side,add_comm]

variable {S : Type} {s : World Bool Bool → S}

/-- Once a small face is available, a nonconstant first question
uses up the entire budget for communicating in that direction.
The rest of the transcript is a function of its answer and the
other report. -/
theorem start (e : Weak.HasEvent μ (rate n)) (a : Transcript.Opens s)
    (cheap : Axis.cost n (Axis.ofMask μ) (Axis.ofMask μ) s ≤ value n) :
    ∃ i, μ.p i.2 = rate n ∧ ∃ g : Bool → Binary.Report → S,
      ∀ w z, s w = s z ↔
        Dialogue.talk (Binary.event i) g w = Dialogue.talk (Binary.event i) g z := by
  obtain ⟨f,surj,fst⟩ := a
  let x := Axis.ofMask μ
  let α := Axis.table n x x
  have c : α.given s Prod.snd ≤ value n := (cost_snd n x x s).trans cheap
  have k : charge n x x f ≤ value n := (α.given_refine Prod.snd fst).1.trans c
  obtain ⟨b,pop⟩ := popular n x x (k.trans (below_bit n).le)
  have l : width x (miss f b) ≤ 1 := by rw [miss_mass]; linarith only [pop]
  have h : 0 < width x (miss f b) := by
    obtain ⟨j,hj⟩ := surj (!b)
    rw [width_eq]
    exact mul_pos (by norm_num) ((x.marginal.mass_pos_iff _ _).mpr
      ⟨j,by simp [miss,hit,hj]⟩)
  have read : FactorsThrough (miss f b ∘ Prod.fst) s :=
    fun {_ _} w => miss_factors f b (fst w)
  obtain ⟨i,m,w⟩ := singleton e (affordable l ((α.given_refine Prod.snd read).1.trans c)) h
  rw [w] at read
  have t := α.given_refine Prod.snd read
  have bind : value n ≤ α.given (Binary.event i ∘ Prod.fst) Prod.snd := by
    change value n ≤ charge n (Axis.ofMask μ) (Axis.ofMask μ) (Binary.event i)
    rw [event_charge,m,value]
  let _ : Nonempty S := ⟨s default⟩
  obtain ⟨g,hg⟩ := (factorsThrough_iff s).mp (t.2.mp (t.1.antisymm (c.trans bind)))
  refine ⟨i,m,fun b j => g (b,j),fun w z => ?_⟩
  have eq (a) : s a = g (Binary.event i a.1,a.2) := congrFun hg a
  simp only [Dialogue.talk,Prod.mk.injEq,← eq]
  exact ⟨fun a => ⟨read a,a⟩,And.right⟩

end Rati.Condensation.NoisyParity.Masks.Interactive.Copies

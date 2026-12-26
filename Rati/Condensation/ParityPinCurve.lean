/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityPeak

/-!
# The continuous branch from the crossing to independence

At the right endpoint the marks and the cost all vanish. On the
closed interval the graph of the mark pair is described by three
closed comparisons. This gives continuity and a unique inverse for
each mark, without differentiating the roots.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Priority
open Real Set

abbrev PinInterval := Icc star.p (1 / 2 : ℝ)
abbrev MarkPair := Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1

def onCurve (p : PinInterval) (hi : p.val < 1 / 2) : Noise :=
  ⟨p.val,by linarith only [star_ge,p.2.1],hi⟩

def atNoise (n : Noise) (hi : star.p ≤ n.p) : MarkPair :=
  let root := pinScore_pinned n hi
  (⟨firstMark n (pinScore n),Ico_subset_Icc_self (first_spec n root.1).1⟩,
    ⟨secondMark n (pinScore n),Ico_subset_Icc_self (second_spec n root.1).1⟩)

/-- Extend the pair of optimal marks to the independent endpoint. -/
def markCurve (p : PinInterval) : MarkPair :=
  if hi : p.val < 1 / 2 then atNoise (onCurve p hi) p.2.1 else (0,0)

private def Balanced (p q r : ℝ) : Prop :=
  left p q r = side p q ∧ joint p q r = side p q ∧ side p q ≤ log 2 - binEntropy p

private theorem balances (n : Noise) (hi : star.p ≤ n.p) (v : MarkPair) :
    atNoise n hi = v ↔ Balanced n.p v.1 v.2 := by
  have root := pinScore_pinned n hi
  constructor
  · rintro rfl
    unfold Balanced atNoise
    simp only [root.costs.1,root.costs.2.1,root.costs.2.2,true_and]
    exact ((pinScore_minimum n).2 (Or.inl rfl)).trans (min_le_right _ _)
  rintro ⟨a,j,_⟩
  have low := (root.sandwich v.1.2 v.2.2).1
  rw [a,j,min_self,min_self] at low
  obtain ⟨x,y⟩ := (root.optimal v.1.2 v.2.2).mp (by rw [cost,a,j,max_self,max_self]; exact low)
  exact Prod.ext (Subtype.ext x.symm) (Subtype.ext y.symm)

private theorem zero_of_side {q : ℝ} (hq : q ∈ Icc (0 : ℝ) 1)
    (small : side (1 / 2) q ≤ 0) : q = 0 := by
  refine hq.1.eq_or_lt.elim Eq.symm fun pos => ?_
  have a := binEntropy_pos (show 0 < 1 / 2 * q by linarith) (by linarith only [hq.2])
  rw [side,show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] at small
  linarith

private theorem balanced_end (v : MarkPair) :
    (0,0) = v ↔ Balanced (1 / 2) v.1 v.2 := by
  have e : binEntropy (1 / 2) = log 2 := by simp
  constructor
  · rintro rfl
    simp [Balanced,joint,entropy,side,left,second]
  rintro ⟨a,_,b⟩
  rw [e,sub_self] at b
  have x := zero_of_side v.1.2 b
  have y := a.trans_le b
  rw [x,left_zero] at y
  exact Prod.ext (Subtype.ext x.symm) (Subtype.ext (zero_of_side v.2.2 y).symm)

theorem continuous_markCurve : Continuous markCurve := by
  have graph : Function.graph markCurve =
      {w : PinInterval × MarkPair | Balanced w.1 w.2.1 w.2.2} := by
    ext ⟨p,v⟩
    rw [Function.mem_graph,mem_ofPred_eq,markCurve]
    split
    · exact balances _ _ _
    · have e : p.val = 1 / 2 := p.2.2.antisymm (by linarith)
      rw [e]
      exact balanced_end v
  rw [continuous_iff_isClosed_graph,graph]
  unfold Balanced
  rw [ofPred_and,ofPred_and]
  exact (isClosed_eq (by unfold left; fun_prop) (by unfold side; fun_prop)).inter
    ((isClosed_eq (by unfold joint entropy second side left; fun_prop)
      (by unfold side; fun_prop)).inter
      (isClosed_le (by unfold side; fun_prop) (by fun_prop)))

/-- The point on the branch corresponding to an admissible noise. -/
def branchPoint (n : Noise) (hi : star.p ≤ n.p) : PinInterval := ⟨n.p,hi,n.small.le⟩

theorem markCurve_point (n : Noise) (hi : star.p ≤ n.p) :
    markCurve (branchPoint n hi) = atNoise n hi := by
  unfold markCurve
  split
  · rfl
  next h => exact (h n.small).elim

def independence : PinInterval := ⟨1 / 2,by linarith only [star.hp.2],le_rfl⟩

theorem markCurve_end : markCurve independence = (0,0) := by
  simp [markCurve,independence]

private theorem noise_injective : Function.Injective Noise.p := by
  rintro ⟨_,_,_⟩ ⟨_,_,_⟩ rfl
  rfl

private theorem unique_on_branch {f : PinInterval → ℝ} {g : Noise → ℝ} {x : ℝ}
    (c : Continuous f) (zero : f independence = 0)
    (matchAt : ∀ n h, f (branchPoint n h) = g n)
    (down : ∀ {n m : Noise}, star.p ≤ n.p → n.p < m.p → g m < g n)
    (inside : x ∈ Ioo 0 (g crossingNoise)) :
    ∃! n : Noise, star.p < n.p ∧ g n = x := by
  let _ : PreconnectedSpace PinInterval := Subtype.preconnectedSpace isPreconnected_Icc
  obtain ⟨p,hp⟩ := intermediate_value_univ independence (branchPoint crossingNoise le_rfl) c
    (show x ∈ Icc _ _ from
      ⟨zero.trans_le inside.1.le,inside.2.le.trans_eq (matchAt crossingNoise le_rfl).symm⟩)
  have lt : p.val < 1 / 2 := by
    refine p.2.2.lt_of_ne fun eq => ?_
    rw [show p = independence from Subtype.ext eq,zero] at hp
    exact inside.1.ne hp
  let n := onCurve p lt
  have e : g n = x := (matchAt n p.2.1).symm.trans hp
  have high : star.p < n.p := by
    refine lt_of_le_of_ne p.2.1 fun eq => ?_
    have same : n = crossingNoise := noise_injective eq.symm
    exact inside.2.ne (e.symm.trans (congrArg g same))
  refine ⟨n,⟨high,e⟩,?_⟩
  rintro m ⟨hi,h⟩
  rcases lt_trichotomy m.p n.p with l|eq|l
  · exact ((down hi.le l).ne (e.trans h.symm)).elim
  · exact noise_injective eq
  exact ((down high.le l).ne (h.trans e.symm)).elim

/-- Each event probability strictly between zero and the first mark
at the crossing occurs exactly once as the first optimal mark later. -/
theorem first_inverse {x : ℝ} (hx : x ∈ Ioo 0 star.q) :
    ∃! n : Noise, star.p < n.p ∧ firstMark n (pinScore n) = x := by
  refine unique_on_branch (g := fun n => firstMark n (pinScore n))
    continuous_markCurve.fst.subtype_val ?_ ?_ (fun h l => (marks_fall h l).1) ?_
  · rw [markCurve_end]; rfl
  · intro n h
    rw [markCurve_point]
    rfl
  rw [crossing_marks.1]
  exact hx

theorem second_inverse {x : ℝ} (hx : x ∈ Ioo 0 star.r) :
    ∃! n : Noise, star.p < n.p ∧ secondMark n (pinScore n) = x := by
  refine unique_on_branch (g := fun n => secondMark n (pinScore n))
    continuous_markCurve.snd.subtype_val ?_ ?_ (fun h l => (marks_fall h l).2) ?_
  · rw [markCurve_end]; rfl
  · intro n h
    rw [markCurve_point]
    rfl
  rw [crossing_marks.2]
  exact hx

/-- An event small enough for either role must serve the first
reader at the lower noise and the second reader at the higher noise. -/
theorem first_before_second {n m : Noise} (a : star.p ≤ n.p) (b : star.p ≤ m.p)
    (eq : firstMark n (pinScore n) = secondMark m (pinScore m)) : n.p < m.p := by
  by_contra! h
  have less := (pinScore_pinned n a).biases.2.1
  rcases h.eq_or_lt with same|lt
  · have e := noise_injective same
    rw [e] at eq
    exact less.ne eq
  exact less.not_ge ((marks_fall b lt).2.le.trans_eq eq.symm)

/-- The continuous score on the closed decreasing branch. -/
def scoreCurve (p : PinInterval) := side p (markCurve p).1

theorem continuous_scoreCurve : Continuous scoreCurve := by
  have c := continuous_markCurve.fst.subtype_val
  unfold scoreCurve side
  fun_prop

theorem scoreCurve_point (n : Noise) (h : star.p ≤ n.p) :
    scoreCurve (branchPoint n h) = pinScore n := by
  rw [scoreCurve,markCurve_point]
  exact (pinScore_pinned n h).costs.2.1

theorem score_inverse_above {t : ℝ} (ht : t ∈ Ioo 0 (binEntropy star.p / 2)) :
    ∃! n : Noise, star.p < n.p ∧ pinScore n = t := by
  refine unique_on_branch continuous_scoreCurve ?_ scoreCurve_point pinScore_falls ?_
  · simp [scoreCurve,markCurve_end,side]
  rw [crossing_score]
  exact ht

theorem score_inverse_below {t : ℝ} (ht : t ∈ Ioo 0 (binEntropy star.p / 2)) :
    ∃! n : Noise, n.p < star.p ∧ pinScore n = t := by
  have positive : 0 < star.p := by linarith only [star_ge]
  obtain ⟨p,hp,e⟩ := intermediate_value_Ioo positive.le (f := fun x => binEntropy x / 2)
    (by fun_prop) (show t ∈ Ioo _ _ by simpa using ht)
  let n : Noise := ⟨p,hp.1,by linarith only [hp.2,star.hp.2]⟩
  have a : pinScore n = t := (pinScore_before n hp.2.le).trans e
  refine ⟨n,⟨hp.2,a⟩,?_⟩
  rintro m ⟨hi,h⟩
  rcases lt_trichotomy m.p n.p with l|eq|l
  · exact ((pinScore_rises l hp.2.le).ne (h.trans a.symm)).elim
  · exact noise_injective eq
  exact ((pinScore_rises l hi.le).ne (a.trans h.symm)).elim

end Rati.Condensation.NoisyParity.Masks.Priority

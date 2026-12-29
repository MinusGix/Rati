/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.ShareLimits

/-! # Passing empirical curves through a square

The two preimages of each positive threshold determine its share.
Vanishing frequencies of exact hits let us use strict inequalities
on both branches even at jumps of the limiting curve.
-/

noncomputable section
namespace Rati.Learning.Tube
open Filter Set Real
open scoped Topology

variable {Y S T D U V W Z : ℕ → ℝ} {p q : ℕ → Prop} {a b c x y ε : ℝ}
variable {R : ℕ → ℝ} {C K L t u d s : ℝ} {f : ℝ → ℝ}
open Occupation
variable {δ : ℝ} {n i j m : ℕ}
variable {F : ℝ → ℝ} {s : Finset ℝ}
variable {φ : ℕ → ℕ} {D : ℕ → ℝ → ℝ}
variable {A B : ℕ → ℝ → ℝ} {G : ℝ → ℝ}

/-- Every fixed level has vanishing empirical mass. -/
def RareLevels (Y : ℕ → ℝ) :=
  ∀ x, Tendsto (fraction Occupation.count (fun i => Y i = x)) atTop (𝓝 0)

def squareShare (F : ℝ → ℝ) (r : ℝ) := F (√r) - F (-√r)

def SquareCurve (G : ℝ → ℝ) := ShareCurve G ∧ G 0 = 0

theorem SquareCurve.zero (hg : SquareCurve G) (ha : a ≤ 0) : G a = 0 :=
  le_antisymm ((hg.1.1 ha).trans_eq hg.2) (hg.1.2 a).1

theorem SquareCurve.root (hg : SquareCurve G) (r : ℝ) : G ((max 0 (√r)) ^ 2) = G r := by
  rw [max_eq_right (sqrt_nonneg _), sq_sqrt']
  rcases le_total 0 r with hr | hr
  · rw [max_eq_left hr]
  rw [max_eq_right hr, hg.2, hg.zero hr]

theorem below_square_zero (Y : ℕ → ℝ) (n : ℕ) (ha : a ≤ 0) :
    belowCount (fun i => Y i ^ 2) n a = 0 := by
  rw [belowCount, fraction_eq, amount, Finset.sum_eq_zero (fun i _ => ?_), zero_div]
  simp [(ha.trans (sq_nonneg (Y i))).not_gt]

theorem below_square_pos (Y : ℕ → ℝ) (n : ℕ) (ha : 0 < a) :
    belowCount (fun i => Y i ^ 2) n a = belowCount Y n (√a) -
      fraction Occupation.count (fun i => Y i ≤ -√a) n := by
  have he (i) : Y i ^ 2 < a ↔ -√a < Y i ∧ Y i < √a := by
    rw [← abs_lt, lt_sqrt (abs_nonneg _), sq_abs]
  have hp := neg_lt_self (sqrt_pos.mpr ha)
  exact le_antisymm
    (fraction_diff count_weights.nonneg (fun i hi => ((he i).mp hi).2)
      (fun i hi => ((he i).mp hi).1.not_ge) (fun i hi => hi.trans_lt hp) _)
    (fraction_sub_le count_weights.nonneg (fun i hi hn => (he i).mpr ⟨not_le.mp hn, hi⟩) _)

theorem RareLevels.weak (ht : RareLevels Y) :
    MatchesCounts Y (countCurve fun b i => Y i ≤ b) :=
  matchesCounts_of_rare (fun b i => Y i = b) ht
    (fun _ _ hn => ⟨fun he => he.lt_of_ne hn, LT.lt.le⟩)

theorem CurveLimit.square (h : CurveLimit (belowCount Y) φ F) (hp : StrictMono φ)
    (ht : RareLevels Y) :
    CurveLimit (belowCount (fun i => Y i ^ 2)) φ (squareShare F) := by
  intro r
  rcases le_or_gt r 0 with hr | hr
  · simp only [below_square_zero _ _ hr, squareShare, sqrt_eq_zero_of_nonpos hr, neg_zero,
      sub_self, tendsto_const_nhds]
  simp only [below_square_pos _ _ hr]
  exact (h (√r)).sub ((ht.weak.curve hp F).mpr h (-√r))

theorem CurveLimit.squareCurve (h : CurveLimit (belowCount (fun i => Y i ^ 2)) φ G) :
    SquareCurve G :=
  ⟨h.share, tendsto_nhds_unique (h 0) (by
    simp only [below_square_zero _ _ le_rfl, tendsto_const_nhds])⟩

theorem SquareCurve.lift (hg : SquareCurve G) : ∃ F, ShareCurve F ∧ squareShare F = G := by
  let F := fun x : ℝ => G ((max 0 x) ^ 2)
  refine ⟨F, ⟨fun _ _ he => hg.1.1 (pow_le_pow_left₀ (le_max_left 0 _) (max_le_max_left 0 he) _),
    fun _ => hg.1.2 _⟩, funext fun r => ?_⟩
  rw [squareShare, show F (-√r) = 0 by
    simp [F, hg.2], sub_zero]
  exact hg.root r

theorem PrefixSupport.square_curve (h : PrefixSupport Y) (ht : RareLevels Y) :
    (∃ φ : ℕ → ℕ, StrictMono φ ∧ CurveLimit (belowCount (fun i => Y i ^ 2)) φ G) ↔
      SquareCurve G := by
  refine ⟨fun ⟨_, _, he⟩ => he.squareCurve, fun hg => ?_⟩
  obtain ⟨F, hf, rfl⟩ := hg.lift
  obtain ⟨φ, hp, he⟩ := h.curve hf
  exact ⟨φ, hp, he.square hp ht⟩

/-- At a nonpositive price the strict squared threshold never accepts. -/
theorem MatchesCounts.square_zero (h : MatchesCounts (fun i => Y i ^ 2) A) (ha : a ≤ 0) :
    Tendsto (fun n => A n a) atTop (𝓝 0) := by
  simpa only [below_square_zero _ _ ha, sub_zero] using h a

def SquareShares (b c x y : ℝ) :=
  OrderedShares b c x y ∧ (b ≤ 0 → x = 0) ∧ (c ≤ 0 → y = 0)

theorem SquareShares.interpolate (h : SquareShares b c x y) :
    ∃ G, SquareCurve G ∧ G b = x ∧ G c = y := by
  obtain ⟨F, hf, hb, hc⟩ := h.1.interpolate
  let G := fun a : ℝ => if a ≤ 0 then 0 else F a
  have he (a z : ℝ) (ha : F a = z) (hh : a ≤ 0 → z = 0) : G a = z := by
    unfold G
    split
    · exact (hh ‹_›).symm
    exact ha
  refine ⟨G, ⟨⟨fun u v huv => ?_, fun a => ?_⟩, ite_eq_left le_rfl⟩,
    he b x hb h.2.1, he c y hc h.2.2⟩
  · unfold G
    split_ifs with h₁ h₂ h₃
    · exact le_rfl
    · exact (hf.2 v).1
    · exact False.elim (h₁ (huv.trans h₃))
    exact hf.1 huv
  unfold G
  split
  · exact ⟨le_rfl, zero_le_one⟩
  exact hf.2 _

theorem MatchesCounts.square_joint (h : MatchesCounts (fun i => Y i ^ 2) A)
    (h' : MatchesCounts (fun i => Y i ^ 2) B) (hs : PrefixSupport Y) (ht : RareLevels Y)
    (b c x y : ℝ) :
    MapClusterPt (x, y) atTop (fun n => (A n b, B n c)) ↔ SquareShares b c x y := by
  constructor
  · intro he
    obtain ⟨φ, hp, hh⟩ := he.tendsto_subseq
    rw [nhds_prod_eq] at hh
    exact ⟨h.ordered h' he,
      fun hb => tendsto_nhds_unique hh.fst ((h.square_zero hb).comp hp.tendsto_atTop),
      fun hc => tendsto_nhds_unique hh.snd ((h'.square_zero hc).comp hp.tendsto_atTop)⟩
  intro he
  obtain ⟨G, hg, rfl, rfl⟩ := he.interpolate
  obtain ⟨φ, hp, hu⟩ := (hs.square_curve ht).mpr hg
  exact MapClusterPt.of_comp hp.tendsto_atTop
    (((h.curve hp G).mpr hu b).prodMk_nhds ((h'.curve hp G).mpr hu c)).mapClusterPt

end Rati.Learning.Tube

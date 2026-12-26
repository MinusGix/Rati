/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityBinarySlice
import Rati.Condensation.ParityBinaryFar

/-!
# Locating prospective minimizers with a common binary law

A row and a column must carry the light face. On either axis it can
appear once or twice. Both axes agree on this count. In the single
case both lines are nearly full.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Binary
open Real Set Weak Weak.FlagBound Rati.Learning

open Priority.Diagonal

namespace Channel

/-- Information needed from the exclusions at one noise. The final
alternative gives a short direct proof at larger noise and retains
the label-sensitive comparison near the crossing. -/
structure Zone (n : Noise) : Prop where
  screened : ∃ θ, Screened n (value n) θ
  mixed : RulesOut n (value n) Cases.asymmetricCase 0 0.11
  small : RulesOut n (value n) Cases.balancedCase 0 0.0055
  large : RulesOut n (value n) Cases.balancedCase 0.04 0.11
  tiny : RulesOut n (value n) Cases.tinyCase 0 0.011
  holes : RulesOut n (value n) Cases.gapCase 0.011 0.08
  mass : RulesOut n (value n) Cases.nearMassCase 0.011 0.08
  far : RulesOut n (value n) Cases.tinyCase 0.08 0.11 ∨ FarChecks n (value n)

variable {n : Noise} {I J S : Type} [Fintype I] [Fintype J] [Fintype S] {T : Channel n I J S}
variable {x : ℝ} {i : I} {j : J}

/-- The common width is the unconditional probability of a marked
report. With two lines it is the entire light atom. -/
def Located (T : Channel n I J S) (μ : Law Bool) :=
  ∃ x ∈ Icc (0.011 : ℝ) 0.08,
    ((∃ b, μ.p b = 2 * x) ∧ ∃ i j, T.Single x i ∧ T.swap.Single x j ∧
      T.line i T.z ≤ 0.06 ∧ T.swap.line j T.z ≤ 0.06 ∧ T.mass ≤ 0.155) ∨
    (T.Double (x / 2) ∧ T.swap.Double (x / 2))

private theorem single_limits (w : T.Under (value n)) (h : Zone n) (hx : x ∈ Ioc (0 : ℝ) 0.11)
    (l : T.Single x i) (r : T.swap.Single x j) :
    x ∈ Icc ((0.011 : ℚ) : ℝ) (0.08 : ℚ) := by
  constructor
  · by_contra! sm
    exact l.reject r h.tiny w ⟨by simpa using hx.1.le,sm.le⟩ T.free T.plain T.swap.plain
  by_contra! big
  have y : Far x := ⟨big.le,by norm_num; linarith only [hx.2]⟩
  rcases h.far with b|b
  · exact l.reject r b w y T.free T.plain T.swap.plain
  exact w.no_far b y l r

private theorem few_holes (w : T.Under (value n)) (h : Zone n)
    (hx : x ∈ Icc ((0.011 : ℚ) : ℝ) (0.08 : ℚ)) (l : T.Single x i) (r : T.swap.Single x j) :
    T.line i T.z ≤ 0.06 := by
  by_contra! big
  exact l.reject r h.holes w hx T.free (l.many big.le) T.swap.plain

theorem Under.locate {T : Channel n (Bool × Bool) (Bool × Bool) S} {μ : Law Bool}
    (w : T.Under (value n)) (h : Zone n) (cut : value n ≤ 0.22)
    (left : T.x = Axis.ofMask μ) (right : T.y = Axis.ofMask μ) : T.Located μ := by
  obtain ⟨_,check⟩ := h.screened
  obtain ⟨x,hx,b,l,r⟩ := w.shapes_at check cut left right
  rcases l with ⟨i,l⟩|l <;> rcases r with ⟨j,r⟩|r
  · have u := single_limits w h hx l r
    have a := few_holes w h u l r
    have c := few_holes w.flip h u r l
    refine ⟨x,by norm_num at u ⊢; exact u,Or.inl ⟨b,i,j,l,r,a,c,?_⟩⟩
    by_contra! big
    exact l.reject r h.mass w u T.free (l.holes a) (r.holes c) (crowded := fun _ => big.le)
  · exact (w.mixed h.mixed hx l r).elim
  · exact (w.flip.mixed h.mixed hx r l).elim
  refine ⟨2*x,?_,Or.inr ?_⟩
  · constructor
    · by_contra! sm
      exact w.doubles h.small (by norm_num; constructor <;> linarith [hx.1]) l r
    by_contra! big
    exact w.doubles h.large (by norm_num; constructor <;> linarith [hx.2]) l r
  rw [mul_div_cancel_left₀ _ two_ne_zero]
  exact ⟨l,r⟩

end Channel

def Covered (p q : ℚ) := ∀ n : Noise, n.p ∈ Icc (p : ℝ) q → Channel.Zone n

theorem Covered.join {p q r : ℚ} (l : Covered p q) (h : Covered q r) : Covered p r := by
  intro n hn
  rcases le_total n.p q with le|le
  · exact l n ⟨hn.1,le⟩
  exact h n ⟨le,hn.2⟩

end Rati.Condensation.NoisyParity.Masks.Binary

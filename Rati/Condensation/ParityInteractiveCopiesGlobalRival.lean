/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityInteractiveCopiesGlobalLower
import Rati.Condensation.ParityInteractiveCopiesTasks

/-!
# A worst rival for every deterministic choice of opening
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Interactive.Copies.Global
open Real Set Priority Priority.Diagonal TwoReader Rati.Learning Dialogue

open Disclosure

/-- Mark the opposite bit, keep the order and send the strongest
affordable disagreement flag on a hit. -/
def challenge (n : Noise) :=
  if n.p ≤ Disclosure.bit.limit.p then Mode.bit else Uncertain.mark n

def rival (n : Noise) (a : Plan) : Plan := (!a.1,a.2.1,challenge n)

def radius (n : Noise) := gap (rate n) (differ (rate n) (challenge n))

variable {μ : Law Bool} {r : Bool} {n : Noise} {k : Mode} (z : switchNoise.p ≤ n.p)

theorem legal (z : switchNoise.p ≤ n.p) : Repeats n (challenge n) := by
  unfold challenge
  split
  · rename_i h
    exact ⟨by decide,allowed_iff.mpr ⟨z,h⟩⟩
  rename_i h
  exact Uncertain.menu_mark (lt_of_not_ge h)

theorem challenge_flags (n : Noise) : agree (rate n) (challenge n) = 0 ∧
    challenge n ≠ .both := by
  unfold challenge Uncertain.mark
  split_ifs <;> simp [agree]

theorem strongest (l : Repeats n k) :
    differ (rate n) k ≤ differ (rate n) (challenge n) := by
  have h := small l.interval
  unfold challenge
  split
  · exact (flags h k).2.2
  rename_i x
  have p := tail_pos h
  have b : rate n ≤ 1-rate n := by linarith only [h.2]
  unfold Uncertain.mark
  rcases allowed_late (lt_of_not_ge x) l with rfl|rfl|rfl|⟨rfl,u⟩
  · split <;> first | exact h.1.le | exact p.le
  · split <;> first | exact h.1.le | exact p.le
  · split <;> first | exact le_rfl | exact b
  rw [ite_eq_left u]

include z

theorem radius_eq :
    let q := rate n
    let t := 1-q
    radius n = if n.p ≤ Disclosure.bit.limit.p then q*t else
      if n.p ≤ heavy.limit.p then q*t^2*(2+t)/(1+t+t^2) else t^2*(1-t^2)/(1+t^2) := by
  have h := small z
  simp only [radius,challenge,Uncertain.mark]
  split
  · exact gap_bit h
  split
  · rw [show differ (rate n) .heavy = 1-rate n by rfl,gap_heavy h]
    unfold three
    dsimp only
    congr 1
    ring
  exact gap_rare h

variable (e : μ.p r = rate n)
include e

theorem beats (a : Plan) (l : Repeats n a.2.2) :
    (view μ r a).deficiency (view μ r (rival n a)) = radius n := by
  rcases a with ⟨b,o,m⟩
  have d := legal z
  have f := lower (small z) e (!b) o l.1 d.1 (challenge_flags n).1
  have g := opposite e (small z) o o l.1 d.1 (!b)
  simpa only [rival,radius,Bool.not_not] using g.antisymm f

theorem upper (a d : Plan) (l : Repeats n a.2.2) (t : Repeats n d.2.2) :
    (view μ r a).deficiency (view μ r d) ≤ radius n := by
  rcases a with ⟨b,o,m⟩
  rcases d with ⟨c,j,k⟩
  have h := small z
  by_cases w : b = c
  · subst c
    exact (same_mark e h b o j m t.1).trans ((two_lb h).trans (le_max_left _ _))
  obtain rfl : b = !c := by cases b <;> cases c <;> simp_all
  exact (opposite e h o j l.1 t.1 c).trans (gap_mono h (strongest t))

/-- The comparison no longer holds the opening fixed. Every
repeat-on-miss plan has the same worst loss, even stopping on a hit. -/
theorem equal_risk (a : Plan) (l : Repeats n a.2.2) :
    IsGreatest ((fun d => (view μ r a).deficiency (view μ r d)) ''
      {d : Plan | Repeats n d.2.2}) (radius n) := by
  refine ⟨⟨rival n a,legal z,beats z e a l⟩,?_⟩
  rintro _ ⟨d,t,rfl⟩
  exact upper z e a d l t

end Rati.Condensation.NoisyParity.Masks.Interactive.Copies.Global

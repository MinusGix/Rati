/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParitySearchSlopes

/-!
# Two simultaneous sign comparisons shrink the mark square

The slope in the chosen coordinate is at least two thirds, while
the other coordinate contributes at most three tenths of a radius.
A thirtieth of a radius remains for errors in computing each sign.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Priority.Search
open Real Set

/-- A coordinate interval inside the search square. -/
structure Span (x e : ℚ) (a : ℝ) : Prop where
  low : e ≤ x
  high : x + e ≤ 1 / 6
  close : |(x : ℝ) - a| ≤ e

/-- Shift the center one quarter of the current radius according
to the sign of the measured excess. -/
def slide (x e f : ℚ) := if f ≤ 0 then x + e/4 else x - e/4

def shrink (e : ℚ) := 3 * e / 4

namespace Span
variable {x e f : ℚ} {a : ℝ}

theorem start (ha : a ∈ domain) : Span (1 / 12) (1 / 12) a := by
  refine ⟨le_rfl,by norm_num,?_⟩
  push_cast
  rw [abs_le]
  constructor <;> linarith only [ha.1,ha.2]

theorem nonneg (s : Span x e a) : 0 ≤ e := Rat.cast_nonneg.mp ((abs_nonneg _).trans s.close)

theorem inside (s : Span x e a) : x ∈ Icc (0 : ℚ) (1/6) :=
  ⟨s.nonneg.trans s.low,(le_add_of_nonneg_right s.nonneg).trans s.high⟩

theorem mem (s : Span x e a) : (x : ℝ) ∈ domain := by
  simpa [domain] using And.intro (Rat.cast_nonneg (K := ℝ) |>.mpr s.inside.1)
    ((Rat.cast_le (K := ℝ)).mpr s.inside.2)

theorem lower (s : Span x e a) : x - e ∈ Icc (0 : ℚ) (1/6) :=
  ⟨sub_nonneg.mpr s.low,(sub_le_self _ s.nonneg).trans s.inside.2⟩

theorem lower_spec (s : Span x e a) : 0 ≤ a - ((x-e : ℚ) : ℝ) ∧
    a - ((x-e : ℚ) : ℝ) ≤ 2*e := by
  have h := abs_le.mp s.close
  push_cast
  constructor <;> linarith only [h.1,h.2]

/-- All slopes, the displacement of the other coordinate, and the
rounding error are evaluated on the original interval. -/
theorem advance (s : Span x e a) (ha : a ∈ domain)
    {F : ℝ → ℝ} (rise : ∀ {t u}, t ∈ domain → u ∈ domain → t ≤ u →
      (2 / 3) * (u - t) ≤ F u - F t)
    (cross : |F a| ≤ 0.3 * e) (err : |(f : ℝ) - F x| ≤ e / 30) :
    Span (slide x e f) (shrink e) a := by
  have hn := s.nonneg
  have lo := s.low
  have hi := s.high
  have base := abs_le.mp s.close
  rw [abs_le] at cross err
  unfold slide shrink
  split
  · rename_i neg
    have l : (f : ℝ) ≤ 0 := Rat.cast_nonpos.mpr neg
    have u : (x : ℝ) - a ≤ e/2 := by
      rcases le_total a (x:ℝ) with ax | ax
      · linarith only [rise ha s.mem ax,l,cross.1,err.1]
      linarith only [ax,(abs_nonneg _).trans s.close]
    refine ⟨by linarith only [hn,lo],by linarith only [hn,hi],?_⟩
    push_cast
    rw [abs_le]
    constructor <;> linarith only [u,base.1]
  rename_i pos
  have l : (0 : ℝ) ≤ f := Rat.cast_nonneg.mpr (le_of_not_ge pos)
  have u : a - (x : ℝ) ≤ e/2 := by
    rcases le_total (x:ℝ) a with ax | ax
    · linarith only [rise s.mem ha ax,l,cross.2,err.2]
    linarith only [ax,(abs_nonneg _).trans s.close]
  refine ⟨by linarith only [hn,lo],by linarith only [hn,hi],?_⟩
  push_cast
  rw [abs_le]
  constructor <;> linarith only [u,base.2]

end Span

end Rati.Condensation.NoisyParity.Masks.Priority.Search

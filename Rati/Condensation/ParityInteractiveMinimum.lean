/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityTableMinimum
import Rati.Condensation.ParityInteractiveModel
import Rati.Condensation.TwoReaderDepth

/-!
# Compact minima for arbitrary finite public conversations
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Interactive
open Real Set Priority TwoReader

/-- At most d messages, in either direction. -/
def bounded (d : ℕ) : TableClass where
  accepts := Transcript d
  constant _ := .stop fun _ _ => rfl
  localize h := h.localize
  rename h := h.rename

/-- All finite public conversations. The number of messages can
depend on the choice of source and protocol. -/
def unlimited : TableClass where
  accepts := fun s => ∃ d, Transcript d s
  constant _ := ⟨0,.stop fun _ _ => rfl⟩
  localize := by
    rintro _ _ _ _ _ _ ⟨d,h⟩ f g
    exact ⟨d,h.localize f g⟩
  rename := by
    rintro _ _ _ _ _ _ ⟨d,h⟩ e
    exact ⟨d,h.rename e⟩

/-- A relaxation. Every transcript class must be rectangular,
whether or not the partition can be computed in a conversation. -/
def rectangles : TableClass where
  accepts := Rectangular
  constant _ := fun _ _ _ => rfl
  localize := by
    intro _ _ _ _ _ _ h f g w z e
    exact h _ _ e
  rename := by
    intro _ _ _ _ _ _ h e w z k
    exact (e _ _).mpr (h w z ((e w z).mp k))

variable (n : Noise) {d k : ℕ} {z : ℝ × ℝ × ℝ}

def price (d : ℕ) := (bounded d).value n

/-- No a priori bound on the masks, labels or messages. -/
def value := unlimited.value n

theorem minimum (d : ℕ) :
    IsLeast (maxExcess '' (protocol d).attainable n) (price n d) :=
  (bounded d).minimum n

theorem antitone : Antitone (price n) := by
  intro d k le
  exact (bounded k).compare n (bounded d) fun _ _ h => Transcript.mono h le

theorem lower_price (d : ℕ) : value n ≤ price n d :=
  unlimited.compare n (bounded d) fun _ _ h => ⟨d,h⟩

theorem rectangle_bound : rectangles.value n ≤ value n := by
  apply rectangles.compare n unlimited
  rintro _ _ _ _ _ _ _ ⟨d,h⟩
  exact h.rectangular

/-- Six messages suffice for the optimum with unlimited interaction.
The two report alphabets first shrink to at most four elements each. -/
theorem six : price n 6 = value n := by
  refine le_antisymm ((bounded 6).compare n unlimited ?_) (lower_price n 6)
  rintro I J _ _ s x y ⟨d,h⟩
  exact h.shorten.mono (by simp only [Nat.card_eq_fintype_card]; omega)

theorem stabilizes (h : 6 ≤ d) : price n d = value n :=
  ((antitone n h).trans_eq (six n)).antisymm (lower_price n d)

theorem lower (h : z ∈ (protocol d).attainable n) : value n ≤ maxExcess z :=
  (lower_price n d).trans ((minimum n d).2 ⟨z,h,rfl⟩)

theorem all_minimum :
    IsLeast (maxExcess '' (⋃ d, (protocol d).attainable n)) (value n) := by
  obtain ⟨z,h,e⟩ := (minimum n 6).1
  refine ⟨⟨z,mem_iUnion.mpr ⟨6,h⟩,e.trans (six n)⟩,?_⟩
  rintro _ ⟨z,k,rfl⟩
  obtain ⟨d,a⟩ := mem_iUnion.mp k
  exact lower n a

theorem attained :
    ∃ (U V : Type) (_ : Fintype U) (_ : Fintype V) (μ : Law U) (ν : Law V)
      (s : World U V → Fin 16), Fintype.card U ≤ 3 ∧ Fintype.card V ≤ 3 ∧ Transcript 6 s ∧
      worst (law n μ ν) obs (raw obs s) = value n := by
  rw [← six]
  exact (bounded 6).attained n

end Rati.Condensation.NoisyParity.Masks.Interactive

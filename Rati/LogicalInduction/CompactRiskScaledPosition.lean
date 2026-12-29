/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.CompactRiskScale
import Rati.LogicalInduction.CompactRiskRenewal

/-!
# A packing bound for the rescaled market

Only the copy bearing today's date can have a gap. Projecting a
portfolio of such copies to the original market preserves every
loss and the total value of the gaps. A common fraction c in the
original problem supplies the fixed width c/2 in the new one.
-/

namespace Rati.LogicalInduction.Compact

open Finset

namespace Risk

open Universal Universal.Effective
open Adaptive (Policy)

variable {Φ World : Type*} {W : WorldStream World} {eval : World → Φ → ℚ}
  {D : ℕ → Φ → Set ℚ} {S : Finset (ℕ × Φ)} {x d : ℕ × Φ → ℚ}
  {m n : ℕ} {c B : ℚ} {A : Set ℚ}

variable {u : ℕ → Φ → ℚ} {i : ℕ × Φ} {j : Φ}
open Moving (QuoteMap)
variable {T : Finset (ℕ × ℕ × Φ)} {y e : ℕ × ℕ × Φ → ℚ}

theorem Hole.meets {d : ℚ} (hole : Hole A c d) : ∃ p, p ∉ A := by
  obtain ⟨r, _, lt, _, miss⟩ := hole
  obtain ⟨t, low, high⟩ := exists_between lt
  exact ⟨1 - t, fun fit => high.not_ge (by simpa using miss _ fit (by simpa))⟩

theorem Hole.mono {d b : ℚ} (hole : Hole A c d) (le : c ≤ b) : Hole A b d := by
  obtain ⟨r, pos, lt, hi, avoid⟩ := hole
  exact ⟨r, pos, lt, hi.trans_le le, avoid⟩

theorem Hole.diagonal {d : ℚ} (hole : Hole (requests D u n i) c d) : n = i.1 := by
  obtain ⟨_, out⟩ := hole.meets
  exact of_not_not fun ne => out fun eq => (ne eq).elim

theorem Hole.scale {d : ℚ} (hole : Hole (requests D u n (n, j)) c d)
    (pos : 0 < u n j) : Hole (D n j) (u n j * c) (u n j * d) := by
  obtain ⟨r, dp, lt, high, miss⟩ := hole
  refine ⟨u n j * r, mul_pos pos dp, mul_lt_mul_of_pos_left lt pos,
    mul_lt_mul_of_pos_left high pos, fun p fit low => ?_⟩
  have key : readPrice (u n j) p ∈ requests D u n (n, j) := by
    intro _
    exact (publish_read pos p).symm ▸ fit
  rw [← le_div_iff₀' pos]
  rw [← lt_div_iff₀' pos] at low
  simpa only [readPrice, sub_sub_cancel] using miss _ key (by
    simpa only [readPrice, sub_sub_cancel] using low)

namespace Scale

def liftCell (i : ℕ × Φ) := (i.1, i)

theorem project (a : Scale W eval u) (pos : 0 < c)
    (good : Position W (scaled eval u) (requests D u) (c / 2) m T y e) :
    ∃ S x d, RelativePosition W eval D c m S x d ∧
      ∑ i ∈ T, y i * e i = ∑ i ∈ S, x i * d i := by
  classical
  let S := T.image Prod.snd
  let x (i : ℕ × Φ) := y (liftCell i) / u i.1 i.2
  let d (i : ℕ × Φ) := u i.1 i.2 * e (liftCell i)
  have diag : ∀ i ∈ T, liftCell i.2 = i := by
    rintro ⟨t, n, j⟩ hi
    have eq : t = n := (good.2 _ hi).2.2.diagonal
    rw [eq]
    rfl
  have mem : ∀ i ∈ S, liftCell i ∈ T := by
    intro i hi
    obtain ⟨k, hk, rfl⟩ := mem_image.mp hi
    rwa [diag k hk]
  have inj : Set.InjOn Prod.snd (T : Set (ℕ × ℕ × Φ)) :=
    fun i hi k hk eq => (diag i hi).symm.trans ((congrArg liftCell eq).trans (diag k hk))
  have convert (f : ℕ × Φ → ℚ) (g : ℕ × ℕ × Φ → ℚ)
      (eq : ∀ i ∈ S, f i = g (liftCell i)) : ∑ i ∈ S, f i = ∑ i ∈ T, g i := by
    rw [show S = T.image Prod.snd from rfl, sum_image inj]
    exact sum_congr rfl fun i hi => (eq _ (mem_image_of_mem _ hi)).trans (congrArg g (diag i hi))
  refine ⟨S, x, d, ⟨⟨fun i hi => div_nonneg (good.1.1 _ (mem _ hi)) (a.pos ..).le,
    fun t w live => ?_⟩, ?_⟩, ?_⟩
  · apply le_trans _ (good.1.2 t w live)
    apply le_of_eq
    apply convert
    rintro ⟨n, j⟩ _
    by_cases after : n ≤ t
    · simp only [x, loss, liftCell, ite_eq_left after, a.value (W.anti after live),
        readPrice, sub_sub_cancel]
      ring
    simp [loss, liftCell, after]
  · rintro ⟨n, j⟩ hi
    obtain ⟨late, active, hole⟩ := good.2 _ (mem _ hi)
    have fresh : Open W eval (n, j) := fun old => active (a.known.mpr old)
    obtain ⟨w, live, big⟩ := a.lower n j fresh
    refine ⟨late, w, live, (hole.scale (a.pos ..)).mono ?_⟩
    change u n j * (c / 2) ≤ c * (1 - eval w j)
    linarith only [mul_le_mul_of_nonneg_left big pos.le]
  symm
  apply convert
  intro i _
  simp only [x, d, div_mul_eq_mul_div]
  rw [← mul_assoc, mul_right_comm, mul_div_cancel_right₀ _ (a.pos ..).ne']

theorem cap (a : Scale W eval u) (pos : 0 < c) (ok : RelativeCap W eval D c m B) :
    Cap W (scaled eval u) (requests D u) (c / 2) m B := by
  intro T y e good
  obtain ⟨S, x, d, valid, eq⟩ := a.project pos good
  exact eq.trans_le (ok S x d valid)

theorem viable (a : Scale W eval u) (filled : ∀ n j, (D n j).Nonempty)
    (precise : Precise W eval D) (small : Small W eval D) :
    Viable W (scaled eval u) (requests D u) := by
  obtain ⟨c, pos, le, cheap⟩ := small
  refine ⟨?_, a.precise precise, c/2, half_pos pos, by linarith, fun ε ep => ?_⟩
  · intro n i
    obtain ⟨p, fit⟩ := filled n i.2
    exact ⟨readPrice (u n i.2) p, fun _ => by simpa [publish_read (a.pos ..)] using fit⟩
  obtain ⟨m, bound⟩ := cheap ε ep
  exact ⟨m, a.cap pos bound⟩

end Scale
end Risk

end Rati.LogicalInduction.Compact

/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityInteractiveThirdTurn
import Rati.Condensation.ParityInteractiveTiming

/-!
# Which marks can follow both small exits?
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Interactive.ThirdTurn
open Real Set Priority Local Parallel TwoReader Rati.Condensation.Bracket

variable {u v : report → Bool}

theorem bounded (s : width axis u < 1 / 4) : width axis u ≤ 3 / 16 := by
  unfold width at *
  rcases spectrum u false with a|a|a|a|a <;> rcases spectrum u true with b|b|b|b|b <;>
    linarith only [a,b,s, (rate_mem axis u true).1, (rate_mem axis u false).1]

private theorem tiny (s : width axis u ≤ 1 / 64) (p : 1 / 128 < width axis u) (i : Bool) :
    rate axis u i = 1 / 128 := by
  rw [← total axis u i] at s p
  rcases spectrum u i with a|a|a|a|a
  · rcases spectrum u (!i) with b|b|b|b|b <;> linarith only [p,s,a,b]
  · exact a
  all_goals linarith only [a,s,(rate_mem axis u (!i)).1]

private theorem later_rates (m : u ≤ v) (s : width axis u ≤ 1 / 64)
    (p : 1 / 128 < width axis u) (q : 11 / 64 ≤ width axis v) (t : width axis v < 1 / 4) :
    (rate axis v false = 1 / 128 ∧ rate axis v true = 23 / 128) ∨
      (rate axis v false = 23 / 128 ∧ rate axis v true = 1 / 128) := by
  have d (i : Bool) : rate axis v i = 1 / 128 ∨ rate axis v i = 23 / 128 := by
    have e : u (i,none) = true := by
      have h := tiny s p i
      rw [axis,rate_ofMask,onBit,Law.mass,Fintype.sum_option,Fintype.sum_bool] at h
      cases k : u (i,none)
      · cases l : u (i,some true) <;> cases g : u (i,some false) <;>
          norm_num [k,l,g,mask,weight] at h
      rfl
    have a := Bool.eq_true_of_true_le (e.symm.trans_le (m (i,none)))
    rw [← total axis v i] at t
    have k := (rate_mem axis v (!i)).1
    have h : rate axis v i < 1 / 4 := by linarith only [k,t]
    rw [axis,rate_ofMask,onBit,Law.mass,Fintype.sum_option,Fintype.sum_bool] at h ⊢
    cases b : v (i,some true)
    · cases c : v (i,some false) <;> norm_num [mask,weight,a,b,c]
    cases c : v (i,some false) <;> norm_num [mask,weight,a,b,c] at h
  unfold width at q t
  rcases d false with a|a <;> rcases d true with b|b
  · linarith only [q,a,b]
  · exact Or.inl ⟨a,b⟩
  · exact Or.inr ⟨a,b⟩
  linarith only [t,a,b]

private theorem costs_time :
    0.149 ≤ timeH (1/128) (15/512) ∧ 0.467 ≤ timeH (1/128) (81/512) := by
  have e := atom_spec (show (0:ℚ) < 1/128 by decide +kernel)
  have m := atom_spec (show (0:ℚ) < 11/512 by decide +kernel)
  have l := atom_spec (show (0:ℚ) < 497/512 by decide +kernel)
  have f := atom_spec (show (0:ℚ) < 77/512 by decide +kernel)
  have g := atom_spec (show (0:ℚ) < 431/512 by decide +kernel)
  have a := (exact_rat 0.149).lt ((e.add m).add l) (by decide +kernel)
  have b := (exact_rat 0.467).lt ((e.add f).add g) (by decide +kernel)
  norm_num [timeH] at a b ⊢
  exact ⟨a.le,b.le⟩

/-- If a sender first excludes both reports carrying the rare mask
value and then adds a regular mark, the two times cost too much.
Only the rows still present at the end are needed for this bound. -/
theorem both_small {S : Type} [Finite S] {f : report × report → S} {a c : report → Bool}
    (m : u ≤ v) (s : width axis u ≤ 1 / 64) (p : 1 / 128 < width axis u)
    (q : 11 / 64 ≤ width axis v) (t : width axis v < 1 / 4)
    (k : a ≤ c) (g : width axis c < 1 / 4) (l : Reads f a u) (r : Reads f c v) :
    0.262 ≤ Axis.cost source axis axis f := by
  let z := fun i => timeH (Local.chance source axis u i) (Local.chance source axis v i)
  have h : (0.149 ≤ z false ∧ 0.467 ≤ z true) ∨ (0.467 ≤ z false ∧ 0.149 ≤ z true) := by
    obtain ⟨b,d⟩ := costs_time
    norm_num at b d
    rcases later_rates m s p q t with ⟨e,i⟩|⟨e,i⟩
    · left
      norm_num [z,Local.chance,mix,tiny s p,e,i,source]
      exact ⟨b,d⟩
    right
    norm_num [z,Local.chance,mix,tiny s p,e,i,source]
    exact ⟨d,b⟩
  have both : 0.616 ≤ z false + z true := by
    rcases h with ⟨e,i⟩|⟨e,i⟩ <;> linarith only [e,i]
  have one (i) : 0.149 ≤ z i := by
    cases i <;> rcases h with ⟨e,i⟩|⟨e,i⟩ <;> linarith only [e,i]
  have t := timing source axis axis k m (by linarith only [g]) l r both one
  linarith only [t,bounded g]

end Rati.Condensation.NoisyParity.Masks.Interactive.ThirdTurn

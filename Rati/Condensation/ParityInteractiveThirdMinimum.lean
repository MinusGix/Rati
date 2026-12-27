/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityInteractiveThirdGain
import Rati.Condensation.ParityInteractiveThirdRates
import Rati.Condensation.ParityInteractiveWindow

/-!
# The third turn is optimal even among arbitrarily long conversations
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Interactive.ThirdTurn
open Real Set Priority Local Parallel TwoReader Rati.Condensation.Bracket

variable {S : Type} [Finite S] {f : report × report → S} {u v : report → Bool}

/-- Three barriers. A width cannot reach 1/4, and the silent
rectangle forces a regular exit on each side. -/
private theorem barriers :
    0.262 < Priority.left source.p (1/4) (1/4) ∧
    0.262 < Priority.left source.p (1/4) 1 ∧ 0.262 ≤ joint source.p (1/64) (1/4) := by
  have t : (1/4 : ℚ) ∈ Ioo 0 1 := by decide +kernel
  have a := (Trial.cost_estimates sample t t).1
  have b := (binary_spec (Trial.noise_mem sample)).scale (k := 7/8) (by decide +kernel)
  have c := (Trial.cost_estimates sample (show (1/64 : ℚ) ∈ Ioo 0 1 by decide +kernel) t).2.2.1
  have l := (exact_rat 0.262).lt a (by decide +kernel)
  have m := (exact_rat 0.262).lt b (by decide +kernel)
  have r := (exact_rat 0.262).lt c (by decide +kernel)
  rw [bit_reply,sample]
  norm_num at l m r ⊢
  exact ⟨l,m,r.le⟩

private theorem large {z : S} (a : width axis u < 1 / 4) (b : width axis v < 1 / 4)
    (cheap : Axis.cost source axis axis f < 0.262) (k : Silent f u v z) :
    11 / 64 ≤ width axis u := by
  have l : width axis u ≤ 1 := by linarith only [a]
  rcases gap _ ⟨l,u,rfl⟩ with g|g
  · exact False.elim (cheap.not_ge (barriers.2.2.trans
      ((joint_anti source g (by norm_num) b.le (by norm_num)).trans
      (final_bound axis axis source l (by linarith only [b]) k))))
  exact g

/-- At the first substantial mark, the other side can already have
excluded at most one rare report. Two would cost too much later. -/
private theorem cross (a : width axis u < 1 / 4) (b : width axis v < 1 / 4)
    (cheap : Axis.cost source axis axis f < maxExcess exampleCosts)
    (p : Path axis axis f u v) (k : 11 / 64 ≤ width axis v)
    (h : Crosses axis axis f u v (1 / 16) (1 / 16)) : False := by
  obtain ⟨w,c,d,e,g,i,_,m,o,l,r⟩ := h
  have s := (width_le axis g).trans a.le
  have t : width axis c ≤ 1 := by linarith only [s]
  have j : width axis d ≤ 1 := by linarith only [o]
  have y : 11 / 64 ≤ width axis c := by
    rcases gap _ ⟨t,c,rfl⟩ with q|q
    · linarith only [q,m]
    exact q
  have z : width axis d ≤ 1 / 64 := by
    rcases gap _ ⟨j,d,rfl⟩ with q|q
    · exact q
    linarith only [q,o]
  rcases le_or_gt (width axis d) (1/128) with w'|w'
  · have bound := r.lower source j t
    rw [Axis.cost_swap] at bound
    have q := left_anti source w' (show width axis c ∈ Icc (0 : ℝ) 1 from
      ⟨width_nonneg axis c,t⟩)
    have full := (left_anti source (show (1:ℝ)/128 ≤ 1/4 by norm_num)
      (right_mem_Icc.mpr zero_le_one))
    exact cheap.not_ge ((endpoint (by norm_num) (by norm_num) y t lead.1.le
      ((size.2.trans barriers.2.1).le.trans full)).trans (q.trans bound))
  exact (cheap.trans size.2).not_ge (both_small i z w' k b (e.trans g) a l p.fst)

theorem converse {d : ℕ} (h : Transcript d f) :
    maxExcess exampleCosts ≤ Axis.cost source axis axis f := by
  by_contra! cheap
  have c := cheap.trans size.2
  obtain ⟨u,v,z,g,p,a,b⟩ := window (by norm_num) (c.trans barriers.1)
    (c.trans barriers.2.1) h
  have m := large a b c g
  have e : Axis.cost source axis axis (f ∘ Prod.swap) < maxExcess exampleCosts := by
    rwa [Axis.cost_swap]
  have k := large b a (e.trans size.2) g.swap
  rcases p.cuts (1/16) (1/16) (by norm_num) (by norm_num)
    (Or.inl (by linarith only [m])) with q|q
  · exact cross a b cheap p k q
  exact cross b a e p.swap m q

/-- The true minimum over all finite conversations with the two
prescribed copies of the ternary law. Three messages attain it. -/
theorem exact_minimum :
    IsLeast (maxExcess '' (⋃ d, (protocol d).available source mask mask))
      (Priority.left source.p (1/128) (11/64)) := by
  rw [← lead.1]
  refine ⟨⟨_,mem_iUnion.mpr ⟨3,offered⟩,rfl⟩,?_⟩
  rintro _ ⟨z,g,rfl⟩
  obtain ⟨d,h⟩ := mem_iUnion.mp g
  exact on_source (fun f => converse f) h

/-- Exactly three messages are necessary and sufficient here. -/
theorem messages (d : ℕ) :
    (∃ z ∈ (protocol d).available source mask mask,
        maxExcess z = Priority.left source.p (1/128) (11/64)) ↔ 3 ≤ d := by
  constructor
  · rintro ⟨z,h,e⟩
    by_contra! short
    have k := Protocol.monotone (P := protocol d) (Q := protocol 2)
      (fun a => Public.mono a (by omega)) h
    have l := minimum.2 ⟨z,k,rfl⟩
    linarith only [l,e,bracket.1,lead.2.2]
  intro m
  exact ⟨_,Protocol.monotone (P := protocol 3) (Q := protocol d)
    (fun a => Public.mono a m) offered,lead.1⟩

end Rati.Condensation.NoisyParity.Masks.Interactive.ThirdTurn

/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityInteractiveTrace
import Rati.Condensation.ParityInteractiveGap
import Rati.Condensation.ParityDialogueJoint

/-!
# One reply suffices at every noise level
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Interactive
open Real Set Priority TwoReader

variable (n : Noise) {d : ℕ}

/-- Every admissible finite conversation pays at least the price of
one reply. The proof works on the original reports, even with fixed
mask laws and arbitrary decodable private records on extensions. -/
theorem records_lower {U V E : Type} [Fintype U] [Fintype V] [Fintype E]
    {μ : Law U} {ν : Law V} {ρ : Law E} {proj : E → World U V}
    {Y : Finset Bool → Type} {a : (D : Finset Bool) → E → Y D}
    (push : ρ.Push (law n μ ν) proj) (dec : Decodes (fun i => obs i ∘ proj) a)
    (h : Public d proj (a Finset.univ)) :
    Dialogue.value n ≤ worst ρ (fun i => obs i ∘ proj) a := by
  classical
  obtain ⟨T,f,k,e⟩ := h
  let t := Set.rangeFactorization f
  have eq (w z) : t w = t z ↔ f w = f z := Subtype.ext_iff
  have m := Protocol.table_le push dec (s := t)
    (fun w z => (e w z).trans (eq _ _).symm)
  rw [worst_eq_maxExcess]
  exact (converse (n := n) (x := Axis.ofMask μ) (y := Axis.ofMask ν)
    (k.rename eq)).trans (maxExcess_mono m)

/-- The infimum over all finite conversations is the one-reply price. -/
theorem collapse : value n = Dialogue.value n := by
  obtain ⟨U,V,_,_,μ,ν,s,_,_,h,e⟩ := attained n
  refine upper n |>.antisymm ?_
  rw [← e]
  exact records_lower n (law n μ ν).push_id (raw_decodes obs s)
    (d := 6) ⟨_,s,h,by simp [raw]⟩

/-- Two messages are necessary and sufficient to attain the minimum
over arbitrary finite interactions, at every imperfect noise level. -/
theorem reply_iff : price n d = Dialogue.value n ↔ 2 ≤ d := by
  constructor
  · intro e
    by_contra! small
    exact (reply_gain n).not_ge ((antitone n (show d ≤ 1 by omega)).trans_eq
      (e.trans (two n).symm))
  intro k
  exact ((antitone n k).trans_eq (two n)).antisymm
    ((collapse n).symm.trans_le (lower_price n d))

theorem exact_minimum :
    IsLeast (maxExcess '' (⋃ d, (protocol d).attainable n)) (Dialogue.value n) :=
  collapse n ▸ all_minimum n

/-- A sharp additive gap valid for every finite transcript. -/
theorem gap_minimum :
    IsLeast ((fun z => maxExcess z - optimum n) '' (⋃ d, (protocol d).attainable n))
      (max 0 (Dialogue.value n - binEntropy n.p / 2)) := by
  have eq : optimum n = min (binEntropy n.p / 2) (Dialogue.value n) :=
    congrArg Prod.snd (Dialogue.gate_pair n)
  have e : max 0 (Dialogue.value n - binEntropy n.p / 2) = Dialogue.value n - optimum n := by
    rw [eq]
    rcases le_total (Dialogue.value n) (binEntropy n.p / 2) with k|k
    · rw [min_eq_right k,sub_self,max_eq_left (sub_nonpos.mpr k)]
    rw [min_eq_left k,max_eq_right (sub_nonneg.mpr k)]
  rw [e]
  obtain ⟨⟨z,h,a⟩,l⟩ := exact_minimum n
  refine ⟨⟨z,h,congrArg (· - optimum n) a⟩,?_⟩
  rintro _ ⟨t,k,rfl⟩
  exact sub_le_sub (l ⟨t,k,rfl⟩) le_rfl

end Rati.Condensation.NoisyParity.Masks.Interactive

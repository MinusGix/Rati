/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityBinaryFrequent
import Rati.Condensation.ParityBinaryHighTight

/-!
# Any competitive common binary record fills the pinned rectangle

This includes arbitrary randomized extensions. At the crossing the
conclusion requires a frequent label. Strictly above the crossing
that requirement follows from the cost bound alone.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Binary
open Real Set Weak Weak.FlagBound Rati.Learning

open Priority.Diagonal TwoReader

variable {n : Noise} {μ : Law Bool} {E S : Type} [Fintype E]
    {ρ : Law E} {proj : E → World Bool Bool} {s : E → S}

/-- A certificate for a shared record after conditioning on the reports. -/
structure Attains [Fintype S] (n : Noise) (μ : Law Bool) (ρ : Law E)
    (proj : E → World Bool Bool) (s : E → S)
    (T : Channel n (Bool × Bool) (Bool × Bool) S) : Prop where
  left : T.x = Axis.ofMask μ
  right : T.y = Axis.ofMask μ
  law : T.Represents ρ proj s
  costs : max (max T.cost T.swap.cost) T.joint = objective ρ (fun i => obs i ∘ proj) s
  atom : ∃ b, μ.p b = bias n
  tight : ∃ i j, T.Tight (bias n / 2) i j

theorem attainment [Fintype S] (high : crossing.p ≤ n.p) (push : ρ.Push (law n μ μ) proj)
    (cheap : objective ρ (fun i => obs i ∘ proj) s ≤ value n) (heavy : Rise.Heavy n ρ s) :
    ∃ T, Attains n μ ρ proj s T := by
  obtain ⟨w,hw⟩ := surprise high push cheap heavy
  obtain ⟨T,l,r,e,m,c⟩ := as_channel push s (s w)
  have t := c.trans_le cheap
  suffices (∃ b, μ.p b = bias n) ∧ ∃ i j, T.Tight (bias n / 2) i j from
    ⟨T,l,r,m,c,this.1,this.2⟩
  rcases le_total n.p 0.3 with low|up
  · have k : (0.16010956:ℝ) ≤ n.p := Anchor.narrow.1.le.trans high
    have range : n.p ∈ Icc (0.16:ℝ) 0.3 := ⟨by linarith only [k],low⟩
    have a := frequent high range push cheap (hw.trans (min_le_left _ _))
    rw [max_le_iff,max_le_iff] at t
    have u : T.Under (value n) :=
      ⟨by rwa [Channel.mass,e,m.total],t.1.1,t.1.2,t.2⟩
    have b := cover n (by norm_num at k low ⊢; exact ⟨k,low⟩)
    exact (u.locate b (cap high).le l r).tight high range u
  have a : High n := by unfold High corr; linarith only [up]
  have d : T.mass ≤ 2 * Weak.information n := by
    rw [Channel.mass,e,m.total]
    linarith only [hw.trans (min_le_right _ _),log_le_sub_one_of_pos (ρ.mass_pos s w)]
  exact (Channel.contender a d t).tight l r

/-- The label type need not itself be finite. -/
theorem at_value (high : crossing.p ≤ n.p) (push : ρ.Push (law n μ μ) proj)
    (cheap : objective ρ (fun i => obs i ∘ proj) s ≤ value n) (heavy : Rise.Heavy n ρ s) :
    (∃ b, μ.p b = bias n) ∧ objective ρ (fun i => obs i ∘ proj) s = value n := by
  let := Fintype.ofFinite (Set.range s)
  rw [objective_range ρ _ s] at cheap ⊢
  obtain ⟨T,h⟩ := attainment high push cheap heavy.range
  obtain ⟨i,j,a⟩ := h.tight
  exact ⟨h.atom,cheap.antisymm (a.joint.symm.trans_le ((le_max_right _ _).trans_eq h.costs))⟩

theorem fit (high : crossing.p < n.p) (push : ρ.Push (law n μ μ) proj)
    (cheap : objective ρ (fun i => obs i ∘ proj) s ≤ value n) :
    (∃ b, μ.p b = bias n) ∧ objective ρ (fun i => obs i ∘ proj) s = value n :=
  at_value high.le push cheap
    (Rise.heavy_of_lt push (cheap.trans_lt
      ((value_lt_iff n).mpr ((Priority.Diagonal.sign n).mpr high))))

/-- Direct converse for any one shared record. -/
theorem converse (push : ρ.Push (law n μ μ) proj) (s : E → S) :
    value n ≤ objective ρ (fun i => obs i ∘ proj) s := by
  rcases le_total n.p crossing.p with low|high
  · obtain ⟨_,_,least⟩ := common_minimum n Bool
    have k := (least Bool μ le_rfl).trans (fixed_le push
      (raw_decodes (fun i => obs i ∘ proj) s))
    rw [binary_value (low.trans Anchor.narrow.2.le),raw_worst] at k
    exact k
  by_contra! lt
  exact lt.ne (at_value high push lt.le (Rise.heavy_of_lt push (lt.trans_le (le_target n)))).2

end Rati.Condensation.NoisyParity.Masks.Binary

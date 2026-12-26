/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityBinaryLaw
import Rati.Condensation.ParityBinaryCrossing
import Rati.Condensation.ParityFixedMasks

/-!
# Arbitrary hidden extensions near the ordered-test tie
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Binary
open Real Set Weak Weak.FlagBound Rati.Learning

open Priority.Diagonal TwoReader

variable {n : Noise} {U V E S : Type} [Fintype U] [Fintype V] [Fintype E]
    {ρ : Law E} {μ : Law U} {ν : Law V} {proj : E → World U V} {s : E → S}

/-- No change to the three costs. All private and shared randomness
left after conditioning on the reports stays in the cell laws. -/
theorem as_channel [Fintype S] (push : ρ.Push (law n μ ν) proj) (s : E → S) (z : S) :
    ∃ T : Channel n (Bool × U) (Bool × V) S,
      T.x = Axis.ofMask μ ∧ T.y = Axis.ofMask ν ∧ T.z = z ∧ T.Represents ρ proj s ∧
      max (max T.cost T.swap.cost) T.joint = objective ρ (fun i => obs i ∘ proj) s := by
  have u : ρ.Push (Axis.table n (Axis.ofMask μ) (Axis.ofMask ν)) proj := by
    intro w
    have e := Axis.ofMask_push n μ ν w
    rw [Law.push_id] at e
    exact (push w).trans e.symm
  obtain ⟨T,a,b,c,h⟩ := Channel.represent u s z
  refine ⟨T,a,b,c,h,?_⟩
  have l : T.cost = ρ.given s (obs false ∘ proj) :=
    h.cost.trans (congrArg₂ (· - ·) (ρ.H_congr (by simp [obs])) (ρ.H_congr (by simp [obs])))
  have r : T.swap.cost = ρ.given s (obs true ∘ proj) :=
    h.flip.cost.trans (congrArg₂ (· - ·) (ρ.H_congr (by simp [obs])) (ρ.H_congr (by simp [obs])))
  rw [objective,info_reports push,Channel.joint,l,r,h.record]
  rfl

variable {μ : Law Bool} {proj : E → World Bool Bool}

/-- The distance to the selected mark probability costs at least
one sixty-fourth as much in nats. This bound applies to every record
meeting the gate budget with a frequent label. -/
theorem stability (band : Anchor.Band n) (push : ρ.Push (law n μ μ) proj)
    (cheap : objective ρ (fun i => obs i ∘ proj) s ≤ n.target)
    (heavy : Rise.Heavy n ρ s) :
    ∃ b, value n + |μ.p b - bias n| / 64 ≤ objective ρ (fun i => obs i ∘ proj) s := by
  let r := Set.rangeFactorization s
  let := Fintype.ofFinite (Set.range s)
  have part (a b : E) : s a = s b ↔ r a = r b := by simp [r,Set.rangeFactorization]
  have eq : objective ρ (fun i => obs i ∘ proj) s = objective ρ (fun i => obs i ∘ proj) r := by
    have c {X : Type} (f : E → X) : ρ.given s f = ρ.given r f :=
      congrArg (· - ρ.H f) (ρ.H_congr (by simp [part]))
    rw [objective,objective,c,c,ρ.H_congr part]
  have hr : Rise.Heavy n ρ r := by
    obtain ⟨w,e⟩ := heavy
    refine ⟨w,e.trans_eq (Finset.sum_congr rfl ?_)⟩
    intro i _
    split_ifs <;> grind
  rw [eq] at cheap ⊢
  obtain ⟨z,small⟩ := (band.window.concentration push cheap hr).1
  obtain ⟨T,l,u,e,m,c⟩ := as_channel push r z
  rw [← c] at cheap ⊢
  rw [max_le_iff,max_le_iff] at cheap
  exact Channel.stability band l u
    ⟨by rwa [Channel.mass,e,m.total],cheap.1.1,cheap.1.2,cheap.2⟩

/-- A record with a frequent label can meet the ordered-test minimum
only at its prescribed bias, and then only with equality. -/
theorem force_atom (band : Anchor.Band n) (push : ρ.Push (law n μ μ) proj)
    (cheap : objective ρ (fun i => obs i ∘ proj) s ≤ value n)
    (heavy : Rise.Heavy n ρ s) :
    (∃ b, μ.p b = bias n) ∧ objective ρ (fun i => obs i ∘ proj) s = value n := by
  obtain ⟨b,h⟩ := stability band push (cheap.trans (le_target n)) heavy
  have eq := h.trans cheap
  have p : |μ.p b - bias n| = 0 := le_antisymm (by linarith only [eq]) (abs_nonneg _)
  exact ⟨⟨b,sub_eq_zero.mp (abs_eq_zero.mp p)⟩,le_antisymm cheap (by linarith only [h,p])⟩

/-- The ordered-test minimum bounds every common binary law on this
interval. The shared alphabet and the finite extension are both arbitrary. -/
theorem lower (band : Anchor.Band n) (push : ρ.Push (law n μ μ) proj) (s : E → S) :
    value n ≤ objective ρ (fun i => obs i ∘ proj) s := by
  by_contra! cheap
  have h := Rise.heavy_of_lt push (cheap.trans_le (le_target n))
  exact cheap.ne (force_atom band push cheap.le h).2

theorem no_saving (μ : Law Bool) : ¬ Weak.CanSave crossing μ μ := by
  rintro ⟨_,_,ρ,_,_,a,push,d,cheap⟩
  have le := lower Anchor.start push (a Finset.univ)
  rw [Anchor.critical] at le
  exact cheap.not_ge (le.trans (TwoReader.lower ρ d))

end Rati.Condensation.NoisyParity.Masks.Binary

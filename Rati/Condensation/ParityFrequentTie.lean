/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityPinFormula

/-!
# The two types of candidate at equality

Use a closed surprise bound. It includes a possible tie that exactly
spends both singleton budgets. Outside that bound the noise must be at
or below the crossing, and both singleton budgets must be exhausted.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks
open Real Set Priority TwoReader

variable {E F S : Type} [Fintype E] [Fintype F] {n : Noise} {ρ : Law E} {s : E → S}

/-- At least one realized label has surprise at most twice the pin score. -/
def Frequent (n : Noise) (ρ : Law E) (s : E → S) : Prop :=
  ∃ z, 0 < ρ.mass s z ∧ -log (ρ.mass s z) ≤ 2 * pinScore n

theorem Frequent.realized : Frequent n ρ s ↔ ∃ w, -log (ρ.mass s (s w)) ≤ 2 * pinScore n := by
  constructor
  · rintro ⟨z,h,m⟩
    obtain ⟨w,rfl⟩ := (ρ.mass_pos_iff s z).mp h
    exact ⟨w,m⟩
  rintro ⟨w,m⟩
  exact ⟨s w,ρ.mass_pos _ _,m⟩

theorem Frequent.same {τ : Law F} {t : F → S}
    (a : Frequent n ρ s) (h : ρ.SameLaw s τ t) : Frequent n τ t := by
  obtain ⟨z,p,q⟩ := a
  exact ⟨z,by rw [← h]; exact ⟨p,q⟩⟩

theorem Frequent.rename {D : Type} {t : E → D} (a : Frequent n ρ s)
    (h : ∀ w z, s w = s z ↔ t w = t z) : Frequent n ρ t := by
  obtain ⟨w,m⟩ := Frequent.realized.mp a
  refine Frequent.realized.mpr ⟨w,?_⟩
  classical
  simpa only [Law.mass,h] using m

variable {U V : Type} [Fintype U] [Fintype V] {μ : Law U} {ν : Law V} {proj : E → World U V}

theorem no_frequent_low (push : ρ.Push (law n μ ν) proj)
    (low : binEntropy n.p ≤ log 2 / 2)
    (cheap : objective ρ (fun i => obs i ∘ proj) s ≤ pinScore n) : ¬ Frequent n ρ s := by
  intro freq
  obtain ⟨w,h⟩ := Frequent.realized.mp freq
  rw [objective,info_reports push,max_le_iff,max_le_iff] at cheap
  have cap := (pinScore_budget n).2
  have a := gain_of_frequent push s low (by linarith only [cheap.1.1,cheap.1.2,cap])
    (e := w) (by linarith only [cap,h])
  unfold gain at a
  linarith only [a,cheap.2,low,cap]

theorem saturate_of_infrequent (push : ρ.Push (law n μ ν) proj)
    (none : ¬ Frequent n ρ s) (a : ρ.given s (obs false ∘ proj) ≤ pinScore n)
    (b : ρ.given s (obs true ∘ proj) ≤ pinScore n) :
    n.p ≤ star.p ∧ ρ.given s (obs false ∘ proj) = pinScore n ∧
      ρ.given s (obs true ∘ proj) = pinScore n := by
  have cap : 2 * pinScore n ≤ binEntropy n.p := by linarith only [(pinScore_budget n).2]
  have every (w : E) : 2 * pinScore n < -log (ρ.mass s (s w)) :=
    lt_of_not_ge fun le => none (Frequent.realized.mpr ⟨w,le⟩)
  have total : 2 * pinScore n ≤ ρ.given s (obs false ∘ proj) + ρ.given s (obs true ∘ proj) := by
    by_contra! lt
    obtain ⟨w,h⟩ := common_label_of_le push s cap lt
    exact (every w).not_ge h.le
  refine ⟨?_,by linarith only [a,b,total],by linarith only [a,b,total]⟩
  by_contra! hi
  have lt := ((pinScore_pinned n hi.le).improves hi).trans_le (min_le_left _ _)
  have ne : Finset.univ.Nonempty (α := E) := by
    have : Nonempty E := by by_contra! empty; simpa using ρ.p.sum_eq_one
    exact Finset.univ_nonempty
  obtain ⟨w,_,minim⟩ := Finset.univ.exists_min_image (fun e => -log (ρ.mass s (s e))) ne
  obtain ⟨e,h⟩ := common_label_of_le push s
    (min_le_left (binEntropy n.p) (-log (ρ.mass s (s w)))) (lt_min
      (by linarith only [lt,a,b]) (by linarith only [every w,a,b]))
  exact (minim e (Finset.mem_univ _)).not_gt (h.trans_le (min_le_right _ _))

variable {I J : Type} [Fintype I] [Fintype J] {x : Axis I} {y : Axis J} {t : I × J → S}

theorem Axis.saturate_of_infrequent (none : ¬ Frequent n (Axis.table n x y) t)
    (cheap : Axis.cost n x y t ≤ pinScore n) :
    (Axis.table n x y).given t Prod.fst = pinScore n ∧
      (Axis.table n x y).given t Prod.snd = pinScore n := by
  obtain ⟨U,V,_,_,μ,ν,l,r,h,_⟩ := Axis.realize n x y
  have a := h.refine_given t (x := Prod.fst) (y := obs false)
    (fun _ _ eq => congrArg l (Sum.inl.inj eq))
  have b := h.refine_given t (x := Prod.snd) (y := obs true)
    (fun _ _ eq => congrArg r (Sum.inr.inj eq))
  rw [Axis.cost,max_le_iff,max_le_iff] at cheap
  obtain ⟨_,p,q⟩ := Masks.saturate_of_infrequent (law n μ ν).push_id
    (fun e => none (e.same (h.mass t))) (a.trans cheap.1.1) (b.trans cheap.1.2)
  exact ⟨cheap.1.1.antisymm (p.ge.trans a),cheap.1.2.antisymm (q.ge.trans b)⟩

end Rati.Condensation.NoisyParity.Masks

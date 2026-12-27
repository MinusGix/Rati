/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityInteractiveOneMaskPolicy

/-!
# All one-mask optima on the original table
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Interactive.OneMask
open Real Set Priority Priority.Diagonal Parallel TwoReader

open Local

variable {U S : Type} [Fintype U] {μ : Law U} {n : Noise} {s : World U Unit → S}

private theorem second_width {B : Type} (g : Bool × Unit → B) :
    let y := Axis.ofMask (uniform Unit)
    ∃ b, Parallel.width y (miss g b) ≤ 1 := by
  intro y
  let b := g (false,())
  have a : rate y (miss g b) false = 0 := by
    apply (rate_zero y).mpr
    rintro ⟨i,⟨⟩⟩ e
    change i = false at e
    simp [miss,hit,b,e]
  exact ⟨b,by rw [Parallel.width,a,zero_add]; exact (rate_mem _ _ _).2⟩

/-- Equality forces the first partition to be a single pure mark.
Only the reply on the frequent first branch enters this part of the
proof. Extra labels on the first side would overcharge the receiver. -/
theorem first {A B : Type} [Finite A] [Finite B] (f : Bool × U → A) (g : A → Bool × Unit → B)
    (ok : maxExcess (raw n μ (Dialogue.talk f g)) ≤ value n) :
    ∃ u, Pure (Axis.ofMask μ) u (width n) ∧ ∀ i j, f i = f j ↔ u i = u j := by
  let x := Axis.ofMask μ
  let y := Axis.ofMask (uniform Unit)
  have cap := maxExcess_le.mp ok
  have paid : charge n x y f ≤ value n :=
    (Dialogue.second_cost n x y f g).symm.trans_le cap.2.1
  obtain ⟨a,pop⟩ := popular n x y (paid.trans (bit_bound n).le)
  have l : Parallel.width x (miss f a) ≤ 1 := by rw [miss_mass]; linarith only [pop]
  obtain ⟨b,k⟩ := second_width (g a)
  let q := Parallel.width x (miss f a)
  let r := Parallel.width y (miss (g a) b)
  have v : Dialogue.prices n q r ≤ raw n μ (Dialogue.talk f g) :=
    ⟨Dialogue.focus_cost n x y f g a b l k,
      (miss_charge n x y f a l).trans_eq (Dialogue.second_cost n x y f g).symm,
      Dialogue.focus_joint n x y f g a b l k⟩
  have t := (optimal_rates ⟨width_nonneg x _,l⟩ (width_unit ⟨k,_,rfl⟩)
    ((maxExcess_mono v).trans ok)).1
  exact ⟨_,exact_charge n x y (f := f) (a := a) t (width_unit_mem n).2 paid⟩

theorem of_exchange (h : Transcript.Reply s) (b : maxExcess (raw n μ s) ≤ value n) :
    Form n μ s := by
  obtain ⟨A,B,_,_,f,g,e⟩ := h
  have k : raw n μ s = raw n μ (Dialogue.talk f g) := tableCosts_congr _ _ _ e
  obtain ⟨u,a,d⟩ := first f g ((congrArg maxExcess k).symm.trans_le b)
  obtain ⟨i,j,w⟩ := branches f g u d
  have t (v z) := (e v z).trans (w v z)
  have eq : raw n μ s = raw n μ (record u i j) := tableCosts_congr _ _ _ t
  exact ⟨_,_,_,a,allowed a ((congrArg maxExcess eq).symm.trans_le b),t⟩

/-- Even if the initial transcript was computed using extra turns,
the second cost is tight on its pooled two-message version. Tightness
preserves every original distinction. -/
theorem of_rectangle (h : Rectangular s) (b : maxExcess (raw n μ s) ≤ value n) :
    Form n μ s := by
  have r := Rectangular.small (by simp : Fintype.card (Bool × Unit) ≤ 2) s
  obtain ⟨l,k,j⟩ := ask_costs n (Axis.ofMask μ) (Axis.ofMask (uniform Unit)) h r
  have e : raw n μ (Rectangular.ask s) ≤ raw n μ s := ⟨l.le,k,j.le⟩
  have f := of_exchange (Rectangular.ask_reply s) ((maxExcess_mono e).trans b)
  have t := f.costs.2.1
  have p := (h.tight (Axis.table n (Axis.ofMask μ) (Axis.ofMask (uniform Unit))) r).mp
    (k.antisymm ((maxExcess_le.mp b).2.1.trans_eq t.symm))
  obtain ⟨u,a,c,g,o,m⟩ := f
  exact ⟨u,a,c,g,o,fun w z => (Iff.intro (fun k => h.keeps r k) (fun k => p k)).trans (m w z)⟩

theorem optimal_iff {d} (h : Transcript d s) :
    maxExcess (raw n μ s) = value n ↔ Form n μ s :=
  ⟨fun e => of_rectangle h.rectangular e.le,Form.price⟩

end Rati.Condensation.NoisyParity.Masks.Interactive.OneMask

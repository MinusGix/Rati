/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityOptimalMasks
import Rati.Condensation.ParityPeak

/-!
# The exact remaining condition for the value and all optimizers

The small-table shape assertion also follows from the classification.
A pair of mask laws can sample the two axes independently. Restricting
a pair of flags back to those axes preserves the form of its partition.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks
open Real Set Priority TwoReader

open Weak

/-- Value and equality cases for all decodable systems, on all finite
extensions of all pairs of independent private masks. -/
def FullSolution (n : Noise) : Prop :=
  optimum n = pinScore n ∧
  ∀ {E U V : Type} [Fintype E] [Fintype U] [Fintype V] {μ : Law U} {ν : Law V}
    {ρ : Law E} {proj : E → World U V} {Y : Finset Bool → Type} {a : (B : Finset Bool) → E → Y B},
    ρ.Push (law n μ ν) proj → Decodes (fun i => obs i ∘ proj) a →
      (worst ρ (fun i => obs i ∘ proj) a = optimum n ↔
        OptimalShared n μ ν proj (a Finset.univ) ∧
        ∀ i, Function.FactorsThrough (a {i}) (fun w => (a Finset.univ w, obs i (proj w))))

variable {n : Noise}

theorem TiesOnFour.solution (h : TiesOnFour n) : FullSolution n :=
  ⟨h.value,fun push dec => h.optimal_iff push dec⟩

/-- Restriction to selected rows and columns preserves a local
partition. We use one preimage of each row and column. -/
private theorem restrict_flags {I J K L S D : Type} {s : I × J → S} {t : K × L → D}
    (l : I → K) (r : J → L)
    (same : ∀ a b, s a = s b ↔ t (l a.1, r a.2) = t (l b.1, r b.2))
    (form : LocalTable t) : LocalTable s := by
  obtain ⟨u,v,eq⟩ := form
  refine ⟨u ∘ l,v ∘ r,fun a b => (same a b).trans ?_⟩
  exact eq _ _

theorem FullSolution.flags (h : FullSolution n) : FlagsOnFour n := by
  intro I J _ _ x y s _ _ cheap freq
  obtain ⟨U,V,_,_,μ,ν,l,r,push,_⟩ := Axis.realize n x y
  let e := fun w : World U V => (l w.1,r w.2)
  let t := s ∘ e
  have cost : worst (law n μ ν) obs (raw obs t) = optimum n := by
    refine le_antisymm ?_ (optimum_le (law n μ ν).push_id (raw_decodes obs t))
    rw [h.1,raw_worst]
    exact (Axis.cost_of_sampling s push).trans cheap
  have form := ((h.2 (law n μ ν).push_id (raw_decodes obs t)).mp cost).1
  have same (a b) : t a = t b ↔ raw obs t Finset.univ a = raw obs t Finset.univ b := by simp [raw]
  rcases form with ⟨lo,g⟩|⟨_,f,p,eq⟩
  · exact (g.infrequent (law n μ ν).push_id lo
      ((freq.same (Law.SameLaw.symm (push.mass s))).rename same)).elim
  have eq' (a b) : t a = t b ↔ f a = f b := by rw [same,eq]; rfl
  have neI : Nonempty I := by by_contra! empty; simpa using x.marginal.p.sum_eq_one
  have neJ : Nonempty J := by by_contra! empty; simpa using y.marginal.p.sum_eq_one
  obtain ⟨i⟩ := neI
  obtain ⟨j⟩ := neJ
  choose L hL using fun a => push.surjective (a,j)
  choose R hR using fun b => push.surjective (i,b)
  let u := fun a => (L a).1
  let v := fun b => (R b).2
  have left (a) : l (u a) = a := congrArg Prod.fst (hL a)
  have right (b) : r (v b) = b := congrArg Prod.snd (hR b)
  have agrees (a b : I × J) : s a = s b ↔ f (u a.1,v a.2) = f (u b.1,v b.2) := by
    rw [← eq']
    simp [t,e,left,right]
  rcases p with ⟨a,b,_,w⟩|⟨a,b,_,w⟩
  · exact Or.inl (restrict_flags u v agrees ⟨a,b,w⟩)
  exact Or.inr (restrict_flags (t := f ∘ Prod.swap) v u (fun a b => agrees a.swap b.swap) ⟨a,b,w⟩)

/-- At a single noise level the small-table test is necessary as
well as sufficient. -/
theorem fullSolution_iff (n : Noise) : FullSolution n ↔ FlagsOnFour n :=
  ⟨FullSolution.flags,fun check => TiesOnFour.solution (tiesOnFour_iff.mpr check)⟩

/-- Exact boundary for *all* optimizers. The analytic tails require
no external tests. The interior test only asks about label patterns. -/
theorem allSolutions_iff : (∀ n : Noise, FullSolution n) ↔ MiddleFlags :=
  ⟨fun h n _ _ => (h n).flags,fun check n => TiesOnFour.solution (check.all n)⟩

/-- A sufficient price test in the form used by the search.
Only tables without a local flag representation need a strict
certificate. The prices and affine bounds may depend on the table. -/
theorem FlagsOnFour.of_prices
    (cover : ∀ {I J : Type} [Fintype I] [Fintype J] (x : Axis I) (y : Axis J)
      (s : I × J → Fin 16), Fintype.card I ≤ 4 → Fintype.card J ≤ 4 →
      ¬ LocalTable s → ¬ LocalTable (s ∘ Prod.swap) →
      ∀ z, 1 - (Axis.table n x y).mass s z ≤ 0.356 →
      ∃ (w : Prices) (u v : ℝ), pinScore n ≤ u ∧ v ≤ log 2 - binEntropy n.p - pinScore n ∧
        0 < w.adjusted u v (Axis.table n x y) Prod.fst Prod.snd s z) : FlagsOnFour n := by
  rintro I J _ _ x y s a b cheap ⟨z,pos,le⟩
  by_contra! nonlocal
  have lower := (log_le_log_iff (by norm_num : (0 : ℝ) < 1 - 0.356) pos).mp
    (by linarith only [pinScore_cap n,le])
  have rare : 1 - (Axis.table n x y).mass s z ≤ 0.356 := by linarith
  obtain ⟨w,u,v,hu,hv,ok⟩ := cover x y s a b nonlocal.1 nonlocal.2 z rare
  exact (w.exclude_tie n x y s z hu hv rare ok).not_ge cheap

end Rati.Condensation.NoisyParity.Masks

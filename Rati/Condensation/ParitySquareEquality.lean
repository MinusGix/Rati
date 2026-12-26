/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParitySquareSections

/-!
# Exact charges on every square

If no label has surprise at most the binary noise entropy then every
nonconstant section pays at least that entropy in singleton costs.
A constant section would lose strictly in the gain comparison. At
equality all conditional surprise bounds are therefore sharp.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks
open Real Set TwoReader

namespace Sections
open Rati.Learning

variable {U V E S K : Type} [Fintype U] [Fintype V] [Fintype E] [Fintype K]
    {n : Noise} {μ : Law U} {ν : Law V} {ρ : Law E} {κ : Law K} {proj : E → World U V}
    {read : World U V × K → E} {s : E → S}

private theorem each_eq {A : Type} [Fintype A] (α : Law A) {f g : A → ℝ}
    (le : ∀ a, f a ≤ g a) (rev : α.p.expect g ≤ α.p.expect f) (a : A) : f a = g a := by
  have eq := (α.p.expect_mono le).antisymm rev
  have at_a := (Finset.sum_eq_sum_iff_of_le (s := Finset.univ)
    (f := fun i => α.p i * f i) (g := fun i => α.p i * g i)
    (fun i _ => mul_le_mul_of_nonneg_left (le i) (α.p.nonneg i))).mp eq a (Finset.mem_univ _)
  exact mul_left_cancel₀ (α.pos a).ne' at_a

private def price (n : Noise) (ρ : Law E) (s : E → S) (e : E) :=
  -log (ρ.mass s (s e)) - binEntropy n.p

/-- Pointwise lower bound with the exact boundary condition retained. -/
private theorem cost_price (a : ∀ w, binEntropy n.p < -log (ρ.mass s (s w)))
    (e : Bool × Bool → E) :
    let f := s ∘ e
    gain (square n) f Prod.fst Prod.snd ≤ (square n).p.expect (price n ρ s ∘ e) ∧
    (gain (square n) f Prod.fst Prod.snd = (square n).p.expect (price n ρ s ∘ e) →
      binEntropy n.p ≤ (square n).given f Prod.fst + (square n).given f Prod.snd) := by
  let f := s ∘ e
  by_cases z : (square n).H f = 0
  · have pos : 0 < (square n).p.expect (price n ρ s ∘ e) :=
      Finset.sum_pos (fun w _ => mul_pos ((square n).pos w) (sub_pos.mpr (a (e w))))
        Finset.univ_nonempty
    have nn (x : Bool × Bool → Bool) : 0 ≤ (square n).given f x :=
      sub_nonneg.mpr ((square n).H_mono (fun _ _ h => congrArg Prod.snd h))
    have neg : gain (square n) f Prod.fst Prod.snd < (square n).p.expect (price n ρ s ∘ e) := by
      rw [gain,z]
      linarith only [nn Prod.fst,nn Prod.snd,pos]
    exact ⟨neg.le,fun eq => (neg.ne eq).elim⟩
  have b := square_boundary n f z
  have c := cross_entropy (square n) ρ f s (Set.range_comp_subset_range _ _)
  refine ⟨?_,fun _ => b⟩
  change gain (square n) f Prod.fst Prod.snd ≤ _
  simp only [gain,Function.comp_def,price,ProbDist.expect_sub,ProbDist.expect_const]
  exact sub_le_sub c b

variable (h : Sample n μ ν ρ proj κ read)
    (a : ∀ w, binEntropy n.p < -log (ρ.mass s (s w)))
    (b : ρ.given s (obs false ∘ proj) + ρ.given s (obs true ∘ proj) ≤ binEntropy n.p)

include h a b

theorem Sample.boundary (m : Index U V K) :
    binEntropy n.p ≤ (square n).given (s ∘ pick read m) Prod.fst +
      (square n).given (s ∘ pick read m) Prod.snd := by
  apply (cost_price a (pick read m)).2
  apply each_eq ((μ.prod ν).prod κ) (fun i => (cost_price a (pick read i)).1) _ m
  rw [h.average]
  apply le_trans _ (h.gain_le s)
  change ρ.p.expect (fun e => -log (ρ.mass s (s e)) - binEntropy n.p) ≤ _
  rw [ProbDist.expect_sub,ProbDist.expect_const]
  exact sub_le_sub_left b (ρ.H s)

omit a b in
theorem Sample.cost (m : Index U V K) (i : Bool) :
    (square n).given (s ∘ pick read m) ((obs i ∘ proj) ∘ pick read m) =
      (square n).given (s ∘ pick read m) (if i then Prod.snd else Prod.fst) := by
  have row (w z : Bool × Bool) : ((obs i ∘ proj) ∘ pick read m) w =
      ((obs i ∘ proj) ∘ pick read m) z ↔
      (if i then Prod.snd else Prod.fst) w = (if i then Prod.snd else Prod.fst) z := by
    cases i <;> simp [obs,pick,h.base]
  refine congrArg₂ (· - ·) ((square n).H_congr ?_) ((square n).H_congr row)
  intro w z
  simp only [Prod.mk.injEq,row]

/-- Each reader pays the exact original surprise on every section. -/
theorem Sample.charges (m : Index U V K) (i : Bool) :
    (square n).given (s ∘ pick read m) ((obs i ∘ proj) ∘ pick read m) =
      (square n).p.expect (ρ.charge s (obs i ∘ proj) ∘ pick read m) := by
  let e := pick read
  let C := fun j => ρ.charge s (obs j ∘ proj)
  let u := fun j k => (square n).given (s ∘ e k) ((obs j ∘ proj) ∘ e k)
  let v := fun j k => (square n).p.expect (C j ∘ e k)
  have le (j k) : u j k ≤ v j k := ρ.given_le_charge (square n) _ s _
  have sum (k) : binEntropy n.p ≤ u false k + u true k := by
    unfold u e
    rw [h.cost,h.cost]
    exact h.boundary a b k
  have bound (k) : binEntropy n.p ≤ v false k + v true k :=
    (sum k).trans (add_le_add (le false k) (le true k))
  have eq := each_eq ((μ.prod ν).prod κ) bound (by
    unfold v e C
    rw [ProbDist.expect_add,h.average,h.average,Law.expect_charge,Law.expect_charge,
      ProbDist.expect_const]
    exact b) m
  change u i m = v i m
  cases i <;> linarith only [eq,le false m,le true m,sum m]

end Sections

end Rati.Condensation.NoisyParity.Masks

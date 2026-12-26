/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityReturnTrial
import Rati.Condensation.ParityTrial

/-!
# Checking the savings of a rounded pair

The two biases may come from any calculation. The certificate uses
only rational arithmetic with outward bounds on the three costs.
Its guarantee is relative to the unrestricted minimum.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Priority.Budget
open Real Set TwoReader Rati.Condensation.Bracket

namespace Capture
open Trial

/-- Outward bounds on the better of the gate and silence. -/
def base (p : ℚ) : Bounds :=
  let g := scale (1/2) (Bracket.binary p)
  let i := add (ln 2) (neg (Bracket.binary p))
  ⟨min g.lo i.lo,min g.hi i.hi⟩

variable {n : Noise} {p q r f u : ℚ}

theorem base_spec (sample : n.p = p) : Holds (base p) n.target := by
  have e := binary_spec (noise_mem sample)
  have a := e.scale (by norm_num : (0 : ℚ) ≤ 1/2)
  have b := two.add e.neg
  rw [← sub_eq_add_neg] at b
  rw [show (((1/2 : ℚ) : ℝ) * binEntropy p) = binEntropy p / 2 by push_cast; ring] at a
  unfold Holds base Noise.target
  rw [sample]
  push_cast
  exact ⟨min_le_min a.1 b.1,min_le_min a.2 b.2⟩

/-- Check a cost ceiling u and a share f of the best possible saving
using only this trial's costs and the old minimum. -/
def check (p q r f u : ℚ) : Bool :=
  let a := firstB p q r
  let b := otherB p q
  let j := jointB p q r
  let m := min (min a.lo b.lo) j.lo
  let c := max (max a.hi b.hi) j.hi
  let l := (3*j.lo + m)/4
  decide (q ∈ Ioo (0 : ℚ) 1 ∧ r ∈ Ioo (0 : ℚ) 1 ∧ 0 ≤ f ∧ 0 ≤ m ∧
    c < (base p).lo ∧ c ≤ u ∧ f*((base p).hi-l) ≤ (base p).lo-c)

theorem checked_cost (sample : n.p = p) (test : check p q r f u) :
    cost n.p q r ≤ u ∧ cost n.p q r < n.target ∧
    (f : ℝ) * (n.target - optimum n) ≤ n.target - cost n.p q r := by
  simp only [check,decide_eq_true_eq] at test
  obtain ⟨hq,hr,hf,hm,hc,hu,h⟩ := test
  obtain ⟨a,b,j,_⟩ := cost_estimates sample hq hr
  have old := base_spec sample
  have ca := (Rat.cast_le (K := ℝ)).mpr hm
  have cb := (Rat.cast_lt (K := ℝ)).mpr hc
  have cd := (Rat.cast_le (K := ℝ)).mpr hu
  have ce := (Rat.cast_le (K := ℝ)).mpr h
  push_cast at ca cb cd ce
  have m := min_le_min (min_le_min a.1 b.1) j.1
  have c := max_le_max (max_le_max a.2 b.2) j.2
  have lower := ca.trans m
  have higher := c.trans_lt (cb.trans_le old.1)
  rw [le_min_iff,le_min_iff] at lower
  have w := higher.le
  rw [max_le_iff,max_le_iff] at w
  rw [← sample] at lower w
  have bound := (refined (n := n) (Trial.unit hq) (Trial.unit hr)
    ⟨lower.1.1,w.1.1⟩ ⟨lower.1.2,w.1.2⟩ ⟨lower.2,w.2⟩).1
  dsimp only [quarter] at bound
  rw [sample] at bound
  have l := (div_le_div_of_nonneg_right
    (add_le_add (mul_le_mul_of_nonneg_left j.1 (show (0 : ℝ) ≤ 3 by norm_num)) m)
      (show (0 : ℝ) ≤ 4 by norm_num)).trans bound
  rw [sample,cost]
  exact ⟨c.trans cd,higher,(mul_le_mul_of_nonneg_left (sub_le_sub old.2 l)
    (Rat.cast_nonneg.mpr hf)).trans (ce.trans (sub_le_sub old.1 c))⟩

/-- The check certifies actual finite independent laws of the specified
biases and actual decodable records. No approximation theorem is assumed. -/
theorem binary (sample : n.p = p) (test : check p q r f u) :
    ∃ μ ν : Law Bool,
      μ.mass id true = q ∧ ν.mass id true = r ∧
      Decodes obs (raw obs (priority (id : Bool → Bool) (id : Bool → Bool))) ∧
      let c := worst (law n μ ν) obs (raw obs (priority id id))
      c ≤ u ∧ c < n.target ∧ (f : ℝ) * (n.target - optimum n) ≤ n.target - c := by
  have a := checked_cost sample test
  simp only [check,decide_eq_true_eq] at test
  obtain ⟨hq,hr,_⟩ := test
  let μ := coin q (Rat.cast_pos.mpr hq.1) (by exact_mod_cast hq.2)
  let ν := coin r (Rat.cast_pos.mpr hr.1) (by exact_mod_cast hr.2)
  refine ⟨μ,ν,μ.push_id true,ν.push_id true,raw_decodes _ _,?_⟩
  dsimp only
  rw [worst_eq,μ.push_id,ν.push_id]
  exact a

/-- Trials at p = 1/5. The last two entries in each row specify a
lower bound on the share of the saving and an upper bound on cost. -/
structure Offer where
  q : ℚ
  r : ℚ
  share : ℚ
  ceiling : ℚ

def offers : List Offer :=
  [⟨0.0907,0.0997,0.91,0.175461⟩,
   ⟨0.08986,0.09874,0.991,0.174267⟩,
   ⟨0.089764,0.098625,0.9997,0.1741301⟩,
   ⟨0.0897619,0.0986225,0.99998,0.17412704⟩,
   ⟨0.08976172,0.09862229,0.999999,0.174126785⟩]

theorem checked : offers.all (fun x => check 0.2 x.q x.r x.share x.ceiling) := by
  decide +kernel

theorem offers_spec {x : Offer} (hx : x ∈ offers) (sample : n.p = 0.2) :
    ∃ μ ν : Law Bool,
      μ.mass id true = x.q ∧ ν.mass id true = x.r ∧
      Decodes obs (raw obs (priority (id : Bool → Bool) (id : Bool → Bool))) ∧
      let c := worst (law n μ ν) obs (raw obs (priority id id))
      c ≤ x.ceiling ∧ c < n.target ∧
      (x.share : ℝ) * (n.target - optimum n) ≤ n.target - c :=
  binary (p := 0.2) (by norm_num at sample ⊢; exact sample) (List.all_eq_true.mp checked x hx)

end Capture

end Rati.Condensation.NoisyParity.Masks.Priority.Budget

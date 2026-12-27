/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Learning.PriorFamily
import Rati.Learning.DisclosureGains

/-!
# Binary disclosure with partial information about the prior
-/

noncomputable section
namespace Rati.Learning.Channel

open Set

namespace Band

/-- Unnormalized binary priors with fixed total mass t.
The mass of state zero is between l and h. -/
def weights (l h t : ℝ) : Set (Bool → ℝ) :=
  {w | w false ∈ Icc l h ∧ w false + w true = t}

variable {s : Bool → ℝ} {l h t : ℝ}
  (a : 0 ≤ l) (b : l ≤ h) (c : h ≤ t)
  (p : 0 < s false) (q : 0 < s true)

theorem convex (l h t : ℝ) : Convex ℝ (weights l h t) := by
  rintro u ⟨m,x⟩ v ⟨n,y⟩ i j r z e
  refine ⟨convex_Icc l h m n r z e,?_⟩
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  linear_combination i * x + j * y + t * e

include a c in
theorem nonneg (w : Bool → ℝ) (d : w ∈ weights l h t) (x : Bool) : 0 ≤ w x := by
  cases x
  · exact a.trans d.1.1
  linarith only [d.1.2,d.2,c]

/-- Three caps on the same guessing problem. -/
def scale (s : Bool → ℝ) (l h t : ℝ) :=
  min (t / (s false + s true)) (min (h / s true) ((t-l) / s false))

include p q in
theorem le_scale (w : Bool → ℝ) (d : w ∈ weights l h t) :
    guessScale s w ≤ scale s l h t := by
  have x := (le_div_iff₀ q).mp (min_le_left (w false / s true) (w true / s false))
  have y := (le_div_iff₀ p).mp (min_le_right (w false / s true) (w true / s false))
  refine le_min ((le_div_iff₀ (add_pos p q)).mpr ?_) (le_min
    ((le_div_iff₀ q).mpr (x.trans d.1.2)) ((le_div_iff₀ p).mpr (y.trans ?_)))
  · rw [mul_add,add_comm]
    exact (add_le_add x y).trans_eq d.2
  linarith only [d.1.1,d.2]

include p q b in
theorem attain_scale : ∃ w ∈ weights l h t, guessScale s w = scale s l h t := by
  let r := scale s l h t
  let m := max l (r * s true)
  let w (x : Bool) := if x then t-m else m
  have f : r * (s false + s true) ≤ t :=
    (le_div_iff₀ (add_pos p q)).mp (min_le_left _ _)
  have g : r * s true ≤ h := (le_div_iff₀ q).mp ((min_le_right _ _).trans (min_le_left _ _))
  have k : r * s false ≤ t-l := (le_div_iff₀ p).mp ((min_le_right _ _).trans (min_le_right _ _))
  have d : w ∈ weights l h t := ⟨⟨le_max_left _ _,max_le b g⟩,show m + (t-m) = t by ring⟩
  refine ⟨w,d,(le_scale p q w d).antisymm (le_min
    ((le_div_iff₀ q).mpr (le_max_right l _)) ((le_div_iff₀ p).mpr ?_))⟩
  change r * s false ≤ t-m
  rw [le_sub_comm]
  exact max_le (le_sub_comm.mp k) (by linarith only [f])

variable {Z : Type} [Fintype Z] [Nonempty Z] (hs : ∀ x, 0 ≤ s x ∧ s x ≤ 1)

include a b c p q

/-- The same choice of prior works simultaneously against every
target channel. The scale is the minimum of the three budgets. -/
theorem sharp (K : Channel Bool Z ℝ) :
    let d := scale s l h t * max 0 (s false * s true - overlap s K)
    IsGreatest ((disclosure s hs).gainsOn K (weights l h t)) d ∧
    IsLeast {ε | (disclosure s hs).SimulatesOn K (weights l h t) ε} d := by
  suffices z : IsGreatest ((disclosure s hs).gainsOn K (weights l h t))
      (scale s l h t * max 0 (s false * s true - overlap s K)) from
    ⟨z,least_of_greatest (convex _ _ _) (nonneg a c) z⟩
  constructor
  · obtain ⟨w,r,e⟩ := attain_scale b p q
    exact mem_iUnion₂.mpr ⟨w,r,by rw [← e]; exact (disclosure_gains _ hs K (nonneg a c _ r)).1⟩
  intro x hx
  obtain ⟨w,r,f⟩ := mem_iUnion₂.mp hx
  exact ((disclosure_gains _ hs K (nonneg a c _ r)).2 f).trans
    (mul_le_mul_of_nonneg_right (le_scale p q w r) (le_max_left _ _))

end Band

/-- For a hidden bit compared with a perfect observation, testing
only the two point masses gives zero gain. A single simulator for
both point masses nevertheless pays one half. -/
theorem endpoint_gap :
    let K := disclosure (fun _ : Bool => (1 : ℝ)) (fun _ => ⟨zero_le_one,le_rfl⟩)
    let L := Channel.id (Θ := Bool) (R := ℝ)
    let W := range fun x : Bool => (ProbDist.dirac (R := ℝ) x).prob
    IsGreatest (K.gainsOn L W) 0 ∧ IsLeast {ε | K.SimulatesOn L W ε} (1 / 2) := by
  let s (_ : Bool) := (1 : ℝ)
  have b : ∀ x, 0 ≤ s x ∧ s x ≤ 1 := fun _ => ⟨zero_le_one,le_rfl⟩
  let K := disclosure s b
  let L := Channel.id (Θ := Bool) (R := ℝ)
  let W := range fun x : Bool => (ProbDist.dirac (R := ℝ) x).prob
  have h (x : Bool) : IsGreatest (K.gains L (ProbDist.dirac x).prob) 0 := by
    have t := disclosure_gains s b L (ProbDist.dirac (R := ℝ) x).nonneg
    have z : guessScale s (ProbDist.dirac x).prob = 0 := by
      cases x <;> simp [guessScale,s,ProbDist.dirac]
    rwa [z,zero_mul] at t
  have r (ε : ℝ) : K.SimulatesOn L W ε ↔ K.Simulates L ε := by
    constructor
    · rintro ⟨G,v⟩
      exact ⟨G,fun x => by
        simpa [meanError,ProbDist.dirac,ite_mul] using v _ ⟨x,rfl⟩⟩
    rintro ⟨G,v⟩
    refine ⟨G,?_⟩
    rintro _ ⟨x,rfl⟩
    simpa [meanError,ProbDist.dirac,ite_mul] using v x
  have f : K.deficiency L = 1 / 2 := by
    rw [show K.deficiency L = _ from deficiency_perfect s b]
    norm_num [Coordinate.uncertainty,s]
  refine ⟨⟨mem_iUnion₂.mpr ⟨_,⟨false,rfl⟩,(h false).1⟩,?_⟩,?_⟩
  · intro v hv
    obtain ⟨_,⟨x,rfl⟩,c⟩ := mem_iUnion₂.mp hv
    exact (h x).2 c
  have z : {ε | K.SimulatesOn L W ε} = {ε | K.Simulates L ε} := Set.ext fun ε => r ε
  change IsLeast {ε | K.SimulatesOn L W ε} _
  rw [z,← f]
  exact best_simulation K L

end Rati.Learning.Channel

/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityMonotone

/-!
# The unique priority intersection

For each p in the rational bracket, first balance the right cost by
choosing q, then the left cost by choosing r. Both choices depend
continuously on p. On this curve, the remaining equation is exactly
H(S) + h(p)/2 = log 2.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Priority
open Real Set

abbrev noiseBox := Icc (pLo : ℝ) pHi
abbrev firstBox := Icc (qLo : ℝ) qHi
abbrev otherBox := Icc (rLo : ℝ) rHi

theorem noise_sub : noiseBox ⊆ rates :=
  Icc_subset_Icc (by norm_num [pLo]) (by norm_num [pHi])

theorem first_sub : firstBox ⊆ firstRange :=
  Icc_subset_Icc (by norm_num [qLo]) (by norm_num [qHi])

theorem other_sub : otherBox ⊆ otherRange :=
  Icc_subset_Icc (by norm_num [rLo]) (by norm_num [rHi])

/-- Strict increase gives uniqueness. Compactness of the target interval
makes the closed graph argument work without differentiating the solution. -/
private theorem curve {X : Type} [TopologicalSpace X] {a b : ℝ} (le : a ≤ b)
    (F : X → ℝ → ℝ) (c : Continuous (fun t : X × ℝ => F t.1 t.2))
    (strict : ∀ x, StrictMonoOn (F x) (Icc a b))
    (bracket : ∀ x, F x a < 0 ∧ 0 < F x b) :
    ∃ f : X → ℝ, Continuous f ∧ ∀ x, f x ∈ Ioo a b ∧ F x (f x) = 0 := by
  have exists_root (x : X) : ∃ y, y ∈ Ioo a b ∧ F x y = 0 :=
    intermediate_value_Ioo le (f := F x)
      (c.comp (continuous_const.prodMk continuous_id)).continuousOn (bracket x)
  choose f hf eq using exists_root
  let g : X → Icc a b := fun x => ⟨f x, Ioo_subset_Icc_self (hf x)⟩
  have graph : Function.graph g = {t : X × Icc a b | F t.1 t.2 = 0} := by
    ext ⟨x,y⟩
    rw [Function.mem_graph, mem_ofPred_eq]
    constructor
    · rintro rfl
      exact eq x
    · exact fun h => Subtype.ext ((strict x).injOn (g x).2 y.2 ((eq x).trans h.symm))
  have cont : Continuous g := by
    rw [continuous_iff_isClosed_graph, graph]
    exact isClosed_eq (c.comp (continuous_fst.prodMk continuous_snd.subtype_val)) continuous_const
  exact ⟨f, cont.subtype_val, fun x => ⟨hf x, eq x⟩⟩

private theorem first_curve :
    ∃ q : noiseBox → ℝ, Continuous q ∧
      ∀ p, q p ∈ Ioo (qLo : ℝ) qHi ∧ rightGap p (q p) = 0 := by
  have le : (qLo : ℝ) ≤ qHi := by norm_num [qLo, qHi]
  apply curve le (fun p : noiseBox => rightGap p)
  · unfold rightGap side
    fun_prop
  · exact fun p => (right_strict (noise_sub p.2)).mono first_sub
  intro p
  have lo := (right_falls (first_sub (left_mem_Icc.mpr le))).antitoneOn
    (noise_sub (left_mem_Icc.mpr (p.2.1.trans p.2.2))) (noise_sub p.2) p.2.1
  have hi := (right_falls (first_sub (right_mem_Icc.mpr le))).antitoneOn
    (noise_sub p.2) (noise_sub (right_mem_Icc.mpr (p.2.1.trans p.2.2))) p.2.2
  exact ⟨lo.trans_lt (sub_neg.mpr lower_corner.2), (sub_pos.mpr upper_corner.2).trans_le hi⟩

private theorem other_curve (q : noiseBox → ℝ) (c : Continuous q)
    (hq : ∀ p, q p ∈ firstBox) :
    ∃ r : noiseBox → ℝ, Continuous r ∧
      ∀ p, r p ∈ Ioo (rLo : ℝ) rHi ∧ leftGap p (q p) (r p) = 0 := by
  have le : (rLo : ℝ) ≤ rHi := by norm_num [rLo, rHi]
  apply curve le (fun p : noiseBox => leftGap p (q p))
  · unfold leftGap left
    fun_prop
  · exact fun p => (left_strict (noise_sub p.2) (first_sub (hq p))).mono other_sub
  intro p
  have h := noise_sub p.2
  have x := first_sub (hq p)
  have y := other_sub (left_mem_Icc.mpr le)
  have z := other_sub (right_mem_Icc.mpr le)
  have low := noise_sub (left_mem_Icc.mpr (p.2.1.trans p.2.2))
  have high := noise_sub (right_mem_Icc.mpr (p.2.1.trans p.2.2))
  have lo := ((left_falls x y).antitoneOn low h p.2.1).trans (left_decreases low y (hq p).1)
  have hi := (left_decreases high z (hq p).2).trans ((left_falls x z).antitoneOn h high p.2.2)
  exact ⟨lo.trans_lt (sub_neg.mpr lower_corner.1), (sub_pos.mpr upper_corner.1).trans_le hi⟩

private theorem compare_marks {p q r q' r' : ℝ} (hp : p ∈ rates)
    (hq : q ∈ firstRange) (hr : r ∈ otherRange) (hq' : q' ∈ firstRange) (hr' : r' ∈ otherRange)
    (b : rightGap p q < rightGap p q') (a : leftGap p q r < leftGap p q' r') :
    q < q' ∧ r < r' := by
  have dq := ((right_strict hp).lt_iff_lt hq hq').mp b
  exact ⟨dq, ((left_strict hp hq).lt_iff_lt hr hr').mp
    (a.trans_le (left_decreases hp hr' dq.le))⟩

/-- A zero of the three residuals in the specified rational box. -/
@[ext] structure Root where
  p : ℝ
  q : ℝ
  r : ℝ
  noise : p ∈ Ioo (pLo : ℝ) pHi
  first : q ∈ Ioo (qLo : ℝ) qHi
  other : r ∈ Ioo (rLo : ℝ) rHi
  a : leftGap p q r = 0
  b : rightGap p q = 0
  e : total p q r = log 2

theorem root_exists : Nonempty Root := by
  obtain ⟨q,cq,hq⟩ := first_curve
  obtain ⟨r,cr,hr⟩ := other_curve q cq (fun p => Ioo_subset_Icc_self (hq p).1)
  let f (p : noiseBox) := total p (q p) (r p)
  have cont : Continuous f := by
    unfold f total entropy second
    fun_prop
  have le : (pLo : ℝ) ≤ pHi := by norm_num [pLo, pHi]
  let l : noiseBox := ⟨pLo, left_mem_Icc.mpr le⟩
  let u : noiseBox := ⟨pHi, right_mem_Icc.mpr le⟩
  have a (p) := first_sub (Ioo_subset_Icc_self (hq p).1)
  have b (p) := other_sub (Ioo_subset_Icc_self (hr p).1)
  have s : (qMid : ℝ) ∈ firstRange := by norm_num [qMid, firstRange]
  have t : (rMid : ℝ) ∈ otherRange := by norm_num [rMid, otherRange]
  have low : f l < log 2 := by
    have h := noise_sub l.2
    obtain ⟨dq,dr⟩ := compare_marks h (a l) (b l) s t
      ((hq l).2.trans_lt (sub_pos.mpr lower_test.2.1))
      ((hr l).2.trans_lt (sub_pos.mpr lower_test.1))
    exact (add_le_add_left (entropy_mono h (a l) (b l) h s t le_rfl dq.le dr.le)
      _).trans_lt lower_test.2.2
  have high : log 2 < f u := by
    have h := noise_sub u.2
    obtain ⟨dq,dr⟩ := compare_marks h s t (a u) (b u)
      ((sub_neg.mpr upper_test.2.1).trans_eq (hq u).2.symm)
      ((sub_neg.mpr upper_test.1).trans_eq (hr u).2.symm)
    exact upper_test.2.2.trans_le (add_le_add_left
      (entropy_mono h s t h (a u) (b u) le_rfl dq.le dr.le) _)
  have : PreconnectedSpace noiseBox := isPreconnected_iff_preconnectedSpace.mp isPreconnected_Icc
  obtain ⟨p,_,eq⟩ := isPreconnected_univ.intermediate_value (mem_univ l) (mem_univ u)
    cont.continuousOn (show log 2 ∈ Icc (f l) (f u) from ⟨low.le, high.le⟩)
  have hp : (p : ℝ) ∈ Ioo (pLo : ℝ) pHi := by
    refine ⟨p.2.1.lt_of_ne fun he => low.ne ?_, p.2.2.lt_of_ne fun he => high.ne' ?_⟩
    · exact (congrArg f (show l = p from Subtype.ext he)).trans eq
    · exact (congrArg f (show u = p from Subtype.ext he.symm)).trans eq
  exact ⟨⟨p,q p,r p,hp,(hq p).1,(hr p).1,(hr p).2,(hq p).2,eq⟩⟩

namespace Root

variable (z : Root)

theorem hp : z.p ∈ rates := noise_sub (Ioo_subset_Icc_self z.noise)
theorem hq : z.q ∈ firstRange := first_sub (Ioo_subset_Icc_self z.first)
theorem hr : z.r ∈ otherRange := other_sub (Ioo_subset_Icc_self z.other)

private theorem le (x y : Root) : x.p ≤ y.p := by
  by_contra! lt
  have a := left_falls y.hq y.hr y.hp x.hp lt
  have b := right_falls y.hq y.hp x.hp lt
  obtain ⟨dq,dr⟩ := compare_marks x.hp y.hq y.hr x.hq x.hr
    (b.trans_eq (y.b.trans x.b.symm)) (a.trans_eq (y.a.trans x.a.symm))
  exact (total_strict y.hp y.hq y.hr x.hp x.hq x.hr lt dq.le dr.le).ne (y.e.trans x.e.symm)

instance : Subsingleton Root where
  allEq x y := by
    have p := le_antisymm (le x y) (le y x)
    have q := (right_strict y.hp).injOn x.hq y.hq (by rw [← p, x.b, p, y.b])
    exact Root.ext p q ((left_strict y.hp y.hq).injOn x.hr y.hr
      (by rw [← p, ← q, x.a, p, q, y.a]))

/-- At the intersection the priority rule pays exactly h(p)/2 in each block. -/
theorem costs :
    left z.p z.q z.r = binEntropy z.p / 2 ∧ side z.p z.q = binEntropy z.p / 2 ∧
    joint z.p z.q z.r = binEntropy z.p / 2 := by
  have a := sub_eq_zero.mp z.a
  have b := sub_eq_zero.mp z.b
  refine ⟨a, b, ?_⟩
  unfold joint
  have h := z.e
  unfold total at h
  linarith

/-- Keep the same marks as noise increases. All three costs fall below the target. -/
theorem improves {p : ℝ} (lo : z.p < p) (hi : p ≤ 0.17) :
    cost p z.q z.r < binEntropy p / 2 := by
  have hp : p ∈ rates := ⟨z.hp.1.trans lo.le, hi⟩
  have a := sub_neg.mp ((left_falls z.hq z.hr z.hp hp lo).trans_eq z.a)
  have b := sub_neg.mp ((right_falls z.hq z.hp hp lo).trans_eq z.b)
  have t := z.e.symm.trans_lt (total_strict z.hp z.hq z.hr hp z.hq z.hr lo le_rfl le_rfl)
  rw [cost, max_lt_iff, max_lt_iff, joint]
  unfold total at t
  exact ⟨⟨a,b⟩, by linarith⟩

end Root

/-- The priority intersection. The defining equations and box determine all three entries. -/
def star : Root := Classical.choice root_exists

end Rati.Condensation.NoisyParity.Masks.Priority

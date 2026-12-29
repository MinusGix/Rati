/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Learning.TwoDecisionTests
import Rati.Learning.Disclosure

/-!
# A single task among arbitrary finite experiments

Consider two paths from no information to full information. One
occasionally replaces the state by a uniform draw. The other
sometimes reports nothing. They cross every intermediate payoff
level. The first cannot simulate the second away from the endpoints.
-/

noncomputable section
namespace Rati.Learning.Channel.DecisionTest
open Set Rati.Math

variable {Θ Y Z A : Type} [Fintype Θ] [Fintype Y] [Fintype Z] [Fintype A] [Nonempty A]
    {B : Channel Θ Y ℝ} {π : ProbDist Θ ℝ} {u : Θ → A → ℝ}

/-- No assumption that the other experiment is a summary. -/
def Identifies (B : Channel Θ Y ℝ) (π : ProbDist Θ ℝ) (u : Θ → A → ℝ) : Prop :=
  ∀ {Z : Type} [Fintype Z] [Nonempty Z] (K : Channel Θ Z ℝ),
    K.bayesValue π u = B.bayesValue π u → B.decisions = K.decisions

def blank (Θ : Type) := (Channel.ofDet (fun _ : Θ => ()) : Channel Θ Unit ℝ)

omit [Fintype Θ] in
theorem blank_le (K : Channel Θ Y ℝ) : K.BlackwellDominates (blank Θ) := by
  refine ⟨blank Y,?_⟩
  ext θ z
  simp [blank,comp_apply,ProbDist.sum_eq_one]

omit [Fintype Θ] in
theorem blank_constant (q : ProbDist Y ℝ) :
    (blank Θ).BlackwellDominates (⟨fun _ => q⟩ : Channel Θ Y ℝ) := by
  refine ⟨⟨fun _ => q⟩,?_⟩
  ext θ y
  simp [comp_apply,blank]

omit [Fintype Θ] in
theorem blank_complete [Nonempty Θ] : (blank Θ).Complete := by
  intro f g h i
  simpa [blank,ProbDist.expect] using h (Classical.arbitrary Θ)

variable [DecidableEq Θ]

theorem perfect_le (K : Channel Θ Y ℝ) : Channel.id.BlackwellDominates K :=
  ⟨K,K.comp_id⟩

abbrev Weight := Icc (0 : ℝ) 1

def low : Weight := ⟨0,le_rfl,zero_le_one⟩
def high : Weight := ⟨1,zero_le_one,le_rfl⟩

theorem path_match (B : Channel Θ Y ℝ) (π : ProbDist Θ ℝ) (u : Θ → A → ℝ)
    (F : Weight → Channel Θ Z ℝ) (a : ∀ θ z, Continuous fun t => F t θ z)
    (l : (blank Θ).BlackwellDominates (F low))
    (r : (F high).BlackwellDominates Channel.id) :
    ∃ t, (F t).bayesValue π u = B.bayesValue π u := by
  classical
  let _ : PreconnectedSpace Weight := Subtype.preconnectedSpace isPreconnected_Icc
  have c : Continuous (fun t => (F t).bayesValue π u) := by
    apply Continuous.finset_sup'_apply (f := fun d t => (F t).payoff (weighted π u) d)
      Finset.univ_nonempty
    intro d _
    unfold payoff score ProbDist.expect
    fun_prop
  exact intermediate_value_univ low high c (show B.bayesValue π u ∈ Icc _ _ from
    ⟨((blank_le B).trans l).optimum_le (weighted π u),
      (r.trans (perfect_le B)).optimum_le (weighted π u)⟩)

def visible (Θ : Type) [Fintype Θ] [DecidableEq Θ] (t : Weight) :
    Channel Θ (Option Θ) ℝ :=
  disclosure (fun _ => 1 - t.val) (fun _ => ⟨sub_nonneg.mpr t.2.2,sub_le_self _ t.2.1⟩)

theorem visible_low : (blank Θ).BlackwellDominates (visible Θ low) := by
  have e : visible Θ low = ⟨fun _ => ProbDist.dirac none⟩ := by
    ext θ y
    cases y <;> simp [visible,low]
  rw [e]
  exact blank_constant _

variable [Nonempty Θ]

theorem visible_high : (visible Θ high).BlackwellDominates Channel.id := by
  refine ⟨Channel.ofDet (fun a => a.getD (Classical.arbitrary Θ)),?_⟩
  ext θ x
  simp [comp_apply,Fintype.sum_option,visible,high,Channel.id]

def obscured (Θ : Type) [Fintype Θ] [DecidableEq Θ] [Nonempty Θ] (t : Weight) :
    Channel Θ Θ ℝ :=
  ⟨fun θ => ProbDist.mix t.val t.2.1 t.2.2 ProbDist.uniform (ProbDist.dirac θ)⟩

theorem obscured_low : (blank Θ).BlackwellDominates (obscured Θ low) := by
  have e : obscured Θ low = ⟨fun _ => ProbDist.uniform⟩ := by
    ext θ y
    simp [obscured,low]
  rw [e]
  exact blank_constant _

theorem obscured_high : obscured Θ high = Channel.id := by
  ext θ y
  simp [obscured,high,Channel.id]

theorem obscured_pos {s : Weight} (h : s ≠ high) (θ z : Θ) : 0 < obscured Θ s θ z := by
  have g : (s : ℝ) < 1 := s.2.2.lt_of_ne (fun e => h (Subtype.ext e))
  have d : (0 : ℝ) < Fintype.card Θ := by exact_mod_cast Fintype.card_pos
  exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr g)
    (by simp [ProbDist.uniform_apply,d])) (mul_nonneg s.2.1 ((ProbDist.dirac θ).nonneg z))

theorem support_obstruction [Nontrivial Θ] {s t : Weight} (h : s ≠ high) (k : t ≠ low) :
    ¬ (obscured Θ s).BlackwellDominates (visible Θ t) := by
  obtain ⟨x,y,w⟩ := exists_pair_ne Θ
  rintro ⟨G,e⟩
  have g : 0 < (t : ℝ) := t.2.1.lt_of_ne (fun m => k (Subtype.ext m.symm))
  have j : 0 < (G.comp (obscured Θ s)) x (some x) := by
    rw [e]
    simpa [visible] using g
  have l : (G.comp (obscured Θ s)) y (some x) = 0 := by rw [e]; simp [visible,w]
  obtain ⟨z,_,m⟩ := Finset.exists_ne_zero_of_sum_ne_zero (show
    (∑ z, obscured Θ s x z * G z (some x)) ≠ 0 from j.ne')
  have a := lt_of_le_of_ne ((G z).nonneg _) (Ne.symm (right_ne_zero_of_mul m))
  exact (mul_pos (obscured_pos h y z) a).not_ge
    ((Finset.single_le_sum (f := fun i => obscured Θ s y i * G i (some x))
      (fun i _ => mul_nonneg ((obscured Θ s y).nonneg i) ((G i).nonneg _))
      (Finset.mem_univ z)).trans_eq l)

theorem Identifies.endpoints [Nontrivial Θ] (h : Identifies B π u) :
    (blank Θ).BlackwellDominates B ∨ B.BlackwellDominates Channel.id := by
  have a (θ z : Θ) : Continuous fun t => obscured Θ t θ z := by
    simp only [obscured,ProbDist.mix_apply]
    fun_prop
  have b (θ : Θ) (z : Option Θ) : Continuous fun t => visible Θ t θ z := by
    cases z with
    | none => simp only [visible,disclosure_none]; fun_prop
    | some x => simp only [visible,disclosure_some]; split <;> fun_prop
  obtain ⟨s,i⟩ := path_match B π u (obscured Θ) a obscured_low
    (by rw [obscured_high]; exact BlackwellDominates.refl _)
  obtain ⟨t,j⟩ := path_match B π u (visible Θ) b visible_low visible_high
  obtain ⟨l,r⟩ := decisions_eq.mp (h _ i)
  obtain ⟨v,w⟩ := decisions_eq.mp (h _ j)
  by_cases g : s = high
  · rw [g,obscured_high] at l
    exact Or.inr l
  by_cases m : t = low
  · rw [m] at w
    exact Or.inl (visible_low.trans w)
  exact False.elim (support_obstruction g m (r.trans v))

/-- Under a full-support prior, exactly the two extreme experiments
can be pinned by the value of one task among all finite rivals. -/
theorem single_iff [Nontrivial Θ] [Nonempty Y] (p : ∀ θ, 0 < π θ) :
    (∃ (A : Type) (_ : Fintype A) (_ : Nonempty A) (u : Θ → A → ℝ),
        UnitPayoff u ∧ Identifies B π u) ↔
      (blank Θ).BlackwellDominates B ∨ B.BlackwellDominates Channel.id := by
  constructor
  · rintro ⟨A,_,_,u,_,h⟩
    exact Identifies.endpoints h
  rintro (l|r)
  · obtain ⟨w,a,C,c,g⟩ := extra_test blank_complete p
    refine ⟨Option Θ,inferInstance,inferInstance,w,a,?_⟩
    intro Z _ _ K e
    have v : B.bayesValue π w ≤ (blank Θ).bayesValue π w :=
      l.optimum_le (weighted π w)
    have b := (g K).trans (mul_nonpos_of_nonneg_of_nonpos c.le
      (sub_nonpos.mpr (e.trans_le v)))
    have m : (blank Θ).BlackwellDominates K := deficiency_zero.mp
      (b.antisymm deficiency_nonneg)
    exact decisions_eq.mpr ⟨(blank_le B).trans m,(blank_le K).trans l⟩
  refine ⟨Answers B π,inferInstance,inferInstance,forecast B π,forecast_unit B π,?_⟩
  intro Z _ _ K e
  have v := r.trans (perfect_le K)
  exact decisions_eq.mpr ⟨v,forecast_certifies B p K v e.ge⟩

end Rati.Learning.Channel.DecisionTest

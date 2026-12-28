/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLTExamples.StoppingBound
import RatiSLTExamples.JointTests

/-!
# Can a learner safely certify that only finite information is available?

Restrict to nonzero signals. The boundary is revisably testable without
any known lower bound on signal magnitude. At a fast truth, a positive
floor changes whether one can stop safely, even when the particular
truth is far from zero.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.Ages.CompactSpeed.FastTest

open Rati.Learning Classification SpeedBand BinaryEvidence Set Filter MeasureTheory
open scoped Topology

abbrev Trial (c : ℝ) := {p : ℝ × ℝ // admissiblePair p ∧ p.1 ≠ 0 ∧ c ≤ |p.1|}

variable {c : ℝ}

def pair (t : Trial c) := t.val

def fast (t : Trial c) := 1 / 2 < (pair t).2

theorem admissible (t : Trial c) : admissiblePair (pair t) := t.property.1

theorem finite_iff_fast (t : Trial c) : finite (encodePair (pair t)) ↔ fast t := by
  rw [finite_encode]
  exact or_iff_right (show (pair t).1 ≠ 0 from t.property.2.1)

theorem revisable (c : ℝ) :
    ∃ D : ∀ n, Code n → Prop, ∀ t : Trial c, ∀ᵐ s ∂actions (pair t),
      ∀ᶠ n in atTop, D n (pack n (ProbDist.samplePrefix n s)) ↔ fast t := by
  obtain ⟨D,hd⟩ := closed_test (admissible (c := c)) (F := {(0,0)}) isClosed_singleton
  refine ⟨D,fun t => ?_⟩
  filter_upwards [hd t] with s hs
  filter_upwards [hs] with n hn
  rw [hn, mem_singleton_iff, representative]
  have hx : (pair t).1 ≠ 0 := t.property.2.1
  split_ifs with h
  · exact iff_of_true rfl (h.resolve_left hx)
  exact iff_of_false (fun e => hx (congrArg Prod.fst e)) (fun he => h (Or.inr he))

variable {t : Trial c}

theorem slow_eligible (ht : (pair t).2 < 1 / 2) : eligible pair fast t := by
  intro v hv he
  have hn : ¬ fast t := ht.asymm
  have hh := compatible_active (mt (finite_iff_fast t).mp hn) hv
  subst v
  have hu : (encodePair (pair t)).2 ≤ Real.exp (-(1 / 2)) := by
    refine closure_minimal (s := (encodePair ∘ pair) '' {u : Trial c | fast u ≠ fast t})
      (t := {w | w.2 ≤ Real.exp (-(1 / 2))}) ?_ (isClosed_le continuous_snd continuous_const) he
    rintro _ ⟨u,hu,rfl⟩
    have hf : fast u := by
      by_contra hh
      exact hu (propext (iff_of_false hh hn))
    exact Real.exp_le_exp.mpr (neg_le_neg hf.le)
  exact hu.not_gt (Real.exp_lt_exp.mpr (neg_lt_neg ht))

theorem fast_eligible (ht : fast t) (hc : 0 < c) : eligible pair fast t := by
  intro v hv he
  have hh : c ≤ |v.1| ∧ Real.exp (-(1 / 2)) ≤ v.2 := by
    refine closure_minimal (s := (encodePair ∘ pair) '' {u : Trial c | fast u ≠ fast t})
      (t := {w | c ≤ |w.1|} ∩ {w | Real.exp (-(1 / 2)) ≤ w.2}) ?_
      ((isClosed_le continuous_const continuous_fst.abs).inter
        (isClosed_le continuous_const continuous_snd)) he
    rintro _ ⟨u,hu,rfl⟩
    have hn : ¬ fast u := fun h => hu (propext (iff_of_true h ht))
    exact ⟨u.property.2.2, Real.exp_le_exp.mpr (neg_le_neg (le_of_not_gt hn))⟩
  rcases (compatible_finite ((finite_iff_fast t).mpr ht) hv.1).mp hv with hx|hx
  · exact (abs_pos.mp (hc.trans_le hh.1)) hx
  exact hh.2.not_gt hx

theorem critical_closure (ht : (pair t).2 = 1 / 2) :
    encodePair (pair t) ∈ closure ((encodePair ∘ pair) '' {u : Trial c | fast u ≠ fast t}) := by
  have hw : Continuous fun b => encodePair ((pair t).1, b) := by unfold encodePair; fun_prop
  refine mem_closure_of_tendsto ((hw.tendsto (pair t).2).mono_left
    (nhdsWithin_le_nhds (s := Ioi (pair t).2))) ?_
  filter_upwards [self_mem_nhdsWithin] with b hb
  have hb' : (pair t).2 < b := hb
  let u : Trial c := ⟨((pair t).1,b), ⟨(admissible t).1,(admissible t).2.trans hb'.le⟩,
    t.property.2⟩
  have hu : fast u := ht.symm.trans_lt hb'
  have hn : ¬ fast t := ht.symm.not_lt
  exact ⟨u,fun e => hn (e ▸ hu),rfl⟩

theorem no_floor_closure (ht : fast t) (hc : c ≤ 0) :
    (0,1) ∈ closure ((encodePair ∘ pair) '' {u : Trial c | fast u ≠ fast t}) := by
  have hw : Continuous fun x : ℝ => (x, (1 : ℝ)) := continuous_id.prodMk continuous_const
  refine mem_closure_of_tendsto ((hw.tendsto 0).mono_left
    (nhdsWithin_le_nhds (s := Ioi 0))) ?_
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (zero_lt_one : (0 : ℝ) < 1))] with x hx hx'
  have hx0 : 0 < x := hx
  let u : Trial c := ⟨(x,0),⟨(abs_of_pos hx0).le.trans (le_of_lt hx'),le_rfl⟩,
    hx0.ne',hc.trans (abs_nonneg _)⟩
  have hu : ¬ fast u := by norm_num [fast, pair, u]
  exact ⟨u,fun e => hu (e.symm ▸ ht), by simp [encodePair, pair, u]⟩

theorem fair_compatible (ht : fast t) : (0,1) ∈ compatible (encodePair (pair t)) := by
  have hw : ((0,1) : ℝ × ℝ) ∈ space := by norm_num [space]
  exact (compatible_finite ((finite_iff_fast t).mpr ht) hw).mpr (Or.inl rfl)

theorem eligible_fast_iff (t : Trial c) :
    eligible pair fast t ↔ (pair t).2 < 1 / 2 ∨ (fast t ∧ 0 < c) := by
  constructor
  · intro he
    rcases lt_trichotomy (pair t).2 (1 / 2) with ht|ht|ht
    · exact Or.inl ht
    · exact False.elim (he _ (self_compatible (encode_mem (admissible t))) (critical_closure ht))
    exact Or.inr ⟨ht,lt_of_not_ge fun hc =>
      he _ (fair_compatible ht) (no_floor_closure ht hc)⟩
  exact fun h => h.elim slow_eligible fun ⟨ht,hc⟩ => fast_eligible ht hc

theorem can_stop_iff (t : Trial c) :
    (∀ δ : ℝ, 0 < δ → ∃ D : Decision Bool Prop, StreamSafe (actions ∘ pair (c := c)) fast D δ ∧
      ∀ᵐ x ∂actions (pair t), D.answers.first x < ⊤) ↔
      (pair t).2 < 1 / 2 ∨ (fast t ∧ 0 < c) :=
  (stopping_at_iff admissible t).trans (eligible_fast_iff t)

variable {δ : ℝ} {D : Decision Bool Prop} (hs : StreamSafe (actions ∘ pair (c := c)) fast D δ)

include hs in
theorem critical_bound (ht : (pair t).2 = 1 / 2) :
    (actions (pair t)).real D.answers.ever ≤ 2 * δ :=
  boundary_bound hs (critical_closure ht)

include hs in
theorem no_floor_bound (ht : fast t) (hc : c ≤ 0) :
    (actions (pair t)).real D.answers.ever ≤
      δ + Real.sqrt δ * Real.exp ((∑' i, path (pair t).1 (pair t).2 i ^ 2) / 2) := by
  simpa only [energyGap, logits, mul_zero, zero_sub, neg_sq] using
    limit_bound hs (fair_compatible ht) (no_floor_closure ht hc)

end Rati.SLT.DiscountProbe.Ages.CompactSpeed.FastTest

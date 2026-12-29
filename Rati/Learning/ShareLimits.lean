/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.CountCurve

/-! # Simultaneous limits for rules that agree in frequency

The comparison is pointwise in the cutoff. The rules may differ on
an exceptional fraction that tends to zero, including possible ties.
-/

noncomputable section
namespace Rati.Learning.Tube
open Filter Set Real
open scoped Topology

variable {Y S T D U V W Z : ℕ → ℝ} {p q : ℕ → Prop} {a b c x y ε : ℝ}
variable {R : ℕ → ℝ} {C K L t u d s : ℝ} {f : ℝ → ℝ}
open Occupation
variable {δ : ℝ} {n i j m : ℕ}
variable {F : ℝ → ℝ} {s : Finset ℝ}
variable {φ : ℕ → ℕ} {D : ℕ → ℝ → ℝ}
variable {A B : ℕ → ℝ → ℝ} {d : ℝ → ℕ → Prop}

def countCurve (d : ℝ → ℕ → Prop) (n : ℕ) (b : ℝ) :=
  fraction Occupation.count (d b) n

def MatchesCounts (Y : ℕ → ℝ) (A : ℕ → ℝ → ℝ) :=
  ∀ b, Tendsto (fun n => A n b - belowCount Y n b) atTop (𝓝 0)

theorem matchesCounts_of_rare (E : ℝ → ℕ → Prop)
    (he : ∀ b, Tendsto (fraction Occupation.count (E b)) atTop (𝓝 0))
    (hd : ∀ b i, ¬E b i → (d b i ↔ Y i < b)) : MatchesCounts Y (countCurve d) := by
  intro b
  rw [tendsto_zero_iff_abs_tendsto_zero]
  refine squeeze_zero (fun _ => abs_nonneg _) (fun n => ?_) (he b)
  rw [Function.comp_apply, abs_sub_le_iff]
  exact ⟨fraction_sub_le count_weights.nonneg
      (fun i hi hn => by_contra fun hh => hn ((hd b i hh).mp hi)) n,
    fraction_sub_le count_weights.nonneg
      (fun i hi hn => by_contra fun hh => hn ((hd b i hh).mpr hi)) n⟩

namespace MatchesCounts
variable (h : MatchesCounts Y A)
include h

theorem at_cut (hp : StrictMono φ) (b x : ℝ) :
    Tendsto (fun k => A (φ k) b) atTop (𝓝 x) ↔
      Tendsto (fun k => belowCount Y (φ k) b) atTop (𝓝 x) := by
  have he := (h b).comp hp.tendsto_atTop
  constructor
  · intro hu
    simpa only [Function.comp_def, sub_sub_cancel, sub_zero] using hu.sub he
  intro hu
  simpa only [Function.comp_def, sub_add_cancel, zero_add] using he.add hu

theorem curve (hp : StrictMono φ) (F : ℝ → ℝ) :
    CurveLimit A φ F ↔ CurveLimit (belowCount Y) φ F :=
  forall_congr' fun b => h.at_cut hp b (F b)

theorem paired (h' : MatchesCounts Y B) (hs : PrefixSupport Y) (F G : ℝ → ℝ) :
    (∃ φ : ℕ → ℕ, StrictMono φ ∧ CurveLimit A φ F ∧ CurveLimit B φ G) ↔
      ShareCurve F ∧ F = G := by
  constructor
  · rintro ⟨φ, hp, hf, hg⟩
    have he := (h.curve hp F).mp hf
    exact ⟨he.share, funext fun b => tendsto_nhds_unique (he b) ((h'.curve hp G).mp hg b)⟩
  rintro ⟨hf, rfl⟩
  obtain ⟨φ, hp, hu⟩ := hs.curve hf
  exact ⟨φ, hp, (h.curve hp F).mpr hu, (h'.curve hp F).mpr hu⟩

end MatchesCounts

def OrderedShares (b c x y : ℝ) :=
  x ∈ Icc (0 : ℝ) 1 ∧ y ∈ Icc (0 : ℝ) 1 ∧ (b ≤ c → x ≤ y) ∧ (c ≤ b → y ≤ x)

theorem OrderedShares.interpolate (h : OrderedShares b c x y) :
    ∃ F, ShareCurve F ∧ F b = x ∧ F c = y := by
  let F := fun t : ℝ => max (if b ≤ t then x else 0) (if c ≤ t then y else 0)
  obtain ⟨hx, hy, hl, hu⟩ := h
  have hx₀ := hx.1
  have hx₁ := hx.2
  have hy₀ := hy.1
  have hy₁ := hy.2
  refine ⟨F, ⟨fun s t hst => max_le_max ?_ ?_, fun t => ?_⟩, ?_, ?_⟩
  · split_ifs <;> order
  · split_ifs <;> order
  · unfold F
    split_ifs <;> exact ⟨le_max_of_le_left (by order), max_le (by order) (by order)⟩
  · simp only [F, le_refl, ite_true]
    exact max_eq_left (by split <;> first | exact hx.1 | apply hu; assumption)
  simp only [F, le_refl, ite_true]
  exact max_eq_right (by split <;> first | exact hy.1 | apply hl; assumption)

theorem MatchesCounts.ordered (h : MatchesCounts Y A) (h' : MatchesCounts Y B)
    (he : MapClusterPt (x, y) atTop (fun n => (A n b, B n c))) :
    OrderedShares b c x y := by
  obtain ⟨φ, hp, hh⟩ := he.tendsto_subseq
  rw [nhds_prod_eq] at hh
  have hu := (h.at_cut hp b x).mp hh.fst
  have hv := (h'.at_cut hp c y).mp hh.snd
  exact ⟨isClosed_Icc.mem_of_tendsto hu (Eventually.of_forall fun k =>
      fraction_mem count_weights.nonneg _ (φ k)),
    isClosed_Icc.mem_of_tendsto hv (Eventually.of_forall fun k =>
      fraction_mem count_weights.nonneg _ (φ k)),
    fun hc => le_of_tendsto_of_tendsto' hu hv fun k => belowCount_mono Y _ hc,
    fun hc => le_of_tendsto_of_tendsto' hv hu fun k => belowCount_mono Y _ hc⟩

theorem MatchesCounts.joint (h : MatchesCounts Y A) (h' : MatchesCounts Y B)
    (hs : PrefixSupport Y) (b c x y : ℝ) :
    MapClusterPt (x, y) atTop (fun n => (A n b, B n c)) ↔ OrderedShares b c x y := by
  refine ⟨h.ordered h', ?_⟩
  intro he
  obtain ⟨F, hF, rfl, rfl⟩ := he.interpolate
  obtain ⟨φ, hp, hu, hv⟩ := (h.paired h' hs F F).mpr ⟨hF, rfl⟩
  exact MapClusterPt.of_comp hp.tendsto_atTop ((hu b).prodMk_nhds (hv c)).mapClusterPt

end Rati.Learning.Tube

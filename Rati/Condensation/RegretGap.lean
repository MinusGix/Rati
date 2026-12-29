/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Condensation.RegretWord

/-!
# A linear penalty whenever the separate floors cannot be attained together

The joint budget and tolerance region is closed. A strict
obstruction at any tolerance persists for slightly larger
errors and for arbitrary randomized block encoders.
-/

noncomputable section
namespace Rati.Condensation.TwoReader.Histogram
open Real Set Rati.Learning Law ProbDist Function

open Experiment

variable {E F G X D : Type} [Fintype E] [Fintype F] [Fintype G] [Fintype D]
    {x : Bool → E → X} {K : Channel E D ℝ} {P : ProbDist E ℝ}
    {ν : Law F} {ρ : Law G} {p : F → E} {u : G → F} {d : G → D}
    {r : Option Bool → ℝ} {t v : ℝ}

variable [Nonempty D]

open Filter Topology Comparison

theorem profiles_closed (x : Bool → E → X) (K : Channel E D ℝ) (P : ProbDist E ℝ) :
    IsClosed {y : (Option Bool → ℝ) × ℝ | y.1 ∈ profiles x K y.2 P} := by
  obtain ⟨A,_,τ,z,e⟩ := realize P
  let y := fun i => x i ∘ z
  let L := onStates K z
  let : CompactSpace (Tables τ D) := isCompact_iff_compactSpace.mp (Weighted.compact _ _)
  have a := continuous_table_error τ L
  have l : Continuous (fun u : Tables τ D => tableCosts y u) :=
    continuous_pi fun i => continuous_tableCosts τ y D i
  have c : IsClosed {w : ((Option Bool → ℝ) × ℝ) × Tables τ D |
      tableCosts y w.2 ≤ w.1.1 ∧ (signal w.2).deficiency L ≤ w.1.2} :=
    (isClosed_le (l.comp continuous_snd) continuous_fst.fst).inter
      (isClosed_le (a.comp continuous_snd) continuous_fst.snd)
  convert isClosedMap_fst_of_compactSpace _ c using 1
  ext w
  simp only [mem_ofPred_eq,profiles_mass x K _ τ z e,budgets_tables,mem_image,
    Prod.exists,exists_and_right,exists_eq_right]
  rfl

theorem profiles_of_approx
    (h : ∀ δ : ℝ, 0 < δ → r + (fun _ => δ) ∈ profiles x K (t + δ) P) :
    r ∈ profiles x K t P := by
  have l : Tendsto (fun δ : ℝ => (r + (fun _ => δ),t + δ)) (𝓝[>] 0) (𝓝 (r,t)) := by
    have c : Continuous (fun δ : ℝ => (r + (fun _ => δ),t + δ)) := by fun_prop
    simpa only [show (fun _ : Option Bool => (0:ℝ)) = 0 from rfl,add_zero] using
      ((c.continuousAt (x := 0)).continuousWithinAt (s := Ioi 0)).tendsto
  apply (profiles_closed x K P).mem_of_tendsto l
  filter_upwards [self_mem_nhdsWithin] with δ u
  exact h δ u

omit [Nonempty D] in
theorem profiles_relax (b : r ∈ profiles x K t P) (c : t ≤ v) :
    r ∈ profiles x K v P := by
  intro F _ ν p e
  obtain ⟨M,u,h⟩ := b ν p e
  exact ⟨M,u,fun i => (h i).trans c⟩

theorem floor_antitone (x : Bool → E → X) (K : Channel E D ℝ) (P : ProbDist E ℝ)
    (a : 0 ≤ t) (c : t ≤ v) : floorPrice x K v P ≤ floorPrice x K t P := by
  intro i
  obtain ⟨b,u,e⟩ := (least_rate x K a (dirac i) P).1
  rw [expect_dirac] at e
  exact (floor_le_budget (a.trans c) (profiles_relax u c) i).trans_eq e

variable {n : ℕ} [NeZero n]

omit [Nonempty D] in
theorem regret_profile_bound (h : (fun i => r i / n) ∈ profiles x K t P)
    (l : totalRegret x K t P n r ≤ n * v) :
    floorPrice x K t P + (fun _ => v) ∈ profiles x K t P := by
  apply profiles_mono h
  intro i
  rw [Pi.add_apply,div_le_iff₀' (Nat.cast_pos.mpr (NeZero.pos n)),mul_add]
  exact totalRegret_le.mp l i

theorem regret_gap (a : 0 ≤ t) (b : floorPrice x K t P ∉ profiles x K t P) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ v ∈ Icc t (t + δ), ∀ (n : ℕ) [NeZero n] (r : Option Bool → ℝ),
      (fun i => r i / n) ∈ profiles x K v P →
        n * δ < totalRegret x K v P n r := by
  obtain ⟨δ,d,c⟩ : ∃ δ : ℝ, 0 < δ ∧
      floorPrice x K t P + (fun _ => δ) ∉ profiles x K (t + δ) P := by
    by_contra! h
    exact b (profiles_of_approx h)
  refine ⟨δ,d,fun v h n _ r l => lt_of_not_ge fun u => c ?_⟩
  exact profiles_mono (profiles_relax (regret_profile_bound l u) h.2)
    (add_le_add (floor_antitone x K P a h.1) le_rfl)

theorem regret_word_gap (a : 0 ≤ t) (c : floorPrice x K t P ∉ profiles x K t P) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ v ∈ Icc t (t + δ), ∀ (n : ℕ) [NeZero n]
      {F G : Type} [Fintype F] [Fintype G] {ν : Law F} {ρ : Law G}
      {p : F → E} {z : G → Sample F n} {B : Finset Bool → Type}
      [Fintype (B Finset.univ)] (h : ρ.Push (ν.iid n) z)
      (s : (A : Finset Bool) → G → B A),
      Decodes (fun i => words n (fun j => x j ∘ p) i ∘ z) s →
      Protects (h.withIndex (s Finset.univ)) (onStates K p) v →
      ν.mass p = P.prob →
      let y := fun i => words n (fun j => x j ∘ p) i ∘ z
      n * δ < totalRegret x K v P n (account (excesses ρ y s)) := by
  obtain ⟨δ,d,l⟩ := regret_gap a c
  refine ⟨δ,d,?_⟩
  intro v b n _ F G _ _ ν ρ p z B _ h s u m e y
  exact l v b n _ (word_profile h s (a.trans b.1) u m e)

end Rati.Condensation.TwoReader.Histogram

/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityGridEntropy

/-!
# A small grid of rare events plus one idle outcome

Place a full event grid inside a fixed fraction t of the mask.
The entropy overhead of the grid is then scaled by t.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.EventGrid
open Real Set

variable {U : Type} [Fintype U] {t : ℝ} {d : ℕ}

/-- Use the original mask with probability t, and return none otherwise. -/
def reserve (μ : Law U) (ht : t ∈ Ioo (0 : ℝ) 1) : Law (Option U) where
  p := {
    prob := fun i => match i with
      | none => 1-t
      | some u => t * μ.p u
    nonneg := by
      rintro (_|i)
      · exact sub_nonneg.mpr ht.2.le
      exact mul_nonneg ht.1.le (μ.p.nonneg i)
    sum_eq_one := by
      rw [Fintype.sum_option, ← Finset.mul_sum,μ.p.sum_eq_one,mul_one,sub_add_cancel] }
  pos := by
    rintro (_|i)
    · exact sub_pos.mpr ht.2
    exact mul_pos ht.1 (μ.pos i)

theorem reserve_entropy (μ : Law U) (ht : t ∈ Ioo (0 : ℝ) 1) :
    (reserve μ ht).H id = binEntropy t + t * μ.H id := by
  rw [id_entropy,id_entropy,Fintype.sum_option,binEntropy_eq_negMulLog_add_negMulLog_one_sub]
  change negMulLog (1-t) + (∑ i, negMulLog (t * μ.p i)) = _
  simp only [negMulLog_mul,Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
    μ.p.sum_eq_one]
  ring

theorem reserve_event {μ : Law U} {a : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1)
    (h : Weak.HasEvent μ a) : Weak.HasEvent (reserve μ ht) (t * a) := by
  obtain ⟨u,rfl⟩ := h
  refine ⟨fun i => i.elim false u,?_⟩
  rw [Law.mass,Law.mass,Fintype.sum_option,Finset.mul_sum,ite_eq_right (by simp),zero_add]
  apply Finset.sum_congr rfl
  intro i _
  cases e : u i <;> simp [reserve,e]

/-- A grid with spacing 1/N, required only through m/N. -/
def Initial (μ : Law U) (N m : ℕ) : Prop :=
  ∀ i : ℕ, i ≤ m → Weak.HasEvent μ (i / (N : ℝ))

theorem initial_reserve {μ : Law U} {N : ℕ} (g : EventGrid μ d)
    (ht : (d : ℝ) / N ∈ Ioo 0 1) : Initial (reserve μ ht) N d := by
  intro i h
  have a := reserve_event ht (g.covers i h)
  have p : 0 < d := g.1
  rwa [show (d:ℝ)/N * ((i:ℝ)/d) = i/N by
    rw [div_mul_eq_mul_div, mul_div_cancel₀ _ (by positivity : (d : ℝ) ≠ 0)]] at a

theorem Initial.exists_mask {N m : ℕ} (small : m < N) :
    ∃ (A : Type) (_ : Fintype A) (μ : Law A), Initial μ N m ∧
      (∀ k : ℕ, m < 2^k → Fintype.card A ≤ k+1) ∧
      μ.H id = binEntropy (m / (N : ℝ)) + m / (N : ℝ) * cost m negMulLog := by
  rcases Nat.eq_zero_or_pos m with rfl|hm
  · refine ⟨Fin 1,inferInstance,uniform _,?_,fun _ _ => by simp,?_⟩
    · intro i h
      rw [Nat.le_zero.mp h,Nat.cast_zero,zero_div]
      exact Weak.HasEvent.empty _
    simp [id_entropy,uniform]
  obtain ⟨A,_,μ,g,sz,e⟩ := optimal hm
  have ht : (m : ℝ) / N ∈ Ioo 0 1 := by
    have hn := hm.trans small
    exact ⟨by positivity,(div_lt_one (by positivity)).mpr (by exact_mod_cast small)⟩
  refine ⟨Option A,inferInstance,reserve μ ht,initial_reserve g ht,fun k h => ?_,?_⟩
  · simpa using (sz k).mpr h
  rw [reserve_entropy,e]

/-- The entropy of an idle outcome followed by a geometric tail. -/
def reserveCost (t : ℝ) := binEntropy t + t * (2 * log 2)

theorem reserveCost_mono : StrictMonoOn reserveCost (Icc (0 : ℝ) (1/2)) := by
  intro t ht u hu lt
  have a := binEntropy_strictMonoOn (by simpa [one_div] using ht)
    (by simpa [one_div] using hu) lt
  exact add_lt_add a (mul_lt_mul_of_pos_right lt
    (mul_pos zero_lt_two (log_pos (by norm_num))))

theorem Initial.build {N : ℕ} (hn : 0 < N) (ht : t ∈ Ioc (0 : ℝ) (1 / 2)) :
    let m := ⌊t * N⌋₊
    ∃ (A : Type) (_ : Fintype A) (μ : Law A), Initial μ N m ∧
      (∀ k : ℕ, m < 2^k → Fintype.card A ≤ k+1) ∧ μ.H id < reserveCost t := by
  have h : (0:ℝ) < N := by exact_mod_cast hn
  let m := ⌊t * N⌋₊
  have l : (m : ℝ) / N ≤ t := (div_le_iff₀ h).mpr (Nat.floor_le (mul_pos ht.1 h).le)
  have mN : m < N := by
    have u := (div_lt_one h).mp (l.trans_lt (by linarith only [ht.2] : t < 1))
    exact_mod_cast u
  obtain ⟨A,_,μ,g,s,e⟩ := Initial.exists_mask mN
  refine ⟨A,inferInstance,μ,g,s,?_⟩
  rw [e]
  have mono := reserveCost_mono.monotoneOn (show (m:ℝ)/N ∈ Icc 0 (1/2) from
    ⟨by positivity,l.trans ht.2⟩) (Ioc_subset_Icc_self ht) l
  rcases Nat.eq_zero_or_pos m with eq|pos
  · have r := reserveCost_mono (left_mem_Icc.mpr (by norm_num)) (Ioc_subset_Icc_self ht) ht.1
    simpa [eq,reserveCost] using r
  refine lt_of_lt_of_le ?_ mono
  exact add_lt_add_right (mul_lt_mul_of_pos_left (entropy_lt_two m) (by positivity)) _

end Rati.Condensation.NoisyParity.Masks.EventGrid

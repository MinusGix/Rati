/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityLocalMinimum
import Rati.Condensation.ParityLocalFlags
import Rati.Condensation.ParityProjection

/-!
# Exact pinning for arbitrary local eligibility rules

Each reader may use any Boolean function of its bit and mask.
The shared record announces the first eligible reader, or neither.
The lower bound allows any finite extension and decodable private slots,
and depends only on the partition induced by the shared record.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Local
open Real Set Priority

open TwoReader

variable {I J U V E S : Type} [Fintype I] [Fintype J] [Fintype U] [Fintype V] [Fintype E]
  {n : Noise} {μ : Law U} {ν : Law V} {ρ : Law E} {proj : E → World U V}

/-- Lower bound directly on the finite tables used in the converse. -/
theorem axis_lower (n : Noise) (x : Axis I) (y : Axis J) (u : I → Bool) (v : J → Bool) :
    pinScore n ≤ Axis.cost n x y (flags u v) := by
  rw [axis_eq]
  exact pin_le n (rate_mem _ _ _) (rate_mem _ _ _) (rate_mem _ _ _) (rate_mem _ _ _)

/-- Only the quantities in the two original mask laws are needed. -/
def onBit (μ : Law U) (u : Bool × U → Bool) (b : Bool) :=
  μ.mass (fun i => u (b,i)) true

theorem rate_ofMask (μ : Law U) (u : Bool × U → Bool) (b : Bool) :
    rate (Axis.ofMask μ) u b = onBit μ u b := by
  have h (i : Bool × U) : (Axis.ofMask μ).marginal.p i = μ.p i.2 / 2 := by
    change (coin (1/2) (by norm_num) (by norm_num)).p i.1 * μ.p i.2 = _
    cases i.1 <;> norm_num [coin] <;> ring
  rw [rate,Law.mass,Fintype.sum_prod_type,Finset.sum_eq_single b]
  · rw [Finset.mul_sum,onBit,Law.mass]
    apply Finset.sum_congr rfl
    intro i _
    rw [h]
    by_cases e : u (b,i) = true <;> simp [e,Axis.ofMask]
    ring
  · intro c _ ne
    exact Finset.sum_eq_zero fun i _ =>
      ite_eq_right (fun e => ne (congrArg Prod.fst e))
  · simp

theorem onBit_mem (μ : Law U) (u : Bool × U → Bool) (b : Bool) :
    onBit μ u b ∈ Icc (0 : ℝ) 1 := rate_ofMask μ u b ▸ rate_mem (Axis.ofMask μ) u b

/-- All three raw costs on axes, in the order used by `TwoReader.excesses`. -/
def tableCosts (n : Noise) (x : Axis I) (y : Axis J) (s : I × J → S) : ℝ × ℝ × ℝ :=
  let α := Axis.table n x y
  let a := α.given s Prod.fst
  let b := α.given s Prod.snd
  (a,b,log 2 - binEntropy n.p + a + b - α.H s)

/-- Pull a partition back along any extension, allowing a renaming of
the shared alphabet. Each cost survives separately. -/
theorem sharedCosts_eq (push : ρ.Push (law n μ ν) proj) {T : Type} {s : E → S}
    {f : World U V → T} (same : ∀ i j, s i = s j ↔ f (proj i) = f (proj j)) :
    sharedCosts ρ (fun i => obs i ∘ proj) s =
      tableCosts n (Axis.ofMask μ) (Axis.ofMask ν) f := by
  have tab := Axis.ofMask_push n μ ν
  have h : ρ.H s = (Axis.table n (Axis.ofMask μ) (Axis.ofMask ν)).H f :=
    (ρ.H_congr (g := f ∘ proj) same).trans ((push.H f).trans (tab.H f).symm)
  have given (i : Bool) :
      ρ.given s (obs i ∘ proj) =
        (Axis.table n (Axis.ofMask μ) (Axis.ofMask ν)).given f (obs i) := by
    refine Eq.trans ?_ ((push.given f (obs i)).trans (tab.given f (obs i)).symm)
    unfold Law.given
    exact congrArg (· - ρ.H (obs i ∘ proj)) (ρ.H_congr (by simp [same]))
  let τ := Axis.table n (Axis.ofMask μ) (Axis.ofMask ν)
  have l : τ.given f (obs false) = τ.given f Prod.fst := by
    unfold Law.given
    exact congrArg₂ (· - ·) (τ.H_congr (by simp [obs])) (τ.H_congr (by simp [obs]))
  have r : τ.given f (obs true) = τ.given f Prod.snd := by
    unfold Law.given
    exact congrArg₂ (· - ·) (τ.H_congr (by simp [obs])) (τ.H_congr (by simp [obs]))
  rw [sharedCosts,info_reports push,h,given,given]
  rw [l,r]
  rfl

theorem objective_eq (push : ρ.Push (law n μ ν) proj) {T : Type} {s : E → S}
    {f : World U V → T} (same : ∀ i j, s i = s j ↔ f (proj i) = f (proj j)) :
    objective ρ (fun i => obs i ∘ proj) s =
      Axis.cost n (Axis.ofMask μ) (Axis.ofMask ν) f :=
  congrArg maxExcess (sharedCosts_eq push same)

variable (u : Bool × U → Bool) (v : Bool × V → Bool)

theorem worst_eq (n : Noise) (μ : Law U) (ν : Law V) :
    worst (law n μ ν) obs (raw obs (flags u v)) =
      score n.p (onBit μ u false) (onBit μ u true) (onBit ν v false) (onBit ν v true) := by
  rw [raw_worst]
  refine (objective_eq (law n μ ν).push_id (s := flags u v) (f := flags u v)
    (fun _ _ => Iff.rfl)).trans ?_
  rw [axis_eq]
  simp only [rate_ofMask]

/-- Arbitrary shared alphabet, finite extension and private records. Only
the shared partition is prescribed. -/
theorem lower {Y : Finset Bool → Type} {a : (B : Finset Bool) → E → Y B}
    (push : ρ.Push (law n μ ν) proj) (dec : Decodes (fun i => obs i ∘ proj) a)
    (same : ∀ i j, a Finset.univ i = a Finset.univ j ↔ flags u v (proj i) = flags u v (proj j)) :
    pinScore n ≤ worst ρ (fun i => obs i ∘ proj) a := by
  apply le_trans _ (TwoReader.lower ρ dec)
  rw [objective_eq push same]
  exact axis_lower _ _ _ _ _

/-- At a pin, fixing the shared partition admits optimal private records
exactly for these rates. Raw records realize the least cost. -/
theorem worst_iff {t : ℝ} (root : Pinned n t) (μ : Law U) (ν : Law V) :
    worst (law n μ ν) obs (raw obs (flags u v)) ≤ t ↔
      let a := onBit μ u false
      let b := onBit μ u true
      let c := onBit ν v false
      let d := onBit ν v true
      Aligned (firstMark n t) (secondMark n t) a b c d ∨
      Aligned (firstMark n t) (secondMark n t) a b (1-c) (1-d) := by
  rw [worst_eq]
  exact optimal_iff root (onBit_mem _ _ _) (onBit_mem _ _ _) (onBit_mem _ _ _) (onBit_mem _ _ _)

/-- Scores with arbitrary finite masks, extensions and decodable slots
whose shared partition is generated by two local flags. -/
def attainable (n : Noise) : Set ℝ :=
  {z | ∃ (U V E : Type) (_ : Fintype U) (_ : Fintype V) (_ : Fintype E)
      (μ : Law U) (ν : Law V) (ρ : Law E) (proj : E → World U V)
      (Y : Finset Bool → Type) (a : (B : Finset Bool) → E → Y B)
      (u : Bool × U → Bool) (v : Bool × V → Bool),
    ρ.Push (law n μ ν) proj ∧ Decodes (fun i => obs i ∘ proj) a ∧
    (∀ i j, a Finset.univ i = a Finset.univ j ↔ flags u v (proj i) = flags u v (proj j)) ∧
    worst ρ (fun i => obs i ∘ proj) a = z}

theorem least_of_pinned {t : ℝ} (root : Pinned n t) : IsLeast (attainable n) t := by
  constructor
  · obtain ⟨μ,ν,dec,h,_⟩ := root.realize
    let test := fun z : Bool × Bool => z.1 && z.2
    exact ⟨Bool,Bool,World Bool Bool,inferInstance,inferInstance,inferInstance,
      μ,ν,law n μ ν,id,_,raw obs (priority id id),test,test,(law n μ ν).push_id,dec,
      by simp [raw,priority,flag,Masks.reply,flags,reply,test,Bool.and_assoc],h⟩
  · rintro _ ⟨_,_,_,_,_,_,_,_,_,_,_,_,u,v,push,dec,same,rfl⟩
    rw [← root.pinScore_eq]
    exact lower u v push dec same

/-- Adding the best parity-only choice gives the same formula at every
noise level. Below the crossing the parity-only choice wins strictly. -/
theorem minimum (n : Noise) :
    IsLeast (insert n.target (attainable n)) (pinScore n) ∧
      (n.p < star.p → ∀ z ∈ attainable n, n.target < z) := by
  have strict : n.p < star.p → ∀ z ∈ attainable n, n.target < z := by
    rintro low _ ⟨_,_,_,_,_,_,_,_,_,_,_,_,u,v,push,dec,same,rfl⟩
    apply lt_of_lt_of_le _ (TwoReader.lower _ dec)
    rw [objective_eq push same,axis_eq]
    exact (min_le_left _ _).trans_lt (before n low (rate_mem _ _ _) (rate_mem _ _ _)
      (rate_mem _ _ _) (rate_mem _ _ _))
  refine ⟨?_,strict⟩
  rcases lt_or_ge n.p star.p with low | high
  · rw [pinScore_before n low.le,target_eq n (low.le.trans star.hp.2)]
    refine ⟨Or.inl rfl,?_⟩
    rintro z (rfl|h)
    · exact le_rfl
    · exact (target_eq n (low.le.trans star.hp.2)).ge.trans (strict low z h).le
  · have h := least_of_pinned (pinScore_pinned n high)
    refine ⟨Or.inr h.1,?_⟩
    rintro z (rfl|hz)
    · exact (pinScore_minimum n).2 (Or.inl rfl)
    · exact h.2 hz

end Rati.Condensation.NoisyParity.Masks.Local

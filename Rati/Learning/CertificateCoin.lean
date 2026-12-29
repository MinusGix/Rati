/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.CertificateSamples
import Rati.Learning.CoinMinimax
import Rati.Learning.SampleMap

/-!
# What if we know which labels are possible on false?

The exact price is the minimax square error for estimating a
coin. This also supplies a lower bound with finitely many
negative examples, even if their number is arbitrarily large.
-/

noncomputable section
namespace Rati.Learning.SampleConversion.BinarySource.Calibration
open Set Real Filter Topology ProbDist

variable {Y : Type*} [Fintype Y] {d : ℝ} {m n : ℕ} {x y : Y}
open CountSimulation

open Classical in
def certain (P : ProbDist Y ℝ) (i : Y) : Bool := decide (P i = 0)

theorem certain_prob (K : Channel Bool Y ℝ) :
    (K true).map (certain (K false)) true = certified K true := by
  simp [certified,map_apply,certain]

def known (P : ProbDist Y ℝ) (v : Fin n → Y) :=
  CoinRisk.rule (certain P ∘ v)

def knownLoss (K : Channel Bool Y ℝ) (f : ProbDist Y ℝ → (Fin n → Y) → ℝ) :=
  ((K true).iid n).expect (fun v => (f (K false) v-certified K true)^2)

theorem known_upper (K : Channel Bool Y ℝ) (hn : 0 < n) :
    knownLoss K (known (n:=n)) = CoinRisk.price n := by
  have he := CoinRisk.equalizer ((K true).map (certain (K false))) hn
  rw [CoinRisk.loss,certain_prob,← iid_map,expect_map] at he
  exact he

omit [Fintype Y] in
def bit (x y : Y) (b : Bool) : Y := if b then y else x

open Classical in
def experiment (x y : Y) (Q : ProbDist Bool ℝ) : Channel Bool Y ℝ where
  kernel b := if b then Q.map (bit x y) else dirac x

theorem experiment_floor (x y : Y) (Q : ProbDist Bool ℝ) (hd : d ≤ 1) :
    Floor (experiment x y Q false) d := by
  classical
  intro i
  by_cases he : i = x
  · simpa [experiment,he] using hd
  simp [experiment,he]

theorem experiment_cert (h : x ≠ y) (Q : ProbDist Bool ℝ) :
    certified (experiment x y Q) true = Q true := by
  classical
  rw [← certain_prob]
  change (Q.map (bit x y)).map (certain (dirac x)) true = _
  have he (P : ProbDist Y ℝ) : P.map (certain (dirac x)) true =
      P.expect (fun i => if i = x then 0 else 1) := by
    rw [map_apply,expect]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : i = x <;> simp [hi,certain]
  rw [he,expect_map]
  simp [expect,bit,h.symm]

open Classical in
theorem experiment_loss (h : x ≠ y) (Q : ProbDist Bool ℝ)
    (f : ProbDist Y ℝ → (Fin n → Y) → ℝ) :
    knownLoss (experiment x y Q) f =
      CoinRisk.loss Q (fun w => f (dirac x) (bit x y ∘ w)) := by
  rw [knownLoss,experiment_cert h]
  change ((Q.map (bit x y)).iid n).expect _ = _
  rw [← iid_map,expect_map]
  rfl

theorem price_lower [Nontrivial Y] (hd : d ≤ 1) (hn : 0 < n)
    (f : ProbDist Y ℝ → (Fin n → Y) → ℝ) {r : ℝ}
    (h : ∀ K, Floor (K false) d → knownLoss K f ≤ r) : CoinRisk.price n ≤ r := by
  classical
  obtain ⟨x,y,he⟩ := exists_pair_ne Y
  refine (CoinRisk.sharp hn).2 ⟨fun w => f (dirac x) (bit x y ∘ w), fun Q => ?_⟩
  rw [← experiment_loss he]
  exact h _ (experiment_floor x y Q hd)

theorem known_sharp (Y : Type*) [Fintype Y] [Nontrivial Y] (hd : d ≤ 1) (hn : 0 < n) :
    IsLeast {r : ℝ | ∃ f : ProbDist Y ℝ → (Fin n → Y) → ℝ,
      ∀ K, Floor (K false) d → knownLoss K f ≤ r} (CoinRisk.price n) := by
  refine ⟨⟨known,fun K _ => (known_upper K hn).le⟩,?_⟩
  rintro r ⟨f,h⟩
  exact price_lower hd hn f h

theorem both_lower [Nontrivial Y] (hd : d ∈ Ioc (0 : ℝ) (1 / 2)) (hn : 0 < n)
    (f : (Fin m → Y) → (Fin n → Y) → ℝ) {r : ℝ}
    (h : ∀ K, Floor (K false) d → sampleLoss K f ≤ r) :
    max (risk d m) (CoinRisk.price n) ≤ r := by
  obtain ⟨K,hK,hk⟩ := sample_lower hd f
  refine max_le (hk.trans (h _ hK)) ?_
  let g (P : ProbDist Y ℝ) (v : Fin n → Y) := (P.iid m).expect (fun w => f w v)
  refine price_lower (show d ≤ 1 by linarith only [hd.2]) hn g (fun L hL => ?_)
  refine le_trans ?_ (h L hL)
  rw [sampleLoss,swap _ _ (fun w v => (f w v-certified L true)^2)]
  apply expect_mono
  intro v
  have hm := average_bound ((L false).iid m) (fun w => f w v) (fun _ => certified L true)
  rwa [expect_const] at hm

end Rati.Learning.SampleConversion.BinarySource.Calibration

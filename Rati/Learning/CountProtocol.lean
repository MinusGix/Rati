/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.CountPilot

/-!
# One randomized rule on the actual input data

Set aside the first two batches for the pilot. Group the rest,
draw one independent random sign per group, and add up the
adjusted counts. Smooth, round and shuffle at the output.
-/

noncomputable section
namespace Rati.Learning.CountSimulation
open Set Real ProbDist

variable {A B C Θ : Type*} [Fintype A] [Fintype B] [Fintype C]
    {a b k n : ℕ} {v h δ : ℝ}

/-- Use the first two batches as independent pairs. -/
def withPilot (k m : ℕ) (G : (Fin k → A × A) → (Fin m → A) → ProbDist C ℝ)
    (s : Fin (k + k + m) → A) : ProbDist C ℝ :=
  let (p,w) := (Fin.appendEquiv (k + k) m).symm s
  let (x,y) := (Fin.appendEquiv k k).symm p
  G (fun i => (x i, y i)) w

theorem withPilot_test (P : ProbDist A ℝ) {m : ℕ}
    (G : (Fin k → A × A) → (Fin m → A) → ProbDist C ℝ) (z : C → ℝ) :
    ((P.iid (k + k + m)).bind (withPilot k m G)).expect z =
      ((P.prod P).iid k).expect (fun t => (P.iid m).expect (fun w => (G t w).expect z)) := by
  rw [expect_bind]
  let F (x y : Fin k → A) (w : Fin m → A) := (G (fun i => (x i, y i)) w).expect z
  refine (add_law P (fun p w => F ((Fin.appendEquiv k k).symm p).1
    ((Fin.appendEquiv k k).symm p).2 w)).trans ?_
  refine (add_law P (fun x y => (P.iid m).expect (F x y))).trans ?_
  exact joint_law P P (fun t => (P.iid m).expect (fun w => (G t w).expect z))

def withNoise (a n : ℕ) (U : ProbDist B ℝ) (G : (Fin n → (Fin a → A) × B) → ProbDist C ℝ)
    (s : Fin (n * a) → A) :=
  (U.iid n).bind (fun y => G (fun i => (blocks a n s i, y i)))

theorem withNoise_test (P : ProbDist A ℝ) (U : ProbDist B ℝ)
    (G : (Fin n → (Fin a → A) × B) → ProbDist C ℝ) (z : C → ℝ) :
    (P.iid (n * a)).expect (fun s => (withNoise a n U G s).expect z) =
      (((P.iid a).prod U).iid n).expect (fun w => (G w).expect z) := by
  unfold withNoise
  simp_rw [expect_bind]
  rw [block_law P (fun x => (U.iid n).expect
    (fun y => (G (fun i => (x i, y i))).expect z))]
  exact joint_law (P.iid a) U (fun w => (G w).expect z)

def protocol (f : A → ℝ) (a b k n : ℕ) (hh : 0 < h) :
    Channel (Fin (k + k + n * a) → A) (Word (n * b)) ℝ :=
  ⟨withPilot k (n * a) (fun u => withNoise a n signs (fun w =>
    render (shuffle (n * b)) hh (∑ i, adjust f b (sampleAverage (pilot f a b) u) (w i))))⟩

theorem finite (K : Channel Θ A ℝ) (L : Channel Θ Bool ℝ) (f : A → ℝ)
    (ha : 0 < a) (hk : 0 < k) (hd : 0 ≤ δ)
    (hg : ∀ x, -(b * δ) ≤ gap (K x) f a b) (hm : ∀ x, (K x).expect f = L x true)
    (hv : 0 < v) (hq : ∀ x, v ≤ coinVar (L x true)) (hn : 0 < n * b) (hh : 0 < h) :
    (K.iid (k + k + n * a)).Simulates (L.iid (n * b)) (penalty f a b k n δ v h) := by
  refine ⟨protocol f a b k n hh, fun x => tv_test (fun z hz => ?_)⟩
  change ((L x).iid (n * b)).expect z ≤
    (((K x).iid (k + k + n * a)).bind (protocol f a b k n hh).kernel).expect z + _
  simp only [protocol, withPilot_test, withNoise_test]
  exact pilot_test (K x) (L x) f ha hk hd (hg x) (hm x) hv (hq x) hn hh hz

end Rati.Learning.CountSimulation

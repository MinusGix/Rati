/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Learning.QaryChannel

/-!
# Least information near a symmetric channel

Use total variation in each input row. The closest approach to
the uniform output gives the smallest mutual information, even
among arbitrary asymmetric channels. This includes targets
that return the correct symbol less often than chance.
-/

noncomputable section
namespace Rati.Learning.Qary
open Real Set

variable {A : Type} [Fintype A] [DecidableEq A] {p q b : ℝ} (m : 2 ≤ Fintype.card A)

def chance (d : ℕ) := 1 - 1 / (d : ℝ)

def adjust (d : ℕ) (p a : ℝ) := max (p - a) (min (p + a) (chance d))

theorem chance_mem {d : ℕ} (h : 2 ≤ d) : chance d ∈ Icc (0 : ℝ) 1 := by
  have o : (1 : ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d by omega)
  exact ⟨sub_nonneg.mpr (one_div_le_one_div_of_le zero_lt_one o |>.trans (by norm_num)),
    sub_le_self _ (by positivity)⟩

theorem adjust_mem {d : ℕ} (h : 2 ≤ d) (hp : p ∈ Icc (0 : ℝ) 1) (hb : 0 ≤ b) :
    adjust d p b ∈ Icc (0 : ℝ) 1 :=
  ⟨le_max_of_le_right (le_min (add_nonneg hp.1 hb) (chance_mem h).1),
    max_le ((sub_le_self _ hb).trans hp.2) ((min_le_right _ _).trans (chance_mem h).2)⟩

theorem moves {d : ℕ} (p : ℝ) (hb : 0 ≤ b) : |p - adjust d p b| ≤ b := by
  rw [abs_le,adjust]
  constructor
  · have v : max (p-b) (min (p+b) (chance d)) ≤ p+b :=
      max_le (by linarith only [hb]) (min_le_left _ _)
    linarith only [v]
  linarith only [le_max_left (p-b) (min (p+b) (chance d))]

theorem better {d : ℕ} (h : 2 ≤ d) (hp : p ∈ Icc (0 : ℝ) 1) (hb : 0 ≤ b)
    (hq : q ∈ Icc (0 : ℝ) 1) (e : |p - q| ≤ b) :
    qaryEntropy d q ≤ qaryEntropy d (adjust d p b) := by
  have u := adjust_mem h hp hb
  have t := abs_le.mp e
  rcases le_total q (chance d) with l|l
  · have w : adjust d p b ≤ chance d :=
      max_le (by linarith only [l,t.2]) (min_le_right _ _)
    exact (qaryEntropy_strictMonoOn h).monotoneOn ⟨hq.1,l⟩ ⟨u.1,w⟩
      (le_max_of_le_right (le_min (by linarith only [t.1]) l))
  have w : chance d ≤ adjust d p b :=
    le_max_of_le_right (le_min (by linarith only [l,t.1]) le_rfl)
  exact (qaryEntropy_strictAntiOn h).antitoneOn ⟨w,u.2⟩ ⟨l,hq.2⟩
    (max_le (by linarith only [t.2]) ((min_le_right _ _).trans l))

theorem error_near (hp : p ∈ Icc (0 : ℝ) 1) (K : Channel A A ℝ)
    (h : ∀ i, tvDist (symmetric m hp i) (K i) ≤ b) (w : ProbDist A ℝ) :
    |p - errorProb w K id| ≤ b := by
  have e (i : A) : |K i i - (1 - p)| ≤ b := by
    have t := abs_event_sub_le_tvDist (symmetric m hp i) (K i) {i}
    simpa [entry,abs_sub_comm] using t.trans (h i)
  have t := one_sub_errorProb w K id
  simp only [id_eq,Finset.sum_ite_eq',Finset.mem_univ,ite_true] at t
  have k : p - errorProb w K id = w.expect (fun i => K i i - (1-p)) := by
    rw [ProbDist.expect_sub,ProbDist.expect_const]
    change _ = (∑ i, w i * K i i) - _
    rw [← t]
    ring
  rw [k,abs_le]
  exact ⟨(w.expect_const (-b)).symm.trans_le (w.expect_mono fun i => (abs_le.mp (e i)).1),
    (w.expect_mono fun i => (abs_le.mp (e i)).2).trans_eq (w.expect_const _)⟩

include m in
theorem fano (w : ProbDist A ℝ) (K : Channel A A ℝ) :
    condEntropy w K ≤ qaryEntropy (Fintype.card A) (errorProb w K id) := by
  refine (fano_ineq m w K id).trans_eq ?_
  rw [qaryEntropy,binaryEntropy_eq_negMulLog,binEntropy_eq_negMulLog_add_negMulLog_one_sub]
  push_cast
  ring

variable [Nonempty A]

theorem least_information (hp : p ∈ Icc (0 : ℝ) 1) (hb : 0 ≤ b) :
    IsLeast {v | ∃ K : Channel A A ℝ, (∀ i, tvDist (symmetric m hp i) (K i) ≤ b) ∧
      v = mutualInfo ProbDist.uniform K}
        (log (Fintype.card A) - qaryEntropy (Fintype.card A) (adjust (Fintype.card A) p b)) := by
  refine ⟨⟨symmetric m (adjust_mem m hp hb),fun i =>
    (distance m hp _ i).trans_le (moves _ hb),(information m _).symm⟩,?_⟩
  rintro _ ⟨K,k,rfl⟩
  rw [mutualInfo,entropy_uniform]
  exact sub_le_sub_left ((fano m _ K).trans (better m hp hb
    ⟨errorProb_nonneg _ _ _,errorProb_le_one _ _ _⟩ (error_near m hp K k _))) _

end Rati.Learning.Qary

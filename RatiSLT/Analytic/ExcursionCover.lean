/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.Analytic.BoxBounds

/-!
# From a joint visit at an unknown time to a fixed endpoint

Within a short interval of dates, condition on the first visit. A
variance bound on the remaining observations gives probability at least
one half of landing in an enlarged box at the right endpoint. This
controls all dates using order H² fixed endpoints per dyadic block.

We only need the estimate in a box of radius 4H² on the scaled sums.
The ordinary iterated-logarithm upper bound puts every sufficiently
late observation there almost surely.
-/

noncomputable section
namespace Rati.SLT.Phase.Stream.LIL

open MeasureTheory ProbabilityTheory Filter Topology Real Set SingularLearningTheory Function

namespace Joint

variable {X I : Type*} [MeasurableSpace X] {q : Measure X} [IsProbabilityMeasure q]
  {F : I → X → ℝ} {i : I} {n m N L : ℕ} {K M h : ℝ} {z : ℕ → X}

/-- A moving target on a finite deterministic set of dates. After
each possible first hit, the fresh observations have probability at
least half to force the same terminal event. -/
theorem first_hit (J : Finset ℕ) (E T : ℕ → Set (ℕ → X)) (A : Set (ℕ → X))
    (hE : ∀ n, MeasurableSet (E n))
    (he : ∀ n x y, (∀ j < n, x j = y j) → (x ∈ E n ↔ y ∈ E n))
    (hT : ∀ n, MeasurableSet (T n))
    (ht : ∀ n x y, (∀ j < N - n, x j = y j) → (x ∈ T n ↔ y ∈ T n))
    (hp : ∀ n ∈ J, 1 / 2 ≤ (law q).real (T n))
    (ha : ∀ n ∈ J, ∀ z ∈ E n, Blocks.data obs n z ∈ T n → z ∈ A) :
    (law q).real (⋃ n ∈ J, E n) ≤ 2 * (law q).real A := by
  classical
  let S (n : ℕ) := E n ∩ ⋂ k ∈ J, ⋂ (_ : k < n), (E k)ᶜ
  let B (n) := Blocks.data obs n ⁻¹' T n
  have hS n : MeasurableSet (S n) := (hE n).inter <| MeasurableSet.iInter fun k =>
    MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ => (hE k).compl
  have hB n : MeasurableSet (B n) := (Blocks.preserves (iid q) n).measurable (hT n)
  have hs (n) (x y) (h : ∀ j < n, x j = y j) : x ∈ S n ↔ y ∈ S n := by
    simp only [S,mem_inter_iff,mem_iInter,mem_compl_iff]
    refine and_congr (he n x y h) (forall_congr' fun k => forall_congr' fun _ =>
      forall_congr' fun hk => not_congr (he _ _ _ fun j hj => h j (hj.trans hk)))
  have hs' {a b} (ha : a ∈ J) (hab : a < b) : Disjoint (S a) (S b) :=
    disjoint_left.mpr fun x hx hy => (mem_iInter.mp (mem_iInter₂.mp hy.2 a ha) hab) hx.1
  have hd : PairwiseDisjoint (↑J : Set ℕ) S := by
    intro a ha b hb hab
    rcases hab.lt_or_gt with h|h
    · exact hs' ha h
    exact (hs' hb h).symm
  have hd' : PairwiseDisjoint (↑J : Set ℕ) (fun n => S n ∩ B n) :=
    fun _ hi _ hj hij => (hd hi hj hij).mono inter_subset_left inter_subset_left
  have hsub : (⋃ n ∈ J, E n) ⊆ ⋃ n ∈ J, S n := by
    intro x hx
    have hx := mem_iUnion₂.mp hx
    have h := Nat.find_spec hx
    refine mem_iUnion₂.mpr ⟨Nat.find hx,h.1,h.2,mem_iInter₂.mpr fun k hk =>
      mem_iInter.mpr fun hl hz => Nat.find_min hx hl ⟨hk,hz⟩⟩
  have hb : (⋃ n ∈ J, S n ∩ B n) ⊆ A := by
    intro x hx
    obtain ⟨n,hn,hx,hb⟩ := mem_iUnion₂.mp hx
    exact ha _ hn _ hx.1 hb
  refine (measureReal_mono hsub (measure_ne_top _ _)).trans <| le_trans ?_
    (mul_le_mul_of_nonneg_left (measureReal_mono hb (measure_ne_top _ _)) zero_le_two)
  rw [measureReal_biUnion_finset hd (fun n _ => hS n) (fun _ _ => measure_ne_top _ _),
    measureReal_biUnion_finset hd' (fun n _ => (hS n).inter (hB n))
      (fun _ _ => measure_ne_top _ _),Finset.mul_sum]
  refine Finset.sum_le_sum fun n hn => ?_
  rw [show (law q).real (S n ∩ B n) = (law q).real (S n) * (law q).real (T n)
    from Gauge.past_future (n := n) (k := N - n) (hS n) (hT n) (hs n) (ht n),mul_left_comm]
  exact le_mul_of_one_le_right measureReal_nonneg (by linarith only [hp n hn])

def quiet (F : I → X → ℝ) (C : ℝ) (n : ℕ) := {z | ∀ i, |total (F i) n z| ≤ C}

theorem measurable_quiet [Countable I] (hF : ∀ j, Measurable (F j)) (C : ℝ) (n : ℕ) :
    MeasurableSet (quiet F C n) := by
  simp only [quiet,ofPred_forall]
  exact MeasurableSet.iInter fun i =>
    measurableSet_le (measurable_total (hF i) n).abs measurable_const

omit [MeasurableSpace X] in
theorem quiet_past (F : I → X → ℝ) (C : ℝ) (n : ℕ) (x y)
    (h : ∀ j < n, x j = y j) : x ∈ quiet F C n ↔ y ∈ quiet F C n := by
  simp only [quiet,mem_ofPred_eq,fun i => total_past (F i) h]

variable [Fintype I]

def allowance (I : Type*) [Fintype I] := √(2 * Fintype.card I + 1 : ℝ)

theorem allowance_pos : 0 < allowance I := by unfold allowance; positivity

theorem quiet_half (H : OrthonormalScores q F) (hL : 0 < L) (hn : n ≤ L) :
    1 / 2 ≤ (law q).real (quiet F (allowance I * √L) n) := by
  let r := (Fintype.card I : ℝ)
  let C := allowance I * √L
  let A (i) := {z | ¬ |total (F i) n z| ≤ C}
  have hr : 0 ≤ r := Nat.cast_nonneg _
  have hC : 0 < C := mul_pos allowance_pos (by positivity)
  have he : C ^ 2 = (2*r+1)*L := by
    unfold C allowance
    rw [mul_pow,sq_sqrt (by positivity),sq_sqrt (by positivity)]
  have ht (i) : (law q).real (A i) ≤ 1 / (2*r+1) := by
    refine ((H.score i).chebyshev n hC).trans ?_
    rw [H.unit i,he,mul_one,mul_comm (2*r+1), ← div_div, div_le_div_iff_of_pos_right
      (by positivity),div_le_iff₀ (by positivity),one_mul]
    exact_mod_cast hn
  have hs : (quiet F C n)ᶜ ⊆ ⋃ i ∈ Finset.univ, A i := by
    intro x hx
    change ¬ ∀ i, |total (F i) n x| ≤ C at hx
    obtain ⟨i,hi⟩ := not_forall.mp hx
    exact mem_iUnion₂.mpr ⟨i,Finset.mem_univ i,hi⟩
  have hu := (measureReal_mono (μ := law q) hs (measure_ne_top _ _)).trans
    ((measureReal_biUnion_finset_le _ _).trans
      (Finset.sum_le_sum fun i _ => ht i))
  rw [probReal_compl_eq_one_sub (measurable_quiet (fun i => (H.score i).measurable) _ _),
    Finset.sum_const,Finset.card_univ,nsmul_eq_mul,← div_eq_mul_one_div] at hu
  have hr' : r / (2*r+1) ≤ 1 / 2 := by field_simp; linarith
  change 1 / 2 ≤ (law q).real (quiet F C n)
  change 1 - (law q).real (quiet F C n) ≤ r / (2*r+1) at hu
  linarith

omit [Fintype I] [MeasurableSpace X] in
private theorem drift (hn : 0 < n) (hl : n ≤ N) (hu : N ≤ n + L)
    (hh : 0 < h) (hs : h ^ 2 * L ≤ 2 * n)
    (hx : |scaled F h n z i| ≤ 4 * h ^ 2) {C : ℝ} (hC : 0 ≤ C)
    (ht : |total (F i) (N - n) (Blocks.data obs n z)| ≤ C * √L) :
    |scaled F h N z i - scaled F h n z i| ≤ 8 + 2 * C := by
  have hp : 0 < N := hn.trans_le hl
  have he : √(n:ℝ) ≤ √(N:ℝ) := by gcongr
  have hnp : (n:ℝ) ≤ N := by exact_mod_cast hl
  have hk : (N:ℝ) ≤ n + (L:ℝ) := by exact_mod_cast hu
  have hd : (√(N:ℝ) - √n) * √N ≤ L := by
    linarith only [sq_sqrt (Nat.cast_nonneg (α := ℝ) n),
      sq_sqrt (Nat.cast_nonneg (α := ℝ) N), hk,
      mul_le_mul_of_nonneg_left he (sqrt_nonneg (n:ℝ))]
  have ha : (√(N:ℝ) - √n) * (4 * h^2) ≤ 8 * √N := by
    apply le_of_mul_le_mul_right _ (show 0 < √(N:ℝ) by positivity)
    linarith only [hs, hnp, sq_sqrt (Nat.cast_nonneg (α := ℝ) N),
      mul_le_mul_of_nonneg_left hd (sq_nonneg h)]
  have hb : h * √L ≤ 2 * √N := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,mul_pow,sq_sqrt (by positivity),sq_sqrt (by positivity)]
    linarith only [hs,hnp,Nat.cast_nonneg (α := ℝ) N]
  have hc : total (F i) N z =
      total (F i) n z + total (F i) (N-n) (Blocks.data obs n z) := by
    nth_rw 1 [← Nat.add_sub_of_le hl]
    exact total_add ..
  have hdiff : (scaled F h N z i - scaled F h n z i) * √N =
      h * total (F i) (N - n) (Blocks.data obs n z) -
        (√(N:ℝ) - √n) * scaled F h n z i := by
    unfold scaled
    rw [hc]
    field_simp
    ring
  apply le_of_mul_le_mul_right _ (show 0 < √(N:ℝ) by positivity)
  rw [show |scaled F h N z i - scaled F h n z i| * √N =
    |(scaled F h N z i - scaled F h n z i) * √N| by rw [abs_mul,abs_of_nonneg (sqrt_nonneg _)],
    hdiff]
  refine (abs_sub ..).trans ?_
  rw [abs_mul,abs_mul,abs_of_pos hh,abs_of_nonneg (sub_nonneg.mpr he)]
  linarith only [mul_le_mul_of_nonneg_left hx (sub_nonneg.mpr he), ha,
    mul_le_mul_of_nonneg_left ht hh.le, mul_le_mul_of_nonneg_left hb hC]

def entry (F : I → X → ℝ) (i : I) (K M h : ℝ) (j n : ℕ) :=
  band F i K M h j n ∩ {z | ∀ k, |scaled F h n z k| ≤ 4 * h ^ 2}

omit [Fintype I] in
theorem measurable_entry [Countable I] (hF : ∀ k, Measurable (F k)) (i : I) (K M h : ℝ) (j n : ℕ) :
    MeasurableSet (entry F i K M h j n) := by
  refine (measurable_band hF i K M h j n).inter ?_
  simp only [ofPred_forall]
  exact MeasurableSet.iInter fun k =>
    measurableSet_le (scaled_measurable (hF k) n h).abs measurable_const

omit [Fintype I] [MeasurableSpace X] in
theorem entry_past (F : I → X → ℝ) (i : I) (K M h : ℝ) (j n : ℕ)
    (x y) (he : ∀ k < n, x k = y k) :
    x ∈ entry F i K M h j n ↔ y ∈ entry F i K M h j n := by
  simp only [entry,mem_inter_iff,band,mem_ofPred_eq,scaled,fun k => total_past (F k) he]

def inflate (I : Type*) [Fintype I] (M : ℝ) := M + (8 + 2 * allowance I)

theorem inflate_ge (I : Type*) [Fintype I] (M : ℝ) : M ≤ inflate I M := by
  unfold inflate
  have := allowance_pos (I := I)
  linarith

omit [MeasurableSpace X] in
theorem endpoint {j : ℕ} (hn : 0 < n) (hl : n ≤ N) (hu : N ≤ n + L)
    (hh : 0 < h) (hs : h ^ 2 * L ≤ 2 * n) (hz : z ∈ entry F i K M h j n)
    (ht : Blocks.data obs n z ∈ quiet F (allowance I * √L) (N - n)) :
    z ∈ band F i K (inflate I M) h j N := by
  intro k
  refine (abs_sub_le _ (scaled F h n z k) _).trans <|
    (add_le_add (drift hn hl hu hh hs (hz.2 k) allowance_pos.le (ht k)) (hz.1 k)).trans ?_
  unfold span inflate
  split
  · exact le_of_eq (add_comm _ _)
  linarith only [mul_nonneg (show 0 ≤ 8 + 2 * allowance I by
    have := allowance_pos (I := I); positivity) (Nat.cast_nonneg j)]

theorem cell (H : OrthonormalScores q F) (i : I) (K M : ℝ) (j : ℕ)
    (hm : 0 < m) (hL : 0 < L) (hh : 0 < h) (hs : h ^ 2 * L ≤ 2 * m) :
    (law q).real (⋃ n ∈ Finset.Icc (max m (N - L)) N, entry F i K M h j n) ≤
      2 * (law q).real (band F i K (inflate I M) h j N) := by
  refine first_hit (N := N) _ _
    (fun n => quiet F (allowance I * √L) (N - n)) _
    (measurable_entry (fun k => (H.score k).measurable) i K M h j) (entry_past _ _ _ _ _ _)
    (fun _ => measurable_quiet (fun k => (H.score k).measurable) ..)
    (fun n => quiet_past _ _ _) ?_ ?_
  · intro n hn
    obtain ⟨hn,hu⟩ := Finset.mem_Icc.mp hn
    exact quiet_half H hL (by omega)
  intro n hn z hz ht
  obtain ⟨hn,hu⟩ := Finset.mem_Icc.mp hn
  have he : m ≤ n := by omega
  exact endpoint (hm.trans_le he) hu (by omega) hh
    (hs.trans (by gcongr)) hz ht

def sweep (F : I → X → ℝ) (i : I) (K M h : ℝ) (j m : ℕ) :=
  ⋃ n ∈ Finset.Icc m (2*m), entry F i K M h j n

theorem sweep_bound (H : OrthonormalScores q F) (i : I) (K M : ℝ) (j : ℕ)
    (hm : 0 < m) (hh : 1 ≤ h) (hs : h ^ 2 ≤ m) {p : ℝ} (hp : 0 ≤ p)
    (ht : ∀ N ≥ m, (law q).real (band F i K (inflate I M) h j N) ≤ p) :
    (law q).real (sweep F i K M h j m) ≤ 4 * h ^ 2 * p := by
  have hh' := zero_lt_one.trans_le hh
  obtain ⟨L,hL,h₀,h₁⟩ := spacing_step one_pos hm hh' hs
  rw [one_mul] at h₀
  rw [one_add_one_eq_two] at h₁
  let N (k : ℕ) := m + (k+1)*L
  let J := Finset.range (m/L+1)
  let A k := ⋃ n ∈ Finset.Icc (max m (N k - L)) (N k), entry F i K M h j n
  have hm' (k) : m ≤ N k := Nat.le_add_right _ _
  have he (k) : (law q).real (A k) ≤ 2 * p :=
    (cell H i K M j hm hL hh' h₁).trans
      (mul_le_mul_of_nonneg_left (ht _ (hm' k)) zero_le_two)
  have hsub : sweep F i K M h j m ⊆ ⋃ k ∈ J, A k := by
    intro z hz
    obtain ⟨n,hn,hz⟩ := mem_iUnion₂.mp hz
    obtain ⟨hn,hu⟩ := Finset.mem_Icc.mp hn
    let k := (n-m)/L
    have hk : k ≤ m/L := Nat.div_le_div_right (by omega : n-m ≤ m)
    refine mem_iUnion₂.mpr ⟨k,Finset.mem_range.mpr (by omega),mem_iUnion₂.mpr
      ⟨n,Finset.mem_Icc.mpr ?_,hz⟩⟩
    have hl : k * L ≤ n-m := Nat.div_mul_le_self _ _
    have hr : n-m < (k+1) * L := by rw [mul_comm];exact Nat.lt_mul_div_succ _ hL
    unfold N
    rw [Nat.add_mul,one_mul] at hr ⊢
    omega
  have hj : (J.card:ℝ) ≤ 2 * h ^ 2 := by
    have hq : (↑(m/L:ℕ):ℝ) ≤ h ^ 2 := by
      apply le_of_mul_le_mul_right _ (show 0 < (L:ℝ) by positivity)
      exact le_trans (by exact_mod_cast Nat.div_mul_le_self m L) h₀
    simp only [J,Finset.card_range,Nat.cast_add,Nat.cast_one]
    linarith only [hq,one_le_pow₀ hh (n := 2)]
  refine (measureReal_mono hsub (measure_ne_top _ _)).trans <|
    (measureReal_biUnion_finset_le _ _).trans
      ((Finset.sum_le_sum (fun k _ => he k)).trans ?_)
  rw [Finset.sum_const,nsmul_eq_mul]
  linarith only [mul_le_mul_of_nonneg_right hj hp]

/-! ## Summing the radial bands -/

def envelope (r j : ℕ) := (1 + (j:ℝ)) ^ r * exp (-j)

theorem envelope_pos (r j : ℕ) : 0 < envelope r j := by unfold envelope; positivity

theorem envelope_sum (r : ℕ) : Summable (envelope r) := by
  have h := summable_pow_mul_exp_neg_nat_mul r (one_pos : (0:ℝ) < 1)
  refine (((summable_nat_add_iff 1).mpr h).mul_right (exp 1)).congr fun j => ?_
  unfold envelope
  push_cast
  rw [mul_assoc, ← exp_add,add_comm (j:ℝ) 1]
  congr 2
  ring

def factorCost (r : ℕ) (K M : ℝ) := 4 * scaleCost M ^ r * exp (K+3*M)

theorem factorCost_pos (r : ℕ) (K : ℝ) (hM : 0 < M) : 0 < factorCost r K M := by
  have := scaleCost_pos hM
  unfold factorCost
  positivity

open Spline

private theorem main_estimate {r : ℕ} (hr : 5 ≤ r) (hM : 0 < M)
    (hl : 0 < log m) (ht : 0 ≤ time m) (hh : 1 ≤ height m) (K : ℝ) (j : ℕ) :
    log m * height m ^ 3 * (4 * height m ^ 2 *
      ((scaleCost M * (1+j) / height m)^r *
        exp (-(height m ^ 2/2) + (K+3*M) - j))) ≤
      factorCost r K M * envelope r j := by
  have hh' := one_pos.trans_le hh
  rw [sub_eq_add_neg, exp_add, exp_add, density_height hl ht]
  have he : height m ^ 5 / height m ^ r ≤ 1 :=
    div_le_one_of_le₀ (pow_le_pow_right₀ hh hr) (by positivity)
  refine le_trans (le_of_eq ?_) (mul_le_of_le_one_right
    (mul_pos (factorCost_pos r K hM) (envelope_pos r j)).le he)
  unfold factorCost envelope
  rw [div_pow, mul_pow (scaleCost M)]
  field_simp

private theorem remainder_estimate {C : ℝ} (hC : 0 ≤ C) (hh : 0 < height m)
    (hs : log m * height m ^ 10 / √m ≤ 1) :
    log m * height m ^ 3 * (4 * height m ^ 2 * (C * height m ^ 3 / √m)) ≤
      4 * C / height m ^ 2 := by
  rw [le_div_iff₀ (by positivity)]
  refine le_trans (le_of_eq ?_) (mul_le_of_le_one_right (by positivity) hs)
  ring

theorem band_estimate (H : OrthonormalScores q F) (hr : 5 ≤ Fintype.card I)
    (i : I) (K : ℝ) (hM : 1 ≤ M) (hm : 0 < m) (hl : 0 < log m)
    (ht : 0 ≤ time m) (hh : 1 ≤ height m) (hb : height m ^ 2 ≤ m)
    (hs : log m * height m ^ 10 / √m ≤ 1) (j : ℕ) :
    log m * height m ^ 3 * (law q).real (sweep F i K M (height m) j m) ≤
      factorCost (Fintype.card I) K (inflate I M) * envelope (Fintype.card I) j +
        4 * cost q F / height m ^ 2 := by
  have hc := cost_nonneg q F
  have hh' := one_pos.trans_le hh
  have hM' := hM.trans (inflate_ge I M)
  have hA := scaleCost_pos (one_pos.trans_le hM')
  let p := (scaleCost (inflate I M) * (1+j) / height m)^Fintype.card I *
    exp (-(height m ^ 2/2) + (K + 3 * inflate I M) - j) +
    cost q F * height m ^ 3 / √m
  have he (N) (hn : m ≤ N) :
      (law q).real (band F i K (inflate I M) (height m) j N) ≤ p := by
    refine (upper H i K j hh' hM' (hm.trans_le hn)).trans ?_
    unfold p
    gcongr
  have hp := sweep_bound H i K M j hm hh hb (by unfold p; positivity) he
  refine (mul_le_mul_of_nonneg_left hp (by positivity : 0 ≤ log m * height m ^ 3)).trans ?_
  unfold p
  rw [mul_add _ (_ * exp _),mul_add]
  exact add_le_add (main_estimate hr (one_pos.trans_le hM') hl ht hh K j)
    (remainder_estimate hc hh' hs)

def bands (h : ℝ) := Finset.range (⌊5 * h ^ 2⌋₊ + 1)

theorem bands_card (hh : 1 ≤ h) : ((bands h).card : ℝ) ≤ 6 * h ^ 2 := by
  simp only [bands,Finset.card_range,Nat.cast_add,Nat.cast_one]
  linarith only [one_le_pow₀ hh (n := 2),
    Nat.floor_le (by positivity : 0 ≤ 5 * h ^ 2)]

/-- Search all dates in a dyadic block, with a range of radial
excesses large enough for any eventually LIL-bounded path. -/
def search (F : I → X → ℝ) (i : I) (K M : ℝ) (m : ℕ) :=
  ⋃ j ∈ bands (height m), sweep F i K M (height m) j m

/-- With at least five constrained coordinates a search over the
whole block costs at most a constant times 1 / (log m H³). -/
theorem search_bound (H : OrthonormalScores q F) (hr : 5 ≤ Fintype.card I)
    (i : I) (K : ℝ) (hM : 1 ≤ M) :
    ∃ C > (0:ℝ), ∀ᶠ m : ℕ in atTop,
      (law q).real (search F i K M m) ≤ C / (log m * height m ^ 3) := by
  let r := Fintype.card I
  let A := factorCost r K (inflate I M)
  have hA : 0 < A := factorCost_pos r K (one_pos.trans_le (hM.trans (inflate_ge I M)))
  have hc := cost_nonneg q F
  have ht : 0 ≤ ∑' j, envelope r j := tsum_nonneg fun _ => (envelope_pos ..).le
  refine ⟨A * (∑' j, envelope r j) + 24 * cost q F + 1,by positivity,?_⟩
  filter_upwards [eventually_gt_atTop 0, Profile.log_top.eventually_gt_atTop 0,
    time_top.eventually_ge_atTop 0, height_top.eventually_ge_atTop 1, height_le,
    (height_error 10).eventually_le_const zero_lt_one] with m hm hl ht hh hb hs
  have hh' := one_pos.trans_le hh
  rw [le_div_iff₀ (by positivity), mul_comm]
  refine (mul_le_mul_of_nonneg_left (measureReal_biUnion_finset_le
    (bands (height m)) (fun j => sweep F i K M (height m) j m)) (by positivity)).trans ?_
  rw [Finset.mul_sum]
  refine (Finset.sum_le_sum (fun j _ => band_estimate H hr i K hM hm hl ht hh hb hs j)).trans ?_
  rw [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,nsmul_eq_mul]
  have hsum := (envelope_sum r).sum_le_tsum (bands (height m)) fun j _ => (envelope_pos ..).le
  have hrem : ((bands (height m)).card : ℝ) * (4 * cost q F / height m ^ 2) ≤
      24 * cost q F := by
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right (bands_card hh) hc]
  exact le_trans (add_le_add (mul_le_mul_of_nonneg_left hsum hA.le) hrem)
    (le_add_of_nonneg_right zero_le_one)

end Joint

end Rati.SLT.Phase.Stream.LIL

/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.FeatureActions

/-!
# Reading a numerical answer from a family of good decisions

Each task has a finite menu. We can simulate its action given
one observation. Whenever two distinct answers force incompatible
actions on some task, compactness gives a finite set of tasks for
each precision. This does not require unique optimal actions.
-/

noncomputable section
namespace Rati.Learning.Experiments
open Filter Set
open scoped Topology

variable {Θ B J D : Type*} [Finite B] [MetricSpace D]
    {A : ℕ → Type*} [∀ i, Fintype (A i)] {P : Sequence Θ A}
    {F : Θ → D} {L : J → Θ → B → ℝ}

/-- Every pair requiring distinct numerical answers has a task
with disjoint sets of zero-loss actions. -/
def ActionSeparates (L : J → Θ → B → ℝ) (F : Θ → D) :=
  ∀ x y, F x ≠ F y → ∃ j, ∀ a, 0 < L j x a + L j y a

variable [TopologicalSpace Θ] [CompactSpace Θ]

theorem ActionSeparates.finite (h : ActionSeparates L F)
    (hl : ∀ j a, Continuous (fun x => L j x a)) (hf : Continuous F)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ p : Finset J × ℕ, ∀ x y, ε ≤ dist (F x) (F y) →
      ∃ j ∈ p.1, ∀ a, 2 * (1 / ((p.2 : ℝ) + 1)) ≤ L j x a + L j y a := by
  classical
  let K := {p : Θ × Θ | ε ≤ dist (F p.1) (F p.2)}
  have hk : IsCompact K := (isClosed_le continuous_const
    ((hf.comp continuous_fst).dist (hf.comp continuous_snd))).isCompact
  let r (n : ℕ) := 1 / ((n : ℝ) + 1)
  let U (i : Finset J × ℕ) := {p : Θ × Θ | ∃ j ∈ i.1,
    ∀ a, 2 * r i.2 < L j p.1 a + L j p.2 a}
  have hu (i) : IsOpen (U i) := by
    simp only [U, ← exists_prop, ofPred_exists, ofPred_forall]
    exact isOpen_iUnion fun j => isOpen_iUnion fun _ => isOpen_iInter_of_finite fun a =>
      isOpen_lt continuous_const (((hl j a).comp continuous_fst).add
        ((hl j a).comp continuous_snd))
  have he : K ⊆ ⋃ i, U i := by
    rintro ⟨x, y⟩ hxy
    obtain ⟨j, hj⟩ := h x y (dist_pos.mp (hε.trans_le hxy))
    have ht : Tendsto (fun n => 2 * r n) atTop (𝓝 0) := by
      simpa only [mul_zero] using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (2 : ℝ)
    obtain ⟨n, hn⟩ := (eventually_all.mpr fun a => ht.eventually_lt_const (hj a)).exists
    exact mem_iUnion.mpr ⟨({j}, n), j, Finset.mem_singleton_self _, hn⟩
  have hm : Monotone U := by
    rintro p q hp z ⟨j, hj, he⟩
    refine ⟨j, hp.1 hj, fun a => lt_of_le_of_lt ?_ (he a)⟩
    unfold r
    exact mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le (by positivity)
      (by gcongr; exact hp.2)) zero_le_two
  obtain ⟨⟨s, n⟩, hn⟩ := hk.elim_directed_cover U hu he hm.directed_le
  refine ⟨(s, n), fun x y hxy => ?_⟩
  obtain ⟨j, hj, he⟩ := hn (show (x, y) ∈ K from hxy)
  exact ⟨j, hj, fun a => (he a).le⟩

omit [∀ i, Fintype (A i)] in
/-- One decoder can honor every fixed precision eventually. For each
observation choose a parameter fitting the longest attainable list of
tests. There is no presumed rate of success of any task. -/
theorem ActionSeparates.decoder [Nonempty Θ] (h : ActionSeparates L F)
    (hl : ∀ j a, Continuous (fun x => L j x a)) (hf : Continuous F)
    (v : J → Θ → (i : ℕ) → A i → ℝ)
    (hv : ∀ j x y i w, ∀ r : ℝ, (∀ a, 2 * r ≤ L j x a + L j y a) →
      2 * r ≤ v j x i w + v j y i w) :
    ∃ R : Rule A D, ∀ ε > 0, ∃ s : Finset J, ∃ r > 0, ∀ᶠ i in atTop, ∀ w x,
      ε ≤ dist (R i w) (F x) → ∃ j ∈ s, r ≤ v j x i w := by
  classical
  let e (m : ℕ) := 1 / ((m : ℝ) + 1)
  have ht : Antitone e := fun m k hmk =>
    one_div_le_one_div_of_le (by positivity) (by gcongr)
  choose a ha using fun m : ℕ => h.finite hl hf (by unfold e; positivity : 0 < e m)
  let p (m : ℕ) := (Finset.range (m+1)).sup a
  have hp : Monotone p := fun _ _ h => Finset.sup_mono (Finset.range_mono (by omega))
  have hm (m) : a m ≤ p m := Finset.le_sup (Finset.mem_range.mpr (by omega))
  let fits (i) (w : A i) x m := ∀ j ∈ (p m).1, v j x i w < e (p m).2
  have mono (i w x) {m k} (h : m ≤ k) (hh : fits i w x k) : fits i w x m :=
    fun j hj => lt_of_lt_of_le (hh j ((hp h).1 hj)) (ht (hp h).2)
  let ok (i) (w : A i) m := ∃ x, fits i w x m
  let last (i) (w : A i) := Nat.findGreatest (ok i w) i
  have pick (i) (w : A i) : ∃ x, ok i w (last i w) → fits i w x (last i w) := by
    by_cases h : ok i w (last i w)
    · obtain ⟨x, hx⟩ := h
      exact ⟨x, fun _ => hx⟩
    exact ⟨Classical.arbitrary Θ, fun hh => (h hh).elim⟩
  choose f hfit using pick
  refine ⟨fun i w => F (f i w), fun ε hε => ?_⟩
  obtain ⟨m, he⟩ := exists_nat_one_div_lt hε
  refine ⟨(p m).1, e (p m).2, by unfold e; positivity, ?_⟩
  filter_upwards [eventually_ge_atTop m] with i hi
  intro w x hd
  by_contra! hn
  have ho : ok i w m := ⟨x, hn⟩
  have hf' := mono i w (f i w) (Nat.le_findGreatest hi ho)
    (hfit i w (Nat.findGreatest_spec hi ho))
  obtain ⟨j, hj, hsep⟩ := ha m (f i w) x (he.le.trans hd)
  have hj' := (hm m).1 hj
  have he' := hv j (f i w) x i w _ hsep
  change 2 * e (a m).2 ≤ _ at he'
  linarith only [he', ht (hm m).2, hf' j hj', hn j hj']

/-- A countable family of tasks suffices. The first n finite lists
can be offered together in a comparison experiment. -/
theorem ActionSeparates.restrict (h : ActionSeparates L F)
    (hl : ∀ j a, Continuous (fun x => L j x a)) (hf : Continuous F) :
    ∃ s : ℕ → Finset J, Monotone s ∧
      ActionSeparates (fun j : {j // ∃ n, j ∈ s n} => L j.val) F := by
  classical
  choose p hp using fun m : ℕ => h.finite hl hf (show 0 < 1 / ((m : ℝ) + 1) by positivity)
  let s (m : ℕ) := (Finset.range (m+1)).sup fun i => (p i).1
  refine ⟨s, fun _ _ hh => Finset.sup_mono (Finset.range_mono (by omega)), ?_⟩
  intro x y he
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (dist_pos.mpr he)
  obtain ⟨j, hj, he'⟩ := hp n x y hn.le
  have hs : (p n).1 ≤ s n :=
    Finset.le_sup (f := fun i => (p i).1) (Finset.mem_range.mpr (Nat.lt_succ_self n))
  exact ⟨⟨j, n, hs hj⟩, fun a => lt_of_lt_of_le (by positivity) (he' a)⟩

end Rati.Learning.Experiments

/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.BooleanFrontierPortfolio
import Rati.LogicalInduction.UniversalDepth

/-!
# When can every trading schedule be protected against?

For bounded claims that admit finite portfolio replication of pairwise
products, a market immune to *every* trading schedule exists exactly when
some day's plausible worlds realize only finitely many payoff vectors.
Neither finite syntax nor a world surviving forever is needed. This covers
Boolean claims with conjunction as well as graded claims.

The one-day argument is quantitative. With shared cap one, nonnegative
gambles can have total peak value at most K + 1 at any price of depth K.
If d profiles are possible and can be packed, K must be at least d − 1.
Uniform quotes on the d profiles attain this bound. The time-dependent
result uses the uniform bound on a tail proved in UniversalDepth.
-/

namespace Rati.LogicalInduction.BooleanFrontier

variable {Φ R : Type*} [Field R]

open Universal (Centered depth_of_li li_of_eventually_centered)

variable [LinearOrder R] [IsStrictOrderedRing R]
  {World : Type*} {s : Set World} {eval : World → Φ → R} {p : Φ → R} {K : R}

theorem centered_nonneg (c : Centered s eval p K) (hs : s.Nonempty) : 0 ≤ K := by
  obtain ⟨w, hw⟩ := hs
  simpa using c 0 (by simp) w hw

/-- Depth K means that price covers at least a 1/(K+1) fraction of every
nonnegative gamble's value in every plausible world. -/
theorem centered_iff : Centered s eval p K ↔
    ∀ a : Gamble Φ R, (∀ w ∈ s, 0 ≤ value a (eval w)) →
      ∀ w ∈ s, value a (eval w) ≤ (K + 1) * value a p := by
  constructor
  · intro c a nn w hw
    have hK := centered_nonneg c ⟨w, hw⟩
    have lim (D : R) (ht : 0 < D) (hd : value a p ≤ D) :
        value a (eval w) - value a p ≤ K * D := by
      rw [value_sub_value eval a p w]
      apply c.bound _ ht _ w hw
      intro v hv
      rw [← value_sub_value eval a p v]
      linarith [nn v hv]
    rcases lt_or_ge 0 (value a p) with pos | neg
    · linarith [lim _ pos le_rfl]
    have hk : 0 < K + 1 := by positivity
    by_contra! bad
    have gain : 0 < value a (eval w) - value a p := by
      rcases neg.eq_or_lt with he | lt
      · rw [he, mul_zero] at bad
        simpa [he] using bad
      exact sub_pos.mpr (lt.trans_le (nn w hw))
    have pos := div_pos gain hk
    have h := lim _ pos (neg.trans pos.le)
    linarith [mul_div_cancel₀ (value a (eval w) - value a p) hk.ne']
  · intro h q risk w hw
    let a : Gamble Φ R := (1 - q.sum (fun φ t => t * p φ), q)
    have price : value a p = 1 := by simp [a, value]
    have e (v : World) : portfolioProfit (fun _ => p) eval q v 0 = value a (eval v) - 1 := by
      rw [← price]
      exact (value_sub_value eval a p v).symm
    have nn : ∀ v ∈ s, 0 ≤ value a (eval v) := by
      intro v hv
      linarith [e v, risk v hv]
    rw [e]
    have le := h a nn w hw
    rw [price] at le
    linarith

/-- The winners wᵢ may be different. The *same* cap must hold for the
sum in every plausible world, including those not chosen as winners. -/
theorem peak_bound {ι : Type*} (c : Centered s eval p K) (t : Finset ι)
    (a : ι → Gamble Φ R) (v : ι → Φ → R) (live : ∀ i ∈ t, v i ∈ eval '' s)
    (nn : ∀ i ∈ t, ∀ w ∈ s, 0 ≤ value (a i) (eval w))
    {d : R} (kd : 0 ≤ (K + 1) * d)
    (cap : ∀ w ∈ s, ∑ i ∈ t, value (a i) (eval w) ≤ d) :
    ∑ i ∈ t, value (a i) (v i) ≤ (K + 1) * d := by
  rcases t.eq_empty_or_nonempty with empty | ⟨j, hj⟩
  · simpa [empty] using kd
  obtain ⟨w, hw, -⟩ := live j hj
  let g : Gamble Φ R := (d, 0) + (-1 : R) • (∑ i ∈ t, a i)
  have val (x) : value g x = d - ∑ i ∈ t, value (a i) x := by
    simp only [g, value_add, value_cash, value_scale, value_sum, neg_one_mul, sub_eq_add_neg]
  have hn : ∀ u ∈ s, 0 ≤ value g (eval u) := by
    intro u hu
    rw [val]
    exact sub_nonneg.mpr (cap u hu)
  have budget := (hn w hw).trans (centered_iff.mp c g hn w hw)
  rw [val, mul_sub] at budget
  calc
    _ ≤ ∑ i ∈ t, (K + 1) * value (a i) p := by
      refine Finset.sum_le_sum fun i hi => ?_
      obtain ⟨u, hu, e⟩ := live i hi
      rw [← e]
      exact centered_iff.mp c _ (nn i hi) u hu
    _ ≤ _ := by rw [← Finset.mul_sum]; exact sub_nonneg.mp budget

/-- A sharp bound on the number of profiles jointly realizable at this depth. -/
theorem card_le (c : Centered s eval p K) (hk : 0 ≤ K) (hp : Packs (eval '' s))
    (t : Finset (Φ → R)) (ht : ↑t ⊆ eval '' s) : (t.card : R) ≤ K + 1 := by
  obtain ⟨a, peak, nn, cap⟩ := hp t ht
  have h := peak_bound c t a id (fun _ hv => ht hv)
    (fun i hi w hw => nn i hi _ ⟨w, hw, rfl⟩)
    (d := 1) (by positivity) (fun w hw => cap _ ⟨w, hw, rfl⟩)
  simp only [id_eq] at h
  rw [Finset.sum_congr rfl (g := fun _ => (1 : R)) (fun i hi => peak i hi)] at h
  simpa using h

theorem finite_of_centered [Archimedean R] (c : Centered s eval p K)
    (hp : Packs (eval '' s)) : (eval '' s).Finite := by
  by_contra inf
  obtain ⟨n, hn⟩ := exists_nat_gt (K + 1)
  obtain ⟨t, ht, e⟩ := Set.Infinite.exists_subset_card_eq inf n
  obtain ⟨_, w, hw, _⟩ := Set.Infinite.nonempty inf
  exact hn.not_ge (e ▸ card_le c (centered_nonneg c ⟨w, hw⟩) hp t ht)

/-- Uniform weighting counts economically distinct profiles, not worlds. -/
def uniform (t : Finset (Φ → R)) (φ : Φ) : R := (∑ v ∈ t, v φ) / t.card

theorem card_mul_value {t : Finset (Φ → R)} (ht : t.Nonempty) (a : Gamble Φ R) :
    (t.card : R) * value a (uniform t) = ∑ v ∈ t, value a v := by
  have ne : (t.card : R) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr ht)
  simp only [value, uniform, Finsupp.sum, mul_add, Finset.sum_add_distrib,
    Finset.sum_const, nsmul_eq_mul]
  congr 1
  rw [Finset.mul_sum, Finset.sum_comm (s := t)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_left_comm, mul_div_cancel₀ _ ne, Finset.mul_sum]

theorem uniform_centered {t : Finset (Φ → R)} (ht : eval '' s = ↑t) :
    Centered s eval (uniform t) ((t.card : R) - 1) := by
  rw [centered_iff]
  intro a nn w hw
  have mem : eval w ∈ t := show eval w ∈ (↑t : Set _) from ht ▸ ⟨w, hw, rfl⟩
  rw [sub_add_cancel, card_mul_value ⟨_, mem⟩]
  refine Finset.single_le_sum (f := value a) (fun v hv => ?_) mem
  obtain ⟨u, hu, rfl⟩ := ht.symm.subset hv
  exact nn u hu

theorem optimal_depth {t : Finset (Φ → R)} (ht : eval '' s = ↑t) (hs : s.Nonempty)
    (hp : Packs (eval '' s)) :
    (∃ p, Centered s eval p K) ↔ (t.card : R) - 1 ≤ K := by
  constructor
  · rintro ⟨q, hq⟩
    linarith [card_le hq (centered_nonneg hq hs) hp t ht.symm.subset]
  · exact fun enough => ⟨_, fun a risk w hw => (uniform_centered ht a risk w hw).trans enough⟩

variable {W : WorldStream World}

omit [Field R] [LinearOrder R] [IsStrictOrderedRing R] in
/-- A decreasing family of profile sets becomes constant as soon as its
cardinality reaches the smallest finite size it will ever reach. -/
theorem finite_iff_stable (W : WorldStream World) (eval : World → Φ → R) :
    (∃ n, (eval '' W.atDay n).Finite) ↔
    ∃ (t : Finset (Φ → R)) (N : ℕ), ∀ n ≥ N, eval '' W.atDay n = ↑t := by
  classical
  constructor
  · rintro ⟨m, hm⟩
    have ex : ∃ k, ∃ (t : Finset (Φ → R)) (n : ℕ), t.card = k ∧ eval '' W.atDay n = ↑t :=
      ⟨_, hm.toFinset, m, rfl, by ext; simp⟩
    obtain ⟨t, N, card, eq⟩ := Nat.find_spec ex
    refine ⟨t, N, fun n hn => ?_⟩
    have sub : eval '' W.atDay n ⊆ ↑t := (Set.image_mono (W.anti hn)).trans eq.subset
    have fin := t.finite_toSet.subset sub
    have e : eval '' W.atDay n = ↑fin.toFinset := by ext; simp
    have hcard : t.card ≤ fin.toFinset.card := by
      rw [card]
      exact Nat.find_min' ex ⟨_, n, rfl, e⟩
    rw [e, Finset.eq_of_subset_of_card_le (fun _ h => sub (fin.mem_toFinset.mp h)) hcard]
  · rintro ⟨t, N, h⟩
    exact ⟨N, (h N le_rfl).symm ▸ t.finite_toSet⟩

theorem uniform_safe (bounded : ∀ φ, ∃ b : R, ∀ w ∈ W.atDay 0, |eval w φ| ≤ b)
    {t : Finset (Φ → R)} {N : ℕ} (stable : ∀ n ≥ N, eval '' W.atDay n = ↑t) :
    IsLogicalInductorStream W eval Set.univ (fun _ => uniform t) :=
  li_of_eventually_centered bounded fun n hn => uniform_centered (stable n hn)

/-- Complete classification for any language permitting simultaneous
unit peaks. In particular a time-independent price suffices. -/
theorem exists_iff [Archimedean R]
    (bounded : ∀ φ, ∃ b : R, ∀ w ∈ W.atDay 0, |eval w φ| ≤ b)
    (packing : ∀ n, Packs (eval '' W.atDay n)) :
    (∃ P, IsLogicalInductorStream W eval Set.univ P) ↔
      ∃ n, (eval '' W.atDay n).Finite := by
  constructor
  · rintro ⟨P, li⟩
    obtain ⟨N, _, _, h⟩ := depth_of_li li
    exact ⟨N, finite_of_centered (h N le_rfl) (packing N)⟩
  · intro fin
    obtain ⟨t, N, st⟩ := (finite_iff_stable W eval).mp fin
    exact ⟨_, uniform_safe bounded st⟩

/-- A product can be a claim, a spread, or any finite combination with
cash. The claim vocabulary and the set of worlds may both be infinite. -/
theorem products_iff [Archimedean R]
    (bounded : ∀ φ, ∃ b : R, ∀ w ∈ W.atDay 0, |eval w φ| ≤ b)
    (hp : Products (eval '' W.atDay 0)) :
    (∃ P, IsLogicalInductorStream W eval Set.univ P) ↔
      ∃ n, (eval '' W.atDay n).Finite := by
  apply exists_iff bounded
  intro n
  apply Products.packs
  · intro a b
    obtain ⟨f, h⟩ := hp a b
    exact ⟨f, fun _ hx => h _ (Set.image_mono (W.anti (Nat.zero_le n)) hx)⟩
  · intro a
    obtain ⟨B, h⟩ := bounded a
    refine ⟨B, ?_⟩
    rintro _ ⟨w, hw, rfl⟩
    exact h w (W.anti (Nat.zero_le n) hw)

end Rati.LogicalInduction.BooleanFrontier

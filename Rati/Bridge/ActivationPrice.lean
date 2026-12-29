/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Bridge.Activation

/-!
# Optimal triggers as proof credit changes

Keep the signals present in each block and the setup charges fixed.
Gross gain may rise at different rates across signals. Shared setup makes
the extremal optima nested, even at ties. For affine repricing, a common
optimizer at two prices certifies the entire intervening price interval.
-/

namespace Rati.Bridge.ActivationPrice

open Finset Activation

variable {B S : Type} [Fintype B] [DecidableEq S]

def Optimal (seen : B → Finset S) (p : S → ℚ) (cost : B → ℚ) (T : Finset S) : Prop :=
  ∀ U, net seen p cost U ≤ net seen p cost T

variable {seen : B → Finset S} {p q : S → ℚ} {cost : B → ℚ} {T U : Finset S}

/-- Moving discarded signals to the higher price recovers at least
their gross increase. Any further gain comes from shared setup. -/
theorem exchange (hc : ∀ b, 0 ≤ cost b) (p q : S → ℚ) (seen : B → Finset S)
    (T U : Finset S) :
    net seen p cost T + net seen q cost U + (∑ s ∈ T \ U, (q s - p s)) ≤
      net seen p cost (T ∩ U) + net seen q cost (T ∪ U) := by
  have h := supermodular seen p cost hc T U
  rw [← union_sdiff_right T U, sum_sdiff_eq_sub subset_union_right, sum_sub_distrib,
    sum_sub_distrib]
  unfold net at *
  linarith

/-- At ties, an arbitrary new optimizer can drop an old signal only
when its gross gain was unchanged. -/
theorem compare_optima (hc : ∀ b, 0 ≤ cost b) (up : ∀ s, p s ≤ q s)
    (old : Optimal seen p cost T) (new : Optimal seen q cost U) :
    Optimal seen p cost (T ∩ U) ∧ Optimal seen q cost (T ∪ U) ∧
    ∀ s ∈ T \ U, p s = q s := by
  have nonneg : ∀ s ∈ T \ U, 0 ≤ q s - p s := fun s _ => sub_nonneg.mpr (up s)
  have h := exchange hc p q seen T U
  have a := old (T ∩ U)
  have b := new (T ∪ U)
  have pos := sum_nonneg nonneg
  refine ⟨fun V => (old V).trans ?_, fun V => (new V).trans ?_, fun s hs => ?_⟩
  · linarith
  · linarith
  · exact (sub_eq_zero.mp ((sum_eq_zero_iff_of_nonneg nonneg).mp (by linarith) s hs)).symm

theorem least_mono (hc : ∀ b, 0 ≤ cost b) (up : ∀ s, p s ≤ q s)
    (old : IsLeast {V | Optimal seen p cost V} T)
    (new : IsLeast {V | Optimal seen q cost V} U) : T ⊆ U :=
  Subset.trans (old.2 (compare_optima hc up old.1 new.1).1) inter_subset_right

theorem greatest_mono (hc : ∀ b, 0 ≤ cost b) (up : ∀ s, p s ≤ q s)
    (old : IsGreatest {V | Optimal seen p cost V} T)
    (new : IsGreatest {V | Optimal seen q cost V} U) : T ⊆ U :=
  Subset.trans subset_union_left (new.2 (compare_optima hc up old.1 new.1).2.1)

/-- Minimizing and maximizing cardinality among the optima gives
the least and greatest optima under inclusion. -/
theorem extrema [Finite S] (seen : B → Finset S) (p : S → ℚ) (hc : ∀ b, 0 ≤ cost b) :
    (∃ T, IsLeast {V | Optimal seen p cost V} T) ∧
    (∃ U, IsGreatest {V | Optimal seen p cost V} U) := by
  classical
  let := Fintype.ofFinite S
  let A := univ.filter (Optimal seen p cost)
  have mem (T : Finset S) : T ∈ A ↔ Optimal seen p cost T := by simp [A]
  have ne : A.Nonempty := by
    obtain ⟨T, _, best⟩ := exists_max_image univ (net seen p cost) univ_nonempty
    exact ⟨T, (mem T).mpr fun U => best U (mem_univ U)⟩
  obtain ⟨T, ht, lo⟩ := exists_min_image A card ne
  obtain ⟨U, hu, hi⟩ := exists_max_image A card ne
  have t := (mem T).mp ht
  have u := (mem U).mp hu
  refine ⟨⟨T, t, ?_⟩, ⟨U, u, ?_⟩⟩
  · intro V hv
    have ok := (compare_optima hc (fun _ => le_rfl) t hv).1
    have eq := eq_of_subset_of_card_le inter_subset_left (lo _ ((mem _).mpr ok))
    exact eq ▸ inter_subset_right (s₁ := T) (s₂ := V)
  · intro V hv
    have ok := (compare_optima hc (fun _ => le_rfl) u hv).2.1
    have eq := eq_of_subset_of_card_le subset_union_left (hi _ ((mem _).mpr ok))
    exact eq.symm ▸ subset_union_right (s₁ := U) (s₂ := V)

/-- A unit charge per selected signal breaks ties by cardinality. -/
theorem net_penalty (seen : B → Finset S) (p : S → ℚ) (cost : B → ℚ) (k : ℚ)
    (T : Finset S) :
    net seen (fun s => k * p s - 1) (fun b => k * cost b) T =
      k * net seen p cost T - T.card := by
  simp only [net, sum_sub_distrib, ← mul_sum, sum_const, nsmul_eq_mul, mul_one]
  ring

/-- Checking both optima avoids assuming any particular scale or minimum
positive gap between distinct values of the original objective. -/
theorem least_of_penalty {k : ℚ} (hc : ∀ b, 0 ≤ cost b) (best : Optimal seen p cost T)
    (penalized : Optimal seen (fun s => k * p s - 1) (fun b => k * cost b) T) :
    IsLeast {V | Optimal seen p cost V} T := by
  refine ⟨best, ?_⟩
  intro U hu
  have meet := (compare_optima hc (fun _ => le_rfl) best hu).1
  have tie := le_antisymm (best (T ∩ U)) (meet T)
  have h := penalized (T ∩ U)
  rw [net_penalty, net_penalty, tie] at h
  have le : T.card ≤ (T ∩ U).card := (Nat.cast_le (α := ℚ)).mp (by linarith only [h])
  have eq := eq_of_subset_of_card_le inter_subset_left le
  exact eq ▸ inter_subset_right (s₁ := T) (s₂ := U)

theorem least_of_checks [Fintype S] {k : ℚ} {x y : B → S → ℚ} (hc : ∀ b, 0 ≤ cost b)
    (first : check seen p cost T x = true)
    (second : check seen (fun s => k * p s - 1) (fun b => k * cost b) T y = true) :
    IsLeast {V | Optimal seen p cost V} T :=
  least_of_penalty hc (check_sound _ _ _ _ _ first) (check_sound _ _ _ _ _ second)

section Repricing

/-- A signed baseline (e.g. minus extra work) and a slope per signal
(e.g. the expected number of additional proofs). -/
def reprice (base d : S → ℚ) (t : ℚ) (s : S) := base s + t * d s

variable {d : S → ℚ} {a b t : ℚ}

omit [DecidableEq S] in
theorem reprice_mono (p : S → ℚ) (hd : ∀ s, 0 ≤ d s) (ab : a ≤ b) (s : S) :
    reprice p d a s ≤ reprice p d b s :=
  add_le_add_right (mul_le_mul_of_nonneg_right ab (hd s)) _

private theorem gap (seen : B → Finset S) (p d : S → ℚ) (cost : B → ℚ)
    (T U : Finset S) (t a : ℚ) :
    net seen (reprice p d t) cost T - net seen (reprice p d t) cost U =
      net seen (reprice p d a) cost T - net seen (reprice p d a) cost U +
        (t - a) * ((∑ s ∈ T, d s) - ∑ s ∈ U, d s) := by
  simp only [net, reprice, sum_add_distrib, ← mul_sum]
  ring

/-- Endpoint optimality suffices even when some slopes are negative. -/
theorem interval (left : Optimal seen (reprice p d a) cost T)
    (right : Optimal seen (reprice p d b) cost T) (lo : a ≤ t) (hi : t ≤ b) :
    Optimal seen (reprice p d t) cost T := by
  intro U
  apply sub_nonneg.mp
  rcases le_total (∑ s ∈ U, d s) (∑ s ∈ T, d s) with up | down
  · rw [gap seen p d cost T U t a]
    exact add_nonneg (sub_nonneg.mpr (left U)) (mul_nonneg (sub_nonneg.mpr lo)
      (sub_nonneg.mpr up))
  · rw [gap seen p d cost T U t b]
    exact add_nonneg (sub_nonneg.mpr (right U)) (mul_nonneg_of_nonpos_of_nonpos
      (sub_nonpos.mpr hi) (sub_nonpos.mpr down))

/-- Given one common optimizer, the entire family of interior optima
is the intersection of the two endpoint families. -/
theorem interior_iff (left : Optimal seen (reprice p d a) cost T)
    (right : Optimal seen (reprice p d b) cost T) (lo : a < t) (hi : t < b) :
    Optimal seen (reprice p d t) cost U ↔
      Optimal seen (reprice p d a) cost U ∧ Optimal seen (reprice p d b) cost U := by
  refine ⟨fun mid => ?_, fun h => interval h.1 h.2 lo.le hi.le⟩
  have eq := le_antisymm (mid T) (interval left right lo.le hi.le U)
  have l := gap seen p d cost T U t a
  have r := gap seen p d cost T U t b
  have same : (∑ s ∈ T, d s) = ∑ s ∈ U, d s := by
    rcases lt_trichotomy (∑ s ∈ T, d s) (∑ s ∈ U, d s) with down | same | up
    · linarith only [r, eq, right U, mul_pos_of_neg_of_neg (sub_neg.mpr hi) (sub_neg.mpr down)]
    · exact same
    · linarith only [l, eq, left U, mul_pos (sub_pos.mpr lo) (sub_pos.mpr up)]
  rw [same, sub_self, mul_zero] at l r
  exact ⟨fun V => (left V).trans (by linarith only [eq, l]),
    fun V => (right V).trans (by linarith only [eq, r])⟩

/-- Two ordinary activation certificates suffice to check a whole interval.
The fractional allocations at the endpoints can be different. -/
theorem certified_iff [Fintype S] (hc : ∀ b, 0 ≤ cost b) (ab : a ≤ b) :
    (∀ t, a ≤ t → t ≤ b → Optimal seen (reprice p d t) cost T) ↔
      (∃ x, check seen (reprice p d a) cost T x = true) ∧
      (∃ y, check seen (reprice p d b) cost T y = true) := by
  constructor
  · intro h
    exact ⟨check_complete _ _ _ hc _ (h a le_rfl ab), check_complete _ _ _ hc _ (h b ab le_rfl)⟩
  · rintro ⟨⟨x, hx⟩, ⟨y, hy⟩⟩ t
    exact interval (check_sound _ _ _ _ x hx) (check_sound _ _ _ _ y hy)

end Repricing

/-- The two signals have separate unit fees. The first breaks even
throughout and can be dropped as the second becomes profitable. -/
theorem incomparable_tie :
    let seen : Bool → Finset Bool := fun s => {s}
    let p : Bool → ℚ := fun s => if s then 0 else 1
    let q : Bool → ℚ := fun s => if s then 2 else 1
    (∀ s, p s ≤ q s) ∧ p true < q true ∧
      Optimal seen p (fun _ => 1) {false} ∧ Optimal seen q (fun _ => 1) {true} ∧
      ¬ ({false} : Finset Bool) ⊆ {true} ∧ ¬ ({true} : Finset Bool) ⊆ {false} := by
  dsimp only
  refine ⟨by decide, by decide, check_sound _ _ _ _ (fun b s => if b = s then 1 else 0) ?_,
    check_sound _ _ _ _ (fun b s => if b = s then 1 else 0) ?_, by decide⟩ <;> decide +kernel

end Rati.Bridge.ActivationPrice

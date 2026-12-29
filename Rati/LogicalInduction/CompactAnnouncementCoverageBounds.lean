/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.CompactAnnouncementCoveragePanel
import Rati.LogicalInduction.CompactAnnouncementLanguageUniform

/-!
# Bounding quotes using redundant tests

Include the positive and negative of each coordinate with enough
cash to make both books nonnegative. These tests force bounded
prices even on previously unbounded menus. They can be imposed
alongside every finite set of other tests.
-/

namespace Rati.LogicalInduction.Compact

open Finset

namespace Announcement

open BooleanFrontier
open Barrier (Solvent Family)
open Game (Funded Defeats Delayed Strategy High)
open Adaptive (Policy)
open Universal (FiniteUpside)

variable {Φ World C V I : Type*} {W : WorldStream World} {eval : World → Φ → ℚ}
  {D : ℕ → Set (Φ → ℚ)} {P Q H : Market Φ ℚ} {s : Set World}
  {p : Φ → ℚ} {a b : Gamble Φ ℚ} {n m i : ℕ} {c d K ε : ℚ}

namespace Coverage

open Game.Replay (Request)
open Universal (blockRisk blockRisk_pos)

variable {A B : Set (Φ → ℚ)} {z : Strategy Φ} {f : Family Φ}
  {L : Request Φ} {q : Portfolio Φ ℚ} {r : Φ → ℚ}

open Mixtures
open Rati.Math.Sperner (InSimplex)

variable {U : Finset (Gamble Φ ℚ)}

theorem Supports.nonempty (h : Supports s eval A c) (live : s.Nonempty) : A.Nonempty := by
  obtain ⟨w, hw⟩ := live
  obtain ⟨p, fit, _⟩ := h w hw ∅ (by simp) 1 one_pos
  exact ⟨p, fit⟩

theorem Supports.depth (h : Supports s eval A c) : Depth s eval A c := by
  classical
  intro a low K _ cap w hw
  by_contra! gt
  obtain ⟨p, fit, test⟩ := h w hw {a} (by simpa) _ (half_pos (sub_pos.mpr gt))
  linarith only [gt, cap p fit, test a (mem_singleton_self _)]

theorem Supports.affine {Ψ : Type*} {R : (Φ → ℚ) → Ψ → ℚ}
    (h : Supports s eval A c) (f : Translation.Affine R) :
    Supports s (R ∘ eval) (R '' A) c := by
  classical
  have all (a : Gamble Ψ ℚ) : ∃ b : Gamble Φ ℚ, ∀ p, value b p = value a (R p) := by
    obtain ⟨b, eq⟩ := f.book a.2
    refine ⟨(a.1, 0) + b, fun p => ?_⟩
    rw [value_add, value_cash, eq]
    rfl
  choose g same using all
  intro w hw T low ε ep
  obtain ⟨p, hp, good⟩ := h w hw (T.image g) (by
    intro b hb v hv
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hb
    rw [same]
    exact low a ha v hv) ε ep
  exact ⟨R p, Set.mem_image_of_mem _ hp, fun a ha => by
    simpa only [same, Function.comp_apply] using good _ (mem_image_of_mem _ ha)⟩

def screen (U : Finset (Gamble Φ ℚ)) : Set (Φ → ℚ) :=
  {p | ∀ a ∈ U, -1 ≤ value a p}

theorem Supports.screened (h : Supports s eval A c) (pos : 0 < c)
    (ok : ∀ a ∈ U, ∀ w ∈ s, 0 ≤ value a (eval w)) :
    Supports s eval (A ∩ screen U) c := by
  classical
  intro w hw T low ε ep
  have both : ∀ a ∈ T ∪ U, ∀ w ∈ s, 0 ≤ value a (eval w) :=
    fun a ha => (mem_union.mp ha).elim (low a) (ok a)
  obtain ⟨p, fit, test⟩ := h w hw (T ∪ U) both (min 1 ε) (lt_min one_pos ep)
  refine ⟨p, ⟨fit, fun a ha => ?_⟩, fun a ha => ?_⟩
  · have wide := test a (mem_union_right _ ha)
    linarith only [wide, mul_nonneg pos.le (ok _ ha w hw), min_le_left 1 ε]
  exact (test a (mem_union_left _ ha)).trans (add_le_add_right (min_le_right ..) _)

theorem bounds [Finite Φ] (bounded : Panel.Bounded s eval) :
    ∃ U : Finset (Gamble Φ ℚ), (∀ a ∈ U, ∀ w ∈ s, 0 ≤ value a (eval w)) ∧
      Panel.Bounded (screen U) id := by
  classical
  let := Fintype.ofFinite Φ
  choose B cap using bounded
  let g (t : ℚ) (j : Φ) : Gamble Φ ℚ := (B j, Finsupp.single j t)
  let U := univ.image (g 1) ∪ univ.image (g (-1))
  have eq t j p : value (g t j) p = B j + t * p j := by
    change B j + Universal.value p (Finsupp.single j t) = _
    rw [Universal.value_single]
  refine ⟨U, ?_, fun j => ⟨B j + 1, fun p fit => ?_⟩⟩
  · intro a ha w hw
    rcases mem_union.mp ha with hl | hr
    · obtain ⟨j, _, rfl⟩ := mem_image.mp hl
      rw [eq]
      linarith only [(abs_le.mp (cap j w hw)).1]
    obtain ⟨j, _, rfl⟩ := mem_image.mp hr
    rw [eq]
    linarith only [(abs_le.mp (cap j w hw)).2]
  have l := fit (g 1 j) (mem_union_left _ (mem_image_of_mem (g 1) (mem_univ j)))
  have r := fit (g (-1) j) (mem_union_right _ (mem_image_of_mem (g (-1)) (mem_univ j)))
  rw [eq] at l r
  change |p j| ≤ _
  exact abs_le.mpr ⟨by linarith only [l], by linarith only [r]⟩

/-- Closed under finite rational probability mixtures. -/
def Mixes (A : Set (Φ → ℚ)) := hull A id ⊆ A

theorem Mixes.screened (mix : Mixes A) (U : Finset (Gamble Φ ℚ)) : Mixes (A ∩ screen U) := by
  rintro _ ⟨k, f, α, fit, dist, rfl⟩
  refine ⟨mix ⟨k, f, α, fun i => (fit i).1, dist, rfl⟩, fun a ha => ?_⟩
  have each i : -1 - a.1 ≤ Universal.value (f i) a.2 := by
    have h : -1 ≤ a.1 + Universal.value (f i) a.2 := (fit i).2 a ha
    linarith only [h]
  change -1 ≤ a.1 + Universal.value (mean f α) a.2
  rw [average]
  have lower := sum_le_sum (s := univ) fun i _ => mul_le_mul_of_nonneg_left (each i) (dist.1 i)
  rw [← sum_mul, dist.2] at lower
  linarith only [lower]

theorem Mixes.image (mix : Mixes A) (S : Set Φ) : Mixes (Sublanguage.row S '' A) := by
  rintro _ ⟨k, f, α, fit, dist, rfl⟩
  choose g hg eq using fit
  refine ⟨_, mix ⟨k, g, α, hg, dist, rfl⟩, ?_⟩
  rw [← funext eq]
  rfl

theorem Mixes.clear (mix : Mixes A) (bounded : Panel.Bounded A id) (live : A.Nonempty) :
    Clears A id A :=
  (hull_clears bounded live).weaken (Set.Subset.refl _) mix

theorem bounded_defense [Finite Φ] (live : ∀ i, (W.atDay i).Nonempty)
    (bounded : Panel.Bounded (W.atDay n) eval)
    (nested : ∀ i ≥ n, D (i + 1) ⊆ D i) (mix : ∀ i ≥ n, Mixes (D i))
    (support : ∀ i ≥ n, Supports (W.atDay i) eval (D i) c)
    (pos : 0 < d) (lt : d < c) : ¬ Wins W eval D n (d, 0) := by
  obtain ⟨U, low, bound⟩ := bounds bounded
  let E i := D i ∩ screen U
  have keep i (le : n ≤ i) : Supports (W.atDay i) eval (E i) c :=
    (support i le).screened (pos.trans lt) (fun a ha w hw => low a ha w (W.anti le hw))
  have clears i (le : n ≤ i) : Clears (E i) id (E i) := by
    apply ((mix i le).screened U).clear _ ((keep i le).nonempty (live i))
    intro j
    obtain ⟨K, hi⟩ := bound j
    exact ⟨K, fun p hp => hi p hp.2⟩
  have carry : Carries W eval E n :=
    fun i le _ _ _ _ cap r hr => cap r ⟨nested i le hr.1, hr.2⟩
  have safe := defend (a := (d, 0)) carry clears (fun i le => (keep i le).depth)
    pos lt (by simp)
  have tr : Translation.Interprets W eval E eval D (fun _ => id) := by
    refine ⟨fun _ => Sublanguage.affine id, fun _ _ _ => rfl, fun _ _ h => h.1⟩
  exact fun hit => safe (tr.wins hit (fun _ _ => rfl))

end Coverage

end Announcement

end Rati.LogicalInduction.Compact

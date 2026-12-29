/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.UniversalDictionaryRead

/-!
# Detecting every difference between safe markets

Approximation is measured by the spread of the residual position. This
makes cash free and automatically accounts for affine identities. Every
bounded position may use its own date and its own approximating portfolio.
-/

namespace Rati.LogicalInduction.Universal

variable {Φ World R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
  {W : WorldStream World} {eval : World → Φ → R} {P Q : Market Φ R}
  {s : Set World} {p p' p'' : Φ → R} {q : Portfolio Φ R}
  {K L d e ε B V : R} {i m n : ℕ} {g : ℕ → R}
  {r u v : ℕ → R} {s₀ a b c D G : R}
  {C E : QuoteCone Φ R}
  {ι : Type*} {books : ι → Portfolio Φ R} {Z : Market ι R}
  {u : Portfolio ι R}

namespace Dictionary

/-- Every bounded payoff can eventually be approximated by dictionary
portfolios up to cash. Take the finite linear combination before measuring
the remaining spread. -/
def Dense (W : WorldStream World) (eval : World → Φ → R)
    (books : ι → Portfolio Φ R) : Prop :=
  ∀ m q d, 0 ≤ d → Spread (W.atDay m) eval q d → ∀ ε : R, 0 < ε →
    ∃ n ≥ m, ∃ u, Spread (W.atDay n) eval
      (q - Finsupp.linearCombination R books u) ε

/-- Two safe markets agreeing on the books must agree on everything. -/
def Determines (W : WorldStream World) (eval : World → Φ → R)
    (books : ι → Portfolio Φ R) : Prop :=
  ∀ P Q, IsLogicalInductorStream W eval Set.univ P →
    IsLogicalInductorStream W eval Set.univ Q →
    Approaches W (payoff eval books) (read P books) (read Q books) →
    Approaches W eval P Q

omit [IsStrictOrderedRing R] in
theorem EventuallySpans.dense (span : EventuallySpans W eval books) :
    Dense W eval books := by
  intro m q d nn width ε pos
  obtain ⟨n, late, u, a, rep⟩ := span _ _ _ nn width
  refine ⟨n, late, u, fun w hw v hv => ?_⟩
  simp only [sub_eq_add_neg, value_add, value_neg, value_combination, rep _ hw, rep _ hv]
  unfold payoff
  simpa using pos.le

theorem Dense.determines [Archimedean R] (h : Dense W eval books)
    (live : ∀ n, (W.atDay n).Nonempty) : Determines W eval books := by
  intro P Q psafe qsafe agree
  apply (approaches_iff live psafe qsafe).mpr
  have short := (approaches_iff live (safe_read psafe books) (safe_read qsafe books)).mp agree
  obtain ⟨j, _, _, dp⟩ := depth_of_li psafe
  obtain ⟨k, _, _, dq⟩ := depth_of_li qsafe
  intro m q width ε pos
  obtain ⟨n, mn, u, small⟩ := h m q 1 zero_le_one width _ (half_pos pos)
  let t := n + j + k
  have nt : n ≤ t := by unfold t; omega
  have size : Spread (W.atDay t) (payoff eval books) u (1 + ε/2) := by
    intro w hw v hv
    have lim := small v (W.anti nt hv) w (W.anti nt hw)
    simp only [sub_eq_add_neg, value_add, value_neg, value_combination] at lim
    have orig := width.mono (W.anti (mn.trans nt)) w hw v hv
    unfold payoff
    linarith
  obtain ⟨a, ta, near⟩ := short.test size (by positivity) (half_pos pos)
  have both := (dp a (by unfold t at ta; omega)).within_one
    (dq a (by unfold t at ta; omega)) (live a)
  have residual := both _ _ (half_pos pos).le (small.mono (W.anti (nt.trans ta)))
  simp only [one_mul, sub_eq_add_neg, value_add, value_neg, value_combination] at residual
  refine ⟨a, mn.trans (nt.trans ta), ?_⟩
  change |value (fun l => value (P a) (books l)) u -
    value (fun l => value (Q a) (books l)) u| ≤ ε/2 at near
  rw [abs_le] at near residual ⊢
  constructor <;> linarith

end Dictionary
end Rati.LogicalInduction.Universal

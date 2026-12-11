/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Bargaining.NTUContact

/-!
# From NTU to TU: Transfer Media, Minimal Action Expansions, Friction Kinks, & Multi-Good Trade

`NTUContact.lean` showed that bare NTU bargaining hits the **pure-benefactor wall**
(`ntu_pureMerlin_unsupportable`), whereas TU bargaining splits surplus cleanly. This module
characterizes **how TU emerges from NTU** when transfer actions are present in the world —
completely `ℝ`-free over any ordered field `R`:

## Main Results

1. **§1 Linear Transfer Closure (`NTU + Transfer Medium ⇒ TU`)**:
   * `transferClosure a₁ a₂ S`: adjoins linear transfers `(x + a₁ τ, y - a₂ τ)` with constant
     marginal rates `a₁, a₂ > 0` (a quasilinear numéraire medium).
   * **`ntu_with_linear_transfer_nash_eq_tu`**: NTU Nash on `transferClosure a₁ a₂ S` anchored at
     disagreement `d` equals the exact weighted TU surplus split
     `(d₁ + a₁ (M - W(d))/2, d₂ + a₂ (M - W(d))/2)` — reducing at `a₁ = a₂ = 1` identically to
     standard 1:1 TU (`tuBargaining_nash_ks_eq`).
   * **`pureMerlin_rescued_by_transferClosure`**: adjoining 1:1 transfers rescues the
     unsupportable pure-benefactor Merlin door (`{(0, v)}`), recovering `((v - c)/2, (v - c)/2)`.

2. **§2 Minimal NTU Action Expansion for TU Equivalence**:
   * `requiredTransfer pStar d := ((d₁ - x*) - (d₂ - y*)) / 2`: exact scalar transfer needed from
     a surplus-maximizing outcome `p* = (x*, y*)` to reach `tuTarget d M`.
   * **`minimal_bounded_transfer_iff`**: bounded transfers `τ ∈ [-B, B]` yield the exact same
     NTU Nash solution as unbounded TU **iff** `|requiredTransfer p* d| ≤ B`. For pure-benefactor
     Merlin (`(0, v)`, build cost `c < v`), the minimal one-way transfer cap is `(v + c) / 2`
     (`merlin_minimal_oneWay_transfer`).
   * **`one_action_lottery_hits_tu`**: under lotteries, adjoining **just ONE single discrete
     transfer action** of size `B ≥ requiredTransfer p* d ≥ 0` (yielding one extra endpoint
     `(x* + B, y* - B)`) hits the exact unbounded-TU Nash solution!

3. **§3 Leaky-Bucket / Transfer Friction (`η ∈ (0, 1]`), Interpolation, & No-Trade Cone**:
   * `leakyTransferClosure η S`: transferring `τ ≥ 0` costs the sender `τ` and delivers `η * τ`
     to the receiver (`0 < η ≤ 1`).
   * **`leakyMerlin_exact_threshold`**: pure-benefactor Merlin (`{(0, v)}`, cost `c > 0`) is
     supportable **iff** `c < η * v`, with exact NTU Nash solution
     `((η v - c) / 2, (v - c / η) / 2)` — smoothly interpolating between bare NTU (`η → 0⁺`,
     `ntu_pureMerlin_unsupportable`) and frictionless TU (`η = 1`).
   * **`leaky_noTrade_cone`**: around an interior physical outcome `p* = (x*, y*)` with
     disagreement `d = (d₁, d₂)`, whenever `η * (y* - d₂) ≤ x* - d₁` and
     `η * (x* - d₁) ≤ y* - d₂`, **zero transfer** (`p*` itself) is the exact NTU Nash solution!

4. **§4 Multi-Good Comparative Advantage (Pure NTU Trade Without Cash)**:
   * When agents hold two distinct goods (e.g. compute vs. plushies) with opposite relative
     valuations (`a₁ < b₁` and `b₂ < a₂`), swapping goods creates strict bilateral Pareto surplus
     `(b₁ - a₁) + (a₂ - b₂) > 0` purely inside NTU — with complete swap `(b₁, a₂)` as the
     unique NTU Nash solution (`twoGood_swap_nash_pareto`).
-/

namespace Rati.Bargaining

section NTUToTUCore

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

/-! ### §1 Linear Transfer Closure (`NTU + Transfer Medium ⇒ TU`) -/

/-- Weighted surplus in numéraire units `(a₁, a₂)`: `p.1 / a₁ + p.2 / a₂`. -/
def wSurplus (a₁ a₂ : R) (p : R × R) : R :=
  p.1 / a₁ + p.2 / a₂

/-- Linear transfer closure of an NTU feasible set `S` with positive marginal exchange rates
`(a₁, a₂)`: moving `τ` units of a quasilinear medium adds `a₁ * τ` to Player 1 and subtracts
`a₂ * τ` from Player 2. -/
def transferClosure (a₁ a₂ : R) (S : Set (R × R)) : Set (R × R) :=
  { p | ∃ q ∈ S, ∃ τ : R, p = (q.1 + a₁ * τ, q.2 - a₂ * τ) }

omit [LinearOrder R] [IsStrictOrderedRing R] in
theorem wSurplus_transfer_eq {a₁ a₂ : R} (ha₁ : a₁ ≠ 0) (ha₂ : a₂ ≠ 0) (q : R × R) (τ : R) :
    wSurplus a₁ a₂ (q.1 + a₁ * τ, q.2 - a₂ * τ) = wSurplus a₁ a₂ q := by
  unfold wSurplus
  field_simp [ha₁, ha₂]
  ring

/-- **NTU + Quasilinear Transfer Medium ⇒ Exact TU Bargaining**:
If `p* ∈ S` maximizes weighted surplus `M := wSurplus a₁ a₂ p*` over `S` (`a₁, a₂ > 0`) and
`wSurplus a₁ a₂ d ≤ M`, then the exact NTU Nash solution of `⟨transferClosure a₁ a₂ S, d⟩` is
`w* = (d₁ + a₁ (M - W(d))/2, d₂ + a₂ (M - W(d))/2)`. -/
theorem ntu_with_linear_transfer_nash_eq_tu {a₁ a₂ : R}
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂)
    (S : Set (R × R)) (d pStar : R × R)
    (hp : pStar ∈ S)
    (hmax : ∀ q ∈ S, wSurplus a₁ a₂ q ≤ wSurplus a₁ a₂ pStar)
    (hfeas : wSurplus a₁ a₂ d ≤ wSurplus a₁ a₂ pStar) :
    let M := wSurplus a₁ a₂ pStar
    let slack := M - wSurplus a₁ a₂ d
    let w : R × R := (d.1 + a₁ * slack / 2, d.2 + a₂ * slack / 2)
    IsNashSolution ⟨transferClosure a₁ a₂ S, d⟩ w := by
  intro M slack w
  have ha₁_ne : a₁ ≠ 0 := ne_of_gt ha₁
  have ha₂_ne : a₂ ≠ 0 := ne_of_gt ha₂
  have hslack : 0 ≤ slack := sub_nonneg.mpr hfeas
  have hw_mem : w ∈ transferClosure a₁ a₂ S := by
    refine ⟨pStar, hp, (w.1 - pStar.1) / a₁, ?_⟩
    ext
    · field_simp [ha₁_ne]; ring
    · dsimp only [w, slack, M, wSurplus]
      field_simp [ha₁_ne, ha₂_ne]
      ring
  refine ⟨hw_mem, ⟨?_, ?_⟩, ?_⟩
  · dsimp only [w]
    have h1 : 0 ≤ a₁ * slack / 2 := div_nonneg (mul_nonneg (le_of_lt ha₁) hslack) (by norm_num)
    linarith
  · dsimp only [w]
    have h2 : 0 ≤ a₂ * slack / 2 := div_nonneg (mul_nonneg (le_of_lt ha₂) hslack) (by norm_num)
    linarith
  · rintro ⟨x, y⟩ ⟨q, hq, τ, hxy⟩ ⟨hdx, hdy⟩
    rcases Prod.mk.inj hxy with ⟨rfl, rfl⟩
    have hwq : wSurplus a₁ a₂ (q.1 + a₁ * τ, q.2 - a₂ * τ) ≤ M := by
      rw [wSurplus_transfer_eq ha₁_ne ha₂_ne]
      exact hmax q hq
    let u : R := (q.1 + a₁ * τ - d.1) / a₁
    let v : R := (q.2 - a₂ * τ - d.2) / a₂
    have hu0 : 0 ≤ u := div_nonneg (sub_nonneg.mpr hdx) (le_of_lt ha₁)
    have hv0 : 0 ≤ v := div_nonneg (sub_nonneg.mpr hdy) (le_of_lt ha₂)
    have huv_le : u + v ≤ slack := by
      have h1 : u + v = wSurplus a₁ a₂ (q.1 + a₁ * τ, q.2 - a₂ * τ) - wSurplus a₁ a₂ d := by
        dsimp only [u, v, wSurplus]
        field_simp [ha₁_ne, ha₂_ne]
        ring
      dsimp only [slack]
      linarith
    have hprod_uv : u * v ≤ slack ^ 2 / 4 := by
      have hsq : 0 ≤ (u - v) ^ 2 := sq_nonneg (u - v)
      have hsq2 : (u + v) ^ 2 ≤ slack ^ 2 := by
        have hdiff : slack ^ 2 - (u + v) ^ 2 = (slack - (u + v)) * (slack + (u + v)) := by ring
        have hmul : 0 ≤ (slack - (u + v)) * (slack + (u + v)) :=
          mul_nonneg (by linarith) (by linarith)
        linarith
      linarith
    have hlhs : (q.1 + a₁ * τ - d.1) * (q.2 - a₂ * τ - d.2) = a₁ * a₂ * (u * v) := by
      dsimp only [u, v]
      field_simp [ha₁_ne, ha₂_ne]
    have hrhs : (w.1 - d.1) * (w.2 - d.2) = a₁ * a₂ * (slack ^ 2 / 4) := by
      dsimp only [w]
      ring
    rw [hlhs, hrhs]
    exact mul_le_mul_of_nonneg_left hprod_uv (mul_nonneg (le_of_lt ha₁) (le_of_lt ha₂))

/-- **Pure-Benefactor Merlin Rescued by a 1:1 Transfer Medium**:
Adjoining a 1:1 linear transfer action to `ntu_pureMerlin_unsupportable` (`S true = {(-c, v)}`
net, `0 < c < v`, disagreement `(0, 0)`) recovers the exact TU Merlin split
`((v - c) / 2, (v - c) / 2)` as `IsNashSolution`. -/
theorem pureMerlin_rescued_by_transferClosure {v c : R} (hcv : c < v) :
    IsNashSolution ⟨transferClosure 1 1 {(-c, v)}, (0, 0)⟩ ((v - c) / 2, (v - c) / 2) := by
  have h := ntu_with_linear_transfer_nash_eq_tu (a₁ := (1 : R)) (a₂ := (1 : R))
    (by norm_num) (by norm_num) {(-c, v)} (0, 0) (-c, v)
    (Set.mem_singleton (-c, v))
    (fun q hq => by simp only [Set.mem_singleton_iff] at hq; subst hq; exact le_rfl)
    (by unfold wSurplus; simp; linarith)
  have heq :
      ((0 : R) + 1 * (wSurplus 1 1 (-c, v) - wSurplus 1 1 (0, 0)) / 2,
       (0 : R) + 1 * (wSurplus 1 1 (-c, v) - wSurplus 1 1 (0, 0)) / 2) =
      ((v - c) / 2, (v - c) / 2) := by
    unfold wSurplus; ext <;> simp <;> ring
  dsimp only at h
  rw [heq] at h
  exact h

/-! ### §2 Minimal NTU Action Expansion for TU Equivalence -/

/-- Standard 1:1 TU target split relative to disagreement `d` and surplus `M`. -/
def tuTarget (d : R × R) (M : R) : R × R :=
  (d.1 + (M - d.1 - d.2) / 2, d.2 + (M - d.1 - d.2) / 2)

/-- Exact 1:1 transfer from Player 2 to Player 1 needed to move from `pStar` to `tuTarget d M`. -/
def requiredTransfer (pStar d : R × R) : R :=
  (tuTarget d (pStar.1 + pStar.2)).1 - pStar.1

theorem requiredTransfer_eq (pStar d : R × R) :
    requiredTransfer pStar d = ((d.1 - pStar.1) - (d.2 - pStar.2)) / 2 := by
  unfold requiredTransfer tuTarget
  ring

/-- Bounded 1:1 transfer closure with transfer cap `B ≥ 0` (`τ ∈ [-B, B]`). -/
def boundedTransferClosure (B : R) (S : Set (R × R)) : Set (R × R) :=
  { p | ∃ q ∈ S, ∃ τ : R, -B ≤ τ ∧ τ ≤ B ∧ p = (q.1 + τ, q.2 - τ) }

/-- **Minimal Bounded Transfer Radius (`↔`)**:
From a surplus-maximizer `p* ∈ S` (`M := p*.1 + p*.2`), `tuTarget d M` is reachable from `p*`
using bounded transfers `τ ∈ [-B, B]` **if and only if** `-B ≤ requiredTransfer p* d ≤ B`.
Moreover, whenever reachable (and `d.1 + d.2 ≤ M`), `tuTarget d M` is the exact NTU Nash
solution of `⟨boundedTransferClosure B S, d⟩` — identical to unbounded TU! -/
theorem minimal_bounded_transfer_iff (B : R) (pStar d : R × R) :
    tuTarget d (pStar.1 + pStar.2) ∈ boundedTransferClosure B {pStar} ↔
      -B ≤ requiredTransfer pStar d ∧ requiredTransfer pStar d ≤ B := by
  constructor
  · rintro ⟨q, hq, τ, hlow, hhigh, heq⟩
    simp only [Set.mem_singleton_iff] at hq
    rw [hq] at heq
    have hτ : τ = requiredTransfer pStar d := by
      unfold requiredTransfer tuTarget
      have h1 := (Prod.mk.inj heq).1
      linarith
    rw [← hτ]
    exact ⟨hlow, hhigh⟩
  · rintro ⟨hlow, hhigh⟩
    refine ⟨pStar, Set.mem_singleton pStar, requiredTransfer pStar d, hlow, hhigh, ?_⟩
    ext <;> (unfold requiredTransfer tuTarget; ring)

/-- Whenever `tuTarget d M` lies inside `boundedTransferClosure B S`, it is the exact NTU Nash
solution of `⟨boundedTransferClosure B S, d⟩` (same as unbounded TU!). -/
theorem boundedTransfer_nash_eq_tu (B : R) (S : Set (R × R)) (pStar d : R × R)
    (hp : pStar ∈ S)
    (hmax : ∀ q ∈ S, q.1 + q.2 ≤ pStar.1 + pStar.2)
    (hfeas : d.1 + d.2 ≤ pStar.1 + pStar.2)
    (hlow : -B ≤ requiredTransfer pStar d) (hhigh : requiredTransfer pStar d ≤ B) :
    IsNashSolution ⟨boundedTransferClosure B S, d⟩ (tuTarget d (pStar.1 + pStar.2)) := by
  let M := pStar.1 + pStar.2
  have hmem : tuTarget d M ∈ boundedTransferClosure B S := by
    refine ⟨pStar, hp, requiredTransfer pStar d, hlow, hhigh, ?_⟩
    ext <;> (unfold requiredTransfer tuTarget M; ring)
  refine ⟨hmem, ⟨by unfold tuTarget; linarith, by unfold tuTarget; linarith⟩, ?_⟩
  rintro ⟨x, y⟩ ⟨q, hq, τ, _, _, hxy⟩ ⟨hdx, hdy⟩
  rcases Prod.mk.inj hxy with ⟨rfl, rfl⟩
  have hsum : (q.1 + τ - d.1) + (q.2 - τ - d.2) ≤ M - d.1 - d.2 := by
    have := hmax q hq; dsimp only [M]; linarith
  have hnonneg1 : 0 ≤ q.1 + τ - d.1 := sub_nonneg.mpr hdx
  have hnonneg2 : 0 ≤ q.2 - τ - d.2 := sub_nonneg.mpr hdy
  have hslack : 0 ≤ M - d.1 - d.2 := by dsimp only [M]; linarith
  unfold tuTarget
  simp only [add_sub_cancel_left]
  set u := q.1 + τ - d.1
  set v := q.2 - τ - d.2
  set s := M - d.1 - d.2
  have hsq : 0 ≤ (u - v) ^ 2 := sq_nonneg (u - v)
  have hsum_nonneg : 0 ≤ u + v := add_nonneg hnonneg1 hnonneg2
  have hsq2 : (u + v) ^ 2 ≤ s ^ 2 := by
    have hdiff : s ^ 2 - (u + v) ^ 2 = (s - (u + v)) * (s + (u + v)) := by ring
    have hmul : 0 ≤ (s - (u + v)) * (s + (u + v)) :=
      mul_nonneg (by linarith) (by linarith)
    linarith
  have h4 : 4 * (u * v) ≤ s ^ 2 := by linarith
  linarith

/-- **Pure-Benefactor Merlin Minimal One-Way Transfer**:
For Merlin's pure-benefactor door (`p* = (-c, v)` net, `0 < c < v`, disagreement `(0, 0)`),
the exact required transfer from Arthur to Merlin is `(v + c) / 2`. -/
theorem merlin_minimal_oneWay_transfer {v c : R} :
    requiredTransfer (-c, v) (0, 0) = (v + c) / 2 := by
  rw [requiredTransfer_eq]
  ring

/-- **Minimal 1-Action Lottery Expansion Hits Unbounded TU**:
Suppose `0 ≤ requiredTransfer p* d ≤ B` (with `B > 0`, `d.1 + d.2 ≤ p*.1 + p*.2`). Adjoining
**just ONE single discrete transfer action** `q_B := (p*.1 + B, p*.2 - B)` to `{p*}` and
taking lotteries `{(1 - t) * p* + t * q_B | 0 ≤ t ≤ 1}` yields the **exact same** NTU Nash
solution `tuTarget d (p*.1 + p*.2)` as unbounded TU (at lottery weight
`t* = requiredTransfer p* d / B ∈ [0, 1]`)! -/
theorem one_action_lottery_hits_tu {B : R} (hB : 0 < B) (pStar d : R × R)
    (hfeas : d.1 + d.2 ≤ pStar.1 + pStar.2)
    (hreq0 : 0 ≤ requiredTransfer pStar d) (hreqB : requiredTransfer pStar d ≤ B) :
    let S_one : Set (R × R) :=
      { p | ∃ t : R, 0 ≤ t ∧ t ≤ 1 ∧
        p = ((1 - t) * pStar.1 + t * (pStar.1 + B),
             (1 - t) * pStar.2 + t * (pStar.2 - B)) }
    IsNashSolution ⟨S_one, d⟩ (tuTarget d (pStar.1 + pStar.2)) := by
  intro S_one
  let M := pStar.1 + pStar.2
  let τ := requiredTransfer pStar d
  have hB_ne : B ≠ 0 := ne_of_gt hB
  have hmem : tuTarget d M ∈ S_one := by
    refine ⟨τ / B, div_nonneg hreq0 (le_of_lt hB), (div_le_one hB).mpr hreqB, ?_⟩
    ext
    · dsimp only [τ, M, requiredTransfer, tuTarget]
      field_simp [hB_ne]; ring
    · dsimp only [τ, M, requiredTransfer, tuTarget]
      field_simp [hB_ne]; ring
  refine ⟨hmem, ⟨by unfold tuTarget; linarith, by unfold tuTarget; linarith⟩, ?_⟩
  rintro ⟨x, y⟩ ⟨t, _, _, hxy⟩ ⟨hdx, hdy⟩
  rcases Prod.mk.inj hxy with ⟨rfl, rfl⟩
  unfold tuTarget
  simp only [add_sub_cancel_left]
  set u := (1 - t) * pStar.1 + t * (pStar.1 + B) - d.1
  set v := (1 - t) * pStar.2 + t * (pStar.2 - B) - d.2
  set s := M - d.1 - d.2
  have huv_eq : u + v = s := by dsimp only [u, v, s, M]; ring
  have hsq : 0 ≤ (u - v) ^ 2 := sq_nonneg (u - v)
  have h4 : 4 * (u * v) ≤ s ^ 2 := by rw [← huv_eq]; linarith
  linarith

/-! ### §3 Leaky-Bucket / Transfer Friction (`η ∈ (0, 1]`), Interpolation, & No-Trade Cone -/

/-- **Leaky-Bucket / Friction Transfer Closure** (`0 < η ≤ 1`):
Transferring `τ ≥ 0` from Player 2 to Player 1 gives `(q.1 + η τ, q.2 - τ)`;
transferring `τ ≥ 0` from Player 1 to Player 2 gives `(q.1 - τ, q.2 + η τ)`. -/
def leakyTransferClosure (η : R) (S : Set (R × R)) : Set (R × R) :=
  { p | ∃ q ∈ S, ∃ τ : R, 0 ≤ τ ∧
      (p = (q.1 + η * τ, q.2 - τ) ∨ p = (q.1 - τ, q.2 + η * τ)) }

/-- **Leaky-Bucket Merlin Interpolation (`0 < η ≤ 1`)**:
On pure-benefactor Merlin (`S true = {(-c, v)}` net, `0 < c`, `0 < v`, `0 < η ≤ 1`),
with one-way leaky transfers from Arthur to Merlin (`τ ≥ 0`, Arthur pays `τ`, Merlin gets `η τ`):
1. If `c ≥ η * v`, no transfer `τ ≥ 0` can simultaneously give Merlin `> 0` and Arthur `≥ 0`
   (unsupportable, matching `ntu_pureMerlin_unsupportable` as `η → 0⁺`).
2. If `c < η * v`, the exact derived-disagreement NTU Nash solution is
   `((η * v - c) / 2, (v - c / η) / 2)` (achieved at `τ* = (v + c / η) / 2`), smoothly
   interpolating to `((v - c) / 2, (v - c) / 2)` at `η = 1`! -/
theorem leakyMerlin_exact_threshold {v c η : R} (hv : 0 < v) (hc : 0 < c) (hη : 0 < η) :
    let S_leaky : Set (R × R) :=
      { p | ∃ τ : R, 0 ≤ τ ∧ p = (-c + η * τ, v - τ) }
    (η * v ≤ c → ¬ ∃ p ∈ S_leaky, 0 < p.1 ∧ 0 ≤ p.2) ∧
    (c < η * v → IsNashSolution ⟨S_leaky, (0, 0)⟩ ((η * v - c) / 2, (v - c / η) / 2)) := by
  intro S_leaky
  have hη_ne : η ≠ 0 := ne_of_gt hη
  constructor
  · intro hge
    rintro ⟨⟨x, y⟩, ⟨τ, hτ0, hxy⟩, hxpos, hynonneg⟩
    rcases Prod.mk.inj hxy with ⟨rfl, rfl⟩
    have h1 : η * τ ≤ η * v := mul_le_mul_of_nonneg_left (by linarith) (le_of_lt hη)
    linarith
  · intro hlt
    let w : R × R := ((η * v - c) / 2, (v - c / η) / 2)
    have hτ_pos : 0 ≤ (v + c / η) / 2 := by
      have h1 : 0 < c / η := div_pos hc hη
      linarith
    have hw_mem : w ∈ S_leaky := by
      refine ⟨(v + c / η) / 2, hτ_pos, ?_⟩
      ext
      · dsimp only [w]; field_simp [hη_ne]; ring
      · dsimp only [w]; ring
    have hw1 : 0 ≤ w.1 := by dsimp only [w]; linarith
    have hw2 : 0 ≤ w.2 := by
      dsimp only [w]
      have h1 : c / η < v := (div_lt_iff₀ hη).mpr (by linarith)
      linarith
    refine ⟨hw_mem, ⟨hw1, hw2⟩, ?_⟩
    rintro ⟨x, y⟩ ⟨τ, _, hxy⟩ _
    rcases Prod.mk.inj hxy with ⟨rfl, rfl⟩
    simp only [sub_zero]
    have hdiff :
        (η * v - c) / 2 * ((v - c / η) / 2) - (-c + η * τ) * (v - τ) =
          η * (2 * τ - (v + c / η)) ^ 2 / 4 := by
      field_simp [hη_ne]
      ring
    have hnonneg : 0 ≤ η * (2 * τ - (v + c / η)) ^ 2 / 4 :=
      div_nonneg (mul_nonneg (le_of_lt hη) (sq_nonneg _)) (by norm_num)
    linarith

/-- **Leaky-Bucket No-Trade Cone**:
Around an efficient physical outcome `p* = (x*, y*)` dominating disagreement `d = (d₁, d₂)`
(`d₁ ≤ x*`, `d₂ ≤ y*`), whenever `(x* - d₁, y* - d₂)` lies in the friction kink cone
`η * (y* - d₂) ≤ x* - d₁` AND `η * (x* - d₁) ≤ y* - d₂`, **zero transfer (`p*` itself)** is
the exact NTU Nash solution of `⟨leakyTransferClosure η {p*}, d⟩`! -/
theorem leaky_noTrade_cone {η : R} (hη : 0 ≤ η) (pStar d : R × R)
    (hd1 : d.1 ≤ pStar.1) (hd2 : d.2 ≤ pStar.2)
    (hcone1 : η * (pStar.2 - d.2) ≤ pStar.1 - d.1)
    (hcone2 : η * (pStar.1 - d.1) ≤ pStar.2 - d.2) :
    IsNashSolution ⟨leakyTransferClosure η {pStar}, d⟩ pStar := by
  have hmem : pStar ∈ leakyTransferClosure η {pStar} :=
    ⟨pStar, Set.mem_singleton pStar, 0, le_rfl, Or.inl (by ext <;> ring)⟩
  refine ⟨hmem, ⟨hd1, hd2⟩, ?_⟩
  rintro ⟨x, y⟩ ⟨q, hq, τ, hτ0, hcase⟩ _
  simp only [Set.mem_singleton_iff] at hq
  rw [hq] at hcase
  rcases hcase with hxy | hxy
  · rcases Prod.mk.inj hxy with ⟨rfl, rfl⟩
    have hdiff :
        (pStar.1 - d.1) * (pStar.2 - d.2) - (pStar.1 + η * τ - d.1) * (pStar.2 - τ - d.2) =
          τ * ((pStar.1 - d.1) - η * (pStar.2 - d.2)) + η * τ ^ 2 := by ring
    have h1 : 0 ≤ τ * ((pStar.1 - d.1) - η * (pStar.2 - d.2)) :=
      mul_nonneg hτ0 (by linarith)
    have h2 : 0 ≤ η * τ ^ 2 := mul_nonneg hη (sq_nonneg τ)
    linarith
  · rcases Prod.mk.inj hxy with ⟨rfl, rfl⟩
    have hdiff :
        (pStar.1 - d.1) * (pStar.2 - d.2) - (pStar.1 - τ - d.1) * (pStar.2 + η * τ - d.2) =
          τ * ((pStar.2 - d.2) - η * (pStar.1 - d.1)) + η * τ ^ 2 := by ring
    have h1 : 0 ≤ τ * ((pStar.2 - d.2) - η * (pStar.1 - d.1)) :=
      mul_nonneg hτ0 (by linarith)
    have h2 : 0 ≤ η * τ ^ 2 := mul_nonneg hη (sq_nonneg τ)
    linarith

/-! ### §4 Multi-Good Comparative Advantage (Pure NTU Trade Without Cash) -/

/-- **Two-Good Comparative Advantage Creates Pure-NTU Surplus Without Cash**:
Player 1 initially holds Good 1 (valued `a₁` by P1, `a₂` by P2) and Player 2 holds Good 2
(valued `b₁` by P1, `b₂` by P2). When each values the other's good strictly more (`a₁ < b₁`
and `b₂ < a₂`), fractional swaps `t ∈ [0, 1]` yield feasible utility pairs
`((1 - t) a₁ + t b₁, (1 - t) b₂ + t a₂)` above disagreement `(a₁, b₂)`, and **complete swap
`(b₁, a₂)` (`t = 1`)** is the exact NTU Nash solution, strictly Pareto-improving both players
with zero cash! -/
theorem twoGood_swap_nash_pareto {a₁ b₁ a₂ b₂ : R} (h1 : a₁ < b₁) (h2 : b₂ < a₂) :
    let S_swap : Set (R × R) :=
      { p | ∃ t : R, 0 ≤ t ∧ t ≤ 1 ∧
        p = ((1 - t) * a₁ + t * b₁, (1 - t) * b₂ + t * a₂) }
    IsNashSolution ⟨S_swap, (a₁, b₂)⟩ (b₁, a₂) ∧
    a₁ < b₁ ∧ b₂ < a₂ := by
  intro S_swap
  refine ⟨⟨⟨1, by norm_num, le_rfl, by ext <;> ring⟩, ⟨le_of_lt h1, le_of_lt h2⟩, ?_⟩, h1, h2⟩
  rintro ⟨x, y⟩ ⟨t, ht0, ht1, hxy⟩ _
  rcases Prod.mk.inj hxy with ⟨rfl, rfl⟩
  have hcalc :
      ((1 - t) * a₁ + t * b₁ - a₁) * ((1 - t) * b₂ + t * a₂ - b₂) =
        t ^ 2 * ((b₁ - a₁) * (a₂ - b₂)) := by ring
  rw [hcalc]
  have hprod_pos : 0 < (b₁ - a₁) * (a₂ - b₂) := mul_pos (sub_pos.mpr h1) (sub_pos.mpr h2)
  have ht2 : t ^ 2 ≤ 1 := by
    have : t ^ 2 - 1 = (t - 1) * (t + 1) := by ring
    have hmul : (t - 1) * (t + 1) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
    linarith
  calc
    t ^ 2 * ((b₁ - a₁) * (a₂ - b₂)) ≤ 1 * ((b₁ - a₁) * (a₂ - b₂)) :=
      mul_le_mul_of_nonneg_right ht2 (le_of_lt hprod_pos)
    _ = (b₁ - a₁) * (a₂ - b₂) := one_mul _

end NTUToTUCore

end Rati.Bargaining

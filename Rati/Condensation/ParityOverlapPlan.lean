/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityOverlapWindow

/-!
# A logarithmic price per inspected position for overlapping readouts

Both trims use the same inspection fraction. A positive mean
number of adjustable places per letter suffices, even when some
public letters reveal the distinguished bit without error.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Words.Overlap
open Real Set TwoReader Masks Rati.Learning Law Law.Local Words.Order Marginal Counts

open Marked

variable (p : Noise) {F U : Type} [Fintype U] (κ : Law U)
    (v : F → U → Option Bool) {n r : ℕ} {η D c : ℝ}
    {P : F → Law State}

def bound (n : ℕ) (η A : ℝ) := exp (n * common p + A * (n * modulus η))

private theorem forecast (j : ∀ i, Mixture κ (localLaw p v i) (P i))
    (s : Scale n r η) (y : Fin n → F)
    (a : (Fin n → Letter U State) → ℝ) (h : Normalized (letters p κ v ∘ y) r η a)
    {A : ℝ} (l : ∀ w, 0 < a w → ∃ k,
      Chosen p (pattern v y (marks w)) (states w) k (A * (n * modulus η))) :
    ∃ q, Forecasts (square p) P read r η (bound p n η A)
      (n * binEntropy p.p + forecastCost (Fintype.card State) n r) y q := by
  choose! k t using l
  let d := fun w => density (pattern v y (marks w)) (states w) (k w)
  let b := fun i : (Fin n → U) × (Fin n → Bool) => wanted (pattern v y i.1) i.2
  let g := fun i j (t : Letter U State) => allowance p i (v j t.1) t.2
  exact Marked.forecasts (d := d) (g := g) (b := b) (ν := (uniform Bool).iid n)
    s ⟨p.pos,p.small⟩ j h (exp_pos _).le (fun w u => density_mean (t w u).range)
    (fun w u => (t w u).cap) (charge_mean p κ v) (fun w u => (t w u).loss)

private theorem good_word (s : Scale n r η) (y : Fin n → F) (o : 0 < c)
    (l : 2 * c * n ≤ ∑ i, room p κ v (y i)) (t : D * √(modulus η) < c)
    (u : Shell.radius D (Counts.bias p) * √(modulus η) <
      c * min (Counts.bias p) (1 - Counts.bias p))
    (w : Fin n → Letter U State) (e : Window p κ v y w D η) :
    ∃ k, Chosen p (pattern v y (marks w)) (states w) k
      (Shell.adjustmentCost c D (Counts.bias p) * (n * modulus η)) := by
  have k : c * n ≤ (slots (pattern v y (marks w)) (states w)).card :=
    le_trans (by linarith only [l,mul_le_mul_of_nonneg_left t.le (Nat.cast_nonneg (α := ℝ) n)]) e.1
  exact Shell.shift s o (parameters p).bias (parameters p).positive k
    ((Finset.card_filter_le _ _).trans_eq (by simp)) e.2 u

variable [Fintype F] (w : Law F)

theorem plan (j : ∀ i, Mixture κ (localLaw p v i) (P i))
    (a : 0 < w.p.expect (room p κ v)) :
    ∃ A δ : ℝ, 0 < A ∧ 0 < δ ∧ ∀ {n r : ℕ} {η : ℝ}, Scale n r η → η ≤ δ →
      Plan (square p) w P read n r η (bound p n η A)
        (n * binEntropy p.p + forecastCost (Fintype.card State) n r) := by
  obtain ⟨D,_,k⟩ := windows p κ v
  obtain ⟨B,_,z⟩ := balanced_mean w (room p κ v)
  let c := w.p.expect (room p κ v) / 4
  have t : 0 < c := by unfold c; positivity
  have l := (parameters p).bias
  obtain ⟨δ,h,e⟩ := small_scale (Shell.radius D (Counts.bias p))
    (mul_pos t (lt_min l.1 (sub_pos.mpr l.2)))
  obtain ⟨α,x,y⟩ := small_scale D t
  obtain ⟨β,o,u⟩ := small_scale B t
  refine ⟨_,min δ (min α β),Shell.adjustment_pos t l (parameters p).positive D,
    lt_min h (lt_min x o),?_⟩
  intro n r η s g
  obtain ⟨b,b',q,f⟩ := z s
  refine ⟨b,b',q,fun i v' => ?_⟩
  obtain ⟨a,m,L⟩ := k s i
  obtain ⟨g₁,g'⟩ := le_min_iff.mp g
  obtain ⟨g₂,g₃⟩ := le_min_iff.mp g'
  have v'' := mul_le_mul_of_nonneg_left (u η ⟨s.mem.1,g₃⟩).le (Nat.cast_nonneg (α := ℝ) n)
  have big : 2 * c * n ≤ ∑ j, room p κ v (i j) := by
    have n' := mul_nonneg (Nat.cast_nonneg (α := ℝ) n) t.le
    unfold c at *
    linarith only [v'',n',f i v']
  exact forecast p κ v j s i a m (fun r h =>
    good_word p κ v s i t big (y η ⟨s.mem.1,g₂⟩) (e η ⟨s.mem.1,g₁⟩) r (L r h))

end Rati.Condensation.NoisyParity.Words.Overlap

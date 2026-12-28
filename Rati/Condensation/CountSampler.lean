/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.LargeDenominators
import Rati.Condensation.SourceGroups
import Rati.Condensation.TableSeeds

/-!
# Realizing signed scores with a deterministic draw

Choose the index among equal pairs or equal triples. Both choices
use the same block of input letters for the table. Even after
inspection the conditional means combine to the required law.
-/

noncomputable section
namespace Rati.Condensation.Law.Marginal.Arithmetic.Sampling
open Finset Function Rati.Learning

open BitPoly Table
variable {E D X Y : Type} [Fintype E] [Fintype D] [Fintype X] [Fintype Y]
    {σ : Law E} {κ : Law D} {α : Law X} {β : Law Y} {n r k : ℕ}

def Indexed (σ : Law E) (κ : Law D) (α : Law X) (r : ℕ) (f : (Fin n → E) → X → D) :=
  ∀ d, OrthogonalBelow σ (r+1)
    (fun w => α.p.expect (fun x => hit d (f w x)) - κ.p d)

theorem Counts.sample {f : D → (Fin n → E) → ℤ}
    (a : Counts σ κ r (Fintype.card X) f) (p : ∀ d w, 0 ≤ f d w) (h : α.IsUniform) :
    ∃ g : (Fin n → E) → X → D, Indexed σ κ α r g := by
  classical
  have := α.nonempty
  let N := Fintype.card X
  have l : (N : ℝ) ≠ 0 := by unfold N; positivity
  let c (w : Fin n → E) (d : D) := (f d w : ℝ) / N
  have b (w) : ∑ d, c w d = 1 := by
    simp only [c,← sum_div,← Int.cast_sum,a.total,Int.cast_natCast]
    exact div_self l
  have u (w) : HasDenominator (Fintype.card X) (c w) := by
    intro d
    refine ⟨(f d w).toNat,?_⟩
    change _ = (N : ℝ) * ((f d w : ℝ) / N)
    rw [mul_div_cancel₀ _ l,← Int.cast_natCast,Int.toNat_of_nonneg (p d w)]
  choose g e using fun w => h.sample (b w) (u w)
  refine ⟨g,fun d => ?_⟩
  have z (w) : α.p.expect (fun x => hit d (g w x)) = c w d := by
    rw [← e w]
    simp [ProbDist.expect,mass,hit,mul_ite]
  have v : OrthogonalBelow σ (r+1) (fun w => (f d w : ℝ) - N * κ.p d) := a.mean d
  convert v.scale (N : ℝ)⁻¹ using 1
  funext w
  rw [z]
  unfold c
  rw [mul_sub,← mul_assoc,inv_mul_cancel₀ l,one_mul,div_eq_inv_mul]

theorem Indexed.choose {f : (Fin n → E) → X → D} {g : (Fin n → E) → Y → D}
    (a : Indexed σ κ α r f) (b : Indexed σ κ β r g)
    {p : (Fin k → E) → Bool} {u : (Fin k → E) → X} {v : (Fin k → E) → Y}
    (h : Gated σ α r p u) (t : Gated σ β r (fun x => !p x) v) :
    ∃ z : (Fin (n + k) → E) → D, IsolatedDraw σ κ r z := by
  let Z (x : Fin n → E) (y) := if p y then f x (u y) else g x (v y)
  refine ⟨fun w => Z (w ∘ firstBlock n k) (w ∘ lastBlock n k),fun d => below_succ.mp ?_⟩
  let G (x : Fin n → E) y := (if p y then α.p.expect (fun i => hit d (f x i))
    else β.p.expect (fun j => hit d (g x j))) - κ.p d
  refine joint_center (H := fun x y => hit d (Z x y) - κ.p d) (G := G)
    (fun x => ?_) (fun y => ?_)
  · simp only [Z,apply_ite (hit d)]
    exact alternative h t (fun i => hit d (f x i)) (fun j => hit d (g x j)) (κ.p d)
  cases m : p y
  · simpa only [G,m,Bool.false_eq_true,↓reduceIte] using b d
  simpa only [G,m,↓reduceIte] using a d

theorem realize (h : Arithmetic.Mixed σ) (s : ∀ d, Signed σ r (κ.p d))
    (a : ∀ d, Positive σ (κ.p d)) :
    ∃ (m : ℕ) (f : (Fin m → E) → D), IsolatedDraw σ κ r f := by
  obtain ⟨n,c⟩ := large_counts s a
  obtain ⟨N,w⟩ := Filter.eventually_atTop.mp c
  have t (P : ℕ) [NeZero P] (l : 1 < P) :
      ∃ g : (Fin n → E) → (Fin N → Fin P) → D, Indexed σ κ (digits P N) r g := by
    have m : N ≤ Fintype.card (Fin N → Fin P) := by
      rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_fin]
      exact (Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left l N))
    obtain ⟨_,u,y⟩ := w _ m
    exact u.sample y (uniformOn_uniform.iid N)
  obtain ⟨_,p⟩ := t 2 (by decide)
  obtain ⟨_,q⟩ := t 3 (by decide)
  obtain ⟨_,x,_,_,u⟩ := h.groups
  obtain ⟨_,_,e⟩ := hidden_uniform 2
  obtain ⟨_,_,v⟩ := hidden_uniform 3
  obtain ⟨_,b⟩ := e N (r+1) (by omega)
  obtain ⟨_,d⟩ := v N (r+1) (by omega)
  obtain ⟨_,_,_,f,g⟩ := choose_index x.two x.three (fun _ => rfl)
    (b.mono (Nat.le_succ r)) (d.mono (Nat.le_succ r))
  exact ⟨_,p.choose q (f.draw u) (g.draw u)⟩

end Rati.Condensation.Law.Marginal.Arithmetic.Sampling

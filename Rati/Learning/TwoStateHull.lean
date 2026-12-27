/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Learning.Payoff

/-!
# Peeling off one corner of a two-state decision problem

Moving from large to small likelihood ratios, take the first
action that catches the extreme action. Truncate the action set
at that point. The removed part contributes a single positive
part of a linear form.
-/

noncomputable section
namespace Rati.Learning.Channel.TwoState
open Set Rati.Math

variable {A : Type*} (a b : A → ℝ) {s : Finset A} {i j : A}

/-- Best weighted reward given a pair of nonnegative likelihoods. -/
def envelope (s : Finset A) (h : s.Nonempty) (p q : ℝ) :=
  s.sup' h (fun i => p * a i + q * b i)

/-- Rightmost point, breaking ties upwards. -/
def Last (s : Finset A) (i : A) :=
  i ∈ s ∧ ∀ j ∈ s, a j ≤ a i ∧ (a j = a i → b j ≤ b i)

theorem last_exists (h : s.Nonempty) : ∃ i, Last a b s i := by
  classical
  obtain ⟨k,m,w⟩ := s.exists_max_image a h
  obtain ⟨i,d,e⟩ := (s.filter fun j => a j = a k).exists_max_image b
    ⟨k,Finset.mem_filter.mpr ⟨m,rfl⟩⟩
  obtain ⟨v,u⟩ := Finset.mem_filter.mp d
  exact ⟨i,v,fun j f => ⟨(w j f).trans_eq u.symm,
    fun g => e j (Finset.mem_filter.mpr ⟨f,g.trans u⟩)⟩⟩

theorem next (l : Last a b s i) (h : ∃ j ∈ s, b i < b j) :
    ∃ j ∈ s, a j < a i ∧ b i < b j ∧ ∃ t : ℝ, 0 < t ∧
      t * a j + b j = t * a i + b i ∧
      ∀ k ∈ s, t * a k + b k ≤ t * a i + b i := by
  classical
  have left (k) (m : k ∈ s) (g : b i < b k) : 0 < a i - a k :=
    sub_pos.mpr ((l.2 k m).1.lt_of_ne fun e => g.not_ge ((l.2 k m).2 e))
  let r := fun k => (b k - b i) / (a i - a k)
  obtain ⟨j,e,c⟩ := (s.filter fun k => b i < b k).exists_max_image r
    (by simpa [Finset.Nonempty] using h)
  obtain ⟨m,g⟩ := Finset.mem_filter.mp e
  have d := left j m g
  have p := div_pos (sub_pos.mpr g) d
  refine ⟨j,m,sub_pos.mp d,g,r j,p,?_,fun k f => ?_⟩
  · have z : r j * (a i - a j) = b j - b i := div_mul_cancel₀ _ d.ne'
    linarith only [z]
  rcases le_or_gt (b k) (b i) with z|z
  · exact add_le_add (mul_le_mul_of_nonneg_left (l.2 k f).1 p.le) z
  have u := (div_le_iff₀ (left k f z)).mp (c k (Finset.mem_filter.mpr ⟨f,z⟩))
  linarith only [u]

theorem envelope_at (h : s.Nonempty) (m : i ∈ s) (p q : ℝ)
    (best : ∀ j ∈ s, p * a j + q * b j ≤ p * a i + q * b i) :
    envelope a b s h p q = p * a i + q * b i :=
  le_antisymm (Finset.sup'_le _ _ best) (Finset.le_sup' (fun z => p * a z + q * b z) m)

private theorem tilt {p q t : ℝ} (hq : 0 ≤ q)
    (e : t * a i + b i ≤ t * a j + b j)
    (side : 0 ≤ (p - t * q) * (a j - a i)) :
    p * a i + q * b i ≤ p * a j + q * b j := by
  linarith only [side,mul_le_mul_of_nonneg_left e hq]

theorem peel (l : Last a b s i) (h : ∃ j ∈ s, b i < b j) :
    ∃ (j : A) (u : Finset A), u ⊂ s ∧ Last a b u j ∧ a j < a i ∧ b i < b j ∧
      ∀ (hs : s.Nonempty) (hu : u.Nonempty) (p q : ℝ), 0 ≤ q →
        envelope a b s hs p q = envelope a b u hu p q +
          max (p * (a i - a j) - q * (b j - b i)) 0 := by
  classical
  obtain ⟨j,m,ax,by',t,_,e,w⟩ := next a b l h
  let u := s.filter fun k => a k ≤ a j
  have sub : u ⊆ s := Finset.filter_subset _ _
  have v : j ∈ u := Finset.mem_filter.mpr ⟨m,le_rfl⟩
  have last : Last a b u j := by
    refine ⟨v,fun k f => ⟨(Finset.mem_filter.mp f).2,fun z => ?_⟩⟩
    have g := (w k (sub f)).trans_eq e.symm
    rw [z] at g
    exact le_of_add_le_add_left g
  refine ⟨j,u,⟨sub,fun g => ax.not_ge (Finset.mem_filter.mp (g l.1)).2⟩,last,ax,by',?_⟩
  intro hs hu p q hq
  rcases le_total (t * q) p with d|d
  · have ge := sub_nonneg.mpr d
    have b₁ (k) (f : k ∈ s) : p * a k + q * b k ≤ p * a i + q * b i :=
      tilt a b hq (w k f) (mul_nonneg ge (sub_nonneg.mpr (l.2 k f).1))
    have b₂ (k) (f : k ∈ u) : p * a k + q * b k ≤ p * a j + q * b j :=
      tilt a b hq ((w k (sub f)).trans_eq e.symm) (mul_nonneg ge (sub_nonneg.mpr (last.2 k f).1))
    rw [envelope_at a b hs l.1 _ _ b₁,envelope_at a b hu v _ _ b₂,
      max_eq_left (by linarith only [b₁ j m])]
    ring
  have g (k) (f : k ∈ s) (r : a j ≤ a k) : p * a k + q * b k ≤ p * a j + q * b j :=
    tilt a b hq ((w k f).trans_eq e.symm)
      (mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr d) (sub_nonpos.mpr r))
  rw [max_eq_right (by linarith only [g i l.1 ax.le]),add_zero]
  let z := fun k => p * a k + q * b k
  refine le_antisymm (Finset.sup'_le _ _ (fun k f => ?_))
    (Finset.sup'_le _ _ fun k f => Finset.le_sup' z (sub f))
  rcases le_total (a k) (a j) with r|r
  · exact Finset.le_sup' z (Finset.mem_filter.mpr ⟨f,r⟩)
  exact (g k f r).trans (Finset.le_sup' z v)

end Rati.Learning.Channel.TwoState

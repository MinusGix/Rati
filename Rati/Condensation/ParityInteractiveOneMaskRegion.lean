/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityInteractiveBinary
import Rati.Condensation.ParityDialogueGrid
import Rati.Condensation.ParityDialogueFull

/-!
# The two budget corners with only one private mask
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Interactive.OneMask
open Real Set Priority Priority.Diagonal Parallel TwoReader

variable {U : Type} [Fintype U] {μ : Law U} {n : Noise}
  {q r : ℝ} {z : ℝ × ℝ × ℝ} {d : ℕ}

/-- The first report can have any finite private law. The second
report consists of its bit. There is no bound on public messages. -/
def attainable (n : Noise) :=
  {z | ∃ (U : Type) (_ : Fintype U) (μ : Law U) (d : ℕ),
    z ∈ (Interactive.protocol d).available n μ (uniform Unit)}

theorem reply {w} (h : w ∈ (Interactive.protocol d).available n μ (uniform Unit)) :
    ∃ v ∈ Dialogue.available n μ (uniform Unit), v ≤ w := by
  obtain ⟨_,_,_,_,_,_,p,g,⟨T,f,k,e⟩,rfl⟩ := h
  exact rectangle_budgets.mp ⟨_,⟨_,_,_,_,_,_,p,g,⟨T,f,Transcript.rectangular k,e⟩,rfl⟩,le_rfl⟩

theorem of_reply {w} (h : w ∈ Dialogue.available n μ (uniform Unit)) :
    w ∈ attainable n := by
  obtain ⟨E,i,ρ,p,Y,a,u,g,k,e⟩ := h
  exact ⟨U,_,μ,2,E,i,ρ,p,Y,a,u,g,exchange k,e⟩

/-- With no second mask the second mark either never fires
or reveals its bit. -/
theorem width_unit (h : Width (Axis.ofMask (uniform Unit)) r) : r = 0 ∨ r = 1 := by
  obtain ⟨i,a,e⟩ := ((uniform_grid Unit).2 _).mp (h.event (uniform_grid Unit))
  simp only [Fintype.card_unit,Nat.cast_one,div_one] at e a
  rcases show i = 0 ∨ i = 1 by omega with rfl|rfl <;> simp [e]

theorem reduce (ok : z ∈ attainable n) :
    ∃ q ∈ Icc (0 : ℝ) 1, ∃ r, (r = 0 ∨ r = 1) ∧ Dialogue.prices n q r ≤ z := by
  obtain ⟨U,_,μ,_,h⟩ := ok
  obtain ⟨_,⟨_,_,_,_,_,_,p,g,k,rfl⟩,b⟩ := reply h
  obtain ⟨q,l,r,v,a⟩ := Dialogue.compress p g k
  exact ⟨_,l.bounds _,_,width_unit v,a.trans b⟩

theorem send (n : Noise) (h : Weak.HasEvent μ q) (a : r = 0 ∨ r = 1) :
    Dialogue.prices n q r ∈ Dialogue.available n μ (uniform Unit) := by
  apply Dialogue.marks n h
  rcases a with rfl|rfl
  · exact Weak.HasEvent.empty _
  exact Weak.HasEvent.full _

theorem marks (n : Noise) (h : q ∈ Icc (0 : ℝ) 1) (a : r = 0 ∨ r = 1) :
    Dialogue.prices n q r ∈ attainable n := by
  obtain ⟨μ,k⟩ := Weak.HasEvent.binary h
  exact of_reply (send n k a)

theorem single_costs (n : Noise) (q : ℝ) :
    Dialogue.prices n q 0 = (0,side n.p q,joint n.p q 0) := by
  simp [Dialogue.prices,Priority.left]

theorem reply_costs (n : Noise) (q : ℝ) :
    Dialogue.prices n q 1 = (Priority.left n.p q 1,side n.p q,0) := by
  rw [Dialogue.prices,joint_swap,joint_one]

/-- At any given second budget, compare two corners. Spend
the largest affordable width on the first mark in either case. -/
theorem feasible_iff {a b j : ℝ} (hb : 0 ≤ b) :
    (∃ z ∈ attainable n, z ≤ (a,b,j)) ↔
      (0 ≤ a ∧ joint n.p (firstMark n b) 0 ≤ j) ∨
      (Priority.left n.p (firstMark n b) 1 ≤ a ∧ 0 ≤ j) := by
  obtain ⟨⟨k,l⟩,top⟩ := first_greatest n hb
  constructor
  · rintro ⟨z,h,u⟩
    obtain ⟨q,t,r,v,w⟩ := reduce h
    have p := w.trans u
    have e : q ≤ firstMark n b := top (show q ∈ _ from ⟨t,p.2.1⟩)
    rcases v with rfl|rfl
    · rw [single_costs] at p
      exact .inl ⟨p.1,((joint_strict_left n zero_lt_one).antitoneOn t.2 k.2 e).trans p.2.2⟩
    rw [reply_costs] at p
    exact .inr ⟨(left_anti n e (right_mem_Icc.mpr zero_le_one)).trans p.1,p.2.2⟩
  rintro (⟨h,v⟩|⟨h,v⟩)
  · refine ⟨_,marks n k (Or.inl rfl),?_⟩
    rw [single_costs]
    exact ⟨h,l,v⟩
  refine ⟨_,marks n k (Or.inr rfl),?_⟩
  rw [reply_costs]
  exact ⟨h,l,v⟩

end Rati.Condensation.NoisyParity.Masks.Interactive.OneMask

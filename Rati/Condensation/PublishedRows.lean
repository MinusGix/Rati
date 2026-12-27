/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.DesignCost

/-!
# Reading a public row of an exact design
-/

noncomputable section
namespace Rati.Condensation.Law.Marginal
open Real Set Rati.Learning

variable {E F D : Type} [Fintype E] [Fintype F] {n r : ℕ}
    {w : Law F} {P : F → Law E} {μ : Law E} {t : F → D}

/-- Each public value determines a short distribution on the fine
word and a conditional law for the states at each fine word. -/
abbrev RowData (F E : Type) (n : ℕ) :=
  Draw (Fin n → F) × ((Fin n → F) → Draw (Fin n → E))

def release (d : Draw (Layer F E n)) : Draw (RowData F E n) :=
  d.bind (fun l => l.1.map (fun a => (a,l.2)))

structure PublishedRows (w : Law F) (P : F → Law E) (μ : Law E) (t : F → D)
    (r : ℕ) (d : Draw (RowData F E n)) : Prop where
  row : ∀ i, Row w t r (d.get i).1 ∧ Correct P r (d.get i).2
  source : ∀ g, d.eval (fun l => l.1.eval (fun h => (l.2 h).eval g)) = (μ.iid n).p.expect g
  latent : ∀ ⦃s : Finset (Fin n)⦄, s.card ≤ r → ∀ g : (Fin n → F) → ℝ, Uses s g →
    d.eval (fun l => l.1.eval g) = (w.iid n).p.expect g

variable {d : Draw (Layer F E n)}

theorem Design.publish (h : Design w P μ t r d) : PublishedRows w P μ t r (release d) := by
  refine ⟨fun i => ⟨(h.valid i.1).1.rows i.2,(h.valid i.1).2⟩,fun g => ?_,?_⟩
  · rw [release,Draw.bind_eval,← h.source]
    apply d.law.p.expect_congr
    intro i
    exact (flatten_eval (d.get i).1 (fun z => ((d.get i).2 z).eval g)).symm
  intro s b g a
  rw [release,Draw.bind_eval]
  refine Eq.trans ?_ (d.law.p.expect_const _)
  exact d.law.p.expect_congr fun i => (flatten_eval (d.get i).1 g).symm.trans
    ((h.valid i).1.local_law b g a)

def listCost (M n r : ℕ) := log (listSize M n r)

theorem list_nonneg (M n r : ℕ) : 0 ≤ listCost M n r :=
  log_nonneg (Nat.one_le_cast.mpr (Nat.succ_pos _))

theorem Design.release_cost (h : Design w P μ t r d) :
    (release d).cost ≤ d.cost + listCost (Fintype.card F) n r := by
  let q := fun i => (d.get i).1.law
  have a : (release d).cost = d.cost + d.law.p.expect (fun i => (d.get i).1.cost) :=
    d.law.tagged_H q (fun _ => id)
  rw [a]
  refine add_le_add le_rfl ((d.law.p.expect_mono (g := fun _ => listCost (Fintype.card F) n r)
    (fun i => (d.get i).1.cost_bound.trans ?_)).trans_eq (d.law.p.expect_const _))
  exact log_le_log (Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr (d.get i).1.law.nonempty))
    (Nat.cast_le.mpr (h.valid i).1.small)

end Rati.Condensation.Law.Marginal

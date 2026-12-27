/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.PublishedRows

/-!
# The source and fine signal underneath the public rows
-/

noncomputable section
namespace Rati.Condensation.Law.Marginal
open Real Set Rati.Learning

variable {E F D : Type} [Fintype E] [Fintype F] {n r : ℕ}
    {w : Law F} {P : F → Law E} {μ : Law E} {t : F → D}

namespace Record

variable (d : Draw (RowData F E n))

def pair (i : d.Ω) : Draw ((Fin n → F) × (Fin n → E)) :=
  (d.get i).1.bind (fun h => ((d.get i).2 h).map (fun x => (h,x)))

abbrev Worlds := Σ i, (pair d i).Ω

def law : Law (Worlds d) := d.law.compound (fun i => (pair d i).law)

def state (v : Worlds d) : Fin n → E := ((pair d v.1).get v.2).2

def hidden (v : Worlds d) : Fin n → F := ((pair d v.1).get v.2).1

omit [Fintype E] [Fintype F] in
theorem evaluate (g : (Fin n → F) → (Fin n → E) → ℝ) :
    (law d).p.expect (fun v => g (hidden d v) (state d v)) =
      d.eval (fun u => u.1.eval (fun h => (u.2 h).eval (g h))) := by
  rw [law,compound_expect]
  exact d.law.p.expect_congr fun i =>
    Draw.bind_eval (d.get i).1 (fun h => ((d.get i).2 h).map (fun x => (h,x)))
      (fun v : (Fin n → F) × (Fin n → E) => g v.1 v.2)

omit [Fintype E] [Fintype F] in
theorem tag_entropy : (law d).H Sigma.fst = d.cost :=
  (d.law.compound_fst (fun i => (pair d i).law)).H id

end Record

open Record

variable {d : Draw (RowData F E n)} (h : PublishedRows w P μ t r d)

include h

theorem PublishedRows.push : (law d).Push (μ.iid n) (state d) := by
  have a : (law d).SameLaw (state d) (μ.iid n) id :=
    SameLaw.of_expect fun g => (evaluate d (fun _ => g)).trans (h.source g)
  exact fun x => (a x).trans ((μ.iid n).push_id x)

theorem PublishedRows.hidden_cost :
    (law d).given (hidden d) Sigma.fst ≤ listCost (Fintype.card F) n r := by
  rw [law,compound_given]
  refine (d.law.p.expect_mono (g := fun _ => listCost (Fintype.card F) n r)
    (fun i => ?_)).trans_eq (d.law.p.expect_const _)
  have a : (pair d i).law.H (fun x => hidden d ⟨i,x⟩) ≤ (pair d i).law.H Sigma.fst :=
    (pair d i).law.H_mono fun _ _ e => congrArg (d.get i).1.get e
  refine a.trans (((pair d i).law.H_card _).trans (log_le_log ?_ ?_))
  · exact Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr (d.get i).1.law.nonempty)
  exact Nat.cast_le.mpr (h.row i).1.small

theorem PublishedRows.joint {s : Finset (Fin n)} (a : s.card ≤ r)
    (g : (Fin n → F) → (Fin n → E) → ℝ)
    (k : ∀ y, Uses s (g y)) (b : ∀ x, Uses s (fun y => g y x)) :
    (law d).p.expect (fun v => g (hidden d v) (state d v)) =
      (w.iid n).p.expect (fun y => (tensor (P ∘ y)).p.expect (g y)) := by
  rw [evaluate]
  have l : Uses s (fun y => (tensor (P ∘ y)).p.expect (g y)) := by
    intro x y e
    have c : g x = g y := funext fun z => b z e
    exact ((k x).tensor_expect P e).trans (congrArg (tensor (P ∘ y)).p.expect c)
  refine Eq.trans ?_ (h.latent a _ l)
  exact d.law.p.expect_congr fun i =>
    (d.get i).1.law.p.expect_congr fun j => (h.row i).2 _ a _ (k _)

end Rati.Condensation.Law.Marginal

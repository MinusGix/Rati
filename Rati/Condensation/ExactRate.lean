/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ExactMessage
import Rati.Condensation.ExactCode
import Rati.Condensation.ViewPenalty
import Rati.Condensation.MixtureReadout

/-!
# Exact simulation at the single-letter price

One message simultaneously realizes the requested experiment on
every subset of the allowed size. Each finite price bound holds
for the entire block, including the information outside the tuple.
-/

noncomputable section
namespace Rati.Condensation.Law.Marginal
open Real Set Rati.Learning

variable {E F D : Type} [Fintype E] [Fintype F] {n r : ℕ}
    {w : Law F} {P : F → Law E} {μ : Law E}
    {X : Type} [Fintype D] {I B C : ℝ} {K : Channel E D ℝ} {v : ℝ}

open Record TwoReader TwoReader.Experiment

theorem Design.code {d : Draw (Layer F E n)} {t : F → D} (h : Design w P μ t r d)
    (a : Regular w P μ I B C) (x : Bool → E → X) (k : 1 ≤ r)
    (c : d.cost - n * I + 3 * listCost (Fintype.card F) n r ≤ n * v) :
    ExactCode μ x (a.mean.push.observe (t ∘ Sigma.fst)) n r
      (price x a.mean.push Sigma.fst + v) := by
  have u := h.publish
  refine ⟨_,_,inferInstance,inferInstance,law (release d),state (release d),Sigma.fst,
    word n t ∘ hidden (release d),u.push,?_,u.exact a.mean⟩
  exact (u.cost k x a.mean a.info).trans (by linarith only [h.release_cost,c])

theorem Regular.code (a : Regular w P μ I B C) (x : Bool → E → X) (t : F → D)
    {z : ℝ} (q : Scale n r z) :
    ExactCode μ x (a.mean.push.observe (t ∘ Sigma.fst)) n r
      (price x a.mean.push Sigma.fst + surcharge (Fintype.card F) (Fintype.card E) B C z) := by
  have : NeZero n := ⟨by
    intro e
    have h := q.one_n
    norm_num [e] at h⟩
  obtain ⟨d,l,c⟩ := a.design t r n q.mem
  apply l.code a x q.positive
  have i : 0 ≤ I := by
    obtain ⟨j⟩ := w.nonempty
    rw [← a.info j]
    exact klDiv_nonneg fun v _ => (μ.pos v).ne'
  have b := q.table_le (B := B) (Fintype.card_pos_iff.mpr w.nonempty)
    (Fintype.card_pos_iff.mpr μ.nonempty) i a.size
  exact (add_le_add (sub_le_sub c le_rfl) le_rfl).trans b

theorem Regular.exactAt (a : Regular w P μ I B C) (x : Bool → E → X) (t : F → D)
    (p : price x a.mean.push Sigma.fst ≤ v) :
    ExactAt μ x (a.mean.push.observe (t ∘ Sigma.fst)) v := by
  intro ε e
  obtain ⟨δ,h,j,b⟩ := surcharge_small (Fintype.card F) (Fintype.card E) B C e
  refine ⟨δ,h,fun n r l k => ?_⟩
  have m : (1:ℝ) ≤ r := by exact_mod_cast l
  have f : 0 < (n:ℝ) := pos_of_mul_pos_right (by linarith only [m,k] : 0 < δ * n) h.le
  have g : (r:ℝ) / n ∈ Ioc (0:ℝ) δ := ⟨by positivity,(div_le_iff₀ f).mpr k⟩
  have y : Scale n r (r / (n:ℝ)) :=
    ⟨l,⟨g.1,g.2.trans j⟩,mul_div_cancel₀ _ f.ne'⟩
  exact (a.code x t y).mono (add_le_add p (b _ g).le) le_rfl

/-- A regular mixture buys every random readout of the label.
The number of inspected positions can be a small positive fraction. -/
theorem Mixture.exactAt (a : Mixture w P μ) (c : ∀ i, klDiv (P i).p μ.p = I)
    (x : Bool → E → X) (p : price x a.push Sigma.fst ≤ v)
    (g : (a.push.observe Sigma.fst).BlackwellDominates K) : ExactAt μ x K v := by
  obtain ⟨B,C,u⟩ := regular a c
  obtain ⟨G,rfl⟩ := g
  obtain ⟨T,j,τ,t,q,e,m⟩ := u.readout x G
  rw [← e]
  exact q.exactAt x t (m.trans_le p)

end Rati.Condensation.Law.Marginal

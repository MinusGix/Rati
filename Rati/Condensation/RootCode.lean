/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.RootFee
import Rati.Condensation.ExactMessage
import Rati.Condensation.ExactCode
import Rati.Condensation.MixtureReadout

/-!
# Exact product observations at square-root overhead

Every positive mixture with equal state divergence and every finite
randomized readout has a uniform bound at all lengths.
-/

noncomputable section
namespace Rati.Condensation.Law.Marginal
open Real Set Rati.Learning

variable {E F D : Type} [Fintype E] [Fintype F] {n r : ℕ}
    {w : Law F} {P : F → Law E} {μ : Law E}
    {X : Type} {I B C : ℝ}

open Record TwoReader TwoReader.Experiment

theorem full_design (p : Mixture w P μ) (t : F → D) (n r : ℕ) :
    ∃ d : Draw (Layer F E n), Design w P μ t r d ∧
      d.cost ≤ log ((Fintype.card F : ℝ)^n + 1) := by
  obtain ⟨v,y,j,g⟩ := tables (n := n) w t r
  have l : Full w v := g
  obtain ⟨d,q,m⟩ := from_book (P := P) (b := fun _ _ => 1) j (fun _ _ => zero_le_one)
    (fun _ _ _ _ _ => by simp only [accepted,mul_one])
  have b : accepted P (n := n) (fun _ _ => 1) = block P := by
    funext f z
    simp only [accepted,mul_one]
  rw [b,show total v (block P) = (μ.iid n).p.prob from funext (l.base p)] at q
  have e := log_le_log (Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr v.law.nonempty))
    (Nat.cast_le.mpr y)
  rw [Nat.cast_add,Nat.cast_one,Nat.cast_pow] at e
  exact ⟨d,q.finish,m.trans e⟩

theorem Regular.root_design (p : Regular w P μ I B C) (t : F → D) (k : 1 ≤ r) (e : r ≤ n) :
    ∃ d : Draw (Layer F E n), Design w P μ t r d ∧
      d.cost - n * I + 3 * listCost (Fintype.card F) n r ≤
        rootFee (Fintype.card F) (Fintype.card E) B C * √((n:ℝ)*r) := by
  have i : 0 ≤ I := by
    obtain ⟨j⟩ := w.nonempty
    rw [← p.info j]
    exact klDiv_nonneg fun v _ => (μ.pos v).ne'
  rcases le_total (2*r) n with b|b
  · have s := scale k b
    obtain ⟨d,h,u⟩ := p.layered s t (s.first_nonneg p.size i)
      (show 0 ≤ costStep n B (r / (n:ℝ)) by unfold costStep; positivity)
      (fun _ v => s.stage_le p.size (Fintype.card_pos_iff.mpr μ.nonempty) i v)
    exact ⟨d,h,(add_le_add (sub_le_sub u le_rfl) le_rfl).trans (root_cost s p.size)⟩
  obtain ⟨d,h,u⟩ := full_design p.mean t n r
  have c : (1:ℝ) ≤ n := by exact_mod_cast k.trans e
  exact ⟨d,h,(add_le_add (sub_le_sub u le_rfl) le_rfl).trans
    (wide_cost c (Fintype.card_pos_iff.mpr w.nonempty) b p.size i)⟩

variable [Fintype D]

theorem root_ratio (g : (0 : ℝ) < n) (r : ℕ) : n * √((r:ℝ)/n) = √((n:ℝ)*r) := by
  rw [sqrt_mul g.le,sqrt_div (Nat.cast_nonneg _),← mul_div_assoc,div_eq_iff (sqrt_pos.mpr g).ne',
    mul_right_comm,mul_self_sqrt g.le]

theorem Regular.root_code (p : Regular w P μ I B C) (x : Bool → E → X) (t : F → D)
    (k : 1 ≤ r) (e : r ≤ n) :
    ExactCode μ x (p.mean.push.observe (t ∘ Sigma.fst)) n r
      (price x p.mean.push Sigma.fst +
        rootFee (Fintype.card F) (Fintype.card E) B C * √((r:ℝ)/n)) := by
  obtain ⟨d,l,c⟩ := p.root_design t k e
  have u := l.publish
  refine ⟨_,_,inferInstance,inferInstance,law (release d),state (release d),Sigma.fst,
    word n t ∘ hidden (release d),u.push,?_,u.exact p.mean⟩
  have g : (0:ℝ) < n := Nat.cast_pos.mpr (k.trans e)
  rw [← root_ratio g] at c
  exact (u.cost k x p.mean p.info).trans (by linarith only [l.release_cost,c])

theorem Mixture.root_code (a : Mixture w P μ) (c : ∀ i, klDiv (P i).p μ.p = I)
    (x : Bool → E → X) {v : ℝ} (p : price x a.push Sigma.fst ≤ v)
    {K : Channel E D ℝ} (g : (a.push.observe Sigma.fst).BlackwellDominates K) :
    ∃ A : ℝ, 0 < A ∧ ∀ n r : ℕ, 1 ≤ r → r ≤ n →
      ExactCode μ x K n r (v + A * √((r:ℝ)/n)) := by
  obtain ⟨B,C,u⟩ := regular a c
  obtain ⟨G,rfl⟩ := g
  obtain ⟨T,j,τ,t,q,e,m⟩ := u.readout x G
  rw [← e]
  refine ⟨rootFee (Fintype.card (F × T)) (Fintype.card E) B C,
    lt_of_lt_of_le (by positivity) (rootFee_lower _ _ _ q.size),fun n r k l => ?_⟩
  exact (q.root_code x t k l).mono (add_le_add (m.trans_le p) le_rfl) le_rfl

end Rati.Condensation.Law.Marginal

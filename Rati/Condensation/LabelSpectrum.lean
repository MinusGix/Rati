/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ActionAverages
import Rati.Condensation.ComparisonRank
import Rati.Condensation.GridProjection

/-!
# Conjugate distributions of a finite label

Use one node for each distinct probability vector, even if infinitely
many source embeddings give that vector. Exactly the nodes of total
variation one are honest probability distributions.
-/

noncomputable section
namespace Rati.Condensation.Law.Marginal.Arithmetic
open Finset Function Rati.Learning

open scoped ComplexOrder ComplexConjugate
variable {D K E : Type} [Fintype D] [Fintype E] {κ : Law D} {σ : Law E}

structure Spectrum (κ : Law D) (K : Type) where
  q : K → D → ℂ
  node : Aut → K
  value : ∀ i d, q (node i) d = act i (κ.p d)
  onto : Surjective node
  inj : Injective q

theorem Compares.spectrum (h : Compares σ κ.p.prob) :
    ∃ (K : Type) (_ : Fintype K), Nonempty (Spectrum κ K) :=
  ⟨Set.range (profile κ.p),h.finite.fintype,⟨Subtype.val,Set.rangeFactorization _,
    fun _ _ => rfl,Set.rangeFactorization_surjective,Subtype.val_injective⟩⟩

namespace Spectrum

variable (P : Spectrum κ K)

def rep (k : K) := (P.onto k).choose

@[simp] theorem node_rep (k : K) : P.node (P.rep k) = k := (P.onto k).choose_spec

theorem q_eq (k : K) (d : D) : P.q k d = act (P.rep k) (κ.p d) := by
  rw [← P.value,P.node_rep]

theorem total (k : K) : ∑ d, P.q k d = 1 := by
  simp only [q_eq,← map_sum,κ.p.sum_eq_one,map_one]

theorem nz (k : K) (d : D) : P.q k d ≠ 0 := by
  rw [q_eq,act_apply,map_ne_zero_iff _ (P.rep k).injective]
  exact_mod_cast (κ.pos d).ne'

def gain (k : K) := ∑ d, ‖P.q k d‖

theorem gain_ge (k : K) : 1 ≤ P.gain k := by
  simpa only [P.total,norm_one,gain] using norm_sum_le univ (P.q k)

abbrev Physical := {k : K // P.gain k = 1}

open Classical in
instance [Fintype K] : Fintype P.Physical :=
  inferInstanceAs (Fintype {k : K // P.gain k = 1})

def center : P.Physical := ⟨P.node ident,by
  simp only [gain,value,act_apply,ident_apply,Complex.norm_of_nonneg (κ.pos _).le,
    κ.p.sum_eq_one]⟩

theorem physical (k : P.Physical) (d : D) : (P.q k.val d).re = ‖P.q k.val d‖ := by
  have t := k.property
  unfold gain at t
  apply (Complex.re_le_norm _).eq_of_not_lt
  intro u
  have b : ∑ x, (P.q k.val x).re < ∑ x, ‖P.q k.val x‖ :=
    sum_lt_sum (fun _ _ => Complex.re_le_norm _) ⟨d,mem_univ _,u⟩
  rw [← Complex.re_sum,P.total,Complex.one_re,t] at b
  exact lt_irrefl _ b

def law (k : P.Physical) : Law D :=
  ⟨⟨fun d => ‖P.q k.val d‖,fun _ => norm_nonneg _,k.property⟩,
    fun d => norm_pos_iff.mpr (P.nz _ d)⟩

theorem inside (k : P.Physical) (d : D) : P.q k.val d = ↑((P.law k).p d) := by
  change _ = (‖P.q k.val d‖ : ℂ)
  exact Complex.ext (P.physical k d) (Complex.nonneg_iff.mp
    (Complex.re_eq_norm.mp (P.physical k d))).2.symm

def bar (k : K) := P.node (reflect (P.rep k))

@[simp] theorem q_bar (k : K) (d : D) : P.q (P.bar k) d = conj (P.q k d) := by
  rw [bar,value,reflect_apply,P.q_eq k]

@[simp] theorem bar_bar (k : K) : P.bar (P.bar k) = k :=
  P.inj (funext fun d => by rw [q_bar,q_bar,Complex.conj_conj])

theorem fixed (k : P.Physical) : P.bar k.val = k.val :=
  P.inj (funext fun d => by rw [q_bar,inside,Complex.conj_ofReal])

@[simp] theorem bar_node (i : Aut) : P.bar (P.node i) = P.node (reflect i) :=
  P.inj (funext fun d => by rw [q_bar,value,value,reflect_apply])

end Spectrum

end Rati.Condensation.Law.Marginal.Arithmetic

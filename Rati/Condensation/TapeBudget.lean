/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.TapeReader
import Rati.Condensation.ViewPenalty

/-!
# A uniform price bound across all context words

The public and private bills both have a vanishing allowance
depending only on the fraction of positions inspected.
-/

noncomputable section
namespace Rati.Condensation.Law.Marginal.Tape
open Real Set Rati.Learning

variable {E F U J : Type} [Fintype E] [Fintype F] [Fintype U]
    {w : Law F} {κ : Law U} {μ : Law E} {z : J → F → U → E} {C M : ℝ}
    {n r : ℕ} {s : Finset (Fin n)} {f : (Fin n → E) → ℝ} {j : Fin n → J}
    {d : J → F → U → E → ℝ}
    {v e : Draw (LabelRow F U n)} {η m R : ℝ} {b : (Fin n → F) → ℝ}
    {Q X : Type} {q : J → F → U → Q} {D : ℝ}

def fee (M N L : ℕ) (D C η : ℝ) :=
  max (D * √(modulus η) + (linearCost M N C + 2 + log M) * modulus η)
    (((L : ℝ)+3) * modulus η + 2 * η * log N)

theorem low_fee (M N L : ℕ) (D C : ℝ) {ε : ℝ} (o : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1/2 ∧ ∀ t ∈ Ioc (0:ℝ) δ, fee M N L D C t ≤ ε := by
  have h : Continuous (fee M N L D C) := by unfold fee; fun_prop
  obtain ⟨u,b,g⟩ := Metric.continuousAt_iff.mp (h.continuousAt (x := 0)) ε o
  refine ⟨min (u/2) (1/2),lt_min (half_pos b) (by norm_num),min_le_right _ _,fun t l => ?_⟩
  have y : dist t 0 < u := by
    rw [Real.dist_eq,sub_zero,abs_of_pos l.1]
    exact (l.2.trans (min_le_left _ _)).trans_lt (half_lt_self b)
  have v := g y
  have p : fee M N L D C 0 = 0 := by simp [fee]
  rw [Real.dist_eq,p,sub_zero] at v
  exact (le_abs_self _).trans v.le

theorem public_bound {M N L : ℕ} {I D : ℝ} (s : Scale n r η) (c : 1 ≤ C) (a : 0 ≤ I)
    (m : 0 < M) (t : 0 < N) (b : 0 < D) :
    tableCost M N r n C η (2 * exp (I + n * D * √(modulus η))) + listCost M n r +
      η * log ((M : ℝ) ^ n + 1) ≤ I + n * fee M N L D C η := by
  have e := zero_lt_one.trans_le s.one_n
  have k : 0 ≤ log 2 := log_nonneg (by norm_num)
  have h := s.capped_le m t (div_nonneg a e.le) c
    (add_nonneg k (show 0 ≤ n * D * √(modulus η) by positivity))
  rw [mul_div_cancel₀ _ e.ne',add_left_comm,exp_add,exp_log zero_lt_two] at h
  refine le_trans ?_ (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (le_max_left _ _) e.le))
  linarith only [h,s.log_two,s.reserve_le m,list_nonneg M n r]

structure Budget (w : Law F) (κ : Law U) (μ : Law E) (z : J → F → U → E)
    (q : J → F → U → Q) (j : Fin n → J) (r : ℕ) (ε : ℝ) (v : Draw (LabelRow F U n)) :
    Prop where
  matched : Matched w (fun _ => κ) r v
  exact : Exact μ z j v
  cost : v.cost ≤ (∑ i, rate w κ μ z q (j i)) + n * ε
  read : ∀ {X : Type} (x : J → E → X), v.eval (reader z j x) ≤
    (∑ i, privateRate w κ z q x (j i)) + n * ε

theorem budget [Finite J] (a : Source w κ μ z) (h : ∀ i, Connected (z i)) (q : J → F → U → Q) :
    ∃ D C, 0 < D ∧ 1 ≤ C ∧ ∀ {n r : ℕ} {η : ℝ}, Scale n r η → ∀ j : Fin n → J,
      ∃ v, Budget w κ μ z q j r
        (fee (Fintype.card F) (Fintype.card E) (Fintype.card U) D C η) v := by
  obtain ⟨C,c,d,p⟩ := probes w κ μ h
  obtain ⟨D,u,t⟩ := trim w κ μ z q
  refine ⟨D,C,u,c,?_⟩
  intro n r η s j
  obtain ⟨b,v,y⟩ := t s j
  have m' : (1 - η)^2 ∈ Ioo (0 : ℝ) 1 := by
    have l : 1 - η ∈ Ioo (0 : ℝ) 1 := ⟨by linarith only [s.mem.2],sub_lt_self _ s.mem.1⟩
    exact ⟨pow_pos l.1 _,pow_lt_one₀ l.1.le l.2 (by decide)⟩
  have k : 1 - (1 - η)^2 ≤ 2 * η := by nlinarith only [sq_nonneg η]
  obtain ⟨v,e,l,f,g,o,z'⟩ := y.build a p c (by positivity) s.mem m' k
  refine ⟨_,g,o,z'.trans (public_bound s c (Finset.sum_nonneg fun _ _ => rate_nonneg _ _ _ _ _ _)
    (Fintype.card_pos_iff.mpr w.nonempty) (Fintype.card_pos_iff.mpr μ.nonempty) u),?_⟩
  intro X x
  refine (reader_mix l s.positive f z x m' k).trans (le_trans ?_
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left (le_max_right _ _) (Nat.cast_nonneg _))))
  linarith only [s.list_le (Fintype.card U)]

theorem cheap [Finite J] (a : Source w κ μ z) (h : ∀ i, Connected (z i))
    (q : J → F → U → Q) {ε : ℝ} (u : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ n r : ℕ, 1 ≤ r → (r : ℝ) ≤ δ * n →
      ∀ j : Fin n → J, ∃ v, Budget w κ μ z q j r ε v := by
  obtain ⟨D,C,_,_,f⟩ := budget a h q
  obtain ⟨δ,b,t,y⟩ := low_fee (Fintype.card F) (Fintype.card E) (Fintype.card U) D C u
  refine ⟨δ,b,fun n r l k j => ?_⟩
  have m : (1:ℝ) ≤ r := by exact_mod_cast l
  have o : 0 < (n:ℝ) := pos_of_mul_pos_right (by linarith only [m,k] : 0 < δ * n) b.le
  have g : (r:ℝ) / n ∈ Ioc (0:ℝ) δ := ⟨by positivity,(div_le_iff₀ o).mpr k⟩
  have s : Scale n r (r / (n:ℝ)) := ⟨l,⟨g.1,g.2.trans t⟩,mul_div_cancel₀ _ o.ne'⟩
  obtain ⟨v,p⟩ := f s j
  have z' := mul_le_mul_of_nonneg_left (y _ g) o.le
  exact ⟨v,p.matched,p.exact,p.cost.trans (add_le_add le_rfl z'),
    fun x => (p.read x).trans (add_le_add le_rfl z')⟩

end Rati.Condensation.Law.Marginal.Tape

/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityLatentTransfer
import Rati.Condensation.SubsetAverage

/-!
# A lower bound for hiding any fixed amount of one-letter information

When the average support defect stays positive, local independence
through order r costs at least a constant times r log(en/r).
No public decoder or prescribed channel is needed.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Words.Latent
open Real Set TwoReader Masks Rati.Learning Law Law.Local Words.Order Rigidity

open Relative

variable (p : Noise) {F S T U Y : Type} [Fintype F] {ν : Law F}
    {n r : ℕ} {z : F → Fin n → State} {s : F → S} {t : F → T}
    {x : F → State} {A : Finset (Fin n)} {i : Fin n} {C ε δ : ℝ}
    {B : Finset (Fin n)} {b : F → Fin n → Bool} {τ : ℝ}
    {L M u : ℝ}

open Marginal

theorem translate (a : Independent ν z s r) (j : 2 ≤ r) (l : r ≤ n)
    (b : τ * n ≤ total p ν z s) :
    τ * r ≤ whole p ν z s Finset.univ := by
  have v : 0 < n := by omega
  let _ : NeZero n := ⟨v.ne'⟩
  obtain ⟨A,_,e⟩ := Finset.exists_subset_card_eq (s := Finset.univ (α := Fin n))
    (show r ≤ _ by simpa using l)
  have k : A.card * total p ν z s ≤ n * whole p ν z s Finset.univ :=
    translate_bound _ A fun T d =>
      (whole_add p a (d.trans e).le).symm.trans_le (whole_le p T)
  rw [e] at k
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr v : (0 : ℝ) < n)
  linarith only [k,mul_le_mul_of_nonneg_left b (Nat.cast_nonneg r)]

private theorem charges {m N R V D H A M L τ δ B w ε : ℝ}
    (v : m ∈ Ioc (0 : ℝ) 1) (u : 0 ≤ N)
    (a : 0 < M) (c : 0 < L) (k : 0 < τ) (d : 0 < δ) (b : 0 < B) (g : 0 < w)
    (j : δ * A ≤ D) (f : 0 ≤ A) (e : w * H ≤ 2 * D) (r : 8 * τ * R ≤ D)
    (l : L * ε ≤ τ) (q : 8 * τ * N ≤ N * (4 * τ) + A * M + L * V)
    (y : m * V ≤ m * (N * ε) + (4 * H + B * R)) :
    3 * τ * (N * m) ≤ (M / δ + 8 * L / w + L * B / (8 * τ)) * D := by
  have s : m * (A * M) ≤ M / δ * D := by
    refine (mul_le_of_le_one_left (mul_nonneg f a.le) v.2).trans ?_
    rw [div_mul_eq_mul_div,le_div_iff₀ d]
    linarith only [mul_le_mul_of_nonneg_left j a.le]
  have t : 4 * L * H ≤ 8 * L / w * D := by
    rw [div_mul_eq_mul_div,le_div_iff₀ g]
    linarith only [mul_le_mul_of_nonneg_left e c.le]
  have x : L * B * R ≤ L * B / (8 * τ) * D := by
    rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity : 0 < 8 * τ)]
    linarith only [mul_le_mul_of_nonneg_left r (mul_pos c b).le]
  linarith only [s,t,x,mul_le_mul_of_nonneg_left q v.1.le,
    mul_le_mul_of_nonneg_left y c.le,mul_le_mul_of_nonneg_left l (mul_nonneg u v.1.le)]

theorem hidden_cost (k : 0 < τ) :
    ∃ c : ℝ, 0 < c ∧ ∀ {n r : ℕ}, 2 ≤ r → r ≤ n → ∀ {F S : Type} [Fintype F]
      {ν : Law F} {z : F → Fin n → State} {s : F → S}, Independent ν z s r →
      8 * τ * n ≤ total p ν z s →
      c * (n * modulus (r / (n : ℝ))) ≤ whole p ν z s Finset.univ := by
  obtain ⟨M,y,h⟩ := single_bound p
  obtain ⟨L,x,d⟩ := transfer p k
  obtain ⟨δ,v,g⟩ := supplement p k
  let ε := min (τ / L) 1
  have j : ε ∈ Ioc (0 : ℝ) 1 := ⟨lt_min (div_pos k x) one_pos,min_le_right _ _⟩
  have q := tiltFee_pos j
  have w := coeff_pos p
  let C := M / δ + 8 * L / (2 * price p - 1) + L * tiltFee ε / (8 * τ)
  have c : 0 < C := by unfold C; positivity
  refine ⟨3 * τ / C,by positivity,fun {n r} l u {F S} _ {ν z s} a b => ?_⟩
  obtain ⟨A,B,_,t,m,z',f⟩ := g ν z s
  have e : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have i : (r : ℝ) / n ∈ Ioc (0 : ℝ) 1 :=
    ⟨div_pos (Nat.cast_pos.mpr (by omega)) e,(div_le_one e).mpr (Nat.cast_le.mpr u)⟩
  let T := atSet (votes p ν z s A) B
  have r' := a.variation T i (mul_div_cancel₀ _ e.ne') l j
  have p' := total_bound p d (t := T) (M := M) (fun _ => h _ _ _) k f
  rw [div_mul_eq_mul_div,div_le_iff₀' c]
  exact charges (modulus_mem i) (Nat.cast_nonneg n) y x k v q w t (Nat.cast_nonneg _)
    z' (translate p a l u b) ((le_div_iff₀' x).mp (min_le_left _ _)) (b.trans p') r'

end Rati.Condensation.NoisyParity.Words.Latent

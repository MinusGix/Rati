/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.SignalRate
import Rati.Condensation.Attainable

/-!
# Explicit finite-length realization of the whole public experiment

One code achieves the forward tolerance exactly and provides a
square-root reverse error at logarithmic extra entropy.
-/

noncomputable section
namespace Rati.Condensation.TwoReader.Experiment
open Real Set Rati.Learning Law

variable {E F B X D : Type} [Fintype E] [Fintype F] [Fintype D]
    {μ : Law E} {ν : Law F} {x : Bool → E → X} {K : Channel E D ℝ}
    {p : F → E} {v a δ : ℝ} (n : ℕ) [NeZero n]

theorem realize (h : ν.Push μ p) (q : F → B) (t : F → D)
    (l : Function.FactorsThrough t q) :
    ∃ (L S : Type) (_ : Fintype L) (_ : Fintype S) (σ : Law L)
        (y : L → Fin n → E) (s : L → S) (g : σ.Push (μ.iid n) y),
      objective σ (fun i => words n x i ∘ y) s ≤ n * price x h q +
        totalCost (Fintype.card F) (Fintype.card E) n n (Fintype.card E) ∧
      (g.withIndex s).BlackwellDominates (h.observe t) ∧
      (h.observe t).SimulatesKL (g.withIndex s) μ.p
        (leakage (Fintype.card E) (Fintype.card D) / n) := by
  have e := precision_mem n
  obtain ⟨L,S,i,j,σ,w,s,c⟩ := ν.signal_cover p q t _ l (letters_symmetric E n) e
  have f := signal_rate x h c
  rw [Fintype.card_fin] at f
  obtain ⟨out,back⟩ := c.observe h (Ioo_subset_Icc_self e)
  have a := Fintype.card_pos_iff.mpr μ.nonempty
  exact ⟨_,_,i,j,σ,_,s,c.push h,f,out,
    back.mono (div_le_div_of_nonneg_right (extra_le _ _ _ a) (Nat.cast_nonneg _))⟩

/-- The complete observation (public message and independent uniform
position), with the cost charged to an actual code. -/
def Published (μ : Law E) (x : Bool → E → X) (k : ℕ) [NeZero k] (v : ℝ)
    {S : Type} [Fintype S] (M : Channel E (S × Fin k) ℝ) : Prop :=
  ∃ (F : Type) (_ : Fintype F) (ν : Law F) (z : F → Fin k → E) (s : F → S)
      (h : ν.Push (μ.iid k) z),
    objective ν (fun i => words k x i ∘ z) s ≤ k * v ∧ h.withIndex s = M

theorem Published.mono {S : Type} [Fintype S] {M : Channel E (S × Fin n) ℝ}
    (h : Published μ x n v M) (e : v ≤ a) : Published μ x n a M := by
  obtain ⟨_,i,ν,z,s,g,c,rfl⟩ := h
  exact ⟨_,i,ν,z,s,g,c.trans (mul_le_mul_of_nonneg_left e (Nat.cast_nonneg _)),rfl⟩

variable [Nonempty D]

theorem Dominated.published (r : Dominated μ x K v) :
    ∃ (S : Type) (_ : Fintype S) (M : Channel E (S × Fin n) ℝ),
      Published μ x n (v + penalty (Fintype.card E) (Fintype.card D) n / n) M ∧
      M.BlackwellDominates K ∧
      K.SimulatesKL M μ.p (leakage (Fintype.card E) (Fintype.card D) / n) := by
  obtain ⟨A,i,ρ,p,q,h,f,l,c,rfl⟩ := r.small
  obtain ⟨L,S,u,w,σ,y,s,g,price',out,back⟩ := realize (x := x) n h q (f ∘ q)
    (fun _ _ t => congrArg f t)
  refine ⟨_,w,_,⟨_,u,σ,y,s,g,price'.trans ?_,rfl⟩,out,back⟩
  rw [mul_add,mul_div_cancel₀ _ (Nat.cast_pos.mpr (NeZero.pos n) : 0 < (n:ℝ)).ne']
  exact add_le_add (mul_le_mul_of_nonneg_left c (Nat.cast_nonneg n)) (totalCost_mono l le_rfl)

theorem Dominated.finite (r : Dominated μ x K v) (d : 0 ≤ δ)
    (b : ∀ i, leakage (Fintype.card E) (Fintype.card D) ≤ n * (2 * μ.p i * δ ^ 2)) :
    Code μ x K n (v + penalty (Fintype.card E) (Fintype.card D) n / n) 0 δ := by
  obtain ⟨_,w,_,⟨_,u,σ,y,s,g,c,rfl⟩,out,back⟩ := r.published n
  exact ⟨_,_,u,w,σ,y,s,g,c,Channel.simulates_zero.mpr out,back.uniform μ.pos d
    (fun i => (div_le_iff₀' (Nat.cast_pos.mpr (NeZero.pos n))).mpr (b i))⟩

/-- The block length is arbitrary, including one. Both errors are
uniform over hidden states and use the same public message. -/
theorem Region.finite (r : Region μ x K v a) (d : 0 ≤ δ)
    (b : ∀ i, leakage (Fintype.card E) (Fintype.card D) ≤ n * (2 * μ.p i * δ ^ 2)) :
    Code μ x K n (v + penalty (Fintype.card E) (Fintype.card D) n / n) a (a + δ) := by
  obtain ⟨_,r',f,g⟩ := r.via
  obtain ⟨A,S,l,m,ρ,y,s,k,cost,out,back⟩ := r'.finite n d b
  exact ⟨A,S,l,m,ρ,y,s,k,cost,by simpa only [zero_add] using out.trans f,g.trans back⟩

end Rati.Condensation.TwoReader.Experiment

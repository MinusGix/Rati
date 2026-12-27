/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.GroupPrice

/-!
# Approximating a target experiment with the entire public observation
-/

noncomputable section
namespace Rati.Condensation.TwoReader.Experiment
open Real Set Rati.Learning Law

open Filter

variable {E X D : Type} [Fintype E] [Fintype D]
    (μ : Law E) (x : Bool → E → X) (K : Channel E D ℝ)

/-- The public observation comprises the whole shared slot and
the indicated position. Raw private slots suffice, by the two-reader
normal form. The three bounds are price, error going to the target
and error coming back from it. -/
def Code (k : ℕ) [NeZero k] (v a b : ℝ) : Prop :=
  ∃ (F S : Type) (_ : Fintype F) (_ : Fintype S) (ν : Law F)
      (z : F → Fin k → E) (s : F → S) (h : ν.Push (μ.iid k) z),
    objective ν (fun i => words k x i ∘ z) s ≤ k * v ∧
    (h.withIndex s).Simulates K a ∧ K.Simulates (h.withIndex s) b

/-- The observation and the target can simulate each other
arbitrarily well at every sufficiently large length. -/
def Attainable (v : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ k : ℕ in atTop, ∀ [NeZero k], Code μ x K k (v+ε) ε ε

/-- A single-draw experiment at the budget can generate the target. -/
def Dominated (v : ℝ) : Prop :=
  ∃ (F B : Type) (_ : Fintype F) (_ : Fintype B) (ν : Law F)
      (p : F → E) (q : F → B) (h : ν.Push μ p),
    price x h q ≤ v ∧ (h.observe q).BlackwellDominates K

variable {μ x K} {v a b ε : ℝ} {k : ℕ} [NeZero k]

theorem Code.mono {w c d : ℝ} (r : Code μ x K k v a b) (l : v ≤ w) (u : a ≤ c) (t : b ≤ d) :
    Code μ x K k w c d := by
  obtain ⟨F,S,i,j,ν,z,s,h,f,⟨G,g⟩,⟨H,e⟩⟩ := r
  exact ⟨F,S,i,j,ν,z,s,h,f.trans (mul_le_mul_of_nonneg_left l (Nat.cast_nonneg _)),
    ⟨G,fun y => (g y).trans u⟩,⟨H,fun y => (e y).trans t⟩⟩

theorem Dominated.nonneg (r : Dominated μ x K v) : 0 ≤ v := by
  obtain ⟨_,_,_,_,_,_,q,h,f,_⟩ := r
  exact (price_nonneg x h q).trans f

theorem histogram_small (μ : Law E) (e : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, ∀ i, Fintype.card E * log (m + 1 : ℝ) ≤ m * (2 * μ.p i * ε ^ 2) := by
  apply eventually_all.mpr
  intro i
  have p : 0 < μ.p i * ε ^ 2 := mul_pos (μ.pos _) (sq_pos_of_pos e)
  filter_upwards [overhead_small (Fintype.card E) (k := 1) one_pos p,
    tendsto_natCast_atTop_atTop.eventually
      (eventually_ge_atTop (-(Cover.overhead 1) / (μ.p i * ε ^ 2)))] with m u d
  simp only [Law.overhead,one_pow] at u
  linarith only [u,(div_le_iff₀ p).mp d]

theorem simulation_small (μ : Law E) (N M : ℕ) (hm : 0 < M) (e : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, ∀ i, overhead N M k ≤ k * (2 * μ.p i * ε ^ 2) := by
  apply eventually_all.mpr
  intro i
  filter_upwards [overhead_small N hm (mul_pos (mul_pos zero_lt_two (μ.pos i))
    (sq_pos_of_pos e))] with k u
  rw [mul_comm]
  exact u.le

/-- First draw enough candidates to hide the chosen one. Next
reuse the choice long enough to amortize its entropy. Finally
apply the ordinary finite cover to many such groups. -/
theorem Dominated.multiples (r : Dominated μ x K v) (e : 0 < ε) :
    ∃ l : ℕ, 0 < l ∧ ∀ᶠ n : ℕ in atTop, ∀ [NeZero n] [NeZero (n * l)],
      Code μ x K (n * l) (v + ε) 0 ε := by
  obtain ⟨F,B,f,b,ν,p,q,h,budget,G,rfl⟩ := r
  have t := half_pos e
  obtain ⟨m,hm,c⟩ := ((eventually_gt_atTop 0).and (histogram_small μ t)).exists
  have : NeZero m := ⟨hm.ne'⟩
  obtain ⟨L,A,l₀,a,ρ,y,s,w,g,i,j⟩ := h.hidden_simulation q G t.le c
  let τ := position m
  obtain ⟨l,hl,lg⟩ := ((eventually_gt_atTop 0).and
    (tendsto_natCast_atTop_atTop.eventually
      (eventually_ge_atTop (2 * τ.H id / (ε / 2))))).exists
  have : NeZero l := ⟨hl.ne'⟩
  let N := Fintype.card ((Fin l → L) × Fin m)
  let M := Fintype.card (Fin l → A)
  have : Nonempty A := ρ.nonempty.map s
  have hm' : 0 < M := Fintype.card_pos
  refine ⟨l,hl,?_⟩
  filter_upwards [simulation_small μ N M hm' t,
    overhead_small N hm' (mul_pos (Nat.cast_pos.mpr hl) t)] with n small cost hn nn
  obtain ⟨d,hc⟩ := ((ρ.iid l).prod τ).letter_cover (Group.state y l)
    (Group.signals (J := Fin m) s l) n
  have u := grouped_push τ w n l
  obtain ⟨out,back⟩ := hc.grouped_comparison (Group.projects τ s ρ y l)
    (ρ.sample_push (fun i a => y a i) w) u t.le small
  refine ⟨_,_,inferInstance,inferInstance,_,_,d,u,?_,Channel.simulates_zero.mpr (out.trans i),?_⟩
  · refine (grouped_bound x h q τ w s g hc).trans ?_
    change (n * l : ℕ) * price x h q + (overhead N M n + 2 * (n * τ.H id)) ≤ _
    rw [Nat.cast_mul]
    have left := mul_le_mul_of_nonneg_left ((div_le_iff₀ t).mp lg) (Nat.cast_nonneg n)
    have right := mul_le_mul_of_nonneg_left budget (mul_nonneg (Nat.cast_nonneg n)
      (Nat.cast_nonneg l))
    linarith only [left,right,cost]
  have r₀ := j.trans back
  rw [add_halves] at r₀
  exact r₀

end Rati.Condensation.TwoReader.Experiment

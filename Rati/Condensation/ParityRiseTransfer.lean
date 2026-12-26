/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityRiseExtension
import Rati.Condensation.ParityOnset
import Rati.Condensation.ParityPeakError

/-!
# A saving persists as noise rises near the crossing

Every finite extension with a sufficiently frequent label can be
carried forward without changing the encoder. Its excess grows by
at most nineteen twentieths of the rise in the gate budget.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Rise
open Real Set Rati.Learning TwoReader Priority Rati.Condensation.Bracket

variable {E U V S : Type} [Fintype E] [Fintype U] [Fintype V]
  {n m : Noise} {ρ : Law E} {μ : Law U} {ν : Law V} {proj : E → World U V} {s : E → S}

theorem Window.growth (h : Window m) (up : n.p ≤ m.p) :
    1.656 * (m.p - n.p) ≤ binEntropy m.p - binEntropy n.p := by
  apply PeakError.slope n.pos up (by linarith only [h.2])
  have e : Holds ⟨1.656,1.656⟩ ((1.656 : ℚ) : ℝ) := ⟨le_rfl,le_rfl⟩
  have l := e.lt (ln_spec (show (0 : ℚ) < 5.24 by decide +kernel)) (by decide +kernel)
  norm_num at l ⊢
  exact l.le.trans (log_le_log (by norm_num) ((le_div_iff₀ m.pos).mpr (by linarith only [h.2])))

/-- Every singleton must spend more than 0.08 nats on agreements.
Either reader can be given the independent seed for the proof. -/
theorem both [Finite S] (h : Window n) (push : ρ.Push (law n μ ν) proj)
    (cheap : objective ρ (fun i => obs i ∘ proj) s ≤ n.target) (heavy : Heavy n ρ s)
    (i : Bool) : 0.08 < onAgreements ρ proj (ρ.charge s (obs i ∘ proj)) := by
  cases i
  case true => exact second h push cheap heavy
  have back := push.comp (swap_push n μ ν)
  have flip (i : Bool) :
      ρ.given s (obs i ∘ (Prod.swap ∘ proj)) = ρ.given s (obs (!i) ∘ proj) := by
    rw [Law.given,Law.given]
    apply congrArg₂ (· - ·) <;> apply ρ.H_congr <;> cases i <;> simp [obs]
  have le : objective ρ (fun i => obs i ∘ (Prod.swap ∘ proj)) s ≤ n.target := by
    rw [objective,info_reports push] at cheap
    rw [objective,info_reports back,flip,flip,Bool.not_true,Bool.not_false,
      max_comm (ρ.given s (obs true ∘ proj)),add_right_comm _ (ρ.given s (obs true ∘ proj))]
    exact cheap
  apply (second h back le heavy).trans_eq
  apply Finset.sum_congr rfl
  intro w _
  have e : ρ.charge s (obs true ∘ (Prod.swap ∘ proj)) w =
      ρ.charge s (obs false ∘ proj) w :=
    pull ρ.push_id (x := obs false ∘ proj) (y := obs true ∘ (Prod.swap ∘ proj))
      (by simp [obs]) s w
  simp [e,same,eq_comm]

private theorem finite_move [Finite S] (h : Window n) (g : Window m) (up : n.p ≤ m.p)
    (push : ρ.Push (law n μ ν) proj)
    (cheap : objective ρ (fun i => obs i ∘ proj) s ≤ n.target) (heavy : Heavy n ρ s) :
    objective (move push m) (fun i => obs i ∘ proj) s ≤
      objective ρ (fun i => obs i ∘ proj) s + 19 / 40 * (binEntropy m.p - binEntropy n.p) := by
  let t := objective ρ (fun i => obs i ∘ proj) s
  have hi : objective ρ (fun i => obs i ∘ proj) s ≤ 0.22 :=
    cheap.trans (h.budget.trans_le (by linarith only [h.entropy.2]))
  have upper : objective ρ (fun i => obs i ∘ proj) s ≤ t := le_rfl
  rw [objective,max_le_iff,max_le_iff,info_reports push] at upper hi
  have a := given_bound push up h.1 hi.1.1 (both h push cheap heavy false).le
  have b := given_bound push up h.1 hi.1.2 (both h push cheap heavy true).le
  have c := entropy_bound push up h.2 (h.concentration push cheap heavy).2
  change objective _ _ _ ≤ t + _
  rw [objective,info_reports (move_push push m),max_le_iff,max_le_iff]
  exact ⟨⟨by linarith only [up,g.growth up,a,upper.1.1],
    by linarith only [up,g.growth up,b,upper.1.2]⟩,
    by linarith only [up,g.growth up,a,b,c,upper.2]⟩

/-- Without changing a single map, pay at most 19/20 of the rise
in the gate budget. At a tie the frequent-label condition matters. -/
theorem transfer (h : Window n) (g : Window m) (up : n.p ≤ m.p)
    (push : ρ.Push (law n μ ν) proj)
    (cheap : objective ρ (fun i => obs i ∘ proj) s ≤ n.target) (heavy : Heavy n ρ s) :
    objective (move push m) (fun i => obs i ∘ proj) s ≤
      objective ρ (fun i => obs i ∘ proj) s + 19 / 20 * (m.target - n.target) := by
  let r := Set.rangeFactorization s
  have part (a b : E) : s a = s b ↔ r a = r b := by simp [r,Set.rangeFactorization]
  have eq (σ : Law E) :
      objective σ (fun i => obs i ∘ proj) s = objective σ (fun i => obs i ∘ proj) r := by
    have c {X : Type} (f : E → X) : σ.given s f = σ.given r f :=
      congrArg (· - σ.H f) (σ.H_congr (by simp [part]))
    rw [objective,objective,c,c,σ.H_congr part]
  have hr : Heavy n ρ r := by
    obtain ⟨w,e⟩ := heavy
    refine ⟨w,e.trans_eq (Finset.sum_congr rfl ?_)⟩
    intro i _
    split_ifs <;> grind
  rw [eq] at cheap
  rw [eq,eq,h.budget,g.budget]
  exact (finite_move h g up push cheap hr).trans_eq (by ring)

end Rati.Condensation.NoisyParity.Masks.Rise

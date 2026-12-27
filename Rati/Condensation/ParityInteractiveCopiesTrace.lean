/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityInteractiveCopiesStep
import Rati.Condensation.ParityInteractivePathRules

/-!
# The price and event obstruction at every public depth
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Interactive.Copies
open Real Set Priority Priority.Diagonal TwoReader

open Parallel

variable {U V S : Type} [Fintype U] [Fintype V] [Finite S]
  {μ : Law U} {ν : Law V} {n : Noise} {t x y : ℝ} {s : World U V → S} {d : ℕ}

theorem retains (agree : AgreeBelowHalf μ ν)
    (cheap : Axis.cost n (Axis.ofMask μ) (Axis.ofMask ν) s ≤ t)
    (budget : t ≤ value n) (bad : value n ≤ t → ¬ Events n μ ν) :
    Keeps (Axis.ofMask μ) (Axis.ofMask ν) s
      (fun x y => Live n μ t x ∧ Live n ν t y) := by
  have sw := (Axis.cost_swap _ _ _ _).trans_le cheap
  have b : value n ≤ t → ¬ Events n ν μ := fun e h => bad e h.swap
  constructor
  · exact fun a => ⟨a.1.unit,a.2.unit⟩
  · intro u v _ a T _ f _ _ read
    apply read.popular n a.2.unit
    have k := full a.2.1 (a.2.early b)
    rw [bit_reply] at k
    exact (sw.trans budget).trans_lt k
  intro u v w _ a _ h _ read
  exact ⟨advance agree.swap sw budget b a.2 h read,a.2⟩

/-- A silent rectangle at this price needs both widths to be exact.
This last step uses only strict monotonicity of residual dependence. -/
theorem finish (l : Live n μ t x) (r : Live n ν t y) (budget : t ≤ value n)
    (cost : joint n.p x y ≤ t) : value n ≤ t ∧ Events n μ ν := by
  have b := (unit n).2
  have k := (rate_mem n).2.trans (by norm_num : (1:ℝ) / 2 < 1)
  have tight := (below_joint n).trans (joint_anti n l.1 b r.1 b)
  have eq := (cost.trans budget).trans (below_joint n)
  have e : x = rate n := l.1.eq_or_lt.resolve_right fun h =>
    eq.not_gt ((joint_strict_left n k (l.1.trans b) b h).trans_le
      (joint_anti n le_rfl (l.1.trans b) r.1 b))
  have f : y = rate n := r.1.eq_or_lt.resolve_right fun h =>
    eq.not_gt ((joint_strict_right n k (r.1.trans b) b h).trans_le
      (joint_anti n l.1 b le_rfl (r.1.trans b)))
  exact ⟨tight.trans cost,.inr ⟨(l.2 e).2,(r.2 f).2⟩⟩

/-- If the two masks cannot supply distinct small probabilities,
every finite conversation pays at least the binary-copy price.
Even a tie is impossible without the requisite events. -/
theorem converse (agree : AgreeBelowHalf μ ν) (sent : Transcript d s)
    (cheap : Axis.cost n (Axis.ofMask μ) (Axis.ofMask ν) s ≤ t)
    (budget : t ≤ value n) : value n ≤ t ∧ Events n μ ν := by
  by_contra no
  have bad : value n ≤ t → ¬ Events n μ ν := fun a b => no ⟨a,b⟩
  have l := retains agree cheap budget bad
  have r := retains agree.swap ((Axis.cost_swap _ _ _ _).trans_le cheap)
    budget (fun a b => bad a b.swap)
  have sw : flip (fun x y => Live n μ t x ∧ Live n ν t y) =
      fun y x => Live n ν t y ∧ Live n μ t x :=
    funext fun _ => funext fun _ => propext and_comm
  have a := (rate_mem n).1
  obtain ⟨u,v,z,c,_,i,j⟩ := reaches ⟨live_of_lt a,live_of_lt a⟩ l
    (by rw [sw]; exact r) sent (fun _ _ e => e)
  exact no (finish i j budget ((final_bound _ _ n i.unit j.unit c).trans cheap))

end Rati.Condensation.NoisyParity.Masks.Interactive.Copies

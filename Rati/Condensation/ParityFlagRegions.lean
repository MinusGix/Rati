/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityFlagPrism
import Rati.Condensation.ParityGainWindow

/-!
# Joining the certified boxes

The boxes cover two flag probabilities and a noise interval.
A frequent label at the pin budget has small enough exceptional
mass that each flag is confined to the first half of the unit interval.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Weak.FlagBound
open Real Set Rati.Learning

open Priority RareEvent Cells

variable {p q t θ a b u v w x y : ℝ} {n : Noise} {score : Noise → ℝ}

theorem Region.flip (h : Region p q θ x y u v score) : Region p q θ u v x y score :=
  fun n hn l hl r hr => (h n hn r hr l hl).flip

theorem Region.join_left (left : Region p q θ x w u v score) (right : Region p q θ w y u v score) :
    Region p q θ x y u v score := by
  intro n hn a ha
  rcases le_total a w with lo|hi
  · exact left n hn a ⟨ha.1,lo⟩
  exact right n hn a ⟨hi,ha.2⟩

theorem Region.join_right (left : Region p q θ x y u w score) (right : Region p q θ x y w v score) :
    Region p q θ x y u v score := (left.flip.join_left right.flip).flip

theorem Region.join_square (ll : Region p q θ x w x w score) (rl : Region p q θ w y x w score)
    (rr : Region p q θ w y w y score) : Region p q θ x y x y score :=
  (ll.join_right rl.flip).join_left (rl.join_right rr)

theorem Region.join_noise (left : Region p w θ x y u v score) (right : Region w q θ x y u v score) :
    Region p q θ x y u v score := by
  intro n hn
  rcases le_total n.p w with lo|hi
  · exact left n ⟨hn.1,lo⟩
  exact right n ⟨hi,hn.2⟩

theorem low_band_of_le (hs : ∀ n, score n ≤ binEntropy n.p / 2)
    (e : 0 < q) (f : q < 1) (le : p ≤ q)
    (upper : binEntropy q ≤ 2 * t)
    (slope : a ≤ log (1 - q) - log q) (floor : b ≤ log 2) :
    Band p q (t + a * (p - q) / 2) t (b - 3 * (t + a * (p - q) / 2)) (b - 3 * t) score := by
  intro m l r h eq
  have n : m.p ≤ q := by linarith only [eq,h.same q,mul_le_mul_of_nonneg_left le h.fst]
  have pos : 0 < 1 - m.p := by linarith [m.small]
  have qpos := sub_pos.mpr f
  have c := sub_le_mul_log_div m.pos.le e.le (fun _ => e.ne')
  have d := sub_le_mul_log_div pos.le qpos.le (fun _ => qpos.ne')
  rw [log_div m.pos.ne' e.ne'] at c
  rw [log_div pos.ne' qpos.ne'] at d
  have cap : binEntropy m.p ≤ 2 * t + a * (m.p - q) := by
    have z := mul_le_mul_of_nonpos_right slope (sub_nonpos.mpr n)
    simp only [binEntropy_eq_negMulLog_add_negMulLog_one_sub,negMulLog] at upper ⊢
    linarith only [c,d,upper,z]
  unfold information
  constructor <;> linarith only [cap,hs m,floor,h.same b,h.same t,h.same (a * q),
    congrArg (a * ·) eq]

theorem low_band (e : 0 < q) (f : q < 1) (le : p ≤ q)
    (upper : binEntropy q ≤ 2 * t)
    (slope : a ≤ log (1 - q) - log q) (floor : b ≤ log 2) :
    Band p q (t + a * (p - q) / 2) t (b - 3 * (t + a * (p - q) / 2)) (b - 3 * t) :=
  low_band_of_le (fun m => (pinScore_budget m).2) e f le upper slope floor

variable {I J S : Type} [Fintype I] [Fintype J]

theorem width_bound_of_le (E : RareEvent n I J) (half : 1 / 2 ≤ θ)
    (small : E.mass ≤ 0.31) (cheap : E.singleton ≤ 0.22) :
    width E θ ∈ Icc (0 : ℝ) (1 / 2) := by
  have h (i) : 1.3 * (mark E θ i - E.freq i) ≤ binEntropy (E.freq i) := by
    obtain ⟨lo,hi⟩ := E.freq_mem i
    unfold mark
    split
    · have c := binary_chord (sub_nonneg.mpr hi) (by linarith : 1 - E.freq i ≤ 1 / 2)
      rw [binEntropy_one_sub] at c
      linarith only [c,mul_le_mul_of_nonneg_left ln_two.1 (sub_nonneg.mpr hi),hi]
    linarith only [binEntropy_nonneg lo hi,lo]
  have v := E.x.marginal.p.expect_mono h
  rw [ProbDist.expect_const_mul,ProbDist.expect_sub,E.mean_freq] at v
  change 1.3 * (width E θ - E.mass) ≤ E.singleton at v
  exact ⟨width_nonneg E θ,by linarith only [v,small,cheap]⟩

theorem width_bound (E : RareEvent n I J) (half : 1 / 2 ≤ θ)
    (small : E.mass ≤ 0.31) (cheap : E.singleton ≤ pinScore n) :
    width E θ ∈ Icc (0 : ℝ) (1 / 2) :=
  width_bound_of_le E half small (by linarith only [cheap,GainWindow.peak n])

theorem Region.exclude [Finite S] (box : Region p q θ 0 (1 / 2) 0 (1 / 2))
    (hn : n.p ∈ Icc p q) (hi : n.p ≤ 0.30) (ht : θ ∈ Icc (1 / 2 : ℝ) (1 - n.p))
    {X : Axis I} {Y : Axis J} {s : I × J → S}
    (cheap : Axis.cost n X Y s ≤ pinScore n) (freq : Frequent n (Axis.table n X Y) s) : False := by
  obtain ⟨z,pos,f⟩ := freq
  let E := away n X Y s z
  have small : E.mass ≤ 0.31 := (away_mass n X Y s z).trans_le
    (GainWindow.table hi cheap pos f).1.le
  have c : contribution E.retained ≤ pinScore n := (joint_le n X Y s z).trans cheap
  rw [Axis.cost,max_le_iff,max_le_iff] at cheap
  have l : E.singleton ≤ pinScore n := (singleton_le n X Y s z).trans cheap.1.1
  have r : E.swap.singleton ≤ pinScore n := (swap_singleton_le n X Y s z).trans cheap.1.2
  have h := box n hn _ (width_bound E ht.1 small l) _
    (width_bound E.swap ht.1 (E.mass_swap.trans_le small) r)
  exact h.exclude E ⟨n.small.le.trans ht.1,ht.2⟩ small l r c

end Rati.Condensation.NoisyParity.Masks.Weak.FlagBound

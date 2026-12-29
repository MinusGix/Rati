/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Condensation.ParityArchive

/-!
# Two noise settings test a joint parity archive

Saving the count is necessary and sufficient even if the user
only requests the law of disagreement. It also suffices for the
full words of both noisy instruments with their private masks.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Frozen.Block
open Rati.Learning CountSimulation TwoReader Real

variable {U V Y Z : Type} [Fintype U] [Fintype V] [Fintype Y] [Fintype Z]
  (μ : Law U) (ν : Law V) {n : ℕ}

theorem certify {x z : Noise} (h : x.p < z.p) (s : Sample U V n → Y)
    (D : Channel Y (Word n) ℝ)
    (hx : D.comp (archive μ ν s) x = disagreements.iid n x)
    (hz : D.comp (archive μ ν s) z = disagreements.iid n z) :
    Function.FactorsThrough total s ∧
      D.comp (archive μ ν s) = disagreements.iid n := by
  rw [← measured μ ν s] at hx hz ⊢
  have hp : 0 < disagreements x true := by rw [yes];exact x.pos
  have hq : 0 < disagreements z false := by rw [no];linarith only [z.small]
  have hl : disagreements x true < disagreements z true := by rwa [yes,yes]
  refine ⟨(count_iff μ ν s).mp (retains_of_two hp hq hl (encode μ ν s) D hx hz),?_⟩
  ext t w
  have g : Restores (encode μ ν s) D (disagreements t) :=
    same_decoder hp hq hl hx hz _
  exact congrArg (fun P : ProbDist (Word n) ℝ => P w) g

theorem restore_iff (s : Sample U V n → Y) :
    (archive μ ν s).BlackwellDominates (disagreements.iid n) ↔
      Function.FactorsThrough total s := by
  constructor
  · rintro ⟨D,hD⟩
    exact (certify μ ν (x:=⟨1/8,by norm_num,by norm_num⟩)
      (z:=⟨1/4,by norm_num,by norm_num⟩) (by norm_num) s D (by rw [hD]) (by rw [hD])).1
  intro h
  obtain ⟨D,hD⟩ := ((count_iff μ ν s).mpr h).restore
  refine ⟨D,?_⟩
  rw [← measured μ ν s]
  ext t w
  exact congrArg (fun P : ProbDist (Word n) ℝ => P w) (hD (disagreements t))

theorem count_exact (n : ℕ) :
    (archive μ ν (total (n:=n))).BlackwellDominates (disagreements.iid n) :=
  (restore_iff μ ν _).mpr (fun _ _ h => h)

theorem sufficient (n : ℕ) : Same (archive μ ν (total (n:=n))) (reports μ ν n) := by
  classical
  exact ⟨(count_exact μ ν n).trans ⟨_,full μ ν n⟩,⟨_,seen μ ν _⟩⟩

theorem full_iff (s : Sample U V n → Y) :
    Same (archive μ ν s) (reports μ ν n) ↔ Function.FactorsThrough total s := by
  classical
  constructor
  · exact fun h => (restore_iff μ ν s).mp
      ((h.1.trans (sufficient μ ν n).2).trans (count_exact μ ν n))
  intro h
  exact ⟨((restore_iff μ ν s).mpr h).trans ⟨_,full μ ν n⟩,⟨_,seen μ ν s⟩⟩

theorem labels {s : Sample U V n → Y}
    (h : (archive μ ν s).BlackwellDominates (disagreements.iid n)) :
    n + 1 ≤ Fintype.card Y :=
  ((count_iff μ ν s).mpr ((restore_iff μ ν s).mp h)).card

end Rati.Condensation.NoisyParity.Masks.Frozen.Block

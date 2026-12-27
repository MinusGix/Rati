/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.WordDensity
import Rati.Condensation.ConditionalExperiment
import Rati.Learning.ChannelPower

/-!
# Independent words realize the power of an observation channel
-/

noncomputable section
namespace Rati.Condensation.Law.Push
open Real Set Rati.Learning

variable {E F D : Type} [Fintype E] [Fintype F] [Fintype D]
    {μ : Law E} {ν : Law F} {z : F → E}

theorem observe_word (p : ν.Push μ z) (t : F → D) (k : ℕ) :
    (p.iid k).observe (word k t) = (p.observe t).power k := by
  ext x y
  have a : (ν.iid k).mass (fun u => (word k z u, word k t u)) (x,y) =
      (ν.iid k).mass (word k (fun i => (z i,t i))) (fun i => (x i, y i)) := by
    apply mass_congr
    intro u
    simp [word,funext_iff,forall_and]
  simp only [observe_apply,a,iid_mass,iid_apply,Channel.power_apply,Finset.prod_div_distrib]

end Rati.Condensation.Law.Push

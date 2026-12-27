/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityExact
import Rati.Condensation.ExactPublished
import Rati.Condensation.ParityPublicOperational

/-!
# Exact decision gaps on actual public messages

Every pair of available experiments can be realized at the same
length. Gains, including ties, transfer without an error allowance.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Words.Public
open Real Set TwoReader Masks Rati.Learning

open Channel Experiment Filter

variable (n : Noise) {Y Z U V : Type} [Fintype Y] [Fintype Z] [Fintype U] [Fintype V]
    {K : Channel (Bool × Bool) Y ℝ} {L : Channel (Bool × Bool) Z ℝ}
    {M : Channel (Bool × Bool) U ℝ} {N : Channel (Bool × Bool) V ℝ}
    {ε : ℝ}

theorem values_of_decisions (A : Type) [Fintype A] [Nonempty A]
    (h : M.decisions = K.decisions) (g : N.decisions = L.decisions) :
    values n A M N = values n A K L := by
  unfold values
  simp_rw [bayes_of_decisions h,bayes_of_decisions g]

variable [Nonempty Y] [Nonempty Z]

theorem exact_pair (a : Available n K) (b : Available n L) (e : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, ∀ [NeZero k],
      ∃ (S T : Type) (_ : Fintype S) (_ : Fintype T)
          (P : Channel (Bool × Bool) (S × Fin k) ℝ)
          (Q : Channel (Bool × Bool) (T × Fin k) ℝ),
        Published (square n) read k (binaryRate n.p + ε) P ∧
        Published (square n) read k (binaryRate n.p + ε) Q ∧
        P.decisions = K.decisions ∧ Q.decisions = L.decisions := by
  filter_upwards [((exact_iff_attainable n K).mpr a).published e,
    ((exact_iff_attainable n L).mpr b).published e] with k p q i
  obtain ⟨S,j,P,f,l⟩ := p
  obtain ⟨T,m,Q,g,r⟩ := q
  exact ⟨S,T,j,m,P,Q,f,g,l,r⟩

/-- One pair attains the full bonus at every sufficiently large
length, with both optimal values attained by actual finite games. -/
theorem exact_bonus (e : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, ∀ [NeZero k],
      ∃ (S T : Type) (_ : Fintype S) (_ : Fintype T)
          (P : Channel (Bool × Bool) (S × Fin k) ℝ)
          (Q : Channel (Bool × Bool) (T × Fin k) ℝ),
        Published (square n) read k (binaryRate n.p + ε) P ∧
        Published (square n) read k (binaryRate n.p + ε) Q ∧
        ∃ b d, IsGreatest (values n Bool P Q) b ∧
          IsGreatest (values n (Option Bool) P Q) d ∧
          IsGreatest (P.gains Q (prior n).prob) d ∧ d - b = bonus n := by
  obtain ⟨u,v,a,b,_,h⟩ := witness_exists n
  filter_upwards [exact_pair n (noisy_available n a) (missing_available n b) e] with k c i
  obtain ⟨S,T,j,m,P,Q,p,q,f,g⟩ := c
  refine ⟨S,T,j,m,P,Q,p,q,binaryValue n u v,advantage n u v,?_⟩
  rw [values_of_decisions n Bool f g,values_of_decisions n (Option Bool) f g,
    gains_of_decisions f g]
  have w := full n a b
  exact ⟨binary n a b,⟨ternary n a b,fun _ k => w.2 (subset n _ k)⟩,w,h⟩

end Rati.Condensation.NoisyParity.Words.Public

/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityDistortionDominance

/-!
# A two-position experiment and a joint forecast
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Words.Double
open Real Set TwoReader Masks Rati.Learning

abbrev Pair := Bool × Bool
abbrev Sample := Fin 2 → Pair
abbrev Masked := Sample × Bool × Bool

variable (n : Noise)

/-- Each reader sees two parities and one private bit. The bits are
independent draws from the *same* law and independent of the source. -/
def experiment (w : Law Bool) := ((square n).iid 2).prod (w.prod w)
def view : Bool → Masked → (Fin 2 → Bool) × (Bool ⊕ Bool) := masked (words 2 read)
def bits (i : Bool) : Masked → Fin 2 → Bool := words 2 read i ∘ Prod.fst

theorem info_two (w : Law Bool) :
    info (experiment n w) view = 2 * (log 2 - binEntropy n.p) := by
  rw [experiment,view,info_masked,info_words,square_info]
  norm_num

/-- Strict improvement in both cost and mistakes, per pair, even
compared with the better reader of any one-pair optimum. Both
forecasts use just the shared record. No additional randomness. -/
def Improves : Prop :=
  ∃ (w : Law Bool) (B : Type) (_ : Fintype B) (s : Masked → B) (d : Bool → B → Fin 2 → Bool),
    Fintype.card B ≤ 5 ∧
    objective (experiment n w) view s < 2 * optimum n ∧
    ∀ i, (experiment n w).mistakes (bits i) s (d i) < 2 * Distortion.onePairFloor n

/-- The forecast at 00 takes priority, otherwise keep the matching
word or choose 11 if the reports differ. -/
def combine (x y : Pair) : Pair :=
  if x = (false,false) ∨ y = (false,false) then (false,false)
  else if x = y then x else (true,true)

def encode (w : Sample) := combine ((w 0).1,(w 1).1) ((w 0).2,(w 1).2)
def forecast (x : Pair) : Fin 2 → Bool := ![x.1,x.2]

/-- Generate the left word uniformly and then add two independent errors. -/
def channel := toss n.p ⟨n.pos,by linarith only [n.small]⟩
def flips := (channel n).prod (channel n)
def model := (uniform Pair).prod (flips n)

def perturb (x e : Pair) : Pair := (xor x.1 e.1,xor x.2 e.2)
def sample (v : Pair × Pair) : Sample :=
  ![(v.1.1,xor v.1.1 v.2.1),(v.1.2,xor v.1.2 v.2.2)]

theorem model_push : (model n).Push ((square n).iid 2) sample := by
  intro w
  let u : Pair × Pair :=
    (((w 0).1,(w 1).1),xor (w 0).1 (w 0).2,xor (w 1).1 (w 1).2)
  have eq : sample u = w := by
    funext i
    revert i
    rw [Fin.forall_fin_two]
    simp [sample,u]
  have inv : Function.LeftInverse
      (fun w : Sample => (((w 0).1,(w 1).1),xor (w 0).1 (w 0).2,xor (w 1).1 (w 1).2))
      sample := by
    rintro ⟨⟨a,b⟩,c,d⟩
    simp [sample]
  rw [Law.mass,Finset.sum_eq_single u,ite_eq_left eq,Law.iid_apply,Fin.prod_univ_two]
  · rw [model,Law.prod_apply,flips,Law.prod_apply]
    unfold u
    rcases h : w 0 with ⟨a,b⟩
    rcases k : w 1 with ⟨c,d⟩
    cases a <;> cases b <;> cases c <;> cases d <;>
      norm_num [uniform,ProbDist.uniform_apply,Pair,square,cell,channel,toss] <;> ring
  · exact fun a _ ne => ite_eq_right fun h => ne (inv.injective (h.trans eq.symm))
  · simp

def exchange (v : Pair × Pair) := (perturb v.1 v.2,v.2)

theorem exchange_push : (model n).Push (model n) exchange := by
  have inv : Function.Involutive exchange := by
    rintro ⟨⟨a,b⟩,c,d⟩
    simp [exchange,perturb]
  intro w
  rw [Law.mass,Finset.sum_eq_single (exchange w),ite_eq_left (inv w)]
  · simp [model,Law.prod_apply,uniform,ProbDist.uniform_apply,exchange]
  · exact fun a _ ne => ite_eq_right fun e => ne ((inv a).symm.trans (congrArg exchange e))
  · simp

theorem exchange_encode : (encode ∘ sample) ∘ exchange = encode ∘ sample := by
  have comm (x y : Pair) : combine x y = combine y x := by
    by_cases h : x = y
    · rw [h]
    simp [combine,h,Ne.symm h,or_comm]
  have back (a b : Bool) : xor (xor a b) b = a := by simp
  funext w
  simp only [Function.comp_apply,encode,sample,exchange,perturb,Matrix.cons_val_zero,
    Matrix.cons_val_one,back]
  exact comm _ _

theorem mistakes (i : Bool) :
    ((square n).iid 2).mistakes (words 2 read i) encode forecast = n.p := by
  rw [Law.mistakes,← show (model n).p.expect _ = ((square n).iid 2).p.expect _
    from (model_push n).expect (fun w =>
      ∑ j, Law.miss (words 2 read i w j) (forecast (encode w) j))]
  cases i <;>
    norm_num [ProbDist.expect,Fintype.sum_prod_type,Fin.sum_univ_two,model,Law.prod_apply,
      flips,channel,toss,uniform,ProbDist.uniform_apply,Pair,words,Law.word,read,sample,
      Law.miss,forecast,encode,combine] <;> ring

end Rati.Condensation.NoisyParity.Words.Double

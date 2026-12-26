/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParitySweepBounds

/-!
# How the four costs change between any two trials

Use the product identity xy − uv = x(y−v) + v(x−u) and one secant
for each entropy. This gives exact linear expressions for the cost
differences with coefficients in rational intervals.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Priority.Sweep
open Real Set Rati.Condensation.Bracket

open SecantBounds

namespace Box

def flip (a : Box) := times a.p a.x
def keep (a : Box) := times (compl a.p) a.x
def otherFlip (a : Box) := times a.p a.y
def otherKeep (a : Box) := times (compl a.p) a.y
def fstMass (a : Box) := scale (1/2) a.x
def sndMass (a : Box) := scale (1/2) (times (compl a.keep) a.y)
def rest (a : Box) := minus (compl a.fstMass) a.sndMass

/-- These conditions suffice for the secant calculation, including
monotonicity of binary entropy on the one interval where it is used. -/
def Valid (a : Box) : Prop :=
  0 < a.p.lo ∧ a.p.hi < 1 ∧ 0 < a.flip.lo ∧ a.flip.hi < 1 ∧
    0 < a.keep.lo ∧ a.keep.hi < 1 ∧ 0 < a.otherFlip.lo ∧ a.otherFlip.hi < 1 ∧
    0 < a.otherKeep.lo ∧ a.otherKeep.hi ≤ 1/2 ∧
    0 < a.fstMass.lo ∧ 0 < a.sndMass.lo ∧ 0 < a.rest.lo

instance (a : Box) : Decidable a.Valid := by unfold Valid; infer_instance

def gateRow (a : Box) : Box := ⟨scale (1/2) (binarySlope a.p),single 0,single 0⟩

def sideRow (a : Box) : Box :=
  let f := binarySlope a.flip
  let k := binarySlope a.keep
  ⟨scale (1/2) (times a.x (minus f k)),
    scale (1/2) (add (times a.p f) (times (compl a.p) k)),single 0⟩

def leftRow (a : Box) : Box :=
  let f := binarySlope a.otherFlip
  let k := times (compl a.x) (binarySlope a.otherKeep)
  ⟨scale (1/2) (times a.y (minus f k)),neg (scale (1/2) (binaryRange a.otherKeep)),
    scale (1/2) (add (times a.p f) (times (compl a.p) k))⟩

def entropyRow (a : Box) : Box :=
  let f := minus (atomSlope a.fstMass) (atomSlope a.rest)
  let k := minus (atomSlope a.sndMass) (atomSlope a.rest)
  ⟨scale (1/2) (times (times a.x a.y) k),
    scale (1/2) (minus f (times (times (compl a.p) a.y) k)),
    scale (1/2) (times (compl a.keep) k)⟩

variable {a : Box} {z w : Point}

private theorem half {b : Bounds} {x : ℝ} (h : Holds b x) : Holds (scale (1/2) b) (x/2) := by
  rw [show x/2 = ((1/2 : ℚ) : ℝ) * x by push_cast; ring]
  exact h.scale (by norm_num)

private theorem zero : Holds (single 0) 0 := by simp [Holds,single]

theorem gate (o : a.Valid) (h : a.Mem z) (k : a.Mem w) :
    Row a.gateRow z w (binEntropy z.1 / 2 - binEntropy w.1 / 2) := by
  obtain ⟨m,hm,eq⟩ := binary_secant h.1 k.1 o.1 o.2.1
  exact ⟨m/2,0,0,half hm,zero,zero,by linarith only [eq]⟩

theorem right (o : a.Valid) (h : a.Mem z) (k : a.Mem w) :
    Row a.sideRow z w (side z.1 z.2.1 - side w.1 w.2.1) := by
  obtain ⟨_,_,l,u,v,r,_⟩ := o
  obtain ⟨f,hf,ef⟩ := binary_secant (mul h.1 h.2.1) (mul k.1 k.2.1) l u
  obtain ⟨g,hg,eg⟩ := binary_secant (mul (complement h.1) h.2.1)
    (mul (complement k.1) k.2.1) v r
  refine ⟨_,_,_,half (mul k.2.1 (sub hf hg)),
    half ((mul h.1 hf).add (mul (complement h.1) hg)),zero,?_⟩
  unfold side
  linarith only [ef,eg]

theorem left_cost (o : a.Valid) (h : a.Mem z) (k : a.Mem w) :
    Row a.leftRow z w (left z.1 z.2.1 z.2.2 - left w.1 w.2.1 w.2.2) := by
  obtain ⟨_,_,_,_,_,_,l,u,v,r,_⟩ := o
  obtain ⟨f,hf,ef⟩ := binary_secant (mul h.1 h.2.2) (mul k.1 k.2.2) l u
  have j := mul (complement k.1) k.2.2
  obtain ⟨g,hg,eg⟩ := binary_secant (mul (complement h.1) h.2.2) j v
    (r.trans_lt (by norm_num))
  have hg' := mul (complement h.2.1) hg
  refine ⟨_,_,_,half (mul k.2.2 (sub hf hg')),(half (binary_mem j v r)).neg,
    half ((mul h.1 hf).add (mul (complement h.1) hg')),?_⟩
  unfold left
  linarith only [ef,congrArg ((1-z.2.1) * ·) eg]

private theorem masses (h : a.Mem z) :
    Holds a.fstMass (z.2.1/2) ∧ Holds a.sndMass (second z.1 z.2.1 z.2.2) ∧
    Holds a.rest (1-z.2.1/2-second z.1 z.2.1 z.2.2) := by
  have e := half (mul (complement (mul (complement h.1) h.2.1)) h.2.2)
  exact ⟨half h.2.1,e,sub (complement (half h.2.1)) e⟩

theorem message (o : a.Valid) (h : a.Mem z) (k : a.Mem w) :
    Row a.entropyRow z w (entropy z.1 z.2.1 z.2.2 - entropy w.1 w.2.1 w.2.2) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,u,v,r⟩ := o
  obtain ⟨s,t,m⟩ := masses h
  obtain ⟨s',t',m'⟩ := masses k
  obtain ⟨f,hf,ef⟩ := atom_secant s s' u
  obtain ⟨g,hg,eg⟩ := atom_secant t t' v
  obtain ⟨b,hb,eb⟩ := atom_secant m m' r
  have j := sub hg hb
  refine ⟨_,_,_,half (mul (mul k.2.1 h.2.2) j),
    half (sub (sub hf hb) (mul (mul (complement h.1) h.2.2) j)),
    half (mul (complement (mul (complement k.1) k.2.1)) j),?_⟩
  unfold entropy
  unfold second at eg eb ⊢
  linarith only [ef,eg,eb]

end Box

end Rati.Condensation.NoisyParity.Masks.Priority.Sweep

/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.MixtureEntropy
import Rati.Condensation.BlockPinning

/-!
# Finite mixtures with varying outcome types

The indices live on positive finite spaces. The sampled values
themselves can be finite experiments, including further draws.
-/

noncomputable section
namespace Rati.Condensation.Law
open Real Set Rati.Learning

structure Draw (X : Type*) where
  Ω : Type
  [finite : Fintype Ω]
  law : Law Ω
  get : Ω → X

attribute [instance] Draw.finite

namespace Draw

variable {X Y : Type*} (d : Draw X)

def eval (u : X → ℝ) := d.law.p.expect (u ∘ d.get)

def size := Fintype.card d.Ω

def pure (x : X) : Draw X where
  Ω := Unit
  law := ⟨⟨fun _ => 1,fun _ => zero_le_one,by simp⟩,fun _ => zero_lt_one⟩
  get _ := x

@[simp] theorem pure_eval (x : X) (f : X → ℝ) : (pure x).eval f = f x :=
  (pure x).law.p.expect_const (f x)

def map (f : X → Y) : Draw Y := ⟨_,d.law,f ∘ d.get⟩

theorem map_eval (f : X → Y) (u : Y → ℝ) : (d.map f).eval u = d.eval (u ∘ f) := rfl

def bind (f : X → Draw Y) : Draw Y :=
  ⟨_,d.law.compound (fun i => (f (d.get i)).law),fun x => (f (d.get x.1)).get x.2⟩

theorem bind_eval (f : X → Draw Y) (u : Y → ℝ) :
    (d.bind f).eval u = d.eval (fun x => (f x).eval u) :=
  d.law.compound_expect _ _

def mix (q : Draw X) {a : ℝ} (h : a ∈ Ioo (0 : ℝ) 1) : Draw X :=
  bind (X := Bool) ⟨_,TwoReader.toss a h,id⟩ (fun b => if b then d else q)

theorem mix_eval (q : Draw X) {a : ℝ} (h : a ∈ Ioo (0 : ℝ) 1) (f : X → ℝ) :
    (d.mix q h).eval f = a * d.eval f + (1 - a) * q.eval f := by
  rw [mix,bind_eval]
  simp [eval,ProbDist.expect,TwoReader.toss]

theorem mix_all (q : Draw X) {a : ℝ} (h : a ∈ Ioo (0 : ℝ) 1) {p : X → Prop}
    (b : ∀ i, p (d.get i)) (c : ∀ i, p (q.get i)) :
    ∀ i, p ((d.mix q h).get i) := by
  rintro ⟨i,j⟩
  change p ((if i then d else q).get j)
  cases i
  · exact c j
  exact b j

variable {A : Type} [Fintype A]

def ofLaw (w : Law A) : Draw A := ⟨A,w,id⟩

theorem of_prob (w : ProbDist A ℝ) :
    ∃ d : Draw A, d.size = Fintype.card {i // 0 < w i} ∧ ∀ f, d.eval f = w.expect f := by
  classical
  let S := {i // 0 < w i}
  have r (f : A → ℝ) : ∑ i : S, w i * f i = w.expect f := by
    rw [← Finset.sum_subtype (Finset.univ.filter (fun i => 0 < w i)) (fun _ => by simp)
      (fun i => w i * f i),Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    rcases (w.nonneg i).eq_or_lt with a|a
    · simp [← a]
    simp [a]
  let p : Law S := ⟨⟨fun i => w i,fun _ => w.nonneg _,by
    simpa using r (fun _ => 1)⟩,fun i => i.2⟩
  exact ⟨⟨_,p,Subtype.val⟩,rfl,r⟩

end Draw

end Rati.Condensation.Law

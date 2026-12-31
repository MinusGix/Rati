/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.Phase.ClusterPaths
import Rati.Condensation.LearnablePart

/-!
# Recurrent supports and shared observations

Record the sets of labels simultaneously positive in some limiting
mixture. For a continuous phase sweep this is a downward closed family
with a connected graph on its active vertices. Conversely every such
family occurs, via the union of the corresponding closed simplex faces.

For a reader observing one posterior draw through any state-dependent
noisy channel, only the two-element faces and the active vertices
matter. A persistent overlap requires two sources for the same report
**in the same limit**. We compute the learnable part and show that
simple two-state readers recover exactly this information.
-/

noncomputable section
namespace Rati.SLT.Phase.JointSupport

open Filter Topology Set Function Rati.Learning Rati.Condensation
open Rati.Condensation.CommonRecovery

variable {I : Type*} {S : Set (I → ℝ)} {L : Set (Set I)}

/-- A set is a face when some single limiting mixture is positive
on all its labels. We include the empty face for nonempty S. -/
def faces (S : Set (I → ℝ)) : Set (Set I) :=
  {T | ∃ p ∈ S, ∀ i ∈ T, 0 < p i}

/-- Loops record active vertices. -/
def edge (L : Set (Set I)) (i j : I) := ({i,j} : Set I) ∈ L

theorem edge_iff {i j : I} :
    edge (faces S) i j ↔ ∃ p ∈ S, 0 < p i ∧ 0 < p j := by
  simp [edge,faces]

theorem vertex_iff {i : I} : ({i} : Set I) ∈ faces S ↔ ∃ p ∈ S, 0 < p i := by
  simp [faces]

/-- A nonempty family of faces, closed under subsets, whose
one-skeleton is connected on its vertices. -/
structure Connected (L : Set (Set I)) : Prop where
  vertex : ∃ i, ({i} : Set I) ∈ L
  down : ∀ ⦃T U⦄, T ⊆ U → U ∈ L → T ∈ L
  chain : ∀ ⦃i j⦄, ({i} : Set I) ∈ L → ({j} : Set I) ∈ L →
    Relation.ReflTransGen (edge L) i j

private def visible (J : Set I) := {p : I → ℝ | ∃ i ∈ J, 0 < p i}

private theorem isOpen_visible (J : Set I) : IsOpen (visible J) := by
  refine isOpen_iff_mem_nhds.mpr ?_
  rintro p ⟨i,hi,hp⟩
  filter_upwards [(continuous_apply i).continuousAt (lt_mem_nhds hp)] with q hq
  exact ⟨i,hi,hq⟩

variable [Fintype I]

theorem some_pos {p : I → ℝ} (hp : p ∈ Gibbs.simplex univ) : ∃ i, 0 < p i := by
  obtain ⟨i,_,hi⟩ := (Finset.sum_pos_iff_of_nonneg (fun i _ => hp.1 i)).mp
    (show 0 < ∑ i, p i by rw [hp.2.1]; exact one_pos)
  exact ⟨i,hi⟩

/-- Connectedness of the limiting set forces connectedness of
co-occurrence. A reader need not have a fixed active set. -/
theorem connected (hs : IsConnected S) (hm : S ⊆ Gibbs.simplex univ) :
    Connected (faces S) where
  vertex := by
    obtain ⟨p,hp⟩ := hs.nonempty
    obtain ⟨i,hi⟩ := some_pos (hm hp)
    exact ⟨i,vertex_iff.mpr ⟨_,hp,hi⟩⟩
  down := by
    rintro T U ht ⟨p,hp,h⟩
    exact ⟨p,hp,fun i hi => h i (ht hi)⟩
  chain := by
    intro i j hi hj
    let J := {k | Relation.ReflTransGen (edge (faces S)) i k}
    by_contra hn
    obtain ⟨p,hp,h₁⟩ := vertex_iff.mp hi
    obtain ⟨q,hq,h₂⟩ := vertex_iff.mp hj
    have hcov : S ⊆ visible J ∪ visible Jᶜ := by
      intro w hw
      obtain ⟨k,hk⟩ := some_pos (hm hw)
      by_cases h : k ∈ J
      · exact .inl ⟨k,h,hk⟩
      exact .inr ⟨k,h,hk⟩
    obtain ⟨w,hw,⟨a,ha,ha'⟩,b,hb,hb'⟩ := hs.isPreconnected _ _
      (isOpen_visible _) (isOpen_visible _) hcov
      ⟨p,hp,i,Relation.ReflTransGen.refl,h₁⟩ ⟨q,hq,j,hn,h₂⟩
    exact hb (Relation.ReflTransGen.tail ha (edge_iff.mpr ⟨_,hw,ha',hb'⟩))

/-- All probability vectors whose support lies in the given family. -/
def region (L : Set (Set I)) : Set (I → ℝ) :=
  {p | p ∈ Gibbs.simplex univ ∧ {i | 0 < p i} ∈ L}

theorem subset (L : Set (Set I)) : region L ⊆ Gibbs.simplex univ := fun _ h => h.1

theorem compact (hl : Connected L) : IsCompact (region L) := by
  have he : IsOpen {p : I → ℝ | {i | 0 < p i} ∈ L}ᶜ := by
    refine isOpen_iff_mem_nhds.mpr fun p hp => ?_
    have h : ∀ᶠ q : I → ℝ in 𝓝 p, ∀ i, 0 < p i → 0 < q i := by
      refine eventually_all.mpr fun i => ?_
      by_cases hi : 0 < p i
      · filter_upwards [(continuous_apply i).continuousAt (lt_mem_nhds hi)] with q hq _
        exact hq
      exact .of_forall fun _ h => (hi h).elim
    filter_upwards [h] with q hq h'
    exact hp (hl.down (fun i hi => hq i hi) h')
  exact (Gibbs.compact_simplex _).inter_right (isOpen_compl_iff.mp he)

/-- Every allowed face is attained. -/
theorem realize (hl : Connected L) : faces (region L) = L := by
  ext T
  constructor
  · rintro ⟨p,⟨_,hp⟩,h⟩
    exact hl.down (fun _ hi => h _ hi) hp
  intro ht
  have h : ∃ U ∈ L, U.Nonempty ∧ T ⊆ U := by
    rcases T.eq_empty_or_nonempty with rfl|hne
    · obtain ⟨i,hi⟩ := hl.vertex
      exact ⟨_,hi,singleton_nonempty _,empty_subset _⟩
    exact ⟨_,ht,hne,Subset.rfl⟩
  obtain ⟨U,hu,hne,htu⟩ := h
  have hp := Gibbs.law_mem hne 0
  refine ⟨Gibbs.law U 0,⟨⟨hp.1,hp.2.1,subset_univ _⟩,hl.down hp.2.2 hu⟩,?_⟩
  exact fun i hi => Gibbs.pos (htu hi) _

private def atom (i : I) := Gibbs.law ({i} : Set I) 0

private theorem atom_support (i j : I) : 0 < atom i j ↔ j = i :=
  Gibbs.pos_iff _ _ _

private theorem atom_vertex (hl : Connected L) {i : I} (hi : ({i} : Set I) ∈ L) :
    atom i ∈ region L := by
  have hp := Gibbs.law_mem (singleton_nonempty i) 0
  exact ⟨⟨hp.1,hp.2.1,subset_univ _⟩,hl.down hp.2.2 hi⟩

private theorem join (hl : Connected L) {p q : I → ℝ}
    (hp : p ∈ Gibbs.simplex univ) (hq : q ∈ Gibbs.simplex univ)
    {T : Set I} (ht : T ∈ L)
    (hs : ∀ i, 0 < p i ∨ 0 < q i → i ∈ T) : JoinedIn (region L) p q := by
  let a (t : unitInterval) (i : I) := (1 - (t : ℝ)) * p i + t * q i
  have h₀ : a 0 = p := by ext i; simp [a]
  have h₁ : a 1 = q := by ext i; simp [a]
  have hc : Continuous a := continuous_pi fun i => by unfold a; fun_prop
  refine ⟨⟨⟨a,hc⟩,h₀,h₁⟩,?_⟩
  intro t
  change a t ∈ region L
  refine ⟨⟨fun i => add_nonneg (mul_nonneg (sub_nonneg.mpr t.2.2) (hp.1 i))
    (mul_nonneg t.2.1 (hq.1 i)),?_,subset_univ _⟩,hl.down ?_ ht⟩
  · unfold a
    rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,hp.2.1,hq.2.1]
    ring
  intro i hi
  apply hs
  by_contra! h
  have he := le_antisymm h.1 (hp.1 i)
  have he' := le_antisymm h.2 (hq.1 i)
  change 0 < a t i at hi
  simp [a,he,he'] at hi

/-- The canonical realization is even path connected. -/
theorem path_connected (hl : Connected L) : IsPathConnected (region L) := by
  obtain ⟨i,hi⟩ := hl.vertex
  have h (j : I) (hij : Relation.ReflTransGen (edge L) i j) :
      JoinedIn (region L) (atom i) (atom j) := by
    induction hij with
    | refl => exact JoinedIn.refl (atom_vertex hl hi)
    | @tail j k _ hjk ih =>
      have hj : ({j} : Set I) ∈ L := hl.down (by simp : ({j} : Set I) ⊆ {j,k}) hjk
      have hk : ({k} : Set I) ∈ L := hl.down (by simp : ({k} : Set I) ⊆ {j,k}) hjk
      refine ih.trans (join hl (atom_vertex hl hj).1 (atom_vertex hl hk).1
        (T := {j,k}) hjk ?_)
      intro b hb
      simpa only [atom_support,mem_insert_iff,mem_singleton_iff] using hb
  refine ⟨_,atom_vertex hl hi,?_⟩
  intro p hp
  obtain ⟨j,hj⟩ := some_pos hp.1
  have hj' : ({j} : Set I) ∈ L := hl.down (singleton_subset_iff.mpr hj) hp.2
  refine (h j (hl.chain hi hj')).trans (join hl (atom_vertex hl hj').1 hp.1 hp.2 ?_)
  rintro k (hk|hk)
  · rwa [(atom_support _ _).mp hk]
  exact hk

/-- A classification of simultaneous supports by connected
families of faces. -/
theorem region_iff :
    (∃ S : Set (I → ℝ), IsCompact S ∧ IsConnected S ∧ S ⊆ Gibbs.simplex univ ∧
      faces S = L) ↔ Connected L := by
  constructor
  · rintro ⟨S,_,hs,hm,rfl⟩
    exact connected hs hm
  intro h
  exact ⟨_,compact h,(path_connected h).isConnected,subset _,realize h⟩

/-! ## Reading a single posterior draw -/

variable {Y : Type*} [Fintype Y] {w : ℕ → ProbDist I ℝ}

theorem simplex_of_trace (hw : CompactTrace (fun n => (w n).prob) S) :
    S ⊆ Gibbs.simplex univ := by
  intro p hp
  obtain ⟨φ,_,ht⟩ := hw.reach p hp
  exact (Gibbs.compact_simplex _).isClosed.mem_of_tendsto ht (.of_forall fun _ =>
    ⟨(w _).nonneg,(w _).sum_eq_one,subset_univ _⟩)

def output (K : Channel I Y ℝ) (p : I → ℝ) (y : Y) := ∑ i, p i * K i y

/-- Limiting TV distance at a specified simultaneous mixture. -/
def separation (K H : Channel I Y ℝ) (p : I → ℝ) :=
  1 - ∑ y, min (output K p y) (output H p y)

theorem continuous_separation (K H : Channel I Y ℝ) : Continuous (separation K H) := by
  have h (T : Channel I Y ℝ) (y : Y) : Continuous (fun p => output T p y) :=
    continuous_finsetSum _ fun i _ => (continuous_apply i).mul continuous_const
  exact continuous_const.sub (continuous_finsetSum _ fun y _ => (h K y).min (h H y))

theorem distance_trace (hw : CompactTrace (fun n => (w n).prob) S) (K H : Channel I Y ℝ) :
    CompactTrace (fun n => tvDist ((w n).bind K) ((w n).bind H)) (separation K H '' S) := by
  refine hw.image fun p _ φ _ ht => ?_
  refine (((continuous_separation K H).tendsto p).comp ht).congr fun n => ?_
  change 1 - (∑ y, min ((w (φ n)).bind K y) ((w (φ n)).bind H y)) = _
  rw [sum_min_eq_one_sub_tvDist,sub_sub_cancel]
  rfl

private theorem output_nonneg (K : Channel I Y ℝ) {p : I → ℝ} (hp : p ∈ Gibbs.simplex univ)
    (y : Y) : 0 ≤ output K p y :=
  Finset.sum_nonneg fun i _ => mul_nonneg (hp.1 _) ((K i).nonneg y)

private theorem output_pos (K : Channel I Y ℝ) {p : I → ℝ} (hp : p ∈ Gibbs.simplex univ)
    (y : Y) : 0 < output K p y ↔ ∃ i, 0 < p i ∧ 0 < K i y := by
  rw [output,Finset.sum_pos_iff_of_nonneg (fun i _ => mul_nonneg (hp.1 i) ((K i).nonneg y))]
  refine exists_congr fun i => ?_
  rw [and_iff_right (Finset.mem_univ i)]
  exact ⟨fun h => ⟨pos_of_mul_pos_left h ((K i).nonneg y),pos_of_mul_pos_right h (hp.1 i)⟩,
    fun h => mul_pos h.1 h.2⟩

/-- Positivity in two different limiting mixtures is insufficient
for a collision. -/
theorem collision (K H : Channel I Y ℝ) {p : I → ℝ} (hp : p ∈ Gibbs.simplex univ) :
    separation K H p ≠ 1 ↔
      ∃ y, (∃ i, 0 < p i ∧ 0 < K i y) ∧ ∃ j, 0 < p j ∧ 0 < H j y := by
  have h (y) (_ : y ∈ Finset.univ) := le_min (output_nonneg K hp y) (output_nonneg H hp y)
  have hn := Finset.sum_nonneg h
  rw [separation,Ne,sub_eq_self,← ne_eq,← hn.lt_iff_ne']
  simpa only [Finset.mem_univ,true_and,lt_min_iff,output_pos K hp,output_pos H hp]
    using (Finset.sum_pos_iff_of_nonneg h)

/-- The persistent link is determined by the graph of simultaneous
support and the two sensors. Channels may depend on the state. -/
def link (L : Set (Set I)) (K H : Channel I Y ℝ) :=
  ∃ i j, edge L i j ∧ ∃ y, 0 < K i y ∧ 0 < H j y

theorem persistent_iff_link (hw : CompactTrace (fun n => (w n).prob) S)
    (K H : Channel I Y ℝ) :
    (¬ Tendsto (fun n => tvDist ((w n).bind K) ((w n).bind H)) atTop (𝓝 1)) ↔
      link (faces S) K H := by
  rw [(distance_trace hw K H).limit_iff,Set.forall_mem_image]
  push Not
  constructor
  · rintro ⟨p,hp,he⟩
    obtain ⟨y,⟨i,hi,hk⟩,j,hj,hh⟩ := (collision K H (simplex_of_trace hw hp)).mp he
    exact ⟨i,j,edge_iff.mpr ⟨_,hp,hi,hj⟩,y,hk,hh⟩
  rintro ⟨i,j,he,y,hk,hh⟩
  obtain ⟨p,hp,hi,hj⟩ := edge_iff.mp he
  exact ⟨p,hp,(collision K H (simplex_of_trace hw hp)).mpr ⟨y,⟨i,hi,hk⟩,j,hj,hh⟩⟩

section Readers

variable {R Θ : Type} {Z : R → Type} [∀ r, Fintype (Z r)]
  (D : Finset R) (w : ℕ → ProbDist I ℝ) (K : ∀ r, Θ → Channel I (Z r) ℝ)

def reader (r : R) (n : ℕ) : Channel Θ (Z r) ℝ :=
  ⟨fun x => (w n).bind (K r x)⟩

def overlapGraph (L : Set (Set I)) (r : R) (x y : Θ) := link L (K r x) (K r y)

/-- The finest fact every reader can learn, allowing the active
mixtures to keep changing with no limiting draw distribution. -/
theorem common (hw : CompactTrace (fun n => (w n).prob) S) :
    learnablePart D (reader w K) = components D (overlapGraph K (faces S)) :=
  CommonRecovery.congr _ fun r _ x y => persistent_iff_link hw (K r x) (K r y)

/-- An iff for arbitrary finite questions and noisy readers. -/
theorem learns [Fintype Θ] [Nonempty Θ] {A : Type} [Fintype A] [Nonempty A] [DecidableEq A]
    (hw : CompactTrace (fun n => (w n).prob) S) (f : Θ → A) :
    Learns D (reader w K) f ↔
      ∀ r ∈ D, ∀ x y, link (faces S) (K r x) (K r y) → f x = f y := by
  rw [learns_iff,common D w K hw,factors]
  rfl

/-- Sufficiency of the graph for all readers, even on different
paths with different recurrent mixtures. -/
theorem same {T : Set (I → ℝ)} {v : ℕ → ProbDist I ℝ}
    (hw : CompactTrace (fun n => (w n).prob) S)
    (hv : CompactTrace (fun n => (v n).prob) T)
    (he : edge (faces S) = edge (faces T)) :
    learnablePart D (reader w K) = learnablePart D (reader v K) := by
  rw [common D w K hw,common D v K hv]
  exact CommonRecovery.congr _ fun _ _ _ _ => by unfold overlapGraph link; rw [he]

end Readers

open scoped Classical in
/-- Two states, each sending its own symbol, except that the
specified label sends a common erasure symbol. -/
def test (i j : I) (b : Bool) : Channel I (Option Bool) ℝ :=
  Channel.ofDet fun k => if k = (if b then j else i) then none else some b

omit [Fintype I] in
theorem test_iff {i j : I} :
    link L (test i j false) (test i j true) ↔ edge L i j := by
  classical
  have h (b : Bool) (k : I) (y : Option Bool) : 0 < test i j b k y ↔
      y = (if k = (if b then j else i) then none else some b) := by
    rw [test,Channel.ofDet_apply]
    split_ifs <;> simp_all
  constructor
  · rintro ⟨a,b,he,y,ha,hb⟩
    have e := ((h _ _ _).mp ha).symm.trans ((h _ _ _).mp hb)
    by_cases h₁ : a = i <;> by_cases h₂ : b = j <;> simp_all
  intro he
  exact ⟨i,j,he,none,(h _ _ _).mpr (by simp),(h _ _ _).mpr (by simp)⟩

/-- A pair is jointly positive somewhere if and only if the test
reader cannot consistently recover the Boolean state. -/
theorem test_learns (hw : CompactTrace (fun n => (w n).prob) S) (i j : I) :
    Learns {()} (reader w (fun _ : Unit => test i j)) id ↔ ¬ edge (faces S) i j := by
  rw [learns _ _ _ hw]
  constructor
  · intro hh he
    exact Bool.false_ne_true (hh () (by simp) false true (test_iff.mpr he))
  intro he _ _ x y h
  cases x <;> cases y <;> try rfl
  · exact (he (test_iff.mp h)).elim
  obtain ⟨a,b,hab,z,ha,hb⟩ := h
  exact (he (test_iff.mp ⟨b,a,by simpa only [edge,pair_comm b a] using hab,z,hb,ha⟩)).elim

/-- Necessity. Already equality of the common parts of the test
readers forces equality of the whole co-occurrence graph. -/
theorem complete {T : Set (I → ℝ)} {v : ℕ → ProbDist I ℝ}
    (hw : CompactTrace (fun n => (w n).prob) S) (hv : CompactTrace (fun n => (v n).prob) T) :
    (∀ i j, learnablePart {()} (reader w (fun _ : Unit => test i j)) =
      learnablePart {()} (reader v (fun _ : Unit => test i j))) ↔
    edge (faces S) = edge (faces T) := by
  constructor
  · intro h
    funext i j
    apply propext
    rw [← not_iff_not,← test_learns hw,← test_learns hv,learns_iff,learns_iff,h i j]
  exact fun h _ _ => same _ _ _ hw hv h

/-! ## Exclusion and higher-order support

Instead of naming the state, name a state to rule out. The loss
is one if the ruled-out state was the true one. This gives an
operational test of faces that may be invisible in all pair tests.
-/

section Exclude

variable {Θ : Type*} [Fintype Θ] [Nonempty Θ] [DecidableEq Θ]

/-- Probability of wrongly ruling out the true state. -/
def miss (F : Channel Θ Y ℝ) (d : Y → Θ) (x : Θ) :=
  ∑ y, if d y = x then F x y else 0

/-- One sequence of rules with vanishing error under each state. -/
def CanExclude (F : ℕ → Channel Θ Y ℝ) :=
  ∃ d : ℕ → Y → Θ, ∀ x, Tendsto (fun n => miss (F n) (d n) x) atTop (𝓝 0)

omit [Fintype Θ] [Nonempty Θ] in
theorem miss_nonneg (F : Channel Θ Y ℝ) (d : Y → Θ) (x : Θ) : 0 ≤ miss F d x := by
  refine Finset.sum_nonneg fun y _ => ?_
  split
  · exact (F x).nonneg y
  exact le_rfl

omit [Nonempty Θ] in
theorem sum_miss (F : Channel Θ Y ℝ) (d : Y → Θ) :
    ∑ x, miss F d x = ∑ y, F (d y) y := by
  unfold miss
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq,Finset.mem_univ,ite_true]

def risk (F : Channel Θ Y ℝ) :=
  ∑ y, Finset.univ.inf' Finset.univ_nonempty fun x => F x y

omit [DecidableEq Θ] in
theorem risk_nonneg (F : Channel Θ Y ℝ) : 0 ≤ risk F :=
  Finset.sum_nonneg fun y _ => Finset.le_inf' _ _ fun x _ => (F x).nonneg y

theorem risk_iff (F : ℕ → Channel Θ Y ℝ) :
    CanExclude F ↔ Tendsto (fun n => risk (F n)) atTop (𝓝 0) := by
  constructor
  · rintro ⟨d,h⟩
    have ht := tendsto_finsetSum Finset.univ (fun x _ => h x)
    rw [Finset.sum_const_zero] at ht
    refine squeeze_zero (fun _ => risk_nonneg _) (fun n => ?_) ht
    rw [sum_miss]
    exact Finset.sum_le_sum fun y _ => Finset.inf'_le _ (Finset.mem_univ (d n y))
  intro h
  have h' (n y) := Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun x => F n x y)
  choose d _ hd using h'
  refine ⟨d,fun x => squeeze_zero (fun _ => miss_nonneg _ _ _) (fun n => ?_) h⟩
  refine (Finset.single_le_sum (f := miss (F n) (d n)) (fun _ _ => miss_nonneg _ _ _)
    (Finset.mem_univ x)).trans_eq ?_
  rw [sum_miss]
  exact Finset.sum_congr rfl fun y _ => (hd n y).symm

/-- A report conditional on both the hidden state and the
posterior label. The mixture is shared across states. -/
def mixed (w : ℕ → ProbDist I ℝ) (K : Θ → Channel I Y ℝ) (n : ℕ) : Channel Θ Y ℝ :=
  ⟨fun x => (w n).bind (K x)⟩

def errorSum (K : Θ → Channel I Y ℝ) (p : I → ℝ) :=
  ∑ y, Finset.univ.inf' Finset.univ_nonempty fun x => output (K x) p y

omit [DecidableEq Θ] in
theorem continuous_errorSum (K : Θ → Channel I Y ℝ) : Continuous (errorSum K) := by
  refine continuous_finsetSum _ fun y _ => ?_
  exact Continuous.finset_inf'_apply _ fun x _ => continuous_finsetSum _ fun i _ =>
    (continuous_apply i).mul continuous_const

omit [DecidableEq Θ] in
theorem errorSum_pos (K : Θ → Channel I Y ℝ) {p : I → ℝ} (hp : p ∈ Gibbs.simplex univ) :
    errorSum K p ≠ 0 ↔ ∃ y, ∀ x, ∃ i, 0 < p i ∧ 0 < K x i y := by
  have h (y) (_ : y ∈ Finset.univ) : 0 ≤ Finset.univ.inf' Finset.univ_nonempty
      (fun x => output (K x) p y) := Finset.le_inf' _ _ fun x _ => output_nonneg _ hp _
  rw [errorSum,← (Finset.sum_nonneg h).lt_iff_ne',Finset.sum_pos_iff_of_nonneg h]
  simp only [Finset.mem_univ,true_and,Finset.lt_inf'_iff,forall_const,output_pos _ hp]

omit [Fintype Θ] in
/-- All exclusion tasks are decided by the joint faces. Failure
means that some face can generate the same symbol in every state. -/
theorem exclusion [Finite Θ] (hw : CompactTrace (fun n => (w n).prob) S)
    (K : Θ → Channel I Y ℝ) :
    ¬ CanExclude (mixed w K) ↔
      ∃ T ∈ faces S, ∃ y, ∀ x, ∃ i ∈ T, 0 < K x i y := by
  let _ := Fintype.ofFinite Θ
  have he : CompactTrace (fun n => risk (mixed w K n)) (errorSum K '' S) :=
    hw.image fun p _ _ _ ht => ((continuous_errorSum K).tendsto p).comp ht
  rw [risk_iff,he.limit_iff,Set.forall_mem_image]
  push Not
  constructor
  · rintro ⟨p,hp,h⟩
    exact ⟨{i | 0 < p i},⟨p,hp,fun _ h => h⟩,(errorSum_pos K (simplex_of_trace hw hp)).mp h⟩
  rintro ⟨T,⟨p,hp,ht⟩,y,h⟩
  refine ⟨p,hp,(errorSum_pos K (simplex_of_trace hw hp)).mpr ⟨y,fun x => ?_⟩⟩
  obtain ⟨i,hi,he⟩ := h x
  exact ⟨i,ht i hi,he⟩

end Exclude

open scoped Classical in
/-- The extra state always sends false. State i can send false
exactly on label i if queried, and always if unqueried. -/
def query (T : Set I) : Option I → Channel I Bool ℝ
  | none => Channel.ofDet fun _ => false
  | some i => Channel.ofDet fun j => if i ∈ T then decide (i ≠ j) else false

/-- Boolean-output exclusion tasks recover precisely the whole
family of recurrent supports, including singleton faces. -/
theorem query_iff [DecidableEq I] (hw : CompactTrace (fun n => (w n).prob) S) (T : Set I) :
    ¬ CanExclude (mixed w (query T)) ↔ T ∈ faces S := by
  classical
  rw [exclusion hw]
  have h₀ (j : I) (b : Bool) : 0 < query T none j b ↔ b = false := by
    rw [query,Channel.ofDet_apply]
    split <;> simp_all
  have h (i j : I) : 0 < query T (some i) j false ↔ (i ∈ T → i = j) := by
    rw [query,Channel.ofDet_apply]
    by_cases h : i ∈ T <;> by_cases e : i = j <;> simp_all
  constructor
  · rintro ⟨U,⟨p,hp,hp'⟩,b,hb⟩
    obtain ⟨j,_,hj⟩ := hb none
    obtain rfl := (h₀ _ _).mp hj
    refine ⟨p,hp,fun i hi => ?_⟩
    obtain ⟨k,hk,hk'⟩ := hb (some i)
    rw [(h _ _).mp hk' hi]
    exact hp' _ hk
  rintro ⟨p,hp,ht⟩
  obtain ⟨j,hj⟩ := some_pos (simplex_of_trace hw hp)
  refine ⟨{i | 0 < p i},⟨p,hp,fun _ h => h⟩,false,?_⟩
  rintro (_|i)
  · exact ⟨j,hj,(h₀ _ _).mpr rfl⟩
  by_cases hi : i ∈ T
  · exact ⟨i,ht i hi,(h _ _).mpr fun _ => rfl⟩
  exact ⟨j,hj,(h _ _).mpr fun h => (hi h).elim⟩

/-- All supports of size at most k. For k at least two every
member of this hierarchy has the same co-occurrence graph. -/
def skeleton (I : Type*) (k : ℕ) := {T : Set I | T.ncard ≤ k}

omit [Fintype I] in
theorem skeleton_edge {k : ℕ} (hk : 2 ≤ k) (i j : I) : edge (skeleton I k) i j := by
  have h := ncard_insert_le i ({j} : Set I)
  rw [ncard_singleton] at h
  exact h.trans hk

theorem skeleton_connected (I : Type*) [Finite I] [Nonempty I] {k : ℕ} (hk : 2 ≤ k) :
    Connected (skeleton I k) where
  vertex := ⟨Classical.arbitrary I,by simp [skeleton]; omega⟩
  down _ _ hs h := (ncard_le_ncard hs).trans h
  chain _ _ _ _ := Relation.ReflTransGen.single (skeleton_edge hk _ _)

/-- On the entire family of k-sparse limiting mixtures, every
individual label ranges over the full unit interval. -/
theorem skeleton_marginal [Nontrivial I] {k : ℕ} (hk : 2 ≤ k) (i : I) :
    (fun p => p i) '' region (skeleton I k) = Icc (0 : ℝ) 1 := by
  classical
  have hl := skeleton_connected I hk
  have ha (b : I) : atom b ∈ region (skeleton I k) :=
    atom_vertex hl (show ({b} : Set I).ncard ≤ k by rw [ncard_singleton]; omega)
  refine subset_antisymm (image_subset_iff.mpr fun p hp => Nodes.range hp.1 i) ?_
  obtain ⟨j,hj⟩ := exists_ne i
  have h₀ : atom j i = 0 := le_antisymm (not_lt.mp fun ht =>
    hj ((atom_support _ _).mp ht).symm) ((ha j).1.1 i)
  have h₁ : atom i i = 1 := by simp [atom,Gibbs.law,Gibbs.weight]
  have h := (path_connected hl).isConnected.isPreconnected.intermediate_value (ha j) (ha i)
    (continuous_apply i).continuousOn
  rwa [h₀,h₁] at h

end Rati.SLT.Phase.JointSupport

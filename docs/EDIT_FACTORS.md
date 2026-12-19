# Which changes belong to the same decision?

Two switches can be flipped separately. Add a button that flips both. No new
setting becomes reachable. Have we acquired one control where there were two?

It depends on what the button does for us. A spelling abbreviation for two
commands is easy to discard. A single operation that gets both changes done
before a deadline may be indispensable. An outside installer might have that
operation while neither process running on the machine can invoke it.

**First recover independent changes. Then ask who can cause them.** This
note treats the first problem. [Embedded control](EMBEDDED_CONTROL.md)
derives which changes one circuit can produce with its actual interface.
[Control products](CONTROL_PRODUCTS.md) classifies independent components
when the cost is parallel running time. Assigning authority and preferences
remains a further step toward a theory of agents.

## Main result

Suppose we know how effects compose and the minimum cost of each effect. We
need no list of elementary instructions. Costs are nonnegative integers, only
the identity is free, and executing two implementations in sequence gives an
upper bound on the cost of their composite. Effects can be irreversible.

> **[Cost.canonical](../Rati/Physics/EditCost.lean)** derives elementary edits
> and partitions them into blocks. Every way to express the effects as an
> internal direct product with additive cost across the two sides comes from
> a unique union of these blocks. Every such union gives a product.

The word “additive” matters. Within a factor, effects can undo each other,
share work, or interact arbitrarily. Across the proposed boundary, the cheapest
joint implementation must cost exactly the sum of the separate minima.

The result also works with infinitely many effects. The corresponding product
of all blocks allows finitely many departures from the identity at a time.
It can have just one nontrivial block. No assertion of novelty relative to
the decomposition literature is intended here.

### What does this recover from a computation?

Here is one way to supply the inputs. Begin with a machine on which we can
execute finite sequences of modifications, a baseline, and some permitted
readouts. Treat two sequences as the same effect when substituting one for the
other anywhere, after any preparation and before any probe, never changes the
answer. This is a two-sided congruence. Concatenation therefore gives a monoid
of effects. If each sequence has an additive execution cost in ticks, take
the least cost in each class. Concatenating cheapest witnesses proves
subadditivity. Positive costs for nonempty sequences ensure only the identity
class is free. This paragraph is a mathematical construction on paper.
[EditDynamics](../Rati/Physics/EditDynamics.lean) defines the contextual tests
as `effect`. The Lean cost theorem starts at the monoid with its cost law.

For example, two implementations that agree on today's answer but differ on
what a later bounded simulation can see represent different effects. If time
is itself observable, elapsed time must be included among the observations.
A cost used only to rank implementations need not be observable.

A single autonomous law of motion supplies neither this range of preparations
nor the resource accounting. A tick can represent latency, while the sum of
processor ticks represents work. They can lead to different answers on the
very same hardware.

## Why the existing interfaces leave this open

| Starting point in Rati | What it establishes | What was already chosen |
|---|---|---|
| [Experiment and dynamics](../Rati/Physics/Experiment.lean) | `dynamics_map` transports whole histories. `sufficient_iff_decoder` characterizes exact prediction. | Installations, which contexts are shared across alternatives, and the readout. An arbitrary intervention type has no composition law. |
| [Embedded circuit](../Rati/Physics/Embedded.lean) and [copies](../Rati/Physics/Copies.lean) | `same_readings` forces common local behavior under common code. `double_agrees` concerns one shared installation. | Sensor and command interfaces, register, deployment map, and which code can be overwritten together. Identical readings alone establish no common write access. |
| [Cartesian subagents](../Rati/Cartesian/Subagents.lean) | `subagent_iff_exists_mul_add` factors a subagent relation through an intermediate frame. | Frames and their choice sets. [Rectangularity](../Rati/Cartesian/Frames.lean) concerns individual fibers of an evaluation map. Here we need the same independent coordinates across *all* results. |
| [Decision memory](../Rati/Physics/DecisionMemory.lean) and [reflection](../Rati/Bridge/Reflection.lean) | `works_iff_no_obstruction` detects cells without a common acceptable answer. `Reconsider.supports_iff` recovers pivotal reasons with independent overwrites. | Future questions, acceptable answers and accessible edits. Pairwise compatibility of acceptable actions can fail to capture a joint obstruction. |
| [Directed cloth](../Rati/Counterfactual/RelevantCloth.lean), [memory](../Rati/Counterfactual/Memory.lean) and [bargaining](../Rati/Counterfactual/Bargaining.lean) | Single-cut response equality detects mutual dependency. Restoration can distinguish every surviving set. `toGame` compiles an arena. | Premises, repair operations, players, the profile-to-wires map and continuation values. Many descendants of a premise need not correspond to many independent edits. |
| [Policy models](../Rati/Cartesian/Decision.lean) and [program choice](../Rati/Bridge/ProgramChoice.lean) | `StructuralModel.toPolicyProblem` holds a predictor fixed in a final-action intervention. `modal_sound` checks both moves under program replacement. | The mechanism to hold fixed and which interventions a chooser may actually make. |

The deepest assumption is **which differences can be produced while holding
which other facts fixed, by what physical means**. A second assumption is
that the counterfactual comparison available to a modeler can also be made or
used at the relevant site. A third is that the resulting freedom belongs to
some persistent entity with a stake in its consequences. These assumptions
can come apart.

## The proof in three steps

### 1. A fixed alphabet admits a finest exact partition

[EditFactors](../Rati/Physics/EditFactors.lean) starts with an arbitrary
function $r:I^*\to X$ on finite edit words. Write $u_A$ for the subsequence of
$u$ retaining the letters in $A$. An **exact cut** satisfies, for every pair,

$$
r(u)=r(v) \quad\Longleftrightarrow\quad
r(u_A)=r(v_A)\ \land\ r(u_{A^c})=r(v_{A^c}).
$$

* The forward implication says that each separate result is determined by
  the joint one. Two names for the same toggle on a single bit violate this
  when put on opposite sides, even though the toggles commute.
* The reverse implication says that no further distinction is encoded in the
  joint execution. A recorder that retains the order of two edits distinguishes
  the words $ab$ and $ba$ even though their separate replays coincide.

This definition has content beyond testing each pair of generators. Consider
three toggles on two bits, flipping the left bit, the right bit, or both.
Each pair in isolation gives two independent coordinates. The three together
have a relation invisible to every pairwise test on the restricted alphabets.

**Why the cuts fit together.** Split a comparison by $A$, then split its
$A$ side by $B$. The three comparisons are on $A\cap B$, $A\setminus B$
and $A^c$. The last two are precisely the comparison on $(A\cap B)^c$ split
by $A$ again. Thus crossing cuts admit intersection. Complements are automatic.

Two letters belong together if no exact cut separates them. Even on an infinite
alphabet, isolating such a class on the letters of two finite words needs only
finitely many separating cuts. Hence every class is a cut. Peel these classes
off the two words to prove that their component results determine the full
result. Conversely, a union of classes then gives a cut. See `Cut.inter`,
`cut_component`, `reconstruct` and `cut_iff`.

**Why this is a product.** Given a desired local result from $u$ and the other
settings from $v$, execute $u_A v_{A^c}$. This replaces that coordinate.
Repeating for finitely many coordinates proves `attainable_iff`. Together
with `profile_eq_iff` this gives a bijection from reachable results to
individually attainable profiles of finite support. No arbitrary choice of
representative affects the profile. A replay can require starting over.
This does not yet give an in-place repair from the present state.

### 2. Changing the instruction language exposes a problem

Equality of word results determines the partition (`component_invariant`).
An injective recoding or an additional exact copy of the readout preserves it.
A passive trace or a set of reachable results contains less information.

[EditMacros](../Rati/Physics/EditMacros.lean) allows any number of new
instructions, each expanding to a word over the old ones, with the old
instructions still available. `range_extend` gives identical attainable
results. By `cut_extend_iff`, a proposed split survives exactly when it
restricts to an old cut and every instruction is invisible on the opposite
side, in every prefix and suffix context. An instruction may mention both
sides and undo all its work on one.

In particular, naming the composite of two effective edits as a single
indivisible instruction forces them together (`macro_fuses`). If we grant
that status to *all* composites, every effective old edit ends up in one
block. Closing the menu under composition and then treating every menu item
as elementary destroys the very distinction we were looking for.

There is also a symmetry obstruction **on paper**. Take the four translations
of a two-bit register, forgetting the original bit names and retaining only
composition and the identity baseline. Any two distinct nonzero translations
form a basis, hence give a two-factor decomposition. Automorphisms permute the
three nonzero translations arbitrarily. Every choice of two axes omits one,
so no such choice is invariant under all automorphisms. A unique list of
abstract factor *types* would still leave the physical axes undetermined.
The [blind toggle plant](../Rati/Physics/ControlTranslations.lean) formalizes
a related obstruction. Two explicit bases give valid operational splits
that no common system of coordinates can display together.

### 3. Cost can recover a privileged alphabet

For an effect $x$ let $c(x)$ be its minimum cost. Call a nonidentity effect an
**atom** when there are no nonidentity $y,z$ with

$$
x=yz,\qquad c(x)=c(y)+c(z).
$$

[EditCost](../Rati/Physics/EditCost.lean) proves the following.

1. Every effect has a minimum-cost word of atoms (`generate`). Split a
   non-atom and recurse on strictly smaller positive costs. Every menu
   implementing all minima at the stated prices must contain every atom
   (`required`). Minimum-cost words themselves need not be unique.
2. Evaluate atom words by multiplication. Given a cut, the two generated
   submonoids commute, because exchanging their words preserves both
   projections. Every effect has a unique pair of factors, by the two
   directions of the cut test. Project a cheapest word onto both sides.
   Their separate minima sum to at most its bill. Subadditivity gives the
   reverse inequality. This proves `split_of_cut`.
3. Conversely, in any additive internal direct product every atom lies on
   one axis. Otherwise its two projections would split it at equal cost.
   Commuting the axes past one another groups any word, and unique
   factorization gives the cut test (`split_iff`). The left submonoid
   determines the set of atoms on its side (`mem_side_iff`).

Thus the partitions above classify all cost-additive products. In particular,
a cost-preserving monoid isomorphism transports atoms and cuts, and hence the
blocks, up to relabeling. This last observation follows directly by applying
the definitions to the isomorphism and its inverse. The theorem does not
require a group, commutativity within a block, or a finite presentation.

**Sensitivity.** [The checked example](../examples/EditFactors.lean) works
for every pair of monoids. With separate charges, the two axes give an
additive split. With one tick for every nonidentity effect, no two nontrivial
factors can split additively. Their separate prices would sum to two. Even a
small strict discount can invalidate a proposed exact boundary. A macro
offered at the existing cost leaves the minimum cost function unchanged.
A faster physical operation can alter it.

The positivity assumption does work. With nonnegative rational displacements
under addition and cost equal to displacement, every positive effect splits
into two halves of equal total cost. There are no atoms. This is a paper
counterexample to simply dropping the discreteness assumption.

## From effects to an embedded decision

### The initial state can couple independent transformations

A description is **stable** if equal states stay equal after every common
continuation. A full deterministic machine state satisfies this. A current
sensor reading often fails. Given an experiment on words, the residual
response $F(u)(q,e)=P(uq,e)$ is stable and determined by any stable predictor
of the current response (`stable_future`, `determines_future`). This is a
semantic construction. Querying every suffix need not be physically possible.

[EditDynamics](../Rati/Physics/EditDynamics.lean) sharpens the result.

* `productModel_iff` says that stability plus the cut test is equivalent to
  representing reachable states by two jointly faithful stable descriptions,
  each ignoring every edit on the other side. Stability makes each next
  coordinate a function of its own previous value and the edit.
* `Cut.effect` and `component_effect_subset` imply that passing from
  transformations tested everywhere to their results at the baseline can
  merge components. For a stable description, `cut_iff_effect` gives the
  exact additional requirement. Whenever two words agree at the baseline,
  their two projections must also agree there. To see sufficiency, reorder
  each word into its two sides using the effect split. Equal first sides can
  be substituted before a common suffix. Exchange the sides and repeat.
* `kernel_iff_bounded` compares two stable descriptions. If one has $N$
  possible states, their equality patterns coincide everywhere exactly when
  they coincide on pairs of words each of length at most $N$. A shortest
  representative has length below $N$. Extend it by one edit and compare to
  another shortest representative. This proves the bound by induction, with
  no state bound on the other side. `cut_iff_bounded` specializes to the
  split test. Enumeration is finite for finite alphabets, potentially costly.
  The bound concerns states, not the number of sensor labels.

**A strict example on paper.** Let a register contain an element of a
nontrivial centerless group, such as the six permutations of three objects.
Allow left and right multiplication. The maps $x\mapsto a x b^{-1}$ form
two commuting families. If this map fixes every $x$, evaluation at the
identity gives $a=b$, then $a$ is central and hence trivial. Thus the pair
is uniquely determined by its transformation. But from the identity,
$(a,a)$ and doing nothing agree, even though the separate left edits differ.
All register states are reachable, so prefix tests detect the difference.
The effect split fails at this baseline. Knowing how transformations compose
does not tell a reasoner which projections can be recovered from its state.

### Which alternatives are actually available?

There are at least three different questions.

1. **Installation.** Which coordinates can an outside experimenter freely
   combine from reset? This is the product theorem.
2. **Continuation.** At a particular state, which replacements can be made
   by appending edits? For stable results the other coordinates stay fixed
   under edits in one block. In-place arbitrary replacement additionally
   requires reachability between every pair of local states. A write-once
   bit already separates these questions.
3. **Embedded control.** Can one procedure, using the information and
   actuators present at a site, implement the requested replacement in
   *every* compatible situation? Each situation having its own successful
   procedure need not suffice.

The third question has a simple reduction on paper to the existing
[decision memory](DECISION_MEMORY.md) test if a selector is given. Fix a
budget and a class of physically runnable local controllers. For context $e$
and target coordinate setting $q$, let $K(q,e)$ contain exactly the controllers
whose actual closed-loop execution attains $q$ within budget while preserving
the protected coordinates. A fixed selector seeing record $o(q,e)$ and
request $q$ exists exactly when

$$
\bigcap_{e:\ o(q,e)=s} K(q,e) \ne \varnothing
$$

for every reached pair $(q,s)$, assuming arbitrary selection on reached
records. Take an element of the intersection for sufficiency. Any working
selector supplies one for necessity.

Putting the selector inside the circuit changes the question.
[`serves_iff`](../Rati/Physics/ControlRequests.lean) derives an exact memory
test for one installation across all requests when their physical loading
leaves the same plant for each context and the loader cannot yet see that
context. [`service_cut_iff`](../Rati/Physics/ControlSharing.lean) shows how
a shared memory limit can couple every variable cell of the response table.
The corresponding [control products](CONTROL_PRODUCTS.md) also have a
different timing law. Across a parallel split, elapsed time is the maximum
of the two minimum durations when a one-tick wait is available.

An observable implementation can preserve all passive predictions while
changing the effect monoid. It can preserve the monoid while losing cheap
implementations. It can preserve both while changing where commands can be
issued. These comparisons call for different evidence.

### What must be added to obtain a game?

A patch to one execution, a register write, a replacement of shared source,
and a change to the code generator act at different times and can propagate
to different installations. Only meaningful protocols should appear as
available replacements. If an edit requires a precondition, the free word
model requires an explicit semantics for invalid requests. Turning them into
a shared error state can itself couple unrelated controls. Partial actions
or a category of typed transitions are natural alternatives.

To obtain a strategic model we still need to assign authority over deviations,
specify what participants can distinguish before acting, and supply preferences.
For example, the same four profiles of two bits can be stable under unilateral
flips at 00 yet unstable there under a joint replacement. Give both participants
the strict ordering $11 > 00 > 01 = 10$. The profiles and values are
unchanged. Which deviations count makes the difference. A transferable
utility bargain additionally assumes a comparison of gains across participants.

A token intervention can hold fixed a predictor that has already run. A
source intervention can change both predictor and execution. Policy selection
can couple observation branches. These are candidates for explaining the
different comparisons in CDT, FDT and UDT. The factor theorem picks no
privileged one. Logical dependence without a realizable common edit needs a
separate account of admissible changes to constraints. Nor does sharing
a signal or an edit determine the weights in a self-location score.

## Other routes and connections

These are research comparisons, separate from the Lean claims.

* **Causal abstraction.** Rubenstein et al., *Causal Consistency of Structural
  Equation Models* (2017), compare interventions across levels. Commuting
  diagrams are a good test of a proposed implementation map. For decomposition
  we also need to reflect distinctions and account for missing or cheaper
  replacements. I would use this route to transport a recovered split.
* **Automata and concurrency.** The residual construction is the
  Myhill–Nerode idea with general readouts. Mazurkiewicz traces and Zielonka's
  *Notes on finite asynchronous automata* study independence and distributed
  realization. Commuting swaps alone allow the shared-toggle obstruction.
  Allowing synchronized actions is the most promising way to study overlapping
  control beyond direct products.
* **Graph products and algebra.** Sabidussi and Vizing's unique factorization
  of connected graphs under Cartesian product suggests using the unlabelled
  transition graph. This can lose the fact that one command acts consistently
  at many vertices. A cost-additive monoid product retains that fact and
  permits directed irreversible effects. The symmetry example explains why
  retaining composition alone is still insufficient in general.
* **Cartesian frames and open games.** [Garrabrant, Herrmann and Lopez-Wild](https://arxiv.org/abs/2109.10996)
  give a language for boundaries once a choice interface is available.
  Ghani et al., *Compositional Game Theory* (2018), separate forward play
  from responses to continuations. These are useful downstream targets for
  the authority and information problem. Taking their strategy sets as
  primitive here would bypass that problem.

The [reconstruction theorem](../Rati/Physics/ControlTransport.lean) now
recovers the timed transformations up to a unique state translation from a
given duration-preserving monoid isomorphism between nonempty resettable
systems that can wait. A next question is how much of this survives when
separate computations have private inputs and can communicate only by
changing a shared part of the plant.

## Checking the formal claims

```sh
lake build Rati.Physics.EditFactors Rati.Physics.EditDynamics \
  Rati.Physics.EditMacros Rati.Physics.EditCost examples/EditFactors.lean
```

The definitions and proofs live in `Rati.Physics.EditFactors`. The example
uses the nested namespace `Examples`. The classification is mathematical,
with classical set membership in the replay operation. There is no claim of
an efficient search algorithm or of a physical procedure for measuring all
minimum costs.

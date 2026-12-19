# Which settings can the computation actually prepare?

Take a system with a local bit $b$ and a display $s$. Our only edit toggles
$b$. On release, the system copies $b$ to the display.

Two register descriptions fit the edit perfectly. We can call the register
$b$, or call it $b\oplus s$. **Arbitrary initialization** in the first
description lets us force a constant display. In the second it lets us keep
or negate the original display. These are different menus on the same
external states. The toggle itself cannot force **any** of these uniform
histories from an unknown start. Every finite sequence of toggles is a
permutation, so both hidden bit values remain possible.

[The checked example](../examples/ControlRegister.lean) motivates three
separate questions.

1. What part of the state can survive every edit unchanged?
2. Does the rest admit a single register description across contexts?
3. Which interventions actually work from every hidden start?

Here the primitives are a whole state $X$, a collection of labelled edits
$a:X\to X$ and, when needed, an ordinary step $F:X\to X$. Labels have
global meaning. A word $w$ issues its edits in order, without feedback.
$w(x)$ denotes the resulting state. The ordinary dynamics begins after the
last edit. This is a hypothesis about accessible operations and their timing.
[Control programs](CONTROL_PROGRAMS.md) puts the issuer inside an autonomous
machine and bounds how many states it needs. [Closed control](CLOSED_CONTROL.md)
also considers what a given machine can deliver without being redesigned.

## Recovering the boundary

Draw an edge $x\to a(x)$ for every edit. For this first step only, forget
direction and take the connected components. Let $e:X\to S$ send a state to
its component, called its **context**. This is the finest unchanged
description in an exact sense. A readout $r$ is unchanged by every edit
if and only if there is a unique $h$ with $r=h\circ e$.
See [`EditAction.invariant_iff`](../Rati/Physics/ControlRegister.lean).

A context need not be physically separate hardware. It can be a parity,
a conserved quantity, or any combination of state variables. An edit can
be irreversible even though the graph used for this quotient is undirected.

Write $X_s=e^{-1}(s)$. A register consists of labels $b:X\to M$ such that
every value of $M$ occurs exactly once in each $X_s$, and equal labels stay
equal under any one edit. Equivalently, $x\mapsto(b(x),e(x))$ is a bijection
and each edit acts by a single function on $M$ while fixing $S$.

For nonempty $X$ there are two exact tests.

| Question | Condition on the labelled action tables |
|---|---|
| Does such a register exist? | All $X_s$ are mutually isomorphic by bijections commuting with each edit. |
| Is the register unique up to a single global relabelling? | Such isomorphisms exist, and there is just one between each pair of **distinct** contexts. |

[`register_iff` and `canonical_iff`](../Rati/Physics/ControlRegister.lean)
use one reference context as the register. Choosing identifications with the
reference gives coordinates. Conversely every proposed identification
between two different contexts can occur in a layout. Thus even one
ambiguous pair obstructs uniqueness. With just one context, permutations
of register labels are already global.

### A test using words

Suppose each point can reach every other point in its context by directed
edits. Two points $x,y$ in different contexts are possible counterparts
exactly when

$$
u(x)=v(x)\ \Longleftrightarrow\ u(y)=v(y)
\quad\text{for all words } u,v.
$$

The map $u(x)\mapsto u(y)$ then extends this one match to a unique
isomorphism. Hence a canonical register exists exactly when each point has
exactly one match in each other context. On finite $X$ both words can be
restricted to length at most $|X|$. If the edits are uniform and can merge
each pair within a context, uniqueness follows under the same reachability
assumption. See [`Mobile.canonical_iff` and `matches_iff_bounded`](../Rati/Physics/ControlAnchors.lean).

A unique relabelling works for **every** possible ordinary step $F$.
[`Canonical.transport`](../Rati/Physics/ControlLayout.lean) transports the
closed law in register coordinates, the timed replacement menu and the
test for a product of machines. A many-to-one reduction of memory has
different consequences. The redundant latch in
[`ControlRegister.lean`](../examples/ControlRegister.lean) preserves the
external effects of the given machine but supplies an extra sensor under
controller replacement. Removing it changes what new code could do.

## What if only the external readout is known?

First drop the information in the edit labels. Fix a product $M\times S$
and the physical step $F$. Only the second coordinate is specified as
an external reading. How much do we know about **uniform initialization**
of the first coordinate?

Every invertible change of coordinates preserving the reading has the
form $(m,s)\mapsto(c_s(m),s)$ for a unique family of permutations $c_s$.
Conjugate the step by this map. All physical trajectories are preserved.
But setting the same new label $m$ across contexts now selects the old
values $c_s(m)$. This characterizes the entire ambiguity under these
assumptions ([`chart_iff` and `recode_run`](../Rati/Physics/ControlLabellingClosed.lean)).

Let $R(m,s)$ be a response, for example the whole sequence of future
external readings. A proposed profile $f(s)$ is **possible** if some
layout admits a common initial label. With nonempty $M$ this just means
that for each $s$ some $m_s$ gives $f(s)$. The more demanding question
is whether the profile occurs in the menu of **every** layout.

$$
\forall c\ \exists m\ \forall s,\qquad R(c_s(m),s)=f(s).
$$

The label can depend on the layout. This quantifier order tests what
the menus have in common. It gives no method of choosing a label in
ignorance of the layout.

**Finite test.** Count mismatches with multiplicity,

$$
b(f)=\sum_s |\{m\mid R(m,s)\ne f(s)\}|.
$$

The smallest number of successful labels over all layouts is exactly
$\max(0,|M|-b(f))$. Thus membership in every menu is equivalent to
$b(f)<|M|$. Each mismatch can rule out one label. Conversely, assign
different mismatches to distinct labels until one supply runs out.
Within each context this prescribes a partial bijection, which can
be completed to a permutation. See [`lower` and `sharp`](../Rati/Physics/ControlLabelling.lean).

**Infinite test.** For any nonempty context set the exact criterion is

$$
\exists s,\qquad
|\{m\mid R(m,s)=f(s)\}|
>
|\{(t,m)\mid t\ne s,\ R(m,t)\ne f(t)\}|.
$$

One column has more successes than all failures available elsewhere.
When $M$ is infinite a partial injection can use up a whole column and
leave no room for its successes. With one context and a unique successful
natural number, every permutation has a successful label even though
there are infinitely many failures.
[`forced_iff_dominates`](../Rati/Physics/ControlLabellingCardinal.lean)
proves necessity as well. If every failure set is smaller than $M$,
partial assignments extend. If exactly one has size $|M|$, fix it first
and try to defeat its remaining successes using the other columns.
Two full-size failure sets suffice to defeat the profile.

**Consequence for decomposition.** The common profiles can vary at
**at most one context**, with no finiteness hypothesis. If two profiles
differed in two columns, compare the sets of labels realizing both entries
of each profile. In one column, exchange the smaller set with a subset
of the larger. This eliminates its profile. The same exceptional column
works for the entire menu. Moreover the initialization menu itself is
identifiable exactly when the original table varies with the register
in at most one context ([`oneSite` and `identifiable_iff`](../Rati/Physics/ControlLabellingLimits.lean)).

Every partition of the input contexts consequently permits recombination.
Yet if there are two distinct common histories of the external state,
the external state has **exactly one physical factor**. In a nontrivial
product, a change to one output coordinate must recur when the other
input coordinate varies. One disagreement confined to a single input
rules that out. The [proof](../Rati/Physics/ControlLabellingProduct.lean)
applies to any family containing such a pair of transformations.

For finite machines [`assuredSeeds`](../Rati/Physics/ControlLabellingCheck.lean)
computes names for all common histories in the original coordinates.
It tests just one row per seed, since the original layout is one of the
possibilities. Prefixes of length $|M\times S|-1$ distinguish any
distinguishable pair of runs. `assuredTest` plugs this menu into the
physical factor search. In the [example](../examples/ControlLabelling.lean)
a two-bit display either stays unchanged or jumps from `00` to `11`
while leaving all other inputs alone.

## The reachable part of a register

A reset word sends any two states with the same context to the same
result. It preserves the context. Such a word realizes a section
$p:S\to X$ with $w(x)=p(e(x))$. In Lean, `E.Setting` consists of just
these sections, identifying different words with the same results.

Suppose at least one reset exists. Then the following conditions are
equivalent for every set of acceptable final states $D$.

* A single word sends all starts into $D$.
* A realizable section takes its values in $D$.

The underlying trick in [`can_iff_setting`](../Rati/Physics/ControlPreparation.lean)
is to prepend a reset to a word that already works from all starts.
The union of realizable sections is the least set meeting every context
and closed under further edits. When every state occurs in such a section,
a canonical register exists exactly when two different sections never
coincide in even one context (`canonical_iff_faithful`).

For example, give an edit label two bits and write its first or second bit
depending on the context. Every state is preparable. Some distinct sections
coincide in the first context and disagree in the second. There is no
common register for this labelled action (`Collision.no_register`).

With a register layout and nonempty state space, the sections are in
bijection with its **writable** values, those settable uniformly by a word.
If a reset exists, the observable histories obtained by the edits are
exactly the histories of those values. This works even when there are
multiple layouts. [`Register.controls_split`](../Rati/Physics/ControlPreparedProduct.lean)
shows that the physical splits computed this way agree.

## Knowing the edits narrows the ambiguity

Restore the requirement that a register respect every named edit. Suppose
at least one such register exists and $X$ is nonempty. Compare three tests
for a postcondition.

* In one particular layout there is a label that works in every context.
* In every admissible layout there is some such label.
* One word of edits works from every physical start.

The third implies the second, even when the edits have no reset. Start
with any common label in a given layout and follow the word. Edit
compatibility gives the same final label in every context. The word
works everywhere, so every point carrying this label satisfies the goal.

The last two tests agree on **all postconditions** exactly when each point
can be prepared in its own context. With two or more contexts, the same
condition is necessary and sufficient for agreement on whole external
histories for **every ordinary step** $F$.
See [`robust_iff_can_forall` and `initialized_eq_iff`](../Rati/Physics/ControlInitialization.lean).

For necessity, select an inaccessible point $x$. Leave it fixed. Send
every other point of its context to a fixed point in a different context,
and leave all other contexts alone. This step is idempotent. Every layout
can keep the external reading unchanged forever by choosing the label
of $x$. A word doing the same would have to prepare $x$ in its context,
contrary to the assumption. With just one external context every history
already agrees.

## What if nothing can reset the register?

A word still guarantees membership in its image $I_w=w(X)$. One can
guarantee $D$ precisely when some $I_w\subseteq D$. On a finite state
space there is a precise description of the strongest guarantees.

* The inclusion-minimal attainable sets are exactly the images of
  **minimum cardinality**. Call this cardinality the minimum rank.
* An image has minimum rank exactly when no further word can merge two
  of its distinct states.
* Any minimum-rank word maps every minimum-rank image bijectively onto
  its own image.
* A common reset exists exactly when each pair in the same context can
  be merged by some word. Different pairs can have different witnesses.

The [proofs](../Rati/Physics/ControlRank.lean) use two facts about
concatenation. The image of $uv$ is $v(I_u)$, and is contained in $I_v$.
Prepending a minimum-rank word to any successful preparation gives an
equally successful minimum-rank one. Once the rank is minimal it cannot
fall further. These arguments are related to synchronization and
minimum-rank words in deterministic automata.

An intervention can specify a whole external history
$f:\mathbb N\to S\to S$. The implementation condition is

$$
\exists w\ \forall x,n,\qquad e(F^n(w(x)))=f(n,e(x)).
$$

On finite $X$ it suffices to find a minimum-rank image $D$ on which
$e(F^n(z))=f(n,e(z))$ for all $z\in D$ and all times. The remaining
uncertainty may be irrelevant to the observation. In the
[partial-register example](../examples/ControlRegister.lean), the first
bit can be written and the second can only be toggled. No word erases
the second bit. Either constant display can still be implemented forever
after the first ordinary tick.

### Can we still recover a writable coordinate?

Join states that belong to the same minimum image. Connected components
give the **finest autonomous readout admitting a reset**. The writable
values of that readout capture every attainable postcondition exactly
when distinct minimum images are disjoint. If they overlap we can keep
the physical state together with a record of a minimum image containing
it. This gives a smallest implementation with a writable coordinate and
bijective transport of the remaining uncertainty.

[Writable control](WRITABLE_CONTROL.md) gives the construction, universal
property and exact memory tests. In a writer with an unknown faulty pair
of letters, one extra bit suffices when updates see the physical state,
while blind updates can require arbitrarily many values.

## Two different decomposition questions

**Can we choose acceptable sets separately in different contexts?**
A request gives a subset of $X_s$ for each $s$. A cut of the contexts
is independent when splicing any two attainable requests across it is
attainable. For finite $X$, it suffices to check splicing just the
minimum-rank images, represented by their intersections with the contexts.
Minimal impossible partial requests on this smaller relation generate a
conflict graph. Every independent cut is a union of its components and
conversely. See [`cut_iff_blocks`](../Rati/Physics/ControlGuarantees.lean).

With a common register, either there is only one strongest guarantee or
all contexts are coupled for this question. Each context reveals the
entire set of possible register values after a word. One cannot splice
two distinct strongest guarantees across a nontrivial cut
(`Register.guarantee_cut_iff`).

**Does the external state split into independently controllable parts?**
Here the objects to be split are the transformations of $S$ through time.
There need be no named coordinates. For finite nonempty $X$ and a nonempty
history menu, [`controls_product_iff`](../Rati/Physics/ControlPreparedProduct.lean)
gives a product accounting for all valid splits exactly when every pair
of valid replacement operations satisfies interchange. This needs neither
a reset nor a register layout. [Closed control](CLOSED_CONTROL.md) explains
the equation and how to recover the factors. A partition of contexts and
a product of the state space answer different questions.

## Finite search

[`prepare?`](../Rati/Physics/ControlPrepareSearch.lean) searches reachable
subsets of $X$ and keeps a shortest witness for each. The empty word is
allowed. A successful word of length less than $2^{|X|}$ always suffices
when the goal is achievable. Search stops at saturation. The alphabet
list has to contain every permitted edit.

| Lean operation | Certified result |
|---|---|
| `E.prepare? alphabet goal` | Returns a shortest word or proves the postcondition impossible from all starts together. |
| `E.strongest alphabet` | Lists precisely the minimum-rank images. |
| `E.program? F read g alphabet` | Returns a shortest preparation for the whole visible law $g$ or detects its impossibility. |

For the [last test](../Rati/Physics/ControlProgram.lean), the readout
$r:X\to Y$ must be preserved by the edits. The target is
$r(F^n(w(x)))=g^n(r(x))$ for all starts and times. To identify acceptable
post-preparation states, compare the ordinary and requested dynamics on
their disjoint union. It is enough to test positions
$0\le n<|X|+|Y|-1$. Thus the search decides a statement about **all**
future times. Neither the powerset bound nor enumerating the alphabet
is meant to be efficient for large machines.

```sh
lake build examples.ControlRegister
lake build examples.ControlLabelling examples.ControlMarked
```

The finite tests, proofs and examples above concern deterministic systems.
An edit vocabulary still has to be justified by the device and the
experiment. A component of the resulting control menu carries no assumed
preferences, objective or beliefs.

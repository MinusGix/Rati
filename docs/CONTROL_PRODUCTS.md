# When does local control determine its own components?

Two blind four-state machines each admit every transition between known
states in one tick. One can independently set, clear or preserve either bit.
The other can toggle any subset of the bits. The first has two intrinsic
factors. The second supports *incompatible* factorizations. An unlabelled
reachability graph cannot tell them apart.

The extra information we use is **which transformation one circuit can
perform uniformly across all starting states, at each exact deadline**.
The input to this analysis is the [embedded control model](EMBEDDED_CONTROL.md)
with one shared sensor, arbitrary deterministic controller design and
unrestricted register size. A new design can be used for each transformation.
The sensor, transition law and notion of time stay fixed.

[Closed control](CLOSED_CONTROL.md) treats the stronger requirement that a
single initial setting give a specified **whole history**. For an arbitrary
partition of the bits, there is a machine in which all bits are independent
at each deadline while exactly that partition survives for histories.

## Main result

Let $E_n$ be the set of functions $S\to S$ realized after $n$ ticks.
A split means that the state has two independent parts, each program acts
separately on them, and any two programs taking the same time can be combined
in that time, taking one part from each. We ask for **one product accounting
for every valid split**. Any number of factors, including just one, is allowed.
Every factor must distinguish some states.

For a nonempty **finite** plant with nonempty commands, the answer is
particularly simple. Write $d(x,y)$ for taking the first part of $x$ and
the remaining part of $y$ in one proposed split. Then

> A full product exists exactly when every pair of valid splits satisfies
> the interchange law
>
> $$
> d(e(x,y),e(z,w))=e(d(x,z),d(y,w)).
> $$
>
> When it exists, its factors and the state distinctions each one records
> are unique up to relabeling. Each valid ordered split is a unique subset
> of these factors.

See [`hasProduct_iff_interchange` and `CutView.uniqueFactors`](../Rati/Physics/ControlFull.lean).
Finiteness of the algebra of central splits suffices. The
[general test](#infinite-products) separates three additional obstructions
in infinite systems. No preference ordering, probability law, player label
or initial partition of state variables enters the theorem.

### What is being split?

[`Decomposition`](../Rati/Physics/ControlDecomposition.lean) comprises a binary
operation $d$ on states and four laws.

1. $d(x,x)=x$.
2. $d(d(x,y),d(z,w))=d(x,w)$.
3. Every $f\in E_n$ preserves it, so $f(d(x,y))=d(f(x),f(y))$.
4. If $f,g\in E_n$ then the function $s\mapsto d(f(s),g(s))$ is in $E_n$.

The first two are the rectangular band laws. Declare $x,y$ equal on the
left if $d(x,-)=d(y,-)$, and similarly on the right. There is exactly one
state with the left of $x$ and the right of $y$ (`product`). Law 3 forbids a
program from transmitting a distinction from one part to the other. Law 4
requires the freedom to combine two whole effects, including their timing.

This is stronger than independence of final readings in a particular
experiment. The mixed state is a mathematical reconstruction. A physical
command to copy from a second live machine is a further requirement.

### Why interchange, and how are the factors recovered?

In any common coordinate system, both sides of the interchange law take
the same entries from the four states. Failure at even one quadruple rules
out *every* faithful common description by coordinate cuts.

A split is **central** if it interchanges with all valid splits.
[`Center`](../Rati/Physics/ControlCenter.lean) is a Boolean algebra. Flipping
the inputs gives complement. The intersection of $d$ and $e$ takes
$d(e(x,y),y)$. A smaller element remembers fewer distinctions. This algebra
exists even when some other valid splits are incompatible.

When the center is finite, take its atoms, the minimal nonzero elements.
Each atom $a$ reads the coordinate $x\mapsto a(x,-)$. No baseline is needed.
[`ControlIntrinsic`](../Rati/Physics/ControlIntrinsic.lean) establishes the
following.

* These coordinates together distinguish states. Subsets of atoms are in
  order-preserving bijection with central splits (`powerset`).
* Arbitrary choices of a state for each atom determine a unique combined
  state (`assemble_states`). At every fixed horizon, choices of one available
  effect per atom determine a unique combined transformation across **all**
  starting states (`assemble_effects`). Programs implementing it can differ.
* Exactly the central splits are displayed as cuts of those coordinates
  (`central_iff`). If every pair interchanges, that includes all valid splits.

For uniqueness, an independent nonconstant site in a presentation covering
all splits supplies a singleton cut. It cannot have a smaller nonzero central
part. Such a part would itself be a nonempty proper subset of that singleton.
Conversely each central atom must contain a site, so it equals its singleton
cut. [`matchFactors`](../Rati/Physics/ControlFull.lean) shows that the
corresponding state equivalence relations agree.

### Why toggling differs from writing

[`Translations`](../Rati/Physics/ControlTranslations.lean) compares the usual
two-bit coordinates with the first bit and the parity of the two bits.
Both can be independently varied by blind toggles. Their selectors are

$$
d(x,y)=(x_1,y_2),\qquad
e(x,y)=(x_1,x_1\mathbin{\oplus} y_1\mathbin{\oplus} y_2).
$$

They violate interchange. The center has only the two trivial splits.
Its single atom groups the entire register while noncentral splits still
exist. The [executable check](../examples/ControlCompute.lean) finds eight
ordered splits including the trivial two. A machine with independent
write-or-hold commands instead has the two original bits as its atoms.

**A sufficient physical condition.** For every pair $x,y$, suppose some
available transformation merges them at a deadline that also permits doing
nothing. The transformation and deadline can depend on the pair. This
forces every split to be central (`central_of_synchronizing`). Merge two
pairs by successive programs, then use one proposed split to apply this
erasure on its right half alone. The other split preserves that partial
erasure by law 3. Its left output therefore ignores both competing right
inputs. Repeat on the opposite half to obtain interchange.

One common reset alongside an idle program is enough. A
[write-once array](../Rati/Physics/ControlCapacity.lean) can set all bits
to true and hence synchronize. If it has any bits, it cannot restore an
unknown state to all false. Reaching a target from each **known** start,
as the toggles can, is weaker still.

## When sites are given

Suppose a proposed description records $v_i(s)$ at each site. It may
discard some physical information. A group of sites is **autonomous** if
two states agreeing on those sites continue to agree there under every
common feedback program at every deadline.

[`autonomous_iff`](../Rati/Physics/ControlAutonomy.lean) reduces this
quantification to two observations about the underlying machine.

1. Every single fixed command preserves agreement on the group.
2. Wherever a future choice can still change the group, the current sensor
   reading is determined by the group. Formally, some common finite word of
   commands followed by a choice between two commands can make a difference.

The second condition includes preparatory delays. A program can remember
an outside signal and use it later, even if changing the very next command
has no effect. When no such future choice remains, extra readings are harmless.

[`parallel_iff_uniform`](../Rati/Physics/ControlProduct.lean) says a cut
works at **all** deadlines exactly when both groups are autonomous, actual
state profiles can be spliced, and for any two raw commands there is **one
raw command** matching the first on one side and the second on the other
at every state. This uniformity follows even though feedback is allowed.
If both sides have choices, the shared sensor must be constant over the
union of states from which either side has a future choice.

With finitely many named sites, [`canonical`](../Rati/Physics/ControlComponents.lean)
gives a unique finest partition classifying every parallel cut exactly when
the entire description is autonomous. Faithful descriptions automatically
pass. Build the components by joining sites for three reasons.

* A minimal impossible joint state involves both sites.
* A minimal impossible joint command response involves both. Compare the
  **whole transformation** at each site over all initial states.
* Varying the state coordinates in one conflict block can alter another
  site's next value under the same command, or change the sensor where a
  future command can still affect that site.

For the last test vary a whole group from the first test, since even changing
a single field can be physically impossible. The equivalence closure of these
links is exact (`parallel_iff_links`). At any deadline the individually
feasible transformations of the components can all be combined (`assemble`).

**A sensor can remove a boundary.** In [the checked example](../examples/Control.lean)
the controller writes both bits. When blind it has two factors in the named
description. Reading the old first bit lets it copy that bit into the second,
breaking autonomy. In general, if the shared sensor distinguishes two states
with future choices, every site admitting a choice belongs to one component
(`active_together`). This concerns the powers of **one unrestricted shared
controller**. Separate circuits with private sensors have a different menu.

## Infinite products

There are three levels of representation. Each requires more than the last.
Assume nonempty states and commands.

| Representation | Exact test |
|---|---|
| All valid splits are cuts of some common faithful coordinates. | Pairwise interchange. |
| Every subset of the representing nonconstant coordinates also defines a valid split. | Interchange, central atoms distinguish all states, and every subset of those atoms occurs as the support of a central element. |
| Every combination of individual states and of equal-time transformations can also be assembled. | Interchange, central atoms distinguish all states, and both the state profiles and the one-tick effect profiles on the atoms have finite character. |

See [`commonCoordinates_iff`](../Rati/Physics/ControlSpectrum.lean),
[`hasCuts_iff`](../Rati/Physics/ControlCuts.lean) and
[`hasProduct_iff`](../Rati/Physics/ControlFull.lean). The latter two
representations have the same unique site names up to bijection, the central
atoms. At the third level the condition about subsets follows automatically.

Here finite character means every partial prescription that cannot be
completed has a finite restriction that cannot be completed. Each atom is
already an independent cut. Thus any finite collection of individually
possible values can be combined. Finite character promotes this to arbitrary
assembly. Conversely, in a full product every infeasible partial profile
has an impossible single entry. The one-tick test propagates by induction.
Combine the first commands for each reading and recursively combine the
continuations. Autonomy lets each continuation ignore the other components'
changes of state (`CombinesAt.all`). For finite commands the effect condition
comes for free (`hasProduct_iff_finite_commands`).

### These obstructions occur in actual plants

* **No smallest parts.** In [`Masks.plant`](../Rati/Physics/ControlMasks.lean)
  states are the elements of any Boolean algebra $B$. A blind command
  $(u,v)$ sends $s$ to $(s\wedge u)\vee v$. This permits waiting and every
  constant reset. **Every Boolean algebra occurs** as the resulting center.
  A proposed split is determined by its mask $d(\top,\bot)$, since preserving
  meet with $x$ forces $d(x,\bot)=d(\top,\bot)\wedge x$. Each mask $a$ gives
  the split $(x\wedge a)\vee(y\wedge\neg a)$. The plant has a full product
  exactly when $B$ is isomorphic to a powerset. For tests on infinite bit
  streams decided from a finite prefix, every nonempty test splits on a
  further bit. There are no atoms, though all splits are compatible
  ([`atomless_example`](../examples/ControlMasks.lean)).
* **States fail to assemble.** Permit only finitely many true bits in an
  infinite array and allow erasing any subset. Every combination of local
  erasures works. The individually available true settings have no joint
  state ([`Sparse.States`](../examples/ControlSparse.lean)).
* **Transformations fail to assemble.** Allow all bit patterns and allow
  each command to set, clear or hold any bits, but invert only finitely
  many. All resets, waiting and all binary splits still work. No single
  tick can invert every unknown bit
  ([`Sparse.Commands`](../examples/ControlSparse.lean)).

The last two examples have **all** the binary cuts on the displayed bits,
and those account for every valid split. Changing coordinates cannot repair
the missing combinations (`CutView.product_iff`).

### Common coordinates when there are no atoms

[`ControlSpectrum`](../Rati/Physics/ControlSpectrum.lean) uses the Stone space
of the center. A point $i$ is a prime ideal. A central split $d$ determines
the region of points whose ideals omit $d$. Identify states at $i$ if they
agree on some such $d$. The resulting quotient value is called a germ.

The central splits on which two distinct states agree form a proper ideal.
Extending it to a maximal ideal gives a point distinguishing the states.
Thus the germs jointly distinguish all states. Each central split acts by
selecting the first input on its region and the second elsewhere. Conversely
every operational split acting by coordinate selection here is central.
This proves the first line of the table without any finiteness assumption.

Any finite list of distinct points admits independent choices of states
and equal-time transformations. For a prescribed local effect at *every*
point, [`assemble_germs_iff`](../Rati/Physics/ControlSpectrum.lean) is exact.
Around each point there must be a region containing it and a **single**
timed program satisfying the prescription throughout that region. The
solvable regions form an ideal. If it omitted the whole space, a maximal
ideal extending it would give an uncovered point. Faithfulness makes the
resulting transformation unique.

[`fullSpectrum_iff`](../Rati/Physics/ControlCompact.lean) shows that arbitrary
state assignments to **all Stone points** work exactly for a finite center
on a nonempty plant. With full assembly one can choose two states differing
at every point carrying a distinction. Agreement anywhere would give a
nonempty region where the states agree, which must contain a point carrying
a distinction. Hence the states differ everywhere. Changing just one point
between them would then isolate it. Compactness forces a discrete spectrum
to be finite. An infinite array of independently writable bits illustrates
the significance of the index set. Its ordinary bit positions give a full
product, while assigning values independently to all Stone points fails
([`infinite_bits`](../examples/ControlMasks.lean)).

## What the monoid of interventions remembers

An [`Effect`](../Rati/Physics/ControlEffects.lean) is a transformation in
some $E_n$. Multiplication means execute the first program and then the
second. Let $\tau(f)$ be the least possible duration. It is subadditive and
vanishes exactly on the identity. The [additive edit theorem](EDIT_FACTORS.md)
therefore applies to these locally realizable effects.

**What makes an edit elementary in time?** A nonidentity effect is an atom
of this cost if and only if *every fastest implementation* needs more than
one reached register value across *every interior tick* (`Effect.atom_iff`).
A singleton boundary permits independent execution of the prefix and suffix,
so the effect factors at equal total cost. Conversely such a factorization
supplies a fastest implementation with a singleton register at the join.
Information written into the plant may remain there. In the
[countdown example](../Rati/Physics/ControlGate.lean), for any positive
duration the plant can erase a datum until the final gate opens. Restoring
it on time needs room for the entire data alphabet at each interior tick.
An elementary effect can take arbitrarily long.

An atom of **cost** is a transformation. An atom of the **center** is a
component of state. They answer different questions.

### Parallel latency

Suppose $E_1$ contains the identity. This can itself use feedback. Any
implementation can now be padded to a later deadline. A physical split
gives two commuting submonoids, each fixing the opposite side. Every effect
factors uniquely into these two parts, with

$$
\tau(fg) = \max(\tau(f),\tau(g)).
$$

To see the upper bound, wait on the faster side and merge. For the lower
bound, combine a fastest joint implementation with waiting to extract each
projection. See [`Parallel.maxSplit`](../Rati/Physics/ControlLatency.lean).
For the same positive integral cost, *any* nontrivial maximum-time product
precludes *every* nontrivial additive product, even along different axes
([`MaxSplit.no_additive`](../Rati/Physics/EditParallel.lean)).

**The converse needs an assumption.** If a single program can force each
specified target state from all starts, the plant is `Resettable`. With
this and waiting, [`maxSplit_iff_decomposition`](../Rati/Physics/ControlResets.lean)
recovers a unique physical split from every maximum-time product. For a
finite center, `canonical_maxSplit` classifies all such products by unique
subsets of the central atoms. [`CutView.maxSplit_iff`](../Rati/Physics/ControlCuts.lean)
does the same on any presentation of all the binary cuts. A nontrivial
maximum-time product under reset and waiting forces the shared sensor to be
constant (`maxSplit_blind`).

A weaker hypothesis allows an exact test. Suppose each pair of states is
reachable at equal times from a common start, allowed to depend on the
pair. With waiting, a proposed maximum-time product is physically represented
exactly when equality of two results at any start implies equality of their
two separate projections there. One generating start suffices if available
([`representable_iff`](../Rati/Physics/ControlDescent.lean)).
In the [discard example](../examples/ControlDescent.lean) one command
applies the same unary Boolean function to all present bits and can discard
the second bit. These operations form a maximum-time product. From $(0,1)$
the identity and constant zero agree after discard and disagree without it.
The corresponding physical split does not exist.

### Bounds and changes of implementation

If every pair has a common start as above, a finite command alphabet makes
the center finite even for infinite plants. A split determines a rule for
mixing pairs of commands. Replaying that rule from a common start determines
the selector on any pair of states. Each of $k$ central atoms needs two
distinct local command effects, and all combinations must fit in the raw
alphabet. Thus at least $2^k$ commands are necessary. For a blind resettable
plant with one-tick waiting the bound is $3^k$. An idle operation and two
noncommuting commands are necessary locally. Both bounds are attained by the
[bit arrays](../Rati/Physics/ControlCapacity.lean). See the proofs in
[`ControlAlphabet`](../Rati/Physics/ControlAlphabet.lean).

[`simulates_iff`](../Rati/Physics/ControlSimulation.lean) tests a proposed
state translation. If the concrete sensor determines the abstract reading,
every timed abstract program can be emulated exactly when each abstract
command has a uniform one-tick implementation.

For nonempty resettable systems, constant maps are the right zeros of the
effect monoid in execution order. Hence any monoid isomorphism induces a
unique state bijection intertwining the actions. If durations are preserved
and both plants can wait, it also recovers all exact-time menus. These
equivalences transport the center, its atoms and which pairs of states each
atom distinguishes ([`reconstruct_timed` and `same_component`](../Rati/Physics/ControlTransport.lean)).
This does not identify internal wiring, code size or the memory needed to
serve multiple requests in one installation.

## Check the results

```sh
lake build Rati.Physics examples.ControlCompute examples.ControlDescent \
  examples.ControlMasks examples.ControlSparse
lake env lean examples/ControlCompute.lean
```

[`partition?`](../Rati/Physics/ControlCheck.lean) classifies supplied finite
coordinates or reports that even the entire description is inadequate.
[`factorOps` and `hasCommon`](../Rati/Physics/ControlCompute.lean) start
without supplied coordinates. They enumerate pairs of projections onto a
reference state, test the resulting cuts and check interchange. The answer
is independent of the reference. The search is intended for small finite
plants.

The proof techniques have precedents in rectangular bands and factor
congruences, Stone representation of Boolean algebras, synchronizing
automata and contingent planning. These are mathematical connections.
The Lean statements concern the specified intervention model. They supply
no criterion for assigning ownership of a controller or choosing goals.

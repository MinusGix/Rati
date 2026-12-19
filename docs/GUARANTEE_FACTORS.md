# Independent guarantees and physical components

Fix a finite nonempty system with deterministic commands. A blind word
acts on every starting state. There is no deadline. A **mark** is a
minimum image of the whole state space under a word. These are the
strongest [guarantees](WRITABLE_CONTROL.md) the controller can enforce.

## Two different products

A physical split takes the first component from $x$ and the second from
$y$ by an operation $d(x,y)$. It must satisfy
$$
d(x,x)=x,\qquad d(d(x,y),d(z,t))=d(x,t).
$$
Each command $a$ must preserve $d$, and each of the two transformations
$x\mapsto d(ax,x)$ and $x\mapsto d(x,ax)$ must be implementable by some
word. [`actions_split_iff_masks`](../Rati/Physics/ControlEditCheck.lean)
shows this suffices to combine arbitrary word actions on the two parts.
One product accounts for all physical splits exactly when they satisfy
[pairwise interchange](CONTROL_PRODUCTS.md).

Every command sends a mark bijectively onto another mark. A word reaching
a mark from all starts sends every mark to that one. Thus on the space
of marks **every value is writable**. The
[canonical product theorem](../Rati/Physics/ControlMarkProduct.lean)
`marks_product` always applies there. Every physical split descends to
a split on marks by
$$
\bar d(B,C)=\{d(x,y)\mid x\in B,\ y\in C\}.
$$
Even incompatible physical splits induce compatible splits of marks.
[`adaptive_product`](../Rati/Physics/ControlAdaptive.lean) gives the
corresponding conclusion for guarantees under feedback by using whole
finite feedback plans as the available interventions.

## What can be recovered?

Suppose products exist at both levels. Write $I$ for the physical
factors and $J$ for the factors of the mark system.
[`mark_factors`](../Rati/Physics/ControlMarkFactors.lean) constructs a
**unique** function $q:J\to I$ such that choosing physical factors
$B\subseteq I$ chooses exactly $q^{-1}(B)$ on marks.
[`Assigns.lift_iff`](../Rati/Physics/ControlMarkProjection.lean) proves
that precisely the unions of fibers of $q$ lift. A physical factor is
missed by $q$ iff the projections of all marks onto it are identical.
The lift, when it exists, is unique for every mark split iff $q$ is onto.

There is a sufficient test for existence and uniqueness on the physical
side. Require that every state belong to a mark. Draw an undirected edge
from $(x,y)$ to $(ax,ay)$ for each command $a$. Require each component
to contain a pair $(z,z)$. [`Diagonal.product`](../Rati/Physics/ControlPair.lean)
and [`Diagonal.grouping`](../Rati/Physics/ControlMarkProjection.lean)
then give a physical product and a surjective assignment. The proof
propagates equality from the diagonal. Backwards propagation works
because candidates in a common mark undergo an injective transformation.
This test is sufficient. Pairwise interchange remains the general
criterion. [`lifts`](../Rati/Physics/ControlLiftCheck.lean) computes all
physical realizations of a proposed mark split.

## Arbitrary groupings can be hidden

Let each visible bit be writable or left alone. A test toggles a hidden
flag if a Boolean guard on the display is true. Changing all guards
preserves the physical image of **every word**. It even preserves the
image of each fixed feedback plan observing any function of the display,
from any display restriction with arbitrary hidden flags
([`same_feedback`](../Rati/Physics/ControlHidden.lean)).

The marks have one factor per visible bit. When every guard is
nonconstant, join each flag to each bit essential to its guard.
[`Varies.graph`](../Rati/Physics/ControlHiddenGraph.lean) recovers the
physical factors as the connected components, allowing arbitrary
changes of coordinates in the definition of a split. With one flag per
bit, let its guard test whether every display bit in its assigned group
is true. [`group_product`](../Rati/Physics/ControlHiddenGroups.lean)
realizes **every grouping** this way on the same state and command types.

The [checked examples](../examples/ControlMarkProduct.lean) include a
two-bit display where a visible split has one lift or none depending on
the guard, an independent hidden toggle giving two lifts, and a translation
system with eight splits that cannot all share one product and just one mark.
These examples limit what can be inferred about physical components from
the guarantees alone.

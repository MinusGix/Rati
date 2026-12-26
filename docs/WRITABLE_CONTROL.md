# A writable register when the physical state cannot be reset

Suppose each edit writes one letter. The device has a persistent fault.
For some ordered pair $(a,b)$ it records $a$ when we write $b$.
It records every other letter correctly. We know which pairs are
possible, but have no way to see or change the pair before writing.

On a three-letter device there are **three** distinct strongest guarantees.
Yet **every autonomous readout that can be reset is constant**. With only
the physical state there is no way to say which of the three preparations
was made. With permission to add memory, one extra bit suffices if the
update sees the physical state. A register updated from the edit alone
needs three values.

This is an example of a general obstruction to recovering an agent's
choice as a variable in the current state. The obstruction is overlap
between the sets a computation can force. We can reconstruct the missing
variable and measure how much information would be required to maintain
it. This note describes the precise sense in which the reconstruction
is canonical.

## The experiment

Take a finite nonempty state space $X$ and named deterministic edits
$a:X\to X$. A word $w$ is chosen once and applied in order, without
seeing the initial state. Write $I_w=w(X)$. A postcondition $D\subseteq X$
is attainable when $I_w\subseteq D$ for some word. Different goals may
use different words. The empty word is allowed. There is no deadline.

[Local edits](LOCAL_EDITS.md) derives the finest external context $e(x)$
that each edit preserves. Here we ask what can be **set**. Let
$\mathcal M$ be the inclusion-minimal attainable sets. Equivalently,
these are the images of words of minimum rank, the least possible
cardinality of $I_w$. The following properties of
[minimum images](../Rati/Physics/ControlRank.lean) drive the construction.

1. $D$ is attainable exactly when it contains some $B\in\mathcal M$.
2. Every edit maps each $B\in\mathcal M$ bijectively onto another
   member $a[B]\in\mathcal M$.
3. A word realizing $B$ maps every member of $\mathcal M$ onto $B$.

For the second claim a collision would yield a smaller image. For the
third, prepending a word to one realizing $B$ can only shrink its image.
Minimality prevents any shrinkage. These proofs also work with an
infinite set of edit names.

## What can the current state remember?

Call $r:X\to V$ autonomous under the edits when equal readings remain
equal under each edit. Call it resettable when it is autonomous and some
word forces a single reading on every start. Other values of $V$ may
still be impossible to write.

Join $x$ to $y$ when some $B\in\mathcal M$ contains both. Let $q(x)$
be the connected component of $x$, retaining isolated points. Lean
constructs this quotient as `E.code`.

> **Finest resettable readout.** The code $q$ is resettable. An
> autonomous $r$ is resettable exactly when $r=g\circ q$ for a unique
> function $g$.

To see necessity, prefix a word resetting $r$ before a word realizing
$B$. The image is still $B$ and autonomy keeps $r$ constant there. So
$r$ must be constant on every connected component. Conversely edits
send edges to edges and any minimum word resets the code.
See [`resettable_iff` and `code_update`](../Rati/Physics/ControlResettable.lean).

A single attainable value of $q$ may hide several different choices.
Say a readout $r$ captures control when the following equivalence holds
for **every** postcondition $D$.

$$
D\ \text{is attainable}
\quad\Longleftrightarrow\quad
\exists v\ \text{writable},\quad r^{-1}(v)\subseteq D .
$$

**Such a readout exists exactly when distinct minimum images are
disjoint.** In that case $q$ works. Indeed each minimum image must be
a whole fiber of any successful readout. Distinct fibers cannot overlap.
Conversely, under disjointness the minimum images are exactly the
writable fibers of $q$. This impossibility applies even to readouts
with no autonomous update rule. See
[`captures_iff`](../Rati/Physics/ControlCells.lean).

An ordinary evolution $F$ can follow the edits. To check whether the
computation can cause a proposed history $f(n,s)$, use the postcondition

$$
D_f=\{x\mid \forall n,\ e(F^n(x))=f(n,e(x))\}.
$$

If the disjointness test passes we need only find one writable code
whose entire fiber is in $D_f$. The evolution $F$ has full access to
the residual state. The proof does not assume that $F$ can be evaluated
on the code alone.

## When the state itself splits

Suppose also that every point belongs to a minimum image. This follows,
for example, if each point can reach every other point of its context by
directed edits. Then disjointness is equivalent to the existence of a
state coordinate such that every value can be written and every edit
is bijective between corresponding fibers.

Lean proves this in [`writablePart_iff`](../Rati/Physics/ControlWritable.lean)
and constructs the following **skew product** in `WritablePart.normal_form`.

$$
X\simeq V\times H,\qquad
a(v,h)=(u_a(v),p_{a,v}(h)).
$$

* $V$ is the writable coordinate. A word can force any chosen $v$ from
  all starts. Its identification is unique up to a single renaming.
* $H$ can be taken to be the fiber over any reference value. Choose a
  word writing that value. Its action identifies every fiber bijectively
  with $H$ and preserves the external context.
* Each $p_{a,v}$ permutes $H$ within contexts. Its dependence on $v$
  can persist. Independence of both directions of influence requires
  additional conditions such as those in [Control products](CONTROL_PRODUCTS.md).

## When the strongest guarantees overlap

Keep the physical point together with a record of a minimum image
containing it. The expanded edit system is

$$
\widehat X=\{(B,x)\mid B\in\mathcal M,\ x\in B\},\qquad
\widehat a(B,x)=(a[B],a(x)).
$$

The **mark** $B$ is fully writable. The residual transport is bijective.
Forgetting the mark preserves and reflects all attainable physical
postconditions. A word working only on the expanded system can be run
on the original after prefixing a minimum word. This may cost additional
edits. Forgetting is injective exactly under disjointness, and surjective
exactly under coverage. These are separate tests.
See [`marked_presents` and `mark_writable`](../Rati/Physics/ControlMarked.lean).

**Why this particular expansion?** Consider any implementation $Y$
with the same edit names and a projection $\pi:Y\to X$ that commutes
with the edits. Require that $X$ can guarantee entry into $\pi(Y)$.
For a commuting projection this is precisely what is needed for
reflection of attainable goals. It is necessary by testing $\pi(Y)$
itself. For sufficiency, prefix an entry word.

Suppose $Y$ has a fully writable coordinate with bijective transport on
the residual states. Then there is a **unique** map $Y\to\widehat X$
preserving the projected physical state and commuting with the edits.
This map is automatically onto. If $C_y$ is the writable fiber containing
$y$, the map sends $y$ to $(\pi(C_y),\pi(y))$. To prove uniqueness, observe
that a proposed map would give a resettable readout of its target mark on
$Y$. This must be constant on $C_y$. Its value has to contain $\pi(C_y)$,
which is already minimal. See
[`Presents.universal` and `lift_onto`](../Rati/Physics/ControlMarkedUniversal.lean).

Thus the expansion is smallest among these implementations. Its states
can include different records of a single physical point. A record here
is extra implementation data. Its construction alone gives the original
computation no new sensing or writing operation.

## The exact cost of the extra record

Let $k(x)$ count the minimum images containing $x$. The expanded machine
has $\sum_x k(x)$ states. If the implementation can be stored as a physical
point and an auxiliary value updated using the full state, the minimum
**number of auxiliary values** is $\max_x k(x)$.

Necessity follows from surjectivity over each point. For sufficiency, use
a different encoding of the marks at each $x$. Only valid pairs of physical
and auxiliary data need be represented. See
[`withStorage_iff`](../Rati/Physics/ControlMarkStorage.lean).

What if the extra register has to be resettable and update using only
its own previous value and the edit? Let $U$ be its available values.
[`blindStorage_iff`](../Rati/Physics/ControlRecorder.lean) gives the
following exact criterion. Find an update table $\delta:U\times A\to U$
and a nonempty set $S\subseteq\mathcal M\times U$ satisfying three tests.

1. $(B,t)\mapsto(a[B],\delta(t,a))$ preserves $S$ for each edit $a$.
2. Each pair in $S$ can be forced by one word from all pairs in $S$.
3. Two distinct marks in $S$ with the same auxiliary value are disjoint.

The construction permits several auxiliary values for one mark.
A coloring of the intersection graph is a necessary lower bound.
The criterion also checks the ability to update and to write the pairs.

## The faulty writer

Take any finite alphabet $I$ with at least two letters. A physical state
is a pair $(a,b)$ together with a record that the fault permits. Writing
$i$ stores $a$ if $i=b$ and $i$ otherwise. All minimum images are obtained
by writing one letter. Distinct letters have distinct images, since on a
diagonal context $(a,a)$ every letter is recorded correctly.

The images for $i$ and $j$ meet in context $(i,j)$. Thus every two images
intersect, and all states lie in one connected component. This forces every
resettable autonomous readout to be constant. A blind record needs at least
$|I|$ values by the intersection condition. Storing the last letter achieves
the bound. With access to the physical state a bit indicating whether the
letter was $b$ suffices. If set, recover $b$ from the fault description.
Otherwise the record is the letter. Some point is shared, so one bit
is also necessary.

[The proof](../Rati/Physics/ControlMarkGap.lean) covers every such alphabet.
For three letters the [checked example](../examples/ControlMarked.lean)
has 21 physical states, 27 marked states and three minimum images.

## Limits and reproduction

Finiteness matters for the quotient theorem. Consider a counter on the
natural numbers with increment as its only edit. For each $n$, the capped
counter $\min(x,n)$ can be updated autonomously and reset with $n$ edits.
Any readout determining them all distinguishes every counter value.
No word resets such a readout. This is proved in `InfiniteCounter.no_finest`
in the example above.

```sh
lake build examples.ControlMarked
```

[`markedSize`, `slots` and `allCovered`](../Rati/Physics/ControlMarkCheck.lean)
compute the size, memory and coverage tests using a complete list of edits.
[`checkBlind`](../Rati/Physics/ControlRecorderCheck.lean) decides the blind
case by enumerating supports and update tables. It first rejects missing
marks and collisions, then tests closure and runs preparation search on
the surviving supports. The search is exponential and intended for small
machines. These costs concern the data needed to **record** the guarantee.
[The cost of issuing the words](CONTROL_PROGRAMS.md) is a different question.

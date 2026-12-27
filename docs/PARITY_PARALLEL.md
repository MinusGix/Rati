# When the two readers send separate messages

At noise $p=0.09$, give each reader a private nine-sided die. Each reader announces whether the bit is one and the die shows one of two chosen faces. These two messages beat sending a whole bit. Replace both dice by ten-sided dice. **No pair of messages can beat sending a whole bit**, even with arbitrarily many labels. Lean proves [both statements](../Rati/Condensation/ParityParallelGridExample.lean).

Why does the extra face hurt? The nine-sided die can mark with probability $2/9$. On the ten-sided grid, $1/5$ leaves too much dependence and $3/10$ costs too much to send. The same calculation explains which masks are interchangeable, how much randomness is enough and what a joint encoder can do better.

Allowing [one of the senders to reply](PARITY_DIALOGUE.md) changes the optimum at every noise. The two models use the same local marks. The second sender can now withhold a redundant message when the first mark fires.

## What each sender knows

Two fair bits $B,C$ disagree with probability $0<p<1/2$. The reports are $X=(B,U)$ and $Y=(C,V)$ with arbitrary finite masks $U,V$ independent of each other and the pair of bits. Use nats and write $h$ for binary entropy, $I=\log 2-h(p)$.

Each sender sees just its report. The shared record has the partition of $S=(f(X),g(Y))$. Both messages remain visible, up to relabeling. For example, recording only whether both flags fire would require a joint encoder. The [model](../Rati/Condensation/ParityParallelModel.lean) allows arbitrary finite message alphabets, extensions of the source and private records from which each reader can recover its full report given $S$.

With raw private reports the three excesses are
$$
H(S\mid X),\qquad H(S\mid Y),\qquad I+H(S\mid X)+H(S\mid Y)-H(S).
$$
Here the last term equals $I(X;Y\mid S)$. For arbitrary decodable records $P_X,P_Y$, add $(d_X,d_Y,d_X+d_Y)$ with $d_X=H(P_X\mid S,X)$ and similarly for $Y$. The [private cost identity](../Rati/Condensation/TwoReaderPrivate.lean) works for any two reports, including joint encoders. It lets the converse treat all three budgets at once.

## One root, two prices of disclosure

Choose the same bit value on both sides. The first sender marks that value on a mask event of probability $q$, the second on an event of probability $r$. Send both mark bits. Define
$$
s_p(q)=\frac{h(pq)+h((1-p)q)}2,\qquad a=(1-p)qr/2.
$$
In order $00,10,01,11$ the four probabilities are
$$
w=(1-(q+r)/2+a,\ q/2-a,\ r/2-a,\ a).
$$
The excesses are $s_p(r),s_p(q)$ and
$$
J_p(q,r)=I+s_p(q)+s_p(r)-H(w).
$$
Only the silent rectangle contributes to the last term. The [ordered announcements](PARITY_PINNING.md) have the very same $J_p$ because suppressing the second mark after a first hit leaves that rectangle unchanged.

At **equal rates** the unique root $q_0\in[0,1]$ of $J_p(q_0,q_0)=s_p(q_0)$ makes the three mutual informations equal,
$$
I(S;X)=I(S;Y)=I(X;Y).
$$
The [symmetric root](../Rati/Condensation/ParitySymmetricRoot.lean) always lies in $(0,1/2)$. Bisect there, increasing $q$ if $H(w)-s_p(q)<I$. Put $B(p)=s_p(q_0)$.

| Shared record and allowed masks | Exact minimum of the largest excess | First strict gain over its unmasked alternative |
|---|---|---|
| [Separate messages](../Rati/Condensation/ParityParallelMinimum.lean), arbitrary masks | $\min\{h(p),B(p)\}$ | $p>\tau\simeq0.089119332154477214$ |
| [Joint encoder](PARITY_BINARY.md), two independent copies of a chosen binary law | $\min\{h(p)/2,B(p)\}$ | $p>p_\Delta\simeq0.160109564507229877$ |

With separate messages the [unmasked minimum](../Rati/Condensation/ParityParallelPlain.lean) is $\min\{h(p),I\}$. With a joint encoder the agreement gate brings it down to $\min\{h(p)/2,I\}$. The balanced cost always lies below $I$. The [comparison theorem](../Rati/Condensation/ParityParallelComparison.lean) shows that the two displayed minima agree exactly for $p\ge p_\Delta$. A [joint encoder with freely chosen laws](PARITY_SOLUTION.md) strictly beats separate messages for **every** $p$. Its own strict gain over the gate or silence starts at $p_\star\simeq0.158955683$. Each threshold compares with a different feasible family.

There is a common calculus behind both rows. The [ratio](../Rati/Condensation/ParitySymmetricLevels.lean) $B(p)/h(p)$ decreases continuously from infinity to zero. The two switches are levels $1$ and $1/2$. For any $0<c\le1$, the maximum of $\min\{c h(p),B(p)\}$ occurs [uniquely at level $c$](../Rati/Condensation/ParityParallelPeak.lean). The proof also needs [absolute decrease](../Rati/Condensation/ParitySymmetricDrop.lean) of $B$ on the relevant branch.

The separate switch has a direct interpretation. At the pin, [the shared entropy](../Rati/Condensation/ParityParallelEntropy.lean) is $I+B(p)$. It passes through **exactly one bit** at $\tau$. The [certified intervals](../Rati/Condensation/ParityParallelBracket.lean) give $\tau\in(0.089119332154477213,0.089119332154477215)$, $q_0(\tau)\simeq0.22220869921479426$ and peak cost $0.30049553032799419$ nats.

## All three budgets

For $t\ge0$ let $m_p(t)$ be the largest $q\in[0,1]$ with $s_p(q)\le t$. If $t\ge h(p)$ take $1$. Otherwise use the unique root on the increasing branch. The [full feasibility test](../Rati/Condensation/ParityParallelEnvelope.lean) for budgets $(l,r,j)$ is
$$
\boxed{\quad l,r\ge0,\qquad J_p(m_p(r),m_p(l))\le j.\quad}
$$
The rates cross because the first message costs the second reader. For any feasible budget pair one can use [two binary laws or a single common law on three points](../Rati/Condensation/ParityParallelRegion.lean). For $0<l,r<h(p)$ the exact joint floor can use a [common binary law](../Rati/Condensation/ParityParallelSize.lean) exactly when the rates coincide or sum to one. Distinct positive budgets at most $h(p)/2$ force three outcomes for a common law.

**Why arbitrary alphabets obey this bound.** If a sender already spends $h(p)$, sending its bit and silencing its partner is affordable. Otherwise a label has probability at least $1/2$. Call it silence. Sum the conditional probabilities of missing that label on the two bit slices to obtain a width $q\le1$. The [alphabet reduction](../Rati/Condensation/ParityParallelReduction.lean) lower-bounds the price by $s_p(q)$. The [product of the silent labels](../Rati/Condensation/ParityParallelCosts.lean) alone contributes at least $J_p(q,r)$. The latter decreases when either rate grows. Concentrating each miss on a single bit and aligning the two bits achieves the bounds when the mask events are available.

**Equality.** For $l,r<h(p)$ the [exact floor with given laws](../Rati/Condensation/ParityParallelLaws.lean) requires both specified events, including a possible empty event. For the equal-budget minimum, [all optimal records](../Rati/Condensation/ParityParallelRecords.lean) fall into two families.

* Below $\tau$ one sender communicates exactly its bit. The other message may spend any amount up to $h(p)$. Only the bit sender's private slot can have surplus, up to the remaining slack.
* Above $\tau$ both senders use aligned marks of probability $q_0(p)$, up to renaming. Each private record must be determined by its own report and the shared message.
* At $\tau$ both families are optimal.

## Holding the laws fixed

Two questions about fixed laws have different tests. To **match all budgets**, [compare the event probabilities](PARITY_SIGNALS.md). Three labels per local message suffice, and two need not. To **beat the best unmasked worst-case price**, the following interval describes every possible pair of laws.

Let $p_c$ solve $h(p_c)=\log 2/2$, so $p_c\simeq0.11002786443835955$. The unmasked choice changes there from sending a bit to silence. Let $a$ be the smallest atom in **either** mask. Define $a_c$ by $s_{p_c}(a_c)=\log 2/2$ on $[0,1/2]$. The [certified cutoff](../Rati/Condensation/ParityParallelAtomBounds.lean) is $a_c\simeq0.27574173492130323$.

* There is a gain at some noise **iff** $a<a_c$. For uniform laws at least one side must have four or more outcomes. One uniform four-point law with the other side deterministic suffices.
* If nonempty, the [winning interval](../Rati/Condensation/ParityParallelRange.lean) is open, contains $p_c$ and has just one upper endpoint. It is the [unique solution](../Rati/Condensation/ParityParallelStop.lean) of $h(p)+s_p(a)=\log 2$. At and above $p_c$, one rare mark already witnesses any possible strict gain over silence.
* The lower endpoint lies in $[\tau,p_c)$. It equals $\tau$ [iff both masks supply](../Rati/Condensation/ParityParallelOnset.lean) an event of size $q_0(\tau)$. In this case the same pair of events wins throughout $(\tau,p_c]$. More generally, at this endpoint a pair of messages, neither of which is exactly a whole bit, [ties the bit price](../Rati/Condensation/ParityParallelStart.lean) and no pair beats it.

For the lower side the proof compares the same local messages at two noises. Adding noise to the opposite bit makes the saving relative to sending a whole bit [increase](../Rati/Condensation/ParityParallelMove.lean). The [strict case](../Rati/Condensation/ParityParallelStrict.lean) excludes the whole-bit ties. For the upper side any useful nonconstant message [costs at least the relevant rare-event bound](../Rati/Condensation/ParityParallelRare.lean). These arguments force one interval even if the optimal pair of messages changes many times.

## Exact prices on a grid

A law has [grid $d$](../Rati/Condensation/ParityEventGrid.lean) if its subsets have exactly the probabilities $0,1/d,\ldots,1$. The uniform law on $d$ points is one example. If the two grids are $d,e$, replace $m_p(r)$ and $m_p(l)$ in the joint floor by
$$
\frac{\lfloor d\,m_p(r)\rfloor}{d},\qquad
\frac{\lfloor e\,m_p(l)\rfloor}{e}.
$$
This [rounding rule](../Rati/Condensation/ParityParallelGrid.lean) is exact. The sum of the two miss probabilities used in the converse is itself a grid point. Every width that the converse needs can therefore be sent as a single aligned mark.

With the same grid on both sides, let $q_-=\lfloor d q_0\rfloor/d$ and $q_+=\lceil d q_0\rceil/d$. The [three-candidate formula](../Rati/Condensation/ParityParallelGridValue.lean) is
$$
\boxed{V_d(p)=\min\{h(p),J_p(q_-,q_-),s_p(q_+)\}.}
$$
If both marks are below the root, the joint price is at least the middle candidate. If one is above, the price on that side is at least the smaller of the two other candidates. The proof includes an exact grid hit. Multiples of $d$ preserve every old choice. Consecutive denominators generally do not.

## Minimum randomness for a whole budget region

For any $d$, start with $d$ units. Give the next atom the larger half, rounded up, and repeat on the remaining units. Divide by $d$. For example, $d=10$ gives weights $(5,3,1,1)/10$. For $d=255$ take $(128,64,32,16,8,4,2,1)/255$.

This [law](../Rati/Condensation/ParityGridLaw.lean) realizes every grid event. The old subset sums cover $0,\ldots,m$ and the new atom adds a translated copy starting at $m$ or $m+1$. The law simultaneously minimizes the following quantities.

* **Support.** The least size is $\lceil\log_2(d+1)\rceil$. Each subset supplies at most one probability.
* **Shannon entropy.** The entropy of the displayed construction is [minimal and strictly below two bits](../Rati/Condensation/ParityGridEntropy.lean), for any $d$. After deleting any $k$ atoms, at least $\lfloor d/2^k\rfloor/d$ mass must remain. To see the induction, either a deleted atom is at most this large and the previous bound applies, or the required event must lie wholly in the remaining atoms. The constructed law meets every tail bound. Supporting lines give the entropy comparison. The two-bit estimate follows recursively because each split costs at most one bit and the remaining mass is at most half.

This saves randomness **for the entire budget region at every noise**. Both lower bounds hold even if the replacement only has to match all budgets at $p=1/4$ and may do better. At that noise $s_p(1/2)<h(p)$. Ask for the exact costs of one mark with the other sender silent. The [fixed-law equality theorem](../Rati/Condensation/ParityParallelLaws.lean) forces the corresponding event up to probability $1/2$. Complements give the rest. [`Parallel.replace_grid`](../Rati/Condensation/ParityParallelReproduce.lean) combines the two directions. This is an entropy bound on the source of private randomness. Generating exact samples from fair bits is a separate question.

The [simulation theorem](PARITY_SIGNALS.md#why-later-decisions-are-preserved) strengthens the budget comparison. One replacement works at all noises and preserves every decision about the bits. In particular the two grid laws simulate one another. The [sharp cutoff](PARITY_SIGNALS.md#when-does-a-difference-become-visible) for using a single noise as a universal test is $p>0.19856067314540499\ldots$.

## Reproduce the examples

[`examples/Condensation.lean`](../examples/Condensation.lean) includes the two thresholds, optimal-law test, fixed-law interval, grid minimum, nine versus ten, and both sides of the 255-to-eight replacement. Run

```sh
lake build examples.CondensationAudit
python3 -B examples/parity_symmetric.py
python3 -B examples/parity_parallel.py
```

The [symmetric example](../examples/parity_symmetric.py) compares the continuous prices. The [grid example](../examples/parity_parallel.py) checks the neighbors by rational logarithm bounds and evaluates the actual compressed laws. At $p=0.09$ it gives $0.300753400733$ for nine faces and $0.302537823097$ for ten. Lean checks the strict separation independently of these rounded values.

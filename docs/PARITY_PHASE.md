# When four shared concepts form groups

**One pair forms before two pairs do.** At zero decision cost the best four-bit encoder singles out one coordinate until noise reaches **42.9037201%**. It then binds two coordinates together in some contexts. Above **44.8439948%**, a fixed partition into two pairs wins. Changing what counts as a downstream failure can undo that progression or create a different kind of pair.

The [continuous certificate](../examples/parity_phase.py) checks every noise rate $0<p<1/2$ and decision price $\lambda\ge0$ in the four-bit model below. Its arithmetic is rational. [Phase.lean](../Rati/Condensation/Phase.lean) proves the general pricing and elimination lemmas. The finite enumeration, interval proof and application to this model are outside Lean.

## The experiment

Keep the [bundle model](PARITY_SYMMETRY.md#multiple-concepts-can-share-a-coin). The readers hold words $B,C=B\oplus D$, with $B$ uniform and $D$ independent, consisting of four independent flips of probability $p$. The joint encoder sees the two parity words. It must respect reader exchange and simultaneous translation of both inputs and the output by any word, and must copy every agreeing coordinate. We permit arbitrary randomization. The encoder may give different roles to the four coordinates. It cannot use private masks. There is one shared word $S$ and the private slots reconstruct the readers' reports exactly.

A reader predicts $S$ from its own report. Pay $\lambda$ nats per failed prediction in addition to the worst block excess, with either of two definitions of failure.

* **Any error** means even one wrong bit is a failure.
* **Two or more errors** means a single fault can be tolerated.

Write $E=S\oplus B$. By the symmetries both readers pay the same conditional entropy $H(E)$. Agreement preservation gives $\Pr(E_i=1)=p/2$, hence $H(E)\le4h(p/2)<4h(p)$ and the joint block never controls the maximum. The objective is therefore $H(E)+\lambda R$, where $R$ is the chosen failure probability. Ordinary expected Hamming loss would add the same $2p\lambda$ to every rule. **Only a decision sensitive to how errors occur together can distinguish these couplings.**

## The five rules

Given the set of disagreements, split it into two subsets. Toss a fair coin to decide which subset the first reader supplies. The second reader supplies the rest. The empty subset is allowed. A single disagreement always uses the coin. For example, $12|34$ divides four coordinates into two named pairs. The digits below denote positions, never the parity values.

| Rule | Two disagreements | Three disagreements | Four disagreements | Equivalent choices |
|---|---|---|---|---:|
| **A · Singleton** | Split | Take all from one reader | $1\mid234$ | 4 |
| **C · One pair** | Keep $12$ together, split every other pair | If both 1 and 2 occur, take them together and the third separately. Otherwise take all together | $1\mid234$ | 12 |
| **B · Two pairs** | Follow $12\mid34$ | Follow $12\mid34$ | $12\mid34$ | 3 |
| **D · Conditional pairs** | Always split | Follow $12\mid34$ | $12\mid34$ | 3 |
| **W · Whole word** | Take all together | Take all together | Take all together | 1 |

In C, the singled-out coordinate belongs to the selected pair. Even this pair breaks apart in a four-way disagreement. Only B chooses two fixed groups and uses them in every context. D keeps that partition for large disagreements but overrides it precisely when two bits disagree. This protects the reader from losing both disputed bits simultaneously.

These are representative rules up to coordinate permutations. The counts match their permutation orbits. The two distinct pairs used in D can be recovered from the four-way split. In C the two-way exceptions identify the pair and the four-way split identifies its distinguished member. Thus the orbit sizes exhaust the vertex counts in the certificate.

## The full phase diagram

Each row lists the winners as the price increases from zero. Each arrow is an exact switch, computed below. At a listed noise boundary take the limiting schedules from both sides, including all rules tied at a coincident price. Noise boundaries are rounded in these tables.

| Noise $p$ | Any error |
|---|---|
| Below 42.9037201% | A → W |
| 42.9037201% to 44.8439948% | C → A → W |
| 44.8439948% to 46.6466786% | B → C → A → W |
| 46.6466786% to 46.6747838% | B → A → W |
| Above 46.6747838% | B → W |

| Noise $p$ | Two or more errors |
|---|---|
| Below 42.9037201% | A at every price |
| 42.9037201% to 44.8439948% | C → A |
| 44.8439948% to 48.5842644% | B → C → A |
| 48.5842644% to 48.6398929% | B → C → D → A |
| Above 48.6398929% | B → D → A |

At the original $p=0.046$, charging for **any** error gives a single switch from A to W at $\lambda\approx0.3495605$. Allowing one error makes A optimal throughout. At $p=0.45$, the any-error switches are approximately $0.019542,0.134181,0.242245$. At $p=0.486$, the two-or-more switches are $0.185621,0.223652,0.239661$. The latter four-rule region is less than 0.056 percentage points wide.

The three-way ties occur at the following prices. These are intersections of phase boundaries. The individual rates are enclosed by the verifier to within $10^{-9}$ in probability units.

| Failure | Tied rules | Noise | Price in nats per failure |
|---|---|---:|---:|
| Any error | B, C, A | 46.646679% | 0.206538 |
| Any error | B, A, W | 46.674784% | 0.208525 |
| Two or more | C, D, A | 48.584264% | 0.237292 |
| Two or more | B, C, D | 48.639893% | 0.187646 |

### Computing any switch

Set $t=p/(1-p)$ and $Z=2(1+t)^4$. Give error word zero mass 2 before normalization. For every nonempty disagreement pattern $d$ add $t^{|d|}$ to each endpoint of its chosen split. Write the resulting masses as $M_e=t^{|e|}P_e(t)$. Then

$$
G=\sum_{M_e>0} M_e\log P_e(t),\qquad
H(E)=\log Z-2p\log t-G/Z.
$$

The common term follows from $\mathbb E|E|=2p$. Define the following rewards $r$ for the two failure events. Larger rewards give smaller risks.

| Rule | Any error $r_1$ | Two or more $r_2$ |
|---|---:|---:|
| A | $4t$ | $0$ |
| B | $2$ | $-2-t^2$ |
| C | $1+2t$ | $-1$ |
| D | $0$ | $-t^2$ |
| W | $6+4t+t^2$ | $-6$ |

Indeed, if $a$ of the six doubles, $b$ of the four triples and $c$ of the one quadruple go to a single reader, and $k$ indicates a one-against-three quadruple, then
$$
r_1=a+bt+ct^2,\quad r_2=-a+(c+k-1)t^2,\quad
R_1=1-(2+4t+t^2 r_1)/Z,\quad R_2=(4t^3+t^4-t^2 r_2)/Z.
$$
For $R_2$ every triple contributes one failed endpoint. A balanced quadruple contributes two, and every other quadruple contributes one.

Maximize $G+\lambda t^2r$. For consecutive winners $X\to Y$, their switch price is exactly
$$
s_{XY}=\frac{G_X-G_Y}{t^2(r_Y-r_X)}.
$$
The diagrams are slices through a family of straight lines at fixed noise. Raising the price can only decrease risk and increase baseline entropy. A winning interval cannot disappear and reappear as **price** increases. Varying **noise** changes the lines themselves. For example, with any-error price 0.4, W wins at 4.6%, A wins at 20%, and W wins again at 40%.

## Why this covers all randomized encoders

At a fixed nonzero disagreement pattern $d$, exchange pairs error $e$ with $e\oplus d$, each equally likely. Preserving agreements restricts $e$ to a subset of $d$. Any kernel is therefore a mixture of vertices that pick one unordered split per pattern. There are $2^{6+8+3}=131072$ vertices. Entropy is concave in their mixture weights. For the prediction that copies the reader's own word the decision term is linear. For optimal prediction it is a minimum of linear functions, also concave. Minimization in either case reduces to vertices.

The certificate uses the risk of copying one's own word. This gives the same optimum as allowing the best predictor. Indeed the error law is independent of the observed word, so any other deterministic prediction at that word amounts to a nonzero correction $z$. The following bounds are in units of $1/Z$.

* For exact recovery, success with $z\ne0$ has mass at most $t^{|z|}(1+t)^{4-|z|}\le t(1+t)^3$, since $z$ must be a subset of the disagreements. Each zero-price winner A, C or B has zero-error mass at least this large. For A the difference is $2+3t-3t^2+t^3-t^4>0$. For B it is $(1-t)(2+5t+4t^2+t^3)>0$. C is their midpoint in zero-error mass.
* For tolerance of one error, both endpoints must lie within distance one of $z$ to avoid any failure on that pattern. This is impossible on a triple or quadruple. On a single disagreement it requires $z$ to be that singleton. On a double it requires $z$ to be supported on that double. Thus at least three singles and three doubles each contribute a failure. Total failure mass is at least $3t+3t^2+4t^3+t^4$, larger than even B's $2t^2+4t^3+2t^4$. A and C do at least as well as B.

Consequently every nonzero correction is beaten in risk by copying under an entropy-minimizing rule. It cannot improve the global objective. This argument does not assume that copying is best for each individual competitor.

Strict concavity further requires any optimal mixture to have the same *labeled* error law at all constituent vertices. Within A, B, C or D, the exceptional singleton or the supported pair errors reveal the grouping. Between different winning types the supports differ, except for B and D with the same pairing, whose zero-error masses differ. Thus even at a transition the optimal vertices cannot be arbitrarily averaged.

## Checking the continuum

Run these commands from the repository root.

```sh
python3 -B examples/parity_phase.py
lake build Rati.Condensation examples
```

**Compression.** Keep the sorted list of nonzero coefficient vectors of $P_e$. The vector length $5-|e|$ retains the Hamming weight even with trailing zeros. There are 4,633 signatures. They preserve entropy and both copying risks for every noise rate. The earlier [pointwise enumerator](../examples/parity_bundles.py) checks two samples separately.

**Elimination.** Divide $0<t<1$ into 16 intervals. On $t\le3/4$ retain A and W for exact recovery, and A for tolerance. On $t\ge3/4$ retain B, C, A, W for exact recovery, and B, C, D, A for tolerance. For every rejected signature $s$ the verifier either finds a strictly better intercept at weakly better reward, or uses two retained competitors $l,h$. Let $u,v$ be lower bounds on their respective gains in $G$ over $s$, and $d_l,d_h$ their reward increments. It suffices that
$$
u>0,\quad d_h\ge0,\quad u d_h-v d_l>0.
$$
If $d_l\ge0$ the first competitor wins. Otherwise at the price where the first might cease to win, the second already wins. This is the determinant argument proved in Lean by `Phase.discard`. It compares alternatives, without claiming that an actual random mixture attains an interpolated entropy.

**Polynomial bounds.** On $t=(i+z)/n$, $0\le z\le1$, expand a positive factor as $P(t)=P(i/n)(1+x(z))$ with $x$ having nonnegative coefficients and zero constant. Factor off any extra powers of $t$ first. Enclose the constant logarithm with [rational bounds](../examples/noisy_parity_bounds.py). For $\log(1+x)$ the even partial sum through degree 6 is a lower bound and degree 7 gives an upper bound. The first interval uses degrees 12 and 13. The derivative of the log minus the degree-$m$ partial sum is $(-x)^m x'/(1+x)$, so these inequalities hold even when $x>1$ and bound the first derivative as well. Multiplication by a polynomial with nonnegative coefficients preserves both bounds. Coefficients are rounded outwards to integer units. A polynomial with nonnegative running coefficient sums is nonnegative on $[0,1]$ by summation by parts. Strict tests additionally check the endpoint sums.

At $t=0$ the linear and constant terms of $G$ are common. On the first interval the exact-word check also removes $M_0\log 2$, which shifts the price to $\lambda+\log 2$ up to a common constant. The tolerance check subtracts the common $4t^3\log 2$ term from the comparison, relaxing the upper bound when $b<4$. Extra $\log t$ terms in rejected signatures use $\log(1/16)$ as an upper bound there. At the other endpoint one distinct competitor ties A at $t=1$ in entropy and tolerance risk. Equality follows by comparing $\prod_e M_e^{M_e}$ on the positive integer masses there. The derivative of its $G$ minus A's is strictly positive on the last interval, so it loses for $t<1$.

**Crossings.** Above $t=3/4$ rewards are strictly increasing in the orders B C A W and B C D A. For clarity write $XYZ$ for the sign of $s_{XY}-s_{YZ}$ after clearing positive denominators. The verifier isolates the two zeros of $G_C-G_A$ and $G_B-G_C$ (one each) and the four triple crossings BCA and BAW for exact recovery, CDA and BCD for tolerance. On each interval of width $1/64$ it proves a fixed sign or a strictly signed derivative, then checks endpoints and bisects the unique crossing with rational logarithm bounds. It also checks $G_A>G_W$, CAW negative through the exact-recovery BCA crossing, tolerance BCA negative through CDA, and BDA negative after BCD. These comparisons suffice to remove any middle line whose successive switch prices are inverted. The remaining switches, restricted to nonnegative prices, give the schedules above.

The certificate establishes these boundaries under agreement preservation, independent equal-rate noise and the two specified losses. The [large-bundle analysis](PARITY_SCALE.md) extends this to five bits, coherent groups and large-word limits. Arbitrary mask-dependent kernels and other value functions remain open.

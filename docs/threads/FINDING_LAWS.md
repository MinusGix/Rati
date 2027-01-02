# Finding Laws in Made-Up Worlds

*A loop that looks for laws of nature in worlds whose laws we know, a referee that nobody can talk into a wrong verdict by guessing, and what this taught us. The proofs are in [`Experiment.lean`](../../Rati/Market/Experiment.lean) and [`Laws.lean`](../../Rati/Market/Laws.lean), and the worlds in [`tools/lab`](../../tools/lab).*

[The monitor](MARKETS_IN_GENERAL.md#a-monitor) watches. It compares explanations, and its verdicts are only as good as its list: if none of the explanations on it is right, luck can look like a rule. This thread is about somebody who can act. Then there is one thing whose chances they know without any explanation of the world, which is their own coin.

## 1. The blind test

A claim says that some change makes no difference. "If a ball is half as large and twice as fast, the force on it is the same." "If the mass is doubled, so is the energy, and nothing else changes." "The colour does not matter." Many laws have this form.

To test it, toss a coin that picks one of the settings that the claim compares. Somebody else sees what came out, moved as the claim says, and bets on which setting it was. If the claim is true, the outcome says nothing about the coin.

- **It is fair** (`blind_test`). If the claim is true, one ever wins a factor of `1 / δ` with a chance of at most `δ`. The world may drift, remember and hide causes, and the bets may come from anywhere, for example from an AI. Nobody has to believe its model.
- **Blindness costs nothing** (`twin_sound`, `won_best`). Each world has a twin, in which the claim is true and nothing else is different. Somebody who knows the world wins with such bets exactly the likelihood ratio between the two.
- **Nobody is much faster** (`no_judge_is_faster`). If a claim is wrong by a small factor `ρ`, every judge needs at least about `log (1 / δ) / (ρ - 1)²` rounds, however cleverly they choose the settings.
- **Late claims pay** (`late_claims`). One may invent a claim after looking at the data, if it pays for its description. Otherwise it has to start from zero. Judged by the same data that suggested it, a true claim is often condemned.
- **The referee is proved** (`wrong_le`). [`tools/Referee.lean`](../../tools/Referee.lean) reads the weights of the coin, the stakes, and what the coin picked. It does not know what the settings are. Its verdicts are fair, with all its rounding.

What the claim is about needs care. It is about what one reads, in each round, given everything before. If a dial adds errors of its own, "half as large and twice as fast" may still be fine, but "twice the mass, twice the energy" becomes false for the readings, since the errors do not double.

## 2. What a law costs

Some laws are easier to refute than others, and one can say so before any experiment. A law allows some tables of what would come out at each setting. Some settings are *free* if the law allows everything there.

- **The price** (`price_of_a_law`). If each setting is in a random free part with a chance of `1 / ρ`, then nobody can win more than the factor `ρ` in a round, however wrong the law is. For a law with equations between numbers, `ρ` is the largest number of settings for each free number. This is Popper's idea that a law says something only so far as it forbids something, with a number.
- **Two examples** (`one_equation`, `equation_bet`). "These six settings all give the same" has the price `6`, and four rounds may be enough for 10 bits. "These two quantities do not act together" is one equation between the four corners of a square. It has the price `4 / 3`, and no experiment on these four gives 10 bits in fewer than 25 rounds.
- **What forbids nothing** (`never_refuted`) cannot be refuted at all.
- **Nearly true** (`nearly_true`, `exact_charge`). Exactly true claims are rare. To ask if a claim is right up to a tolerance, add noise of one's own to the outcome, such that differences within the tolerance can hardly be seen. Then each bet pays for the most that such a difference could have won.

## 3. What is missing

If one renames the metre, no law of nature changes. So suppose that the quantities in front of us obey a law that *does* change. Then something with units is not among them.

- **Something hidden always explains it** (`completed_explains`), and there is a least such thing (`Explains.tells`). Its states are all changes, up to those that still make no difference.
- **One constant is enough** exactly if all changes that leave it alone make no difference (`one_constant_iff`). So each refuted change rules out all constants that it would have left alone.
- **Nobody can show that two constants are missing** (`one_constant_always_fits`). For every finite list of refuted changes, some odd units explain them all. Only a limit on how odd units may be can rule this out. In worlds where two constants are missing, the loop can therefore name units that are all wrong.

The loop was only told the units of what it could set and read, and made 300 noisy experiments in each world. It tried all units with whole exponents up to 3, which are 145 up to the sign. In 8 runs of each of these worlds the right answer was always on the list, and no true claim was refuted. (The script makes two of these runs.)

| what one sees | what the loop says is missing | what is hidden |
| --- | --- | --- |
| the glow of a hot body | mass · length² / time | Planck's constant |
| the energy of a fast body | length / time | the speed of light |
| the pull between two weights | length³ / (mass · time²) | Newton's constant |
| the force on a ball in a stream | nothing | nothing |
| ... close to the speed of sound | length / time, and mostly one or two others, such as length³ · time² | the speed of sound |
| ... with a wind in the room | the same | the speed of the wind |
| light in lumps | between 2 and 50, and energy is among them | the energy of a lump |

The last three rows say what this cannot do. The loop cannot tell a constant of nature from the wind in the room. For this one would have to change the room. In the last row the brightness obeys every change of units on average, and only the way in which the outcomes scatter shows that there are lumps. So the evidence is weaker, and more units stay possible.

## 4. What the loop taught us

[`study.py`](../../tools/lab/study.py) repeats the numbers of this section and the last in about three minutes, except where it says otherwise. It also hands the bets to the referee in Lean, which agrees on every verdict. `Settled` means that a direction has no true shift, and that every shift was refuted. This is much harder than to refute most claims, since most wrong claims are very wrong.

**The referee does not buy speed. It buys the right to look.** Against a cubic regression on the same 200 rounds, in 30 invented worlds of each kind:

| world | loop: true claims killed, settled | regression, one look | regression, 19 looks |
| --- | --- | --- | --- |
| calm | 0 of 207, 100 % | 5, 98 % | 22, 99 % |
| nasty: drift, after-effects, wild values | 0 of 207, 73 % | 0, 48 % | 16, 56 % |
| only watching, and a hidden cause | **98** of 207, 97 % | 137, 94 % | 171, 97 % |
| a dial with its own errors | **36** of 207, 90 % | 38, 57 % | 119, 84 % |

The regression knows nothing of after-effects, and the guesser in the loop learns them. In nasty worlds this is the whole difference: without this memory it settles only 33 %. In the last two rows the promise does not hold. Whoever only watches has no coin, and a bad dial makes the claims false for the readings.

**Long steps are levers.** An error of a law that grows with each step is ten times as large after ten steps, and gives up to a hundred times the evidence. In another test, 400 rounds gave 2.5 bits for single steps and 191 bits for steps of ten. So by `no_judge_is_faster` the best thing to choose is the distance.

**Strong laws want spread, weak laws want returns.** Where one claim ties many settings, a plain coin over all settings is hard to beat. A coin that preferred settings where the open claims should fail gained nothing. But to see whether two quantities act together one has to come back to the same few settings. Spread out, the loop found 1 of 11 such pairs, and 10 of 11 when it came back to a few that are far apart. In worlds without any pattern it was 0 and 7 of 12. This is for calm worlds and 300 rounds. In nasty ones it was none when spread out, and 11 of 42 when it came back. Smoothness is what lets one learn about a setting from its neighbours.

**Believing a law is the best way to find its errors.** Once some claims look good, the guesser may take them for granted and learn faster. This does not help against claims that are clearly wrong, which die anyway. It helps against claims that are nearly right: in an earlier run over 800 rounds it caught 11 of 27, and 4 without it.

**Tolerance is expensive.** The plain test has no mercy: after 600 rounds it has killed about 9 of 10 claims that are off by 0.3 to 0.6, which is two to four times the noise. The test that allows errors up to 0.3 killed none of these and none that are better, as it should. But it also caught only 1 in 10 of those that are off by 0.6 to 1.2, and 7 in 10 of those beyond.

**A law speaks of whole histories.** In one world each pull on a piece of honey adds to what is left of the last one. If the loop uses the same piece again and again, it condemns 106 of 128 claims that are true of a fresh piece, and rules out the right units. What is left from the last pull is itself a hidden length. If each setting is a whole history of a fresh piece, the hidden time is among its answers again, but so are some ten others.

**A bad guesser is never unfair, but it may never end.** In a test by one of the critics, in a world where only the parity of some levels matters, 156 wrong claims were all alive after 500 rounds, since the guesser believed in smooth curves.

**The lab found an error of its author.** In the first version it insisted that something is missing in the plain stream. This was right. One level of speed meant a factor of `2^1.3`, and one level of force a factor of `2`.

## 5. What is not covered, and what comes next

Three AI critics, each with its own task, tried to break the first version, and much of the above comes from them. What is still open:

1. **Who invents the claims?** So far a list of all small ones. Since nobody has to trust the guesser, this is the place for an AI, with `late_claims` as its price list.
2. **Laws in the wrong coordinates.** If fast bodies pass each other, their speeds do not add up, but some function of them does. No claim of the form above holds, and the loop kills them all and has nothing to say. One would like to claim that *some* scale makes a law simple. Is there a price for this?
3. **Which claims are enough?** True claims add up, but not near the edge of what one can set. If two claims are alive and their sum is dead, one of them is wrong, and the loop does not use this yet.
4. **What can one never find out?** If the world may pick another table in each round, a law cannot be told from the averages of the worlds that obey it. How large is this set for a given kind of claim?
5. **Nature or the room?** What has to change between two rooms to tell a constant of nature from a local one?
6. **Where to look next.** The window of settings is fixed. Most of the work of a real experimenter is to move it.
7. **Is the price always reached?** `price_of_a_law` is only shown to be sharp for one equation.

## Background

`blind_test` is a conditional randomization test that one may stop at any time ([Grünwald, Henzi and Lardy](https://arxiv.org/abs/2209.12637); [Shaer, Maman and Romano](https://arxiv.org/abs/2210.00354)), for settings that are tied by a change of the outcome. [Pérez-Ortiz and others](https://arxiv.org/abs/2208.07610) study such tests of symmetry. That a failure of dimensional analysis shows a hidden quantity is known, too ([an example](https://arxiv.org/abs/1711.03918)), and physicists restore broken symmetries in this way (spurions). [POPPER](https://arxiv.org/abs/2502.09858) lets language models propose and test hypotheses with similar statistics, and [NewtonBench](https://arxiv.org/abs/2510.07172) has worlds with altered laws for them. We have not found a proved referee, the price of a law in this form, or a fair list of units for a missing constant, but we have not searched long.

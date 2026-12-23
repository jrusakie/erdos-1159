# Shallow blocking sets in finite projective planes

[Paper (PDF)](1159.pdf) · [LaTeX source](1159.tex) · [Lean statements](lean/Check.lean) · [Verification runs](https://github.com/jrusakie/erdos-1159/actions/workflows/lean.yml)

**Partial result on [Erdős problem 1159](https://www.erdosproblems.com/1159).** How few points per line can one allow while meeting every line of an arbitrary finite projective plane? The question of an absolute bound remains open.

## Result

Let *L* = log *q* and *H* = log *L*, with natural logarithms. For every sufficiently large order *q*, the paper gives a construction in **every** projective plane of that order. The same set of points satisfies all three bounds.

| Quantity | Bound |
| --- | --- |
| Points on each line | At least 1 |
| Points on each line | At most ⌈eL − (e + 1/2)H + 200⌉ |
| Total number of points | At most q(L − H + 22) |

If *B* counts the sets satisfying these bounds, then log *B* = qL² − 2qLH + O(qL), uniformly in the plane.

The [November 2026 manuscript by GPT-6.2 Astra](https://github.com/Heinz1729/erdos1159-shallow-blocking/blob/136907eb62ee5a6459ef9aad180c9b623e67cde0/papers/submission/shallow-blocking.tex) gives the bound ⌈eL − H/2 + 64⌉ for all orders. The new estimate lowers that cap by eH + O(1) asymptotically. The proof gives no explicit order from which the comparison holds.

## Proof outline

The initial sample favours points whose incident lines have room for more hits. A product of ratios of truncated exponential series assigns each point its weight. Omitting one line factor lets us track the available mass on that line even if the line itself fills up.

The second phase picks a point shared by several uncovered lines. The number of lines grouped together decreases over time. Sections 5–7 estimate the joint probabilities and account for the fact that one selection can cover several lines at once. Section 8 completes the covering deterministically. Section 9 counts possible outputs.

## What Lean checks

The [main Lean theorem](lean/Erdos1159.lean) derives a blocking set from the explicit hypotheses of `Repair.Seed`. The probabilistic construction of that seed, the asymptotic bounds and the enumeration remain paper proofs.

| Source | Scope |
| --- | --- |
| [Weights](lean/Erdos1159/Weights.lean) | Truncated exponential ratios, derivatives and loss bounds |
| [Incidence](lean/Erdos1159/Incidence.lean) | Line intersections and bounds for two pencils |
| [Compensation](lean/Erdos1159/Compensation.lean) | Clock derivative and correction for choosing the centre itself |
| [Moments](lean/Erdos1159/Moments.lean) | Distinct-centre sums, simultaneous losses and rate normalization |
| [Repair](lean/Erdos1159/Repair.lean) | Potential argument and deterministic completion |

### Reproduction

With Elan, Git, Bash and Python 3 installed, run the following from the repository root. Lean and Mathlib are pinned to 4.34.1.

```sh
(cd lean && lake exe cache get)
bash verify.sh
```

The [script](verify.sh) builds the project, prints 50 statements, checks their axiom dependencies against `propext`, `Classical.choice` and `Quot.sound`, and replays the local modules with `leanchecker`. For an additional replay including imported modules, run `bash verify.sh --fresh`. The manual GitHub workflow runs the standard checks.

To rebuild the paper, run `tectonic 1159.tex`.

## Authorship and citation

Juan Rusakiewicz Serna directed the project. OpenAI Codex (GPT-6 series) developed the mathematical argument, drafted the paper and wrote and tested the Lean code. This research draft awaits independent mathematical review. Please cite the revision you use together with [CITATION.cff](CITATION.cff).

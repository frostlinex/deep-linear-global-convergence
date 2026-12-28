# Global convergence of deep linear gradient flow

**Train a deep linear network with squared loss by gradient flow. For any data, any depth and any widths, almost every starting point leads to a global minimum.** This repository contains a paper with a proof and a complete verification of the main theorem in Lean 4.

[Read the paper (PDF)](paper/linear-flow.pdf) · [Read the formal statement](lean/DeepLinearChallenge.lean) · [Zenodo record, DOI 10.5281/zenodo.25726362](https://doi.org/10.5281/zenodo.25726362)

## Results

For the loss F(W) = ½‖W_N ⋯ W₁X − Y‖² with n parameters:

- **Theorem A.** Every trajectory converges to a critical point. The starting points that miss the global minimum form a set of dimension at most n − 1, so they have measure zero. Those along which the negative curvature is o(1/t) form a set of dimension at most n − 2. Both bounds are attained.
- **Two conjectures follow.** They are the overfitting conjecture of Chitour, Liao and Couillet ([Conjecture 1](https://arxiv.org/abs/1811.03568v3)) and [Conjecture 41(a)](https://arxiv.org/abs/1910.05505v5) of Bah, Rauhut, Terstiege and Westdickenberg.
- **Two conjectures fail as stated.** The paper gives counterexamples to Conjecture 41(b) and 41(c).

The theorem says nothing about how long training takes, or about generalization.

## Independent work

On 28 December 2026 Sebastian Senge posted [a written proof](https://github.com/ssenge/LAIF/tree/4f540a52ffbd476b1f330ec7071d5fab67cf7fc8/laif/linear-networks-general-widths) that almost every start converges to a global minimizer, which also settles both conjectures. It was public before this repository. The two proofs were found independently. To our knowledge the dimension bounds, their sharpness, the counterexamples and the verification in Lean are only here. The paper lists other related work.

## What is verified

| Statement | Lean |
|---|---|
| Theorem A, both parts | Verified, no unproved assumption |
| Both conjectures, in the wording of their sources | Verified, no unproved assumption |
| Both dimension bounds are attained | Verified |
| Comparison theorem (Theorem B) for polynomials | Verified |
| Comparison theorem for analytic functions | Verified under one classical fact, stated as a hypothesis |
| Counterexample to Conjecture 41(b), Example 11.3 | Verified |
| Counterexample to Conjecture 41(c) | Scalar case verified, the rest on paper only |
| Convergence rates in Section 10 | Paper only |

[FIDELITY.md](lean/FIDELITY.md) compares every numbered statement of the paper with its Lean version and lists all differences. The proof uses the [non-oscillation theorem of Do, Jentzen and Kuckuck](https://github.com/formalmaths/gradient-nonoscillation). An unmodified copy of their Lean library is included and compiled with ours.

No human expert has reviewed this work.

## Check it

You need git, [elan](https://github.com/leanprover/elan) and about 15 GB of disk space.

```sh
sh scripts/verify.sh
```

The script downloads Mathlib in compiled form, builds the other libraries from source, prints the axioms of the main theorems and runs Lean's comparator. The comparator checks that the library proves exactly the statements in `DeepLinearChallenge.lean`. The first run builds the library of Do, Jentzen and Kuckuck and can take 20 minutes or more.

## Contents

| Path | Contents |
|---|---|
| [paper/](paper/) | The paper and its LaTeX source |
| [lean/DeepLinearChallenge.lean](lean/DeepLinearChallenge.lean) | The main statements, using Mathlib only |
| [lean/LinearFlow/](lean/LinearFlow/) | The proofs |
| [lean/DefinableGradient/](lean/DefinableGradient/) | The library of Do, Jentzen and Kuckuck, unmodified |
| [lean/formalization.yaml](lean/formalization.yaml) | Sources, scope and how the formalization was made |

## Use of AI

AI systems did most of the research and writing. An OpenAI model (GPT-6.3 Astra) found the proof and wrote the first version of the paper. Anthropic models (Claude) revised it, wrote the formal proof and prepared this release. The author directed the work and takes responsibility for it.

## License

[MIT](LICENSE). The text of the paper is also available under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The folder [lean/DefinableGradient](lean/DefinableGradient/) is an unmodified copy of the library of Do, Jentzen and Kuckuck and keeps its own license (Apache 2.0).

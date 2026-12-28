# The paper and the Lean statements

Numbers refer to [linear-flow.tex](../paper/linear-flow.pdf). "Same" means that the Lean statement has the hypotheses
and the conclusion of the paper, up to notation. Factors are counted from `0` in Lean, so the paper's `W_{i+1}`
is `fac W i`.

## Statements

| Paper | Lean | Relation |
|---|---|---|
| Theorem A(a) | `flow_exists_and_converges`, first part of `theoremA` | same; uniqueness is added |
| Theorem A(b) | `theoremA` | same, for packing and for Hausdorff dimension; the non-oscillation theorem is proved, not assumed |
| after Theorem A: loss tends to its minimum from almost every start | `global_convergence_ae` | same |
| Corollary 1.1 | `conjecture_41a`, `overfitting_conjecture` | same; the two conjectures are stated in the wording of the cited arXiv versions, and their assumptions on the data are not needed |
| Section 1.2: for `N = 2` nonglobal critical points are strict saddles | `strict_saddle_two_layers` | same |
| Proposition 2.1 | `Obs.decided`, `Obs.limit`, `Obs.contDiffAt`, `Obs.iteratedDeriv`, `Obs.iteratedDeriv_tendsto_zero` | same, for total definable functions; the limits of the derivatives are `Obs.limit` applied to `Obs.iteratedDeriv` |
| Proposition 2.2 | `gradient_limit_eq_zero`, `terminal_estimate` | same |
| Theorem B | `theoremB`, `theoremB_polynomial`, `comparison_theorem` | see 1 below |
| Example 2.3 | `ExampleB.lam_limits`, `ExampleB.hessian_zero`, `ExampleB.neutralSubspace_eq`, `ExampleB.isCompared`, `ExampleB.dim_eq` | same, and the dimension is exactly `1` |
| Lemma 3.1 | `controlledPaths` | finite cover instead of finite partition, see 2 |
| Lemma 3.2 | `exists_monochromatic_box` | same |
| Lemma 4.1 | `SpectralTail.differential_estimate`, `DiffEst.eq_zero` | same; `U` need not be orthogonal; `ξ ↦ y[ξ]` is stated to be injective, which for a linear map of `ℝⁿ` to itself is the same as invertible |
| Lemma 5.1 | `pair_estimate`, `exists_pair_pieces` | same |
| Lemma 5.2 | `exists_codes`, `exists_rounding` | same, with `n` curves instead of `m ≤ n`; the statement records continuity and right derivatives of modulus at most `3`, not that the curves are piecewise linear |
| Lemma 5.3 | `cone_invariant` | same, with `C_n ε < γ` instead of `≤`; `ε` is chosen in the proof, so nothing is lost |
| Lemma 5.4 | `horizon_estimate` | same |
| Section 6 | `ClassData.hasCovers`, `dimP_le_of_covers`, `comparison_theorem` | same |
| Section 7.1 | `IsSlowFlow.inv_const`, `exists_uniform_bound`, `converges_of_bounded` | same |
| (7.2), (7.3) | `exists_row_basis`, `loss_reduced` | same |
| Lemma 7.1 | `exists_normalForm` with `NormalForm.missed_pos_iff`, `NormalForm.missed_le`, `NormalForm.rank_lt` | same; that exactly `r_M - r` missed singular values are positive is `missed_pos_iff` |
| Lemma 8.1 | `factor_chart`, `exists_chart_of_saddle` | same; the assumption `r < min(r_M, r_max)` is not needed |
| Lemmas 9.1 to 9.3 | `rseg_eq_zero_of_psd`, `Approach.upper`, `Approach.lower`, `two_functions` | other coordinates, see 3 |
| Proposition 9.4 | `sharp_first`, `sharp_second`, `nonglobalSet_dim_eq`, `flatSet_dim_eq` | same, for every depth |
| Proposition 10.1 | `gradient_inequality` | the inequality with all three exponents; without the optimality claim |

## Differences

1. **Theorem B.** The paper takes the o-minimal structure of globally subanalytic sets and the Łojasiewicz
   inequality from the literature. In Lean, `theoremB` has one hypothesis for this, `AnalyticTameness`: some
   polynomially bounded o-minimal structure contains the restrictions of real analytic functions to balls. This is
   a theorem of Gabrielov and van den Dries. It is not proved here. The Łojasiewicz inequality is then derived
   (`lojasiewicz_of_polyBounded`). For polynomials nothing is assumed, because the semialgebraic structure is
   constructed. The network loss is a polynomial, so Theorem A does not use `AnalyticTameness`.
   `comparison_theorem` is the version for an arbitrary o-minimal structure, with the Łojasiewicz inequality
   as a hypothesis.
   If `n - k - ℓ < 0`, the paper's bound means that the set is empty. Lean states this as `k + ℓ ≤ n` for
   nonempty sets.
2. **Lemma 3.1.** The Lean version gives finitely many pieces that cover the set, and they may overlap. The proof of
   Theorem B only uses that each point lies in some piece. The lemma is proved in Lean for every o-minimal
   structure, without Valette's theorem.
3. **Section 9.** The Lean proof of Theorem A(b) does not use the chart of Lemma 8.1. It works in the original
   coordinates with idempotents `p i` that depend on the parameters (`Network/Frame.lean`). The matrices
   `p (i+1) W p i` play the role of `Z_{i+1}`, and the two functions of Lemma 9.3 are entries of
   `ggFun` and `ffFun` (`Network/Family.lean`), which correspond to the prefixes and suffixes of Section 9.4. Lemma 8.1
   itself is proved separately in `Chart/`.
4. **Section 10.** The two smaller exponents are proved as in the paper, near one critical point. The exponent
   `1 - 1/(2N)` is proved in another way, for all bounded parameters at once (`loss_near_values`). Theorem A uses
   only this one, through `lojasiewicz`.

## Not formalized

* Lemma 3.1 as a partition.
* `AnalyticTameness`.
* The claim in Proposition 10.1 that the exponents are optimal, and the convergence rates after the proposition.
* Section 11 (balanced initialization), except two statements in `Balanced.lean`: `counterexample`, which is Example 11.3 and
  refutes Conjecture 41(b), and `all_negative`, the scalar case against Conjecture 41(c).
* The example (1.2) of a nonglobal critical point with positive semidefinite Hessian, and the remark after Lemma 8.1.
  No proof uses them.

## What has to be read to trust the theorems

Lean checks the proofs. The definitions have to be read. All definitions used in Theorem A and in the two conjectures are
in [DeepLinearChallenge.lean](DeepLinearChallenge.lean), which imports Mathlib only. `Defs.lean` repeats them for the library,
and the comparator checks that the two copies agree. For Theorem B read also:

* `kPlus`, `neutralSubspace`, `EndpointCondition`, `IsCompared`, `startSet` in `Statement.lean`;
* `dimP` in `Defs.lean`; Hausdorff dimension is Mathlib's `dimH`.

Controls for these definitions, all proved in Lean:

* `dim_H ≤ dim_P` (`dimH_le_dimP`), which would fail if `dimP` were too small.
* For widths one and `X = Y = 1` the exceptional set has dimension exactly `n - 1`. For the widths `2, 1, …, 1, 2`
  the set with `λ → 0` has dimension exactly `n - 2`. So the sets in Theorem A are not empty for formal
  reasons, and the bounds cannot be improved.
* In Example 2.3 one has `k₊ = 2`, one neutral direction and dimension exactly `4 - 2 - 1`.

Two separate AI reviews compared the statements with the paper, without access to this file. The first covered Theorem A
and `global_convergence_ae`, Theorem B, Lemma 3.1 and Proposition 9.4. The second covered the final form of Theorem B,
Lemmas 7.1 and 8.1, Proposition 10.1 and Example 2.3. They found no vacuous or wrong statement. The differences they
found are listed here or were removed. The second one noted that two parts of the text had no Lean statement: the number
of positive missed singular values in Lemma 7.1(a), now `NormalForm.missed_pos_iff`, and the exact neutral subspace in
Example 2.3, now `ExampleB.neutralSubspace_eq`. Neither of them proved `AnalyticTameness`. The second one checked its edge
cases by hand and judged it to be the known theorem.

The statements for Corollary 1.1 were added after the reviews. They were compared with the TeX sources of
arXiv:1910.05505v5 (Conjecture 41(a)) and arXiv:1811.03568v3 (Conjecture 1). A second AI check against the PDFs of both papers on
28 December 2026 agreed.

## Observations on the paper

No gap was found. These points are harmless:

* Section 5.1: the first version did not say that all trajectories of a class stay in one compact set up to the time `s₀`. The
  paper now fixes this set as a further countable choice, as Lean does (`cov_of_class`).
* Lemma 5.3 can be proved with right derivatives at the first exit time, without differentiating the maximum `p`
  almost everywhere.
* Lemma 8.1 does not need `r < min(r_M, r_max)`, and it holds at every point with the normal form (7.4), critical
  or not.

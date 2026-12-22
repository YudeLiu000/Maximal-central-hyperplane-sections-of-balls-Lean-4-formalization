# Maximal central hyperplane sections of $\ell_p$ balls

**Yude Liu, Xinbao Lu, and Qiang Sun**

This Lean 4 formalization classifies all central hyperplane sections of maximal volume in the real $\ell_p^n$ unit ball for $2 < p < \infty$. It also proves how the maximizing directions change with the exponent and the dimension.

[Paper (PDF)](paper/Maximal_Sections_of_lp_Balls.pdf) · [Main theorem](Proofs/Original.lean#L82-L94) · [Results by section](docs/Results.md) · [Build and verification](docs/Verification.md) · [License](#license) · [How to cite](#how-to-cite)

## The classification

Write $B_p^n = \{x \in \mathbb R^n : \sum_i |x_i|^p \leq 1\}$ and $d_k = (e_1+\cdots+e_k)/\sqrt{k}$. For a unit normal $a$, consider the Euclidean $(n-1)$-dimensional volume of $B_p^n \cap a^\perp$.

For each integer $n \geq 3$ there is a unique exponent $p_n > 2$ at which the sections perpendicular to $d_n$ and $d_2$ have equal volume. Up to coordinate permutations and independent sign changes, the complete list of maximizing normals is

| Exponent | Maximizing normals |
| --- | --- |
| $2 < p < p_n$ | $d_n$ |
| $p = p_n$ | $d_n$ and $d_2$ |
| $p_n < p < \infty$ | $d_2$ |

The thresholds increase strictly to $p_\infty$, where $26.2645 < p_\infty < 26.2655$. The formalization proves $p_\infty-p_n = c/n + O(n^{-2})$ with an [explicit positive coefficient](Proofs/ThresholdExpansion.lean#L11-L24). For example, $4.997 < p_3 < 5$ and $7.5 < p_4 < 7.75$. Thus at $p=5$ the maximizing normal changes from $d_2$ in dimension three to $d_4$ in dimension four.

## Proof history and formalization

On **21 November 2026**, we identified all central hyperplane sections of maximal volume in $B_p^n$ for $n \geqslant 3$ and $2 < p < \infty$. Our first proof combined analytic arguments with rigorous numerical computations.

On **13 December 2026**, we obtained our first purely analytic proof of the same result.

We subsequently explored several alternative approaches and simplified the proof through successive revisions.

The Lean 4 formalization presented here corresponds to the version of the paper included in this repository.

**Use of AI.** We used OpenAI’s Codex extensively to explore proof strategies, develop and simplify mathematical arguments, prepare the manuscript, and formalize the proofs in Lean 4.

## Build

Install [Git](https://git-scm.com/downloads) and [elan](https://github.com/leanprover/elan). From the repository root, run

```sh
lake exe cache get
lake build
```

The project pins Lean **4.24.0** and [Mathlib **v4.24.0**](https://github.com/leanprover-community/mathlib4/tree/f897ebcf72cd16f89ab4577d0c826cd14afaafc7). The [verification guide](docs/Verification.md) gives the separate axiom audit and kernel replay commands.

## Where to start

All three entry points are in [`Original.lean`](Proofs/Original.lean).

| Lean declaration | Contents |
| --- | --- |
| [`Lp.original_main`](Proofs/Original.lean#L82-L94) | The classification, uniqueness of each crossing, strict growth and the characterization of the limiting exponent by a volume ratio. |
| [`Lp.original_with_bounds`](Proofs/Original.lean#L97-L113) | Numerical bounds, the sharp errors in the dimension estimates and the asymptotic expansion for the same thresholds. |
| [`Lp.original_complete`](Proofs/Original.lean#L120-L141) | The preceding results together with the local maximum reduction, dimension criteria and uniform estimates. |

[`MaximalSections.lean`](Proofs/MaximalSections.lean#L51-L86) defines the ball, the orthogonal hyperplane, the section volume, the diagonal normals and the signed permutation orbit. `Lp.Maximizes` compares with **every** unit normal.

Some intermediate theorems take the analytic estimates as hypotheses. [`Lp.all_inputs`](Proofs/MainTheorem.lean#L87-L95) supplies their proofs. [`Lp.main_theorem`](Proofs/MainTheorem.lean#L124-L128) combines them with the existence of the thresholds. The final classification requires no additional analytic assumptions.

To inspect the statements in a Lean editor, open this directory as a Lake project and use

```lean
import Original

#check Lp.original_main
#check Lp.original_complete
#print axioms Lp.original_main
```

## License

The [MIT License](LICENSE) applies only to the Lean formalization and its verification and build code. This covers the Lean files in [`Proofs/`](Proofs/) and [`checks/`](checks/), the [module list](Proofs/modules.txt), [`lakefile.lean`](lakefile.lean) and the Lean examples in this README. When distributing copies or substantial portions of the software, retain the copyright and permission notices in `LICENSE`.

**Paper.** The [manuscript PDF](paper/Maximal_Sections_of_lp_Balls.pdf) is excluded from the MIT License. Yude Liu, Xinbao Lu, and Qiang Sun retain copyright in the manuscript. **All rights reserved.** See the [paper notice](paper/README.md).

Third-party dependencies, including Lean and Mathlib, retain their own licenses.

## How to cite

Please cite the paper when using the mathematical results. If you use the Lean proofs or verification tools, please also cite the formalization and include a link to the exact release or commit you used. For a specific result, give the Lean declaration name, such as [`Lp.original_main`](Proofs/Original.lean#L82-L94).

The PDF has no byline or publication date. The citations below use the names listed above. The year 2026 refers to the software.

```bibtex
@misc{maximalSectionsPaper,
  author = {Liu, Yude and Lu, Xinbao and Sun, Qiang},
  title  = {Maximal central hyperplane sections of {$\ell_p$} balls},
  note   = {Manuscript accompanying the lp-maximal-sections project}
}

@misc{maximalSectionsLean,
  author = {Liu, Yude and Lu, Xinbao and Sun, Qiang},
  title  = {Maximal central hyperplane sections of {$\ell_p$} balls:
           A {Lean} 4 formalization},
  year   = {2026},
  note   = {lp-maximal-sections, {Lean} 4.24.0 and {Mathlib} v4.24.0}
}
```

These citation requests are for scholarly attribution and impose no additional conditions on the MIT License.

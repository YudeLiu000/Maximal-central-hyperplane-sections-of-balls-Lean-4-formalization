# Guide to the formal results

The table follows the mathematical order of *Maximal central hyperplane sections of* $\ell_p$ *balls*. Each link points to a Lean declaration, so the guide can be used without a copy of the manuscript. A single paper statement sometimes has several Lean components.

## Notation

- [`Lp.E n`, `ballP`, `plane` and `sectionVol`](../Proofs/MaximalSections.lean#L51-L73) use the Euclidean space indexed by `Fin n`. Section volume is measured in the subspace itself. A nonzero normal gives [dimension $n-1$](../Proofs/MaximalSections.lean#L446-L458).
- [`Lp.diag n k`](../Proofs/MaximalSections.lean#L75-L86) has $k$ leading coordinates equal to $1/\sqrt{k}$. The [corresponding hyperplane](../Proofs/DensityChart.lean#L36-L55) is given by the sum of the first $k$ coordinates being zero. `Orbit` uses equality of absolute values after a permutation, allowing each sign to change independently.
- [`Lp.Introduction.A`](../Proofs/AreaDef.lean#L6-L10) divides the section volume by the volume of the $(n-1)$-dimensional ball. The paper writes $D_k(p)=A_p(d_k)$. In Sections 4–6 the reciprocal parameter is $q=1/p$, and [`Lp.W n q`](../Proofs/MaximalSections.lean#L2689-L2709) is $D_n(p)/G(p)$.
- [`Lp.arc n s`](../Proofs/MaximalSections.lean#L78-L80) joins $d_2$ to $d_n$ for $0\le s\le 1$. The [three-dimensional function](../Proofs/MaximalSections.lean#L1240-L1243) uses $s=t^2$ and divides by its value at the first endpoint.

## Statements in mathematical order

### 1–2. Classification and preliminaries

| Result | Lean declarations |
| --- | --- |
| Maximizing directions, crossing exponents and their limit | [`original_main`](../Proofs/Original.lean#L82-L94), [`original_complete`](../Proofs/Original.lean#L120-L141) |
| Endpoint values, strict monotonicity, strict log-convexity and the logarithmic derivative series | [`Moments.endpoints` and monotonicity](../Proofs/MomentConvexity.lean#L22-L93), [`Euler.series_closed`](../Proofs/LogDerivative.lean#L232-L239) |

### 3. Reduction to the arc

| Result | Lean declarations |
| --- | --- |
| Strict coordinate balancing and the right derivative at zero | [`average_normalized`](../Proofs/Exact3Balance.lean#L31-L40) |
| Local and global maximizers on each level | [`shape_on_level_normalized`](../Proofs/Exact3Balance.lean#L137), [`sphere_local_iff`](../Proofs/SphereLocal.lean#L45) |
| Growth along the final part of the arc and along the diagonals | [`arc_inc_normalized`](../Proofs/Exact3Balance.lean#L293), [`diagonal_normalized`](../Proofs/Exact3Balance.lean#L331) |
| Radial monotonicity for blocks and strict convexity of the first marginal in the squared coordinate | [`blocks_permuted`](../Proofs/Restore3Geometry.lean#L61) |
| Density at the origin with the product of two coefficients fixed | [`fixed_product`](../Proofs/Restore3Strict.lean#L188) |
| Two-width inequality | [`two_width_inequality`](../Proofs/TwoWidths.lean#L68) |

### 4. Dimensions four and higher

| Result | Lean declarations |
| --- | --- |
| Two strict bounds with the same interpolation weight | [`interpolate_given`](../Proofs/TwoChordConclusion.lean#L21), [`interpolate_area`](../Proofs/TwoChordConclusion.lean#L71) |
| First zeros, logarithmic slopes and the first-lobe power bound | [`H_deriv`](../Proofs/LobeFoundation.lean#L185), [`shape_statement`](../Proofs/ManuscriptLobe.lean#L94), [`fourshape`](../Proofs/FamilyPower.lean#L92) |
| Endpoint extension and strict convexity of the first-lobe integral | [`iconvex`](../Proofs/ChordFamily.lean#L166), [`iconvex_interval`](../Proofs/FullChord.lean#L13) |
| Bounds on zeros, the derivative and the tail | [`fourzeros`](../Proofs/FamilyZeros.lean#L17) |
| Exponential envelope | [`lobeenvelope`](../Proofs/ManuscriptEnvelope.lean#L43) |
| Laplace transform bound, including zero | [`tailuniform`](../Proofs/FullChord.lean#L101) |
| Strict bounds for the tail contribution | [`tailsmall`](../Proofs/FullChord.lean#L110) |

### 5. Dimension three

| Result | Lean declarations |
| --- | --- |
| Integral representation of the derivative | [`three_formula`](../Proofs/ThreeFormula.lean#L34) |
| Sign interval and strict minima at interior critical points | [`critical_of_positive_interval`](../Proofs/ExactSign.lean#L199), [`overlap_sign_interval`](../Proofs/OverlapSign.lean#L8), [`three_critical`](../Proofs/ThreeArcCritical.lean#L106) |
| For $0<q<1/2$, the ratio $U/V$ decreases strictly on $[1,b)$, where $b=2^{1-q}$. | [`ratio`](../Proofs/Restore5Join.lean#L325) |
| Analytic extension of $\Phi$ and strict derivative bounds | [`overlapbounds`](../Proofs/Restore5Barrier.lean#L254) |
| Twice differentiability and curvature comparison | [`twice_differentiable`](../Proofs/Restore5Inputs.lean#L85), [`overlap_curvature`](../Proofs/Restore5Inputs.lean#L124) |

### 6. Crossings and the appendix

| Result | Lean declarations |
| --- | --- |
| For each $n\ge 3$, $W_n(q)$ increases strictly with $q$ on $(0,1/2)$. For each fixed $q$ in this interval, $W_3(q)<W_4(q)<\cdots<1$ and $\lim_{n\to\infty}W_n(q)=1$. | [`wn`](../Proofs/MainTheorem.lean#L97), [`main_identity` and `main_error`](../Proofs/MainPart.lean#L12-L43) |
| $W_2'(q)<0$ for $0<q\le 4/17$, and $W_2(q)<W_3(q)$ for $4/17\le q<1/2$. | [`wtwo`](../Proofs/MainTheorem.lean#L104) |
| Sharp maximal errors, threshold intervals and dimension criteria | [`BoundsConclusion`](../Proofs/Corollary.lean#L13), [`cor_bounds`](../Proofs/Corollary.lean#L37), [`SharpComparison`](../Proofs/Corollary.lean#L94) |
| Uniform error below $1/8$ for $n\ge 6$ and $p\ge 10$ | [`uniformdiag`](../Proofs/UniformTail.lean#L216) |
| Low-dimensional crossing intervals | [`lowdiag`](../Proofs/Corollary.lean#L32), [`low_table`](../Proofs/LowChecks.lean#L11) |

The appendix also gives the [uniform expansion of the diagonal volume](../Proofs/DiagonalExpansion.lean#L73) and the [asymptotic expansion and limiting ratio](../Proofs/ThresholdExpansion.lean#L45-L84) for the crossing exponents. In the leading coefficient, $W_2'$ is the derivative with respect to $q$.

## Reading the reduction

The [conditional classification](../Proofs/ExactReduction.lean#L124-L149) separates the geometric argument from the analytic estimates. The proof of [`all_inputs`](../Proofs/MainTheorem.lean#L87-L95) instantiates all seven fields of [`AnalyticInputs`](../Proofs/MaximalSections.lean#L2808-L2822). The [final theorem](../Proofs/MainTheorem.lean#L124-L128) then uses these estimates and the threshold construction. Comments about outstanding assumptions in intermediate modules refer to that stage of the argument.

Two endpoint conventions matter when evaluating formulas. The crossing argument uses the [right limit of $W_2$ at zero](../Proofs/ExactPairValue.lean#L28), and the three-dimensional argument uses the [even analytic extension of $\delta$](../Proofs/Exact5Delta.lean#L98-L112). In both cases the quotient formula applies on its positive domain.

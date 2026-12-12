---
title: Paper-to-Lean index
---

# Paper-to-Lean index

The page numbers refer to the [included preprint](preprint.pdf). The final declaration is [`IP.theorem_1_4_torus`][theorem].

| Preprint | Checked result | Lean declaration |
| --- | --- | --- |
| Theorem 1.4, p. 3 | Convergence through all positive cutoffs at every Duhamel order, in the spatial Sobolev path norm almost surely and in each finite Bochner Lᵖ space with p ≥ 1 | [`IP.theorem_1_4_torus`][theorem] |
| §2, Fourier conventions | The spatial Fourier coefficient uses Lebesgue measure on the torus with normalization (2π)⁻² | [`IP.spatialFourierCoeff_eq_volume`][normalization] |
| §2, Sobolev norm | The spatial Sobolev completion is linearly isometric to the weighted sequence space | [`IP.sobolevWeightedFourierIso`][isometry] |
| Lemma 2.2, p. 5 | The balanced complex Gaussian moment equals the compatible Wick pairing count | [`IP.integral_fourier_eq_wickPairingCount`][wick] |
| Proposition 4.1, p. 11 | The finite cutoff coefficient is a sum over frequency-decorated trees | [`IP.fourierCoefficient_eq_decoratedWordSum`][trees] |
| Lemma 4.4, p. 14 | Each complete Wick pairing produces a moment graph satisfying the structural hypotheses of the tail estimate | [`IP.WickFlow.Shapes.momentGraph`][structure] |
| Lemma 4.5, p. 16, and Appendix A, p. 19 | The weighted sum of conserved flows is finite and satisfies the stated cutoff tail estimate | [`IP.WickFlow.Shapes.weighted_graph_tail`][tail] |

<!-- Keep links relative on GitHub and point them at the source tree when Jekyll publishes this page. {% assign blob = site.github.repository_url | append: '/blob/main/' %}{% capture source_links %} -->
[theorem]: ../IP/TorusConvergence.lean#L102
[normalization]: ../IP/TorusPolynomial.lean#L54
[isometry]: ../IP/SobolevFourier.lean#L109
[wick]: ../IP/ProductWick.lean#L137
[trees]: ../IP/DecoratedExpansion.lean#L194
[structure]: ../IP/WickFlowTree.lean#L73
[tail]: ../IP/WickFlowTree.lean#L82
<!-- {% endcapture %}{{ source_links | replace: '../', blob }} -->

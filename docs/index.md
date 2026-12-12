---
title: Theorem 1.4 for the 2D periodic nonlinear Schrödinger equation
---

# Theorem 1.4 for the 2D periodic nonlinear Schrödinger equation

[Read the preprint](preprint.pdf) · [View Theorem 1.4 in Lean][theorem] · [Verify the proof][verify]

**Hetian Fu** · *Mild probabilistic ill-posedness for the 2D periodic nonlinear Schrödinger equation with quadratic nonlinearity ū²*

Theorem 1.4 proves convergence of every finite-order Duhamel coefficient for Gaussian Fourier data when 0 ≤ α < 1. For each order, the cutoff sequence converges to the same random path almost surely and in every finite Bochner Lᵖ space with p ≥ 1. The convergence is uniform in time on every bounded interval [−T,T] in each spatial Sobolev space Hˢ with s < −α.

The Lean proof constructs these spatial paths on the two-dimensional torus. The [paper-to-Lean index](paper-to-lean.md) connects the manuscript’s statements to their checked declarations. The [repository README][readme] gives the build commands.

<!-- Keep links relative on GitHub and point them at the source tree when Jekyll publishes this page. {% assign blob = site.github.repository_url | append: '/blob/main/' %}{% capture source_links %} -->
[theorem]: ../IP/TorusConvergence.lean#L102
[verify]: ../Verify.lean
[readme]: ../README.md
<!-- {% endcapture %}{{ source_links | replace: '../', blob }} -->

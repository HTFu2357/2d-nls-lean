# Theorem 1.4 for the 2D periodic nonlinear Schrödinger equation

[Read the preprint](docs/preprint.pdf) · [View Theorem 1.4 in Lean](IP/TorusConvergence.lean#L102) · [Verify the proof](Verify.lean)

This repository formalizes Theorem 1.4 and its dependencies from Hetian Fu’s *Mild probabilistic ill-posedness for the 2D periodic nonlinear Schrödinger equation with quadratic nonlinearity $ \overline{u}^2 $*.

Fix $ 0\le\alpha<1 $ and independent normalized circular complex Gaussian Fourier data. For each Duhamel order $ n\ge 0 $ there is a random path $ u^{(n)} $. As the cutoff $ N $ tends to infinity through the positive integers, $ u_N^{(n)} $ converges to this path almost surely in $ C([-T,T];H^s(\mathbb T^2)) $ and in the corresponding Bochner $ L^p $ space for every $ s<-\alpha $, $ 0<T<\infty $, and $ 1\le p<\infty $. One probability-one event works for all orders, intervals, and admissible Sobolev exponents at fixed $ \alpha $. [Paper-to-Lean index](docs/paper-to-lean.md)

## Build and verify

With the Lean toolchain manager (`elan`) installed, run these commands from the repository root.

```sh
lake exe cache get
lake build
lake env lean Verify.lean
```

The toolchain and manifest pin Lean 4.19.0 and mathlib. The first command downloads mathlib’s cached build artifacts. The second checks the proof library. The third prints the theorem, Sobolev isometry, and graph-tail lemma, and fails if any of them relies on an axiom outside `propext`, `Classical.choice`, and `Quot.sound`.

## Citation and license

Citation metadata is in [CITATION.cff](CITATION.cff). The [MIT License](LICENSE) covers the Lean code only. The preprint PDF is excluded from that license.

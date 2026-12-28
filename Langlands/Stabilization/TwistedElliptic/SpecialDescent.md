# Descent of the special adelic space from geometric inputs

This module proves `Enlargement.Descent` for a special point from two bundles of
hypotheses on the enlargement `P` and the twisted inner form `D`. It follows
Labesse, *Stable twisted trace formula: elliptic terms*, §IV.2, pp. 513–514, and
§V.3, pp. 525–526. Following `SpecialSpace.md`, write \(B\) for the geometric
adeles, \(j(q)=\delta^*\) for the special point in \(G_1^*(B)\), \(\theta'\) for the twist of
the enlargement, and \(\mathrm{disc}_\sigma(x)=x\,u_\sigma\,\sigma(x)^{-1}\) for the discrepancy
(`Enlargement.discrepancy`).

## Hypotheses

* `TransporterConcrete.Inputs P` are the geometric inputs of the transporter class.
  Through `transporter_class_of_inputs` they give, for every transporter, a
  factorization and a single represented class. They also say that \(Z_J\)
  centralizes \(I_1^*\) and that central points stay central.
* `SpecialDescent.Inputs P D` includes local constancy of the Galois orbits
  on \(G_1^*(B)\), \(I_1^*(B)\) and \(S_1(B)\). It also records that
  \(i(c)^{-1}\delta^*\theta'(i(c))=\delta^*\) (`twisted_fixed`) and
  \(x^{-1}\delta^*\theta'(x)\in j(G^*(B))\) (`twisted_conj`).
  The adelic chart and diagonal map are injective. The image of the chart
  consists precisely of the \(g\) satisfying
  \(\sigma(g)=u_\sigma^{-1}z_\sigma\,g\,\theta^*(u_\sigma)\)
  (`chart_descent` and `chart_surjective`).

  The statements of `SpecialSpaceInputs` give these fields for every `P` and `D`.

## The argument

Two identities in an arbitrary group with an endomorphism \(\theta'\) carry the
computations. `transporter_apply` applies \(\sigma\) to the transporter equation.
`conj_apply` computes the twisted conjugate of the transformed special point. Both
use only that \(z_\sigma\) is central, that \(b_\sigma\) commutes with \(i(c_\sigma)\),
and that \(i(c_\sigma)\) twisted-fixes \(\delta^*\).

* `admissible_mul`. Admissibility is invariant under \(x\mapsto i(c)\,x\). We have
  \(\mathrm{disc}_\sigma(i(c)x)=i(c)\,\mathrm{disc}_\sigma(x)\,\sigma(i(c))^{-1}\)
  (`discrepancy_mul`), and \(b_\sigma\in Z_J\) commutes with \(i(c)\).
* `admissible_of_transporter`. A transporter is admissible. If
  \(\mathrm{disc}_\sigma(x)=b_\sigma i(c_\sigma)\), then
  \(\sigma(x)=i(c_\sigma)^{-1}b_\sigma^{-1}x\,u_\sigma\)
  (`action_eq_of_discrepancy`). Applying \(\sigma\) to
  \(x\,j(\varphi_{\mathbb A}(\delta))\,\theta'(x)^{-1}=\delta^*\) and using
  `chart_descent` gives
  \(\sigma(\delta^*)=z_\sigma b_\sigma^{-1}\delta^*\theta'(b_\sigma)\). By injectivity
  of \(j\) and of the diagonal map this is the descent condition `D.Descent q b`.
* `transporter_of_admissible`. An admissible point is a transporter. Write
  \(x^{-1}\delta^*\theta'(x)=j(g)\) by `twisted_conj`. The stable factor
  \(c_\sigma\) of the discrepancy (`stableCochain`) is chosen as a function of
  \((b_\sigma,u_\sigma,\sigma(x))\). It is therefore locally constant
  (`stableCochain_lc`). `conj_apply` and the descent condition show that \(g\)
  satisfies the identity of `chart_surjective`, so \(g=\varphi_{\mathbb A}(\delta)\).
* `transporter_unique`. The point of a transporter is unique, by injectivity of \(j\)
  and of \(\varphi_{\mathbb A}\).
* `transporter_mul`. Left translation by \(i(c_0)\) preserves transporters with the
  same point, with stable cochain \(c_0\,c_\sigma\,\sigma(c_0)^{-1}\).
* `class_mul`. Factorizations of \(x\) and of \(i(c_0)x\) represent the same class.
  The input `stable_factor` writes \(i(c_0)=\iota(k_0)\,t(s(s_0))\). These data form a
  `Frame.Shift` of the concrete frame. The translated factorization of
  `TransporterShift` represents the class of the original (`frame_class_eq`), and
  every factorization of a transporter represents one class only.
* `descent_of_inputs` proves the three parts of `Descent`.
  - The first follows from `admissible_mul` and the coset description `eq_mul_of_mk_eq`.
  - The second is `admissible_of_transporter`.
  - For the third, `image_exists` gives a pair \((\delta,[x])\) for one
    representative. `transporter_mul`, `transporter_unique` and `class_mul` show
    that every representative of the coset gives the same pair. This yields both
    uniqueness of the image and the properties of every representative.

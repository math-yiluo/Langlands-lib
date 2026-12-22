# Class stability from conjugacy of quasi-semisimple parts

Module `Langlands.TraceFormula.GeometricKernel.ClassStabilityReduction`. It proves
`Adelic.classStability_of_radicalSemisimpleConjugacy`: the statement
`RadicalSemisimpleConjugacyStatement` of [RadicalSemisimple](RadicalSemisimple.md)
implies `Adelic.ClassStabilityStatement` of [ClassStability](ClassStability.md).
The module does not prove `RadicalSemisimpleConjugacyStatement`.

The first statement is about rational points: for $d\in P(F)$ and $n\in N(F)$, the
quasi-semisimple part of $dn$ is $r^{-1}s\,\theta(r)$ for some $r\in N(F)$, where
$s$ is that of $d$. The second is about the adelic principal images of
these points and the coarse classes. The reduction is bookkeeping between the
two.

## Coarse classes of principal points

Write $\iota$ for the principal map `principal F G` from rational points to
adelic points. It is the composite of `AdelicGroupPoints.rational F G` with the
base-point identification `basePointEquiv`.

- `principal_injective`: $\iota$ is injective, because
  `AdelicGroupPoints.rational_injective` gives injectivity of the first map and
  `basePointEquiv` is an equivalence.
- `principal_mem_coarseClass_iff`: $\iota(d)\in$ `coarseClass θ s` if and only if
  `IsSemisimplePart θ d (g⁻¹ * s * θ g)` for some rational $g$. By definition a
  point of the class is $\iota(d')$ for such a $d'$; injectivity gives $d'=d$.
- `principal_mem_coarseClass_iff_of_conj`: suppose quasi-semisimple parts are
  unique, $s$ is that of $d$, $s'$ is that of $d'$, and
  $s'=r^{-1}s\,\theta(r)$. Then $\iota(d')$ and $\iota(d)$ lie in the same coarse
  classes. If $s'=g^{-1}s_0\theta(g)$, then
  $s=rs'\theta(r)^{-1}=(gr^{-1})^{-1}s_0\,\theta(gr^{-1})$. If
  $s=g^{-1}s_0\theta(g)$, then $s'=(gr)^{-1}s_0\,\theta(gr)$. Both identities are
  checked by `group` after expanding $\theta$ of products and inverses.

## The reduction

Take the data of `Adelic.ClassStabilityStatement`, a class $\mathfrak o$, a point
$p$ of the rational parabolic and a point $r$ of the rational lattice of the
radical.

1. `b.Transports` at $J$ (whose roots are simple by `roots_subset`) and
   `image_roots` give $N=\theta^{*}N$ for the standard unipotent functor $N$.
2. $\mathfrak o$ is `coarseClass θ s₀` for a quasi-semisimple $s_0$, by the
   definition of `Classes`.
3. `mem_parabolic_iff` writes $p$ = `rational F G q` with $q$ a rational point of
   the standard parabolic functor. `mem_lattice_iff` writes the value of $r$ as
   `rational F G q'` with $q'$ a rational point of the radical.
   `adelicPointsIso_rational` turns $\theta$ applied to it into
   `rational F G (q' ≫ θ)`. These lemmas are in
   `Langlands.TraceFormula.GeometricKernel.StructureProof`.
4. Put $d$ = `basePointEquiv.symm q` and $n$ = `basePointEquiv.symm (q' ≫ θ)`.
   Then $\iota(d)$ is $p$, $\iota(n)$ is $\theta$ applied to the value of $r$, and
   $\iota(dn)$ is their product. The point $d$ lies in
   `standardParabolicPoints i ν J`, since points of a subgroup functor are
   stable under precomposition (`comp_mem`). The point $n$ lies in
   `standardUnipotentPoints i ν J`, by `comp_mem_radical_iff` with step 1 and
   `radical_eq`.
5. `JordanStatement` gives a unique quasi-semisimple part for every rational
   point. Let $s$ be that of $d$ and $t$ that of $dn$.
   `RadicalSemisimpleConjugacyStatement` gives $r_0\in N(F)$ with
   $t=r_0^{-1}s\,\theta(r_0)$. `principal_mem_coarseClass_iff_of_conj` concludes
   that $\iota(dn)\in\mathfrak o$ if and only if $\iota(d)\in\mathfrak o$.

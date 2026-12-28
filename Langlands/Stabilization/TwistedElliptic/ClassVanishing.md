# Vanishing of second cohomology from finite levels

This module gives two reduction steps for proving that a discrete module
\(M\) over a profinite Galois group has no continuous second cohomology,
in the form `CoeffComplex.VanishesTwo` of `LeftExtension`: every locally
constant 2-cocycle \(a\) of \(\mathrm{Gal}(K/F)\) in \(M\) satisfies
\(a(\sigma,\tau)=\sigma f(\tau)\,f(\sigma)/f(\sigma\tau)\) for a locally
constant 1-cochain \(f\).

## Main results

- `tensor_h2_subsingleton`: for a finite group \(G\), a representation \(A\)
  over the integers with a Tate class \(\alpha\in H^2(G,A)\)
  (`Langlands.Tate.IsTateClass`), and a representation \(D\) on a free
  module with no nonzero invariant vector, \(H^2(G,A\otimes D)=0\).
- `levelCocharacter_eq_zero_of_fixed`,
  `latticeRepresentation_eq_zero_of_fixed`: for an anisotropic torus \(T\)
  over \(F\) split over a normal subextension \(L\) of a separable closure
  \(K\), a cocharacter of \(T_L\) fixed by \(\mathrm{Gal}(L/F)\) is zero.
  The second is the same statement for the representation
  `TorusPointsTensorGalois.latticeRepresentation F L T`.
- `exists_coboundary_of_rep`: let \(L/F\) be a finite Galois subextension of
  a Galois extension \(K/F\), and \(V\) a representation of
  \(\mathrm{Gal}(L/F)\) over a commutative ring with
  \(H^2(\mathrm{Gal}(L/F),V)=0\), embedded in \(M\) by an injective additive
  map \(\Phi\) satisfying
  \(\Phi(\sigma|_L\cdot v)=\sigma\cdot\Phi(v)\). A 2-cocycle of
  \(\mathrm{Gal}(K/F)\) in \(M\) with values in \(\Phi(V)\), invariant in
  each variable under right multiplication by the fixing subgroup of \(L\),
  is the coboundary of a 1-cochain with the same invariance.
- `vanishesTwo_of_levels`: for a separable closure \(K\) of \(F\), suppose
  \(M\) is the union of subgroups \(R(L)\), increasing in the finite Galois
  subextension \(L\), and that above some \(L_0\) every 2-cocycle with
  values in \(R(L)\), invariant under the fixing subgroup of \(L\), is the
  coboundary of a 1-cochain with the same invariance. Then
  `CoeffComplex.VanishesTwo (K ≃ₐ[F] K) M` holds.
- `Adelic.vanishesTwo_of_reps`: let \(U\) be an affine group scheme locally
  of finite type over a number field \(F\). Suppose that for every finite
  Galois \(L\subseteq\bar F\) containing a given \(L_0\) there is a
  representation \(V\) of \(\mathrm{Gal}(L/F)\) over the integers with
  \(H^2(\mathrm{Gal}(L/F),V)=0\) and an injective equivariant map
  \(\Phi:V\to\) `Classes U` whose image contains the classes of level \(L\)
  (`Adelic.levelClass`). Then
  `CoeffComplex.VanishesTwo (Gal F) (Classes U)` holds.

## Proof

For `tensor_h2_subsingleton`, cup product with \(\alpha\) is a bijection
\(\hat H^0(G,D)\to\hat H^2(G,A\otimes D)\) (`Langlands.Tate.freeTensorCup`,
the Tate–Nakayama theorem for free \(D\)). The source vanishes because every
zeroth Tate class is represented by an invariant vector
(`GaloisCohomology.Local.tateCohomology_zero_subsingleton`), and
\(\hat H^2\) agrees with \(H^2\) (`TateCohomology.isoGroupCohomology`).

For `levelCocharacter_eq_zero_of_fixed`, extension along \(L\subseteq K\)
(`cocharacterLattice.towerExtension`) is injective because \(T_L\) is split
(`cocharacterLattice.towerExtension_bijective`). It intertwines the action
of \(\sigma\in\mathrm{Gal}(K/F)\) with that of \(\sigma|_L\)
(`cocharacterLattice.towerExtension_galois`). So the extension of a fixed
cocharacter is fixed by \(\mathrm{Gal}(K/F)\), hence zero by
`Endoscopy.Rigid.AnisotropicTorusH2.cocharacter_eq_zero_of_fixed`.

For `exists_coboundary_of_rep`, write \(s\) for a set-theoretic section of
the restriction \(\mathrm{Gal}(K/F)\to\mathrm{Gal}(L/F)\)
(`GaloisCohomology.Local.restrictSection`). The invariance hypothesis makes
\(a(\sigma,\tau)\) depend only on \(\sigma|_L\) and \(\tau|_L\)
(`GaloisCohomology.Local.eq_of_restrictNormal_eq`). Define
\(c(g,h)\in V\) by \(\Phi(c(g,h))=a(s(g),s(h))\). Since \(\Phi\) is
injective and equivariant, the cocycle identity of \(a\) at
\((s(g),s(h),s(j))\) gives the cocycle identity of \(c\) in the form of
`groupCohomology.mem_cocycles₂_iff`. As \(H^2(\mathrm{Gal}(L/F),V)=0\),
`groupCohomology.H2π_eq_zero_iff` gives \(f'\) with
\(c(g,h)=g f'(h)-f'(gh)+f'(g)\). Then \(f(\sigma)=\Phi(f'(\sigma|_L))\)
is invariant under the fixing subgroup of \(L\), because that subgroup is
the kernel of restriction, and its coboundary is \(a\) by the equivariance
of \(\Phi\).

For `vanishesTwo_of_levels`, a locally constant 2-cocycle \(a\) is right
invariant under the fixing subgroup of some finite Galois \(L_1\)
(`Endoscopy.Rigid.AnisotropicTorusH2.exists_finiteGalois_rightInvariant₂`)
and has finitely many values, each in some \(R(L_x)\). The compositum
\(L\) of \(L_0\), \(L_1\) and the \(L_x\) satisfies all hypotheses, and the
1-cochain obtained there is locally constant because it is right invariant
under the open fixing subgroup of \(L\)
(`GaloisCohomology.Local.isLocallyConstant_of_rightInvariant`).

`Adelic.vanishesTwo_of_reps` applies `vanishesTwo_of_levels` to the
subgroups \(R(L)\) of classes of level \(L\), described in `ClassLevels`.
They increase with \(L\) (`Adelic.levelClass_inclusion`) and exhaust
`Classes U` (`Adelic.exists_levelClass_eq`). At a level \(L\supseteq L_0\),
`exists_coboundary_of_rep` applies to the given \(V\) and \(\Phi\), because
every value of the cocycle is a class of level \(L\) and so lies in the
image of \(\Phi\).

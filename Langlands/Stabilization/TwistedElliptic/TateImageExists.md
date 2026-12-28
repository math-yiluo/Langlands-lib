# Every cocharacter has a Tate–Nakayama image

Let $U$ be an anisotropic torus over a number field $F$.

`sum_galoisRepresentation_eq_zero`: for a finite Galois $L\subseteq\overline F$
splitting $U$, every cocharacter $x$ over $L$ has norm zero. The norm
$\sum_g gx$ is fixed by $\operatorname{Gal}(L/F)$. Its extension to
$\overline F$ (`cocharacterLattice.towerExtension`, equivariant by
`towerExtension_galois`) is therefore fixed by
$\operatorname{Gal}(\overline F/F)$, hence zero
(`AnisotropicTorusH2.cocharacter_eq_zero_of_fixed`). The extension is injective.

`exists_tateImage_of_cocharacter` proves that for every $\nu\in X_*(U_{\overline F})$ there is a class $c$
with `TateImage U ν c`. Take a finite Galois splitting field $L\subseteq\overline F$
(`exists_finiteGaloisSplittingField_inside`) and $x$ over $L$ extending to $\nu$.
Take a normalized cocycle representing `fundamentalClasses F L`
(`RelativeIdeleCocycle.cohomologyClass_surjective`) and idele lifts $b$. Then
$c$ is the class of `tateCocycle`, which is locally constant by
`isLocallyConstant_restrictNormal`.

`finite_quot`: the coinvariants `Quot U` are finite. The cocharacter lattice
over $\overline F$ is finitely generated (`IsSplitTorus.finite_cocharacterLattice`),
so its coinvariants are too. Every coinvariant class is killed by
$|\operatorname{Gal}(L/F)|$: writing $\nu$ as the extension of $x$,
$|\operatorname{Gal}(L/F)|\,[\nu]=\sum_g[g\nu]$ is the class of the extension of the norm
of $x$, which is $0$. A finitely generated torsion abelian group is finite
(`Module.finite_of_fg_torsion`).

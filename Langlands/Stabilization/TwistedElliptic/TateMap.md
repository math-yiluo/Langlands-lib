# The Tate–Nakayama map on cocharacters

Let $U$ be an anisotropic torus over a number field $F$.

**Witnesses at a level.** For a finite Galois intermediate field $L$ of
$\overline F/F$ splitting $U$, `tateImage_of_level` gives the `TateImage` witness
built from a norm-zero cocharacter $x$ over $L$, a normalized cocycle $a$
representing `fundamentalClasses F L`, and idele lifts $b$.
`tateCochain_add` shows the Tate cochain is multiplicative in $x$
(`ideleValue_add`). `lcClass_tateCocycle_eq` shows that if the norm-zero tensor
cocycles of $x$ and $x'$ differ by the coboundary $g\mapsto g v-v$, the two
classes agree: evaluating $v$ by `tensorValue` gives the cohomology.
`normZeroCochain_galois_sub` provides such a coboundary for $x'=kx$ with
$k\in\operatorname{Gal}(L/F)$. This is finite Tate–Nakayama
(`Endoscopy.LocalDuality.finiteTensor`): the class of the norm-zero cocycle
depends only on the coinvariant class of the lattice element, and $kx$ and $x$
have the same coinvariant class. The Tate class condition is `fundamentalTate`.

**The map.** `tateMap U hT hA ν` is the class with `TateImage U ν (tateMap …)`
(`exists_tateImage_of_cocharacter`). By `tateImage_unique`, `tateImage_iff` shows that
`TateImage U ν c` holds exactly when $c$ = `tateMap U hT hA ν`. `tateMap_add`
proves additivity, computed with one splitting field and one cocycle for both
cocharacters. `tateMap_galois` proves invariance under
$\operatorname{Gal}(\overline F/F)$: $\sigma\nu$ extends $\sigma|_L\cdot x$, and
`normZeroCochain_galois_sub` and `lcClass_tateCocycle_eq` apply.

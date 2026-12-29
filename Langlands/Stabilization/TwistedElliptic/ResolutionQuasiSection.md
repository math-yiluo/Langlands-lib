# A multiple of the identity through the resolution map

For a torus resolution in characteristic zero let $r:S=T_{\rm sc}\to T$
be its map of ambient maximal tori. `resolutionQuasiSection` proves that
some $g:T\to S$ has composite $g\circ r=[n]_S$ for $n>0$.

The simply connected cover of the derived group is finite, and the derived
subgroup inclusion is a closed immersion. The relation `r_spec` and
`isFinite_torusRestriction` imply that $r$ is finite. This is the finite-map
argument of `TorusResolution.cocharacterMap_r_injective` applied at a common
finite Galois splitting field $L/F$, obtained by taking the compositum of
two splitting fields. After base change to $L$, finiteness makes the map
$i:X_*(S_L)\to X_*(T_L)$ injective by
`cocharacterMapInt_injective_of_isFinite`.

`retract_finite` applies `AmbientBounds.exists_retraction` to this
equivariant map of lattices. It gives an equivariant additive map $p$ in
the reverse direction with $pi=n$ for some positive integer $n$.
`descend_retraction` forms its transpose $q$ by the perfect pairing of a
split torus, so that
\[
  \langle q\chi,y\rangle_T=\langle\chi,py\rangle_S.
\]
Galois invariance of both pairings gives equivariance of $q$.
`IsSplitTorus.existsUnique_hom_of_equivariant_characterMap` descends this
character pullback to $g$ over $F$. Pairing with each cocharacter $x$ of
$S_L$ gives $\langle q\chi,ix\rangle_T=n\langle\chi,x\rangle_S$.
Perfectness, determination of maps by characters, and injectivity of base
change yield $g\circ r=n\,\mathrm{id}_S$. Finally `comp_groupHom_zsmul`
evaluates this identity as an $n$-th power in the underlying group object.

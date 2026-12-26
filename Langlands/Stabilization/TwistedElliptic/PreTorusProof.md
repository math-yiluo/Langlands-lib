# Galois descent of a cocharacter sublattice of an anisotropic torus

`Langlands.Stabilization.TwistedElliptic.preTorus` proves `PreTorusStatement`
from [PreTorus](PreTorus.md). Let \(F\) be a number field, \(\bar F\) its
algebraic closure, \(\Gamma=\operatorname{Gal}(\bar F/F)\), and \(U\) an
anisotropic \(F\)-torus. Let \(Y\subseteq X_*(U_{\bar F})\) be a
\(\Gamma\)-stable sublattice; it may have smaller rank than
\(X_*(U_{\bar F})\) and need not be saturated. The theorem gives a
`LatticeTorus U Y`, that is, an \(F\)-torus \(A\) with a homomorphism
\(i:A\to U\) over \(F\) such that \(\nu\mapsto i_{\bar F}\circ\nu\) is
injective on \(X_*(A_{\bar F})\) with image \(Y\). Every such realization
is anisotropic, and two realizations are isomorphic over \(U\) by a unique
isomorphism. This is the torus Labesse attaches to the lattice of
pre-endoscopic coroots in *Stable twisted trace formula: elliptic terms*
(2004), §II.4.

The lemmas live in the namespace `LatticeTorus`. The anisotropy lemma
holds over any field. Existence and uniqueness use only that \(F\) is
perfect, so that \(\bar F\) is a separable closure of \(F\); number
fields are perfect. Composition below is written as composition of maps,
so \(j\circ p\) is the Lean composite `p ≫ j`.

## Faithfulness on geometric cocharacters

`hom_ext_geometric` shows that two homomorphisms \(f,g:A\to B\) out of an
\(F\)-torus agree if \(f_{\bar F}\circ x=g_{\bar F}\circ x\) for every
\(x\in X_*(A_{\bar F})\). The base change \(A_{\bar F}\) is split by
`AlgebraicFundamentalGroup.isSplitTorus_baseChange_of_isSepClosure`. Then
`IsSplitTorus.hom_ext_of_cocharacters_over_field` gives
\(f_{\bar F}=g_{\bar F}\). Base change along \(\operatorname{Spec}\bar F\to
\operatorname{Spec}F\) is faithful by
`GaloisCocharacterDescent.faithful_algebraPullback`, so \(f=g\).

For a realization \(P=(A,i)\), `cancel` shows that \(i\) can be cancelled
among homomorphisms \(f,g:B\to A\) out of a torus. If
\(i\circ f=i\circ g\), then for each \(x\in X_*(B_{\bar F})\) the
cocharacters \(f_{\bar F}\circ x\) and \(g_{\bar F}\circ x\) of \(A\) have
the same image under \(i_{\bar F}\). Injectivity of \(P\) on cocharacters
makes them equal. Then `hom_ext_geometric` gives \(f=g\).

## The lattice of a realization

`toLattice` sends \(x\in X_*(A_{\bar F})\) to \(i_{\bar F}\circ x\in Y\). It
is additive because composition in the preadditive category of commutative
group schemes is additive. `toLattice_bijective` restates the two conditions
of a realization, and `latticeEquiv` is the resulting additive isomorphism
\(X_*(A_{\bar F})\simeq Y\). It is \(\Gamma\)-equivariant by
`latticeEquiv_galois`. This is
`Endoscopy.Rigid.latticeMap_torusAction`: the map on cocharacter lattices
induced by an \(F\)-morphism commutes with the Galois actions.

## Uniqueness

Let \(P=(A,i)\) and \(Q=(B,j)\) be realizations. `exists_hom` forms the
equivariant isomorphism
\(l=\mathrm{latticeEquiv}_Q^{-1}\circ\mathrm{latticeEquiv}_P\) from
\(X_*(A_{\bar F})\) to \(X_*(B_{\bar F})\). It is characterized by
\(j_{\bar F}\circ l(x)=i_{\bar F}\circ x\). Then
`Endoscopy.Rigid.exists_hom_of_latticeMap` realizes \(l\) by a homomorphism
\(p:A\to B\) over \(F\). For every \(x\),
\[
  (j\circ p)_{\bar F}\circ x=j_{\bar F}\circ l(x)=i_{\bar F}\circ x,
\]
so \(j\circ p=i\) by `hom_ext_geometric`.

`existsUnique_iso` applies this in both directions, giving \(p:A\to B\) with
\(j\circ p=i\) and \(q:B\to A\) with \(i\circ q=j\). Then
\(i\circ q\circ p=i\) and \(j\circ p\circ q=j\), so `cancel` for \(P\)
and for \(Q\) gives \(q\circ p=\mathrm{id}_A\) and
\(p\circ q=\mathrm{id}_B\). If \(e:A\simeq B\) is an isomorphism with
\(j\circ e=i=j\circ p\), then `cancel` for \(Q\) gives \(e=p\).

## Anisotropy

`isAnisotropic` uses the criterion `isAnisotropic_of_cocharacter_eq_zero`: a
commutative group scheme with no nonzero homomorphism
\(\mathbb G_m\to A\) over \(F\) has split rank zero. Let
\(\nu:\mathbb G_m\to A\) be such a homomorphism. The torus \(U\) is affine
by `SplittingAssembly.isAffine_of_isTorus`, so
`IsAnisotropic.cocharacter_eq_zero` gives \(i\circ\nu=0\). The base change
of cocharacters `cocharacterLattice.baseChange` is additive and compatible
with composition, so the geometric cocharacter \(\nu_{\bar F}\) satisfies
\(i_{\bar F}\circ\nu_{\bar F}=(i\circ\nu)_{\bar F}=0\). Injectivity of the
realization gives \(\nu_{\bar F}=0\). Then \(\nu=0\) by
`cocharacterLattice.algebraBaseChange_injective`. This argument does not
use that \(F\) is a number field.

## Existence

`subAction` restricts the Galois action `latticeAction U` to \(Y\)
(`Representation.subrepresentation`), and `subAction_apply` computes it in
the ambient lattice. `isOpen_ker_subAction` shows that its kernel is open.
By `torusLatticeGaloisContinuity` there is a finite extension
\(L\subseteq\bar F\) of \(F\) such that every \(\sigma\) fixing \(L\) acts
trivially on \(X_*(U_{\bar F})\), hence on \(Y\). The fixing subgroup of
\(L\) is open, and it lies in the kernel.

`free_finite` shows that \(Y\) is free of finite rank. The lattice
\(X_*(U_{\bar F})\) is free of finite rank by
`IsSplitTorus.free_finite_cocharacterLattice`. A submodule of a free
finite \(\mathbb Z\)-module is free (`Submodule.basisOfPid`) and finitely
generated, since \(\mathbb Z\) is Noetherian.

`nonempty` then applies `torusGaloisCocharacterRealization` to \(M=Y\) with
the restricted action and the inclusion \(y:Y\to X_*(U_{\bar F})\), which is
equivariant by `subAction_apply`. This gives an \(F\)-torus \(S\), a
homomorphism \(f:S\to U\) and an equivariant isomorphism
\(e:Y\simeq X_*(S_{\bar F})\) with \(f_{\bar F}\circ e(m)=m\) for all
\(m\in Y\). Every cocharacter of \(S_{\bar F}\) has the form \(e(m)\).
Hence \(x\mapsto f_{\bar F}\circ x\) is injective, and its image is exactly
\(Y\). So \((S,f)\) is a `LatticeTorus U Y`.

`preTorus` combines `nonempty`, `isAnisotropic` and `existsUnique_iso`.

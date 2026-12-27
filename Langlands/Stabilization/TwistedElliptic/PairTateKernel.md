# Source representatives in the kernel

For a morphism of tori \(f:S\to T\) over a number field, assume a
`LatticePresentation` of its geometric cocharacter cokernel. At a finite
Galois splitting level \(E\), `AtLevel.sourceClass` is the adelic Tate
class of \((s,0)\) for an invariant cocharacter \(s\) in the kernel of
\(f_*\). Use a cocycle representing the arithmetic fundamental class
at this level.

`LatticePresentation.toTorsion_eq_one_iff` says that an adelic pair class has trivial image under
`toTorsion` precisely when it is such a source class at some splitting
level above a prescribed finite Galois level. This works for any lower
bound. If \(f_*\) is injective on geometric cocharacters,
`toTorsion_injective` follows because extension from a splitting level
is injective and the zero pair gives the identity.

## Proof

Use `exists_total` from `PairTateGlobal` to represent the class by
\((s,x)\). The coordinate of \(x\) vanishes if and only if
\([x]=[f_*u]\) in the finite coinvariants for some source cocharacter
\(u\). Indeed, `Weighted.GeometricLie.coinvariants_map_eq_zero_iff`
lifts the geometric coinvariant to the kernel of the presentation
projection. Integral exactness lifts it further to a source cocharacter.
The splitting isomorphisms and `geomCoinv` carry this equality back to
\(E\). The converse follows from `value_post`.

The norm factors through coinvariants by `Representation.norm_comp_self`.
Consequently \(Nx=Nf_*u\), so \(s-Nu\) is invariant and killed by
\(f_*\). The pair \((Nu,x)\) gives the identity by `total_relation`.
The addition law therefore identifies the original class with that of
\((s-Nu,0)\). Conversely the coordinate formula `toTorsion_total`
vanishes on every source class.

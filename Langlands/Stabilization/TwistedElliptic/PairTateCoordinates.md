# The torsion coordinate of an admissible pair

For a morphism \(f:S\to T\) of commutative group schemes over a number
field \(F\), `LatticePresentation f ρ` specifies an exact sequence of
absolute Galois modules
\[
 X_*(S)\xrightarrow{f_*}X_*(T)\xrightarrow{q} M\to 0
\]
with action \(ρ\) on \(M\). The cocharacters here are geometric. The
projection is integral and equivariant. Injectivity of \(f_*\) is not
required. This is an input for constructing the vertical maps in
`RelativeCentre.DegreeOneSquare` for pairs of tori.

Let \(E/F\) be a finite Galois splitting level for \(T\). Write \(j\)
for extension to the algebraic closure. `AtLevel.geomCoinv` identifies
all cocharacter coinvariants at the level with geometric coinvariants by
`coinvariantsTransport`, using surjectivity of Galois restriction and
bijectivity of lattice extension. `value` sends a target cocharacter
\(x\) at this level to \([q(jx)]\) in \(M_\Gamma\).

For an admissible pair \((s,x)\) one has \(Nx=f_*s\). In coinvariants
\([Nx]=[E:F][x]\) since all Galois translates have the same class.
The image of \(f_*s\) vanishes by compatibility of extension with
postcomposition and exactness. Hence `coordinate` takes values in the
torsion subgroup of \(M_\Gamma\). It kills the relations from
`PairTateRelations`, since those require \([x]=[f_*u]\) at this level.

If both tori split over \(E\) and \(L\) is a larger splitting level,
`exists_inflated` produces a pair at \(L\) with the same adelic class
and the same coordinate for any arithmetic fundamental cocycles at the
two levels. This uses `total_inflate` for the adelic class. Only the
source cocharacter acquires a degree factor. The target cocharacter
extends unchanged, so transitivity of extension gives the coordinate
identity.

# Global torsion coordinate for a pair of tori

Let \(S,T\) be tori over a number field \(F\), with \(f:S\to T\) and a
`LatticePresentation` of the cocharacter cokernel \(M\) with projection
\(q:X_*(T)\to M\). `LatticePresentation.toTorsion` constructs the
homomorphism
\[
 (\mathrm{pair}\ f).H^0 \longrightarrow (M_\Gamma)_{\mathrm{tors}} .
\]
The complex on the left has adelic class coefficients for \(S,T\) in
degrees \(-2,-1\). By `toTorsion_total`, the image of the Tate class of
an admissible pair \((s,x)\) at a finite Galois splitting level is
\([q(jx)]\), where \(j\) extends cocharacters to the algebraic closure.
This holds for every cocycle representing the arithmetic fundamental
class at that level.

## Construction

This descends the finite coordinate of `PairTateCoordinates` using
`PairTateExact`. The relation `Represents` requires a common representative
of the adelic class and the coordinate at every sufficiently large
splitting level, for every arithmetic cocycle there. `exists_total` uses
`compare_exhaust` to find one representative above any prescribed level.
By `exists_inflated`, that representative gives a coordinate satisfying
the relation, since enlarging the field preserves both values.

For uniqueness, choose a common splitting level above the two bounds and
use the same arithmetic cocycle. By `compare_injective`, representatives
of the same adelic class are equal modulo the lattice relations.
`coordinate_relation` then identifies their coordinates. Products of
representatives work at every level above both bounds, so the unique
coordinate is multiplicative. Applying uniqueness to a given admissible
pair proves the stated formula.

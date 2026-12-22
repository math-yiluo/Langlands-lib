# Proof of the comparison of centralizer indices

The theorem `stableIndexCount` proves `StableIndexStatement` from
`StableIndex`. This is Labesse, *Stable twisted trace formula: elliptic
terms* (2004), Corollary III.1.3 and its proof. The argument there runs
through the exact sequence of pointed sets for \(I\subset C\). The Lean
proof builds the connecting map and its fibres directly on representatives.

Notation is as in `StableIndex`: \(F\) has characteristic zero,
\(\Gamma=\operatorname{Gal}(\bar F/F)\), \(C=G_p\) is the full centralizer
`(full hG θ p).group`, and \(I=I_p\) is the stable centralizer `stable hG θ p`
with inclusion `stableι` into \(G\). Geometric points are `Geom`, with the
Galois action of `GaloisPoint`. Inside \(G(\bar F)\), the subgroups
\(I(\bar F)\) and \(C(\bar F)\) are `geomStable` and `geomFull`. The
boundary of \(x\) is \(x\sigma(x)^{-1}\).

## Auxiliary facts

- `geometricPoint` is multiplicative, fixed by \(\Gamma\), natural for
  homomorphisms (`geometricPoint_map`) and injective. A \(\Gamma\)-fixed
  geometric point of an affine group is the extension of a rational point
  (`exists_geometricPoint`). This is Galois descent,
  `GaloisPoint.mem_range_extend_iff_algebraic`.
- `mem_geomFull_iff` restates membership in \(C(\bar F)\) as
  `endpoint θ p x = geometricPoint p`. Hence a rational point lies in
  \(C(\bar F)\) exactly when it lies in the twisted centralizer
  `(rationalTwist θ).centralizer p` (`geometricPoint_mem_geomFull_iff`).
- The maps `stableι` and `(full hG θ p).hom` are closed immersions, so
  they are injective on geometric points (`stable_injective`,
  `full_injective`). The map `stableι` factors as `intoFull` followed by
  `(full hG θ p).hom` (`onPoints_stableι`).
- A rational point whose geometric point lies in \(I(\bar F)\) lies in
  `stablePoints` (`mem_stablePoints_of_geometricPoint`). Its preimage in
  \(I(\bar F)\) is \(\Gamma\)-fixed by injectivity, and it descends because
  \(I\) is affine.
- `geomStable_transport` and `geomFull_transport` read the last part of
  `StableConjugacyStatement`, proved by `stableConjugacy`, on geometric
  points. A stable transporter \(x\) from \(p\) to \(q\) satisfies
  \(t\in I_q(\bar F)\iff xtx^{-1}\in I_p(\bar F)\), and likewise for the
  full centralizers. A representative in \(C(\bar F)\) of a fixed coset is
  a stable transporter from \(p\) to \(p\), so it normalizes
  \(I(\bar F)\).

## The connecting map

For a stable transporter \(x\), each boundary \(x\sigma(x)^{-1}\) has a
unique preimage in \(I(\bar F)\) (`pullValue`). These preimages form the
cocycle `pull`. The cocycle identity follows from the one for boundaries
(`boundary_cocycle`) by injectivity. Local constancy comes from
`smul_locallyConstant`: the Galois orbit of a geometric point of a smooth
affine group is locally constant, because the stabilizer contains the
fixing group of a finite extension (`IdentityComponent.exists_finite_fixing_algHoms`).
Two representatives \(x\) and \(y=bx\) with \(b\in I(\bar F)\) give
cohomologous cocycles, with change of cochain \(b^{-1}\) (`pull_sound`).
If \(x=w\) lies in \(C(\bar F)\), the image of `pull` in \(C\) is the
coboundary of \(w\). So its class lies in the kernel (`pull_kernel`).

`connecting` takes a fixed component to the class of `pull` at a chosen
representative `rep` in \(C(\bar F)\). By `pull_sound`, every
representative gives the same class (`connecting_val`), which is
`IsBoundary`. For surjectivity, a class \([z]\) in the kernel satisfies
\(z_\sigma=a\sigma(a)^{-1}\) in \(C(\bar F)\) for some \(a\). The image
\(x\) of \(a\) in \(G(\bar F)\) is then a stable transporter in
\(C(\bar F)\), and its cocycle is \(z\) (`connecting_surjective`).

## The fibres

Fix a component \(c_0\) with representative \(x_0\). Right translation
\(g\mapsto I(\bar F)\,x_0g\) by \(g\in C(F)\) preserves the boundary, since
\(g\) is rational. So it lands in the fibre of \(c_0\) (`shift`,
`connecting_shift`). Because \(x_0\) normalizes \(I(\bar F)\), two
translates agree exactly when \(g'g^{-1}\) lies in \(I(\bar F)\cap G(F)=I(F)\)
(`shift_eq_iff`). Hence `fibreMap` is well defined and injective on
\(I(F)\backslash C(F)\).

For surjectivity, let \(c\) have representative \(x\) with the same
class. Then \(x\sigma(x)^{-1}=b^{-1}x_0\sigma(x_0)^{-1}\sigma(b)\) for
some \(b\in I(\bar F)\). The element \(x_0^{-1}bx\in C(\bar F)\) is
\(\Gamma\)-fixed, so it is a rational point \(g\) of the centralizer. Then
\(x_0g=bx\) represents \(c\) (`fibreMap_surjective`). This gives
`fibre_equiv`.

## Finiteness

`componentHom` sends a geometric point of a smooth affine group \(H\) to
the class of the corresponding rational point of \(H_{\bar F}\)
(`baseChangeCoeffEquiv`) in the finite group
`RationalComponentQuotient`. If this class is trivial, the point lies in
\((H^\circ)(\bar F)\) (`componentHom_eq_one`). The proof uses
`IdentityComponent.baseChangeIso`: the identity component commutes with
extension of the field.

For \(H=C\), the inclusion `neutral_le_stable` (\(C^\circ\subset I\)) puts
the kernel inside `fullStable`. This is the preimage of \(I(\bar F)\) in
\(C(\bar F)\), which therefore has finite index. A fixed component is
determined by the coset modulo `fullStable` of a preimage of its
representative, so `FixedComponents` is finite
(`finite_fixedComponents`).

## Assembling the statement

The coset of \(1\) shows that `FixedComponents` is nonempty. The kernel is
finite and nonempty as the image of `connecting`. Partitioning
`FixedComponents` into fibres (`Equiv.sigmaFiberEquiv`) and replacing each
fibre by `RationalComponents` gives \(\widetilde\iota=\iota\,j\).

For stable invariance, let \(x\) be a stable transporter from \(p\) to
\(q\). Conjugation \(y\mapsto xyx^{-1}\) maps fixed components at \(q\) to
fixed components at \(p\) (`conjMap`). With \(a=x\sigma(x)^{-1}\) and
\(b=y\sigma(y)^{-1}\), the boundary of \(xyx^{-1}\) is
\[
  \bigl(x\,y\,(x^{-1}a^{-1}x)\,y^{-1}x^{-1}\bigr)\,(x b x^{-1})\,a .
\]
Each factor lies in \(I_p(\bar F)\) by transport along \(x\) and along
\(y\); the latter is a stable transporter from \(q\) to itself
(`conj_transporter`). Conjugation by \(x^{-1}\), a stable transporter from
\(q\) to \(p\) (`reverse_endpoint`, `reverse_transporter`), is inverse to
it (`conjEquiv`). So the two counts agree.

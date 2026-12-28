# Realizing the conjugate maps in the composition formula

Use the notation of `CorrectionPoints`, with addition for products of
maps to commutative groups. After base change to the algebraic closure,
define the following morphisms of tori.

| Lean name | Morphism |
| --- | --- |
| `twistT` | \(t_\sigma=t+r'(f' Z_\sigma+V_\sigma v)\) |
| `twistC` | \(c_\sigma=c+v'r' V_\sigma\) |
| `twistV` | \(V_{\sigma,\tau}=f' W_{\sigma,\tau}+V_{\sigma\tau}-V_\sigma\) |

The first two equations in `CorrectionPoints` for the ambient and
quotient tori show that \(t_\sigma(\sigma x)=\sigma t(x)\) and
\(c_\sigma(\sigma z)=\sigma c(z)\). The second correction axiom gives
\(V_{\sigma,\tau}(\sigma\tau z)=\sigma V_\tau(\tau z)\).
These formulas express the Galois conjugates needed for composition
in terms of the given morphisms. Their local constancy follows by
combining local constancy of \(Z,V,W\) with continuity of multiplication
and the projections on the Galois group.

The evaluation lemmas for `atGeom` and `atWide` used here and in
`CorrectionClasses` follow from functoriality of the base change
equivalences and the pointwise product and division of homomorphisms.

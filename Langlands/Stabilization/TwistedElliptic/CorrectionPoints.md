# Galois identities on the covering and quotient tori

Fix an alignment from a resolution \(R\) to a resolution \(S\) with
torus maps \(t,a,b,c\) and a correction \(Z,V,W\). Write \(r,f,v\)
for the structural maps of \(R\), and use primes for those of \(S\).
Use additive notation on geometric points of tori.

`Alignment.Correction.actT` rewrites the discrepancy axiom as
\[
 \sigma t(x)=t(\sigma x)+r'\big(f'Z_\sigma(\sigma x)
                      +V_\sigma(\sigma v(x))\big).
\]
Applying this at \(r(y)\) and using the alignment square shows that
\[
 \sigma b(y)=b(\sigma y)+f'Z_\sigma(r(\sigma y))
                       +V_\sigma(\sigma v(r(y)))
\]
after applying \(r'\). The kernel of \(r'\) has bounded exponent \(n>0\).
Indeed the image of a kernel point in the simply connected cover lies
in the kernel of the central isogeny, by the resolution square `r_spec`
and injectivity of the derived subgroup inclusion. The covering torus
embeds in that cover. `pow_eq_one_of_r_eq_one` therefore obtains the
bound from `IsCentralIsogeny.exists_pow_eq_one_kernel`.

`geom_divisible` uses splitting over the algebraic closure and
`DiagramRegularWeylProof.rationalPoints_divisible` to divide \(y\) by
\(n\). Applying the equality modulo the kernel to the resulting point
and multiplying by \(n\) proves the displayed equality, `actB`.

Finally `actC` lifts a quotient point \(z\) to \(x\) using
`TorusResolution.geometricExact` and applies \(v'\) to the first
identity. The complex relation \(v'r'f'=0\) gives
\[
 \sigma c(z)=c(\sigma z)+v'r' V_\sigma(\sigma z).
\]

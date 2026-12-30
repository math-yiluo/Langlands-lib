# A finite level for simultaneous norm calculations

`Adelic.exists_norm_level` supplies the finite extension used to compare
adelic norms for two tori \(T,U\) over a number field \(F\). Its input
consists of a geometric isomorphism \(c:T_{\bar F}\simeq U_{\bar F}\),
a locally constant function \(v\) on \(\Gamma_F\), and a locally
constant function \(w\) on \(\Gamma_F^2\). In `InnerContinuityProof`
the functions are the two correction terms on the last torus.

The proof takes the compositum of four finite Galois extensions inside
\(\bar F\). The first contains a field of definition of the local
isomorphism furnished by `Descent.FiniteStage.isoModel`. The next two
split the tori. For the last one, apply
`exists_finiteGalois_rightInvariant₂` to
\((\rho,\sigma)\mapsto(v(\sigma),w(\rho,\sigma))\). Consequently,
if \(\sigma,\tau\) have the same restriction to the compositum \(L\),
then \(v(\sigma)=v(\tau)\) and \(w(\rho,\sigma)=w(\rho,\tau)\)
for every \(\rho\). Uniformity in \(\rho\) will allow the same permutation
of norm factors to work in both correction identities.

Refining the local isomorphism to \(L\) gives an isomorphism \(d\)
over \(L\). The proof also compares its actual values on points with
those of \(c\). The inclusion \(L\to\bar F\) tensored with the identity
of \(\mathbb A_F\) gives a morphism between the two affine test schemes
over \(F\). The square with their structure maps to the field spectra
commutes by composition of the algebra maps (`test_comp`).
Naturality of the local isomorphism along this morphism and recovery
after refinement show that applying \(d\) before extending the point
gives the same result as applying `atWide c.hom` afterwards
(`recover_points`).

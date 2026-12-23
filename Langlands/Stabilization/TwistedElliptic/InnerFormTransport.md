# Transport of twisted spaces along a twisted inner form

This module proves the second half of
`Langlands.Stabilization.TwistedElliptic.TwistedInnerFormStatement`
(module `Langlands.Stabilization.TwistedElliptic.InnerForm`): the clause
about every `L : QuasiSplitChart F` and every `D : TwistedInnerForm θ L`.
This is the content of Labesse, *Stable twisted trace formula: elliptic
terms* (2004), §III.2, Lemma III.2.2, for the rational chart
\(G\theta\). The module adds no definitions and no axioms.

The main theorem is

```
theorem twistedInnerForm_forall [CharZero F] (hG : IsConnectedReductive G)
    (θ : G ≅ G) (L : QuasiSplitChart F) (D : TwistedInnerForm θ L) :
    Function.Bijective D.phi ∧ (left equivariance) ∧ (right equivariance) ∧
      ∀ p x, (∃ r : rationalPoints G, geometricPoint r = p) ↔
        D.Descent (D.translate x p) (D.translatedCochain x)
```

whose four conjuncts are literally those of the target statement.

## Helper lemmas (namespace `InnerFormTransport`)

Write \(\psi\) for `geomIso D.groupIso`, \(r\) for `D.origin`,
\(\theta^*\) for `geomAut L.twist`, so that `D.phi p` is
\(\psi(p)\,r\).

- `geomIso_trans`: `geomIso (e ≪≫ f) = geomIso f ∘ geomIso e`, since
  `geomIso` is conjugation of `rationalPoints.mapEquiv` by `geomEquiv`.
- `geomIso_innerIso`: the inner automorphism `innerIso` of the base change at
  the point corresponding to \(r\) acts on coefficient points as
  \(g\mapsto r g r^{-1}\). The proof uses `comp_innerIso_hom` and identifies
  the constant point at the terminal test object with the point itself.
- `geomAut_apply`, `smul_geomAut`: `geomAut θ` is the target-side point map
  `affinePointsTarget θ.hom` (by `GaloisPointComparison.baseChangeCoeffEquiv_map`),
  so it commutes with the Galois action by the naturality
  `affinePointsTarget_naturality`.
- `commute_of_isCentralPoint`: a point of the scheme centre commutes with
  every geometric point (evaluate the centre condition at the identity test
  morphism).
- `exists_geometricPoint_iff`: for connected reductive `G` over a field of
  characteristic zero, a geometric point is the image of a rational point
  iff it is fixed by every \(\sigma\in\operatorname{Gal}(\bar F/F)\). The
  forward direction is `GaloisPoint.conjugate_extend`; the converse is
  `GaloisPoint.mem_range_extend_iff_algebraic` followed by the comparison
  `GaloisPointComparison.rationalCoeffEquiv`.

## Lemmas on a twisted inner form (namespace `TwistedInnerForm`)

- `compatible_apply`: applying `geomIso` to both sides of `D.compatible`
  (with `geomIso_trans` and `geomIso_innerIso`) gives
  \(\psi(\theta g)=r\,\theta^*(\psi g)\,r^{-1}\).
- `phi_injective`: \(\psi\) is injective and right multiplication by \(r\)
  cancels.
- `descent_step`: for every \(\sigma\), \(p\) and \(x\), the descent
  equation at \(\sigma\) for `D.translate x p` \(=x\,\phi(p)\,\theta^*(x)^{-1}\)
  and the cochain \(a_\sigma=x\,u_\sigma\,\sigma(x)^{-1}\) holds iff
  \(\phi(\sigma p)=\phi(p)\). From `D.space_descent` one gets
  \(\sigma\phi(p)=u_\sigma^{-1}z_\sigma\,\phi(\sigma p)\,\theta^*(u_\sigma)\).
  After expanding the conjugation of `TwistedSpace.ofAut` (with
  `smul_geomAut` to move \(\sigma\) through \(\theta^*\)), both sides of the
  descent equation reduce to a common left factor
  \(z_\sigma\,\sigma(x)\,u_\sigma^{-1}\) and a common right factor
  \(\theta^*(u_\sigma)\,\theta^*(\sigma x)^{-1}\) around \(\phi(\sigma p)\),
  resp. \(\phi(p)\). The private lemma `descent_algebra` carries out this
  cancellation in an arbitrary group, using only that \(z_\sigma\) is
  central (`commute_of_isCentralPoint` applied to `D.z_central`).

## Proof of `twistedInnerForm_forall`

1. Bijectivity: injectivity is `phi_injective`; a preimage of \(q\) is
   \(\psi^{-1}(q r^{-1})\).
2. Left equivariance: \(\psi(gp)\,r=\psi(g)\,(\psi(p)\,r)\) because \(\psi\)
   is multiplicative.
3. Right equivariance: \(\psi(p\,\theta g)\,r=\psi(p)\,r\,\theta^*(\psi g)\)
   by multiplicativity and `compatible_apply`.
4. Rationality criterion: by `exists_geometricPoint_iff`, \(p\) is rational iff
   \(\sigma p=p\) for all \(\sigma\); by injectivity of `D.phi` this is
   \(\phi(\sigma p)=\phi(p)\) for all \(\sigma\), which is the descent
   condition by `descent_step`.

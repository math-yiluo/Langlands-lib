# Vanishing in degree two and naturality of the normalized adelic Tate map

This module proves `PreCharacterStatement` of `PreCharacter` as the theorem
`preCharacter`. The statement concerns anisotropic tori over a number field
\(F\). It asks that the adelic classes have vanishing second continuous
cohomology. It also asks that, for a homomorphism \(f:U\to V\) of
anisotropic tori, the graph `TateImage U` of the normalized adelic Tate map
be carried to `TateImage V` by composing geometric cocharacters with \(f\)
and pushing classes forward along `classMap f`. These are the vanishing and
naturality inputs to Labesse, *Stable twisted trace formula: elliptic terms*
(2004), §IV.3.

## Main results

- `Adelic.tateImage_witness_enlarge`: a witness of `TateImage U ν c` at a
  finite Galois splitting field \(E\) of \(U\) gives a witness at every
  finite Galois extension \(E'\supseteq E\) of \(F\) inside \(\bar F\).
- `preCharacter : PreCharacterStatement`.

## Proof

**Locally constant translation.** For an adelic class \(m\) of a torus \(U\),
[`AdelicCoefficient.isLocallyConstant_classes`](AdelicCoefficientProof.md)
gives local constancy of \(\sigma\mapsto\sigma\cdot m\). The action here is
`Adelic.classAction U`. One can see the open stabilizer at a finite Galois
level \(L\) representing \(m\). By `exists_levelClass_eq` and
`classAction_levelClass_of_mem` in [ClassLevels](ClassLevels.md),
\(\mathrm{Gal}(\bar F/L)\) fixes the class.

**Enlarging a witness.** A witness at \(E\) consists of a norm-zero
cocharacter \(x\) of \(U_E\) extending to \(\nu\), a representative \(a\) of
the fundamental class of \(E/F\) with idele lifts \(b\), and a locally
constant cocycle \(z\) of class \(c\) with
\(z(\sigma)=\mathrm{tateCochain}\,U\,E\,x\,b\,(\sigma|_E)\). At \(E'\), choose
a representative \(a'\) of the fundamental class of \(E'/F\)
(`RelativeIdeleCocycle.cohomologyClass_surjective`) and idele lifts \(b'\).
`tateCochainEnlarge` (module `TateCochainEnlargeProof`) gives an adelic class
\(m\) with

\[
\mathrm{tateCochain}\,U\,E'\,x'\,b'\,(\sigma|_{E'})
 = m^{-1}\,\mathrm{tateCochain}\,U\,E\,x\,b\,(\sigma|_E)\,\sigma\cdot m,
\]

where \(x'\) is the extension of \(x\) to \(E'\)
(`cocharacterLattice.towerExtension`). The new cocycle is
\(z'(\sigma)=m^{-1}z(\sigma)\,\sigma\cdot m\). It is a cocycle by a direct
computation, it is locally constant by the previous paragraph, and it is
cohomologous to \(z\), so it also represents \(c\). The four conditions hold:

- \(x'\) extends to \(\nu\), since extension along \(E\subseteq E'\subseteq\bar F\)
  is extension along \(E\subseteq\bar F\)
  (`Endoscopy.Cover.towerExtension_towerExtension`);
- \(x'\) has norm zero. The Galois action on \(x'\) factors through
  restriction to \(E\) (`cocharacterLattice.towerExtension_galois`), and the
  fibres of the surjection \(\mathrm{Gal}(E'/F)\to\mathrm{Gal}(E/F)\) all
  have the same size (`Tate.NormZeroInflation.sum_comp_fibre`). So the norm
  of \(x'\) is the extension of a multiple of the norm of \(x\), which is
  zero;
- \(z'\) represents \(c\), as just shown;
- the values of \(z'\) are the Tate cochain of \(x'\) and \(b'\), by the
  displayed identity.

**The theorem.** The vanishing clause is `Adelic.vanishesTwo_classes` of the
module `LevelTensor`. For naturality, let \(E\) be the field of a witness
of `TateImage U ν c`. Choose a finite Galois level \(L_0\) such that \(V\)
splits over every finite Galois \(L\supseteq L_0\)
(`exists_finiteGalois_isSplitTorus`). Let \(L\) be the compositum of \(L_0\)
and the image of \(E\) in \(\bar F\). This image is Galois over \(F\) and
finite dimensional, being isomorphic to \(E\)
(`AlgEquiv.ofInjectiveField`). Embed \(E\) in \(L\) compatibly with
\(\bar F\). Then `Adelic.tateImage_witness_enlarge` moves the witness to
\(L\), over which both \(U\) and \(V\) split. Finally
`Adelic.tateImage_map_of_isSplitTorus` (module `TateImageMap`) pushes it
forward along \(f\). The result is a witness of
`TateImage V (ν ≫ geomTorusMap f) (mapContinuousH1Hom (classMap f) _ c)`.

# Naturality of the arithmetic Tate–Nakayama isomorphism

For a torus \(T\) over a number field \(F\), `TorusClass.tate` is an
isomorphism

\[
  (X_*(T)_\Gamma)_{\mathrm{tors}}
     \longrightarrow H^1(F,T(\overline{\mathbb A})/T(\overline F)).
\]

The source is written multiplicatively. Here \(\Gamma\) is the absolute
Galois group and \(\overline{\mathbb A}=\overline F\otimes_F\mathbb A_F\).
This is the cocharacter form of the torus isomorphism in Kottwitz,
*Stable trace formula, elliptic singular terms* (1986), §2, (2.1.1),
pp. 373–374. The normalization uses `arithmeticClasses` as in
`Elliptic.AdelicTorusDuality`. The theorem `tate_natural` proves
compatibility with the first arrow in `TorusClassSequence`. For any
homomorphism \(f:S\to T\) of tori,

\[
  f_*\bigl(\operatorname{tate}_S(x)\bigr)
   = \operatorname{tate}_T\bigl(X_*(f)_\Gamma(x)\bigr).
\]

## Proof

Use `GlobalTateNakayama.geometricDuality` at a chosen finite Galois
splitting level. Its injectivity follows from `geometricDuality_injective`.
For surjectivity, `exists_level_levelClass` represents a given class
at some splitting level. Invert the finite-level isomorphism
`levelClassMap` there. The comparison `geometricDuality_eq_level`
identifies the resulting value with the value at the chosen level.
The formula `tate_at` makes this independence explicit.

For naturality, take a common finite Galois splitting field. Represent
the source torsion class by a cocharacter of norm zero. Postcomposition
commutes with the Galois action, so it preserves the norm-zero condition.
The lemma `towerExtension_comp` of `TorusShaLattice` compares the two
geometric cocharacters after extension to the algebraic closure.

Use `levelDuality_witness` twice with the same fundamental cocycle and
the same idèle lifts. In the resulting products the individual factors
match by `TorusShaGaloisNatural.adelicEvaluation_comp`. This proves
equality of the inflated cocycles after applying the coefficient map.
Passing to classes and using `tate_at` proves the formula.

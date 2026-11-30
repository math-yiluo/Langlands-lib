# Absolute Galois conjugation on continuous local Weil classes

The module `Langlands.VirtualRepresentation.Weil.GaloisConjugationExact`
shows that conjugation by an element of the absolute Galois group acts
trivially on continuous representations of the local Weil group of a p-adic
field up to isomorphism, and therefore acts trivially on their exact
Grothendieck group.

## Results

Let `F : PadicField.{u} p` and `κ : Field.absoluteGaloisGroup F.Carrier`.
The automorphism `galoisConjugationWeil F κ` of `localWeilGroup F` is defined
in `Langlands.Weil.Local.IntermediateWeil`. It sends \((g, n)\) to
\((\kappa g \kappa^{-1}, n)\), so its projection to the absolute Galois group
is conjugation by \(\kappa\) (`localProjection_galoisConjugationWeil`) and it
preserves `localDegree F` (`localDegree_galoisConjugationWeil`).

- `Langlands.Weil.Local.restrict_galoisConjugationWeil_isIsomorphic`: for every
  `A : LocalWeilRepresentation.{u, uW} F` with `A.IsContinuous`, the
  restriction of `A` along `galoisConjugationWeil F κ` is
  `FiniteRepresentation.IsIsomorphic` to `A`.
- `Langlands.VirtualRepresentation.ExactGrothendieckGroup.continuousRestrict_galoisConjugationWeil`:
  `continuousRestrict (galoisConjugationWeil F κ)` is `LinearMap.id` on the
  exact Grothendieck group of continuous finite-dimensional complex
  representations of `localWeilGroup F` with carriers in universe `uW`.

The universes `u` and `uW` are independent. Continuity of `A` is needed
because the proof uses the decomposition of continuous representations.
No irreducibility or semisimplicity is assumed, and the carrier may be zero.

## Proof

The private lemma `exists_weil_of_equal_galoisAction` takes a continuous
representation \(\gamma\) of the absolute Galois group on the carrier of `A`
and finds a Weil element \(a\) with
\(\gamma(\mathrm{proj}\,a) = \gamma(\kappa)\). The absolute Galois group is
nonarchimedean (`LocalClassField.absoluteGaloisNonarchimedean`), so
`open_kernel_of_continuous_nonarchimedean_representation` makes
\(\ker\gamma\) open. The set of \(g\) with \(g\kappa^{-1}\in\ker\gamma\) is then
open and contains \(\kappa\). It meets the image of the Weil group by
`localProjection_denseRange`.

For `restrict_galoisConjugationWeil_isIsomorphic`:

1. `localWeilUnramifiedCorrectionFor F A hA` supplies representations
   \(\tau\) and \(\sigma\) of the Weil group on the carrier of `A`. Here
   \(\tau\) is continuous and trivial on `localInertia F`,
   \(\sigma(g) = A(g)\,\tau(g)\) for all \(g\), and \(\sigma\) has local
   Galois type. Galois type gives a continuous \(\gamma\) of the absolute
   Galois group with \(\gamma \circ \mathrm{proj} = \sigma\). The commuting
   clause of the correction is not used.
2. For every absolute Galois element \(d\) and Weil element \(w\), the
   element \(c_d(w)\,w^{-1}\) has degree one. Here \(c_d\) is
   `galoisConjugationWeil F d`. So the element lies in `localInertia F`, and
   \(\tau(c_d(w)) = \tau(w)\).
3. Take \(a\) from the lemma and put \(d = \mathrm{proj}\,a\). Then
   \(c_d(w) = a w a^{-1}\), because both sides have the same projection and
   `localProjection_injective` applies. Since \(\gamma(d) = \gamma(\kappa)\),
   \[
     \sigma(c_\kappa(w)) = \gamma(\kappa\,\mathrm{proj}(w)\,\kappa^{-1})
       = \gamma(d\,\mathrm{proj}(w)\,d^{-1}) = \sigma(c_d(w)).
   \]
   Writing \(\sigma = A\tau\) on both sides and using step 2, cancelling
   the invertible \(\tau(w)\) gives \(A(c_\kappa(w)) = A(a w a^{-1})\).
4. The operator \(A(a^{-1})\), as a linear equivalence, satisfies
   \(A(a^{-1})\,A(c_\kappa(w)) = A(w)\,A(a^{-1})\). It is therefore a
   `Representation.Equiv` from the restricted representation to `A`.

For `continuousRestrict_galoisConjugationWeil`, `hom_ext` reduces the
equality to the generators `ofRepresentation`. On a generator,
`restrict_ofRepresentation` and `ofRepresentation_eq_of_equiv` apply the
isomorphism above.

## Source

John Tate, *Number theoretic background*, in *Automorphic Forms,
Representations and L-Functions*, Proc. Sympos. Pure Math. 33, Part II
(1979), pp. 3–26. Registered as `tate-1979-number-theoretic-background`;
the retained `Part II.pdf` has SHA-256
`c890894fe19783890cc4def2c5bf92a18d71619acf8ba7005aefce4984fe70d6`, and
printed page \(p\) is PDF page \(p+9\).

- (1.5.1), printed p. 7 (PDF p. 16): for a nonarchimedean local field (a
  "Z-case"), the automorphisms of \(W_F\) compatible with
  \(\sigma \in G_F\) are the restrictions of \(\mathrm{Inn}(\sigma)\). Such a
  restriction is not inner if \(\sigma \notin W_F\), but it is essentially
  inner, meaning it induces an inner automorphism of every relative Weil
  group \(W_{E/F}\).
- (2.1), printed p. 9 (PDF p. 18): every representation of \(W_F\) factors
  through some \(W_{E/F}\), so essentially inner automorphisms act as the
  identity on \(M(W_F)\) and \(R(W_F)\).

The two theorems are these assertions for `galoisConjugationWeil` on
\(M(W_F)\) and on the exact Grothendieck group. Tate's argument, printed
p. 8 (PDF p. 17), works in the relative Weil groups and uses
\(H^1(\mathrm{Gal}(E/F), C_E) = 0\). The Lean proof works on the absolute
Weil group instead. It uses the same-carrier unramified correction
`localWeilUnramifiedCorrectionFor`, whose sources (Tate (2.2.1) and Henniart
1980, §2.3) are recorded in
[RepresentationStatements.md](../../Weil/Local/RepresentationStatements.md).
It also uses density of the Weil group in the absolute Galois group, which
Tate's proof of (1.5.1) uses as well.

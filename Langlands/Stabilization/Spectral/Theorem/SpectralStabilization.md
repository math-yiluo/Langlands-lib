# Spectral stabilization at every pair of labels

`SpectralStabilizationStatement` is the induction step of Mœglin–Waldspurger,
*Stabilisation de la formule des traces tordue*, volume II, X.8.1,
pp. 1241–1243. For the adelic twist and the full relevant elliptic family
it asserts (1) and (2), in the notation of `AdelicSpectralIdentity`.

* `S.trace d = E.distribution` identifies the invariant discrete trace with
  the sum of the stable discrete distributions on transferred tests, with
  the global MW weights.
* `E.SpectralIdentity d` identifies the coefficients at \((\nu,c^V)\) with
  `E.atPair V ν c`. The latter sums the transfers from the source labels
  mapping to this pair over the data unramified off \(V\). Equality in the
  complexified representation space is written in coordinates on the common
  basis of inequivalent irreducible twisted representations. The full
  semi-finite coefficient functions also agree.
* `E.TraceIdentity P` gives the corresponding trace formula for the model
  `P` at parameter zero on matching tests, including spherical insertions.
  Both the trace expansion difference and its regrouped geometric expression
  vanish on all tests with the level units. This is the input to X.8.5.

## Induction and comparison hypotheses

`P.Realizes` identifies the normalized discrete trace with the indicated
semi-finite coefficients. `E.Inputs` includes semi-finiteness of the stable
sources, compatibility and size controls for transfer, and the uniform
family bounds. `E.Exhausts false` requires all relevant elliptic data.
`TripletDescentStatement` supplies the descent used in the proper Levi sum.

`Formula` provides matching test expansions at each admissible level.
Its `geometry` uses VI.5.4 in the coordinates of `GeometricSide`, including
the reduction away from the remaining classes in VII.3.5. `support` and
`regroup` supply the finite support and identify the full trace formula
difference with the sum of the remaining class terms. This is the geometric
input from VI.6.11 and VII with local weighted orbital stabilization, as
used in X.7.2 and X.8.1(3). No vanishing at the remaining classes is imposed.
`Formula.Induction` specifies the local geometric comparison on proper
intervals of X.3.5, the X.4.9 weighted character comparison under this
hypothesis, and the X.5.10 coefficient identity in the proper Levi terms.

## Separation hypotheses

If there are no remaining classes one uses separating multipliers on the
full test space. In the exceptional argument `ExceptionalInputs` gives
separating multipliers on a test set containing the pure products that kill
the remaining orbital integrals at one displayed factor. Each test in the
set kills those orbital integrals at some admissible level. This allows
variation of all archimedean factors together.

At each infinitesimal character `AtCharacter` supplies the invariant and
endoscopic realizations on the tensor space. At a large level the local
classes in the joint kernel at a new place are `allowed`. `ProperCover`
is the local Fourier input of X.3.4 for propagation from this kernel.
`AuxiliaryPlaces` supplies the choice of a new place for each global sharp
character, with the ordinary, twisted or restriction of scalars presentation
of `SharpAuxiliary`. Existence of a large level and `PureDensity` at large
admissible levels are explicit inputs. The latter is pointwise approximation
of irreducible trace vectors at fixed compact types. The theorem does not
construct these local and adelic realizations.

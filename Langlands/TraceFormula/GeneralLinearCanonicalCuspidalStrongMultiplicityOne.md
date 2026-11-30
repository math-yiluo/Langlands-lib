# Strong multiplicity one for irreducible cuspidal summands of `L²([GL_{r+1}])`

Let `F` be a number field with compact adele quotient, `G = GL_{r+1}` over `F` and `L²([G])` the
canonical space `Lp ℂ 2 (canonicalMeasure F G)`. The module proves strong multiplicity one for
irreducible closed invariant subspaces of the cuspidal subspace of `L²([G])`. It assumes
Jacquet–Shalika's recovery of cuspidal constituents over `F`, in the form
`Automorphic.Unramified.CuspidalEulerConstituentRecoveryAt.{0, 0} F`. That hypothesis concerns
finite families `Fin p → …` and `Fin q → …` of cuspidal classes: equal Euler polynomials of the
two direct sums at almost all places give a bijection `Fin p ≃ Fin q` matching the classes. The
proof uses only its instance for two one-element families, through
`HeckeIsolation.eq_of_sameEulerPolynomials`: two cuspidal classes with the same Euler polynomials
at almost all places are equal.

## Results

- `standardHeckeScalar_eq_of_intertwiner`: let `A` be a spectral presentation of a cuspidal
  realization `S` and `p ∉ A.exceptional`. Here `A.exceptional` is the finite exceptional set
  chosen in `A`, outside which `A` supplies a spherical Hecke spectrum of its local component
  (`CuspidalSpectralPresentation.hasSpectrum`). Let `j` be an injective intertwining map from
  the local representation of `S` at `p` to a representation `σ` of `GL_{r+1}(F_p)`, with image
  in a set `X`. If the standard spherical Hecke element `h_i` (`standardHeckeElement`) acts by a scalar `c`
  on all spherical smooth vectors of `σ` lying in `X`, then the `i`-th standard Hecke scalar of
  the Satake parameter of `A` at `p` is `c`.
- `exists_cuspidalSpectralPresentation`: every cuspidal operator realization has a spectral
  presentation with factors in `Type`. It is obtained from
  `cuspidalSpectralAttachmentExistence` and `IsoClass.hasSpectralSystem_iff`.
- `hasSpectralSystem_of_presentation`: the spectral system of a presentation of `S` is attached
  to the cuspidal class of `S`.
- `canonicalCuspidal_eq_of_cornerCharacter`: let `P` and `Q` be irreducible closed invariant
  subspaces of `canonicalFullAEL2CuspidalSubmodule`. Let `U p` be open compact subgroups of the
  local points with `U p = glIntegralSubgroup F (r + 1) p`, `μp p` Haar measures, and `T` a finite
  set of finite places. Suppose that for every `p ∉ T` there is a character `χ` of
  `Hecke.HeckeAlgebra.Corner (μp p) (U p)` such that every `h` acts by `χ h` on every
  `U p`-fixed smooth vector of the local-points restriction lying in `P` or in `Q`. Then `P = Q`.

Nonzero fixed vectors in `P` and `Q` are not assumed. The presentations supply the nonzero
spherical vectors that the argument uses.

## Proof of `standardHeckeScalar_eq_of_intertwiner`

The spherical part of the local component of `A` at `p` contains a nonzero vector `v` on which
`h_i` acts by the standard Hecke scalar (`A.hasSpectrum`). The local component embeds into the
local representation of `S`. Composed with `j`, and lifted to smooth parts and fixed vectors
(`smoothLift`, `fixedVectorsMap`), this gives an injective map `J` on spherical vectors.
`Hecke.cornerAction_intertwiner` shows that `J` commutes with the action of `h_i`. The vector
`J v` is nonzero and lies over `X`, so `h_i` acts on it by `c`. Comparing the two expressions for
`J (h_i v)` gives the equality of scalars.

## Proof of `canonicalCuspidal_eq_of_cornerCharacter`

1. *Realizations.* `generalLinearCanonicalCuspidalSummandRealization` gives cuspidal
   realizations `R₁`, `R₂` and injective linear maps `j₁`, `j₂` into `L²([G])`. Each `jᵢ` sends a
   vector to a canonical class of its cusp form, has range with closure `P` (resp. `Q`), and
   intertwines the local actions with `canonicalL2LocalAction`. Let `A` and `B` be spectral
   presentations of `R₁` and `R₂`.
2. *Equal Euler polynomials.* Let `p ∉ T ∪ A.exceptional ∪ B.exceptional`, and `X = P ∪ Q`. For
   every `i`, `exists_sphericalHecke_eigen_of_cornerCharacter`
   (`GeneralLinearSphericalCornerComparison`) gives one scalar `c` by which `h_i` acts on the
   spherical vectors of `canonicalL2LocalAction` lying in `X`. The intertwining maps `j₁`, `j₂`
   take values in `X`, so by `standardHeckeScalar_eq_of_intertwiner` the standard Hecke scalars of
   `A` and of `B` at `p` are both `c`. `eq_of_standardHeckeScalar_eq` gives equal Satake
   parameters, hence equal Euler polynomials, at every finite place outside the finite set
   `T ∪ A.exceptional ∪ B.exceptional`. Here `A.exceptional` and `B.exceptional` are the finite
   exceptional sets chosen in the two presentations, outside which they supply spherical spectra;
   they need not consist of ramified places, since `CuspidalSpectralPresentation.restrict` may
   enlarge them.
3. *Equal classes and realizations.* `HeckeIsolation.eq_of_sameEulerPolynomials` (the instance
   of constituent recovery for one-element families) identifies the cuspidal classes of `R₁` and
   `R₂`. `cuspidalOperatorMultiplicityOne` gives `R₁.realization = R₂.realization`, hence
   `R₁ = R₂`.
4. *Equal subspaces.* For every vector `f`, `j₁ f` and `j₂ f` are canonical classes of the same
   cusp form. They coincide by `IsGeneralLinearFormClass.unique` and the injectivity of
   `canonicalL2Equiv`. So `j₁ = j₂`, and `P` and `Q` are the closure of the same range.

## Sources

Strong multiplicity one for cuspidal automorphic representations of `GL_n` is
Jacquet–Shalika, *On Euler products and the classification of automorphic forms II*, Amer. J.
Math. 103 (1981), Theorem 4.4, p. 809. Multiplicity one is due to Shalika and
Piatetski-Shapiro. In this module, constituent recovery and operator multiplicity one enter
through the Library declarations named above.

# The σ-stable weak lift with two split supercuspidal places, one place at a time (statement)

Module `Langlands.TraceFormula.CuspidalCyclicStableWeakLiftAtPlaceStatement`, namespace
`Langlands.TraceFormula`. This statement module contains no proof. It defines one
proposition, with universe parameters `u uV uW`:

- `CuspidalCyclicStableWeakLiftAtPlaceStatement`.

## Hypotheses

The hypotheses are those of `CuspidalCyclicStableWeakLiftStatement` (module
`Langlands.TraceFormula.CuspidalCyclicStableWeakLiftStatement`), binder for binder and in the
same order, followed by one more binder: a finite place `v : Langlands.Global.FinitePlace K`.
In words:

- `K` and `L` are number fields in `Type u` with `[Algebra K L]`. The adele quotients
  `AdeleQuotient K` and `AdeleQuotient L` are compact. `σ : L ≃ₐ[K] L` generates a cyclic
  extension of degree `l` (`IsCyclicAlgebra σ l`), and `l ≠ 1`. No primality is assumed.
- Every infinite place `u` of `K` splits with cyclic shift action:
  `IsCyclicShiftSplit K L u.Completion σ l`.
- `r ≠ 0`, and `S` is a cuspidal operator realization of `GL_{r+1}` over `K` with unitary
  central character. `D : CuspidalSpectralPresentation.{u, uV} S` has irreducible and
  admissible local components `π_v` at every finite place.
- `v₁ ≠ v₂` are finite places of `K` with `IsCyclicShiftSplit K L (vᵢ.adicCompletion K) σ l`,
  and `π_{v₁}` and `π_{v₂}` are supercuspidal (`LocalRealization.IsSupercuspidal`).
- `v` is a finite place of `K`.

## Conclusion

There are `T : CuspidalOperatorRealization L r` and
`P : CuspidalSpectralPresentation.{u, uW} T` such that:

1. `T` has unitary central character.
2. `P.spectralSystem.IsArithmeticWeakBaseChangeOf D.spectralSystem`. That is, for all but
   finitely many places `v'` of `K`, `v'` lies outside the exceptional set of `D`, and the
   places of `L` above `v'` have ramification index one and lie outside the exceptional set
   of `P`. At each such place `w`, the Satake parameters of `P` are those of `D` at `v'`
   raised to the residue degree of `w`.
3. Suppose `hv : v ∉ D.spectralSystem.exceptional` and every `w : FinitePlacesAbove L v` has
   ramification index one over `𝓞 K`. Then for every such `w`, the local component
   `P.localComponent w.1` has the spherical Hecke spectrum
   `(D.spectralSystem.eigenvalues v hv).power (w.1.asIdeal.inertiaDeg (𝓞 K))`.
   Here `LocalRealization.HasSphericalHeckeSpectrum` means that the vectors fixed by the
   integral subgroup form a nonzero space, on which every standard spherical Hecke operator
   acts by the scalar of these Satake parameters.
4. Suppose `IsCyclicShiftSplit K L (v.adicCompletion K) σ l`. Then for every
   `w : FinitePlacesAbove L v` there is an equivalence of representations between `π_v` and
   `completionPlaceAboveRepresentation v w (P.localComponent w.1).representation`, the local
   component of `P` at `w` pulled back to `GL_{r+1}(K_v)` along the completed embedding
   `K_v → L_w`.
5. Every finite local component of `P` is irreducible and admissible.
6. The class of `T` is `σ`-stable: `T.isoClass.IsGaloisStable σ`.
7. The local components of `P` at all places of `L` above `v₁` and at all places above `v₂` are
   supercuspidal.

### Comparison with `CuspidalCyclicStableWeakLiftStatement`

Clauses 1, 2, 5, 6 and 7 are the clauses of the same numbers of
`CuspidalCyclicStableWeakLiftStatement`, in the same Lean form. Clause 4 is clause 4 of that
statement at the one place `v`.

Clause 3 is weaker than clause 3 of that statement at `v`. It asks only for the spherical
spectrum of the local components at the places above `v`. That statement also asks that these
places lie outside `P.spectralSystem.exceptional`, with the given Satake parameters as the
presentation's own eigenvalues there.

So `CuspidalCyclicStableWeakLiftStatement` implies this statement, with the same `T` and `P`
for every `v`. Outside the exceptional set of a presentation, its local component has the
presentation's Satake parameters as spherical spectrum
(`CuspidalSpectralPresentation.hasSpectrum`).

## Instances

The module declares no instances. Like `CuspidalCyclicStableWeakLiftStatement`, it makes the
five `AddCommGroup` instances declared in
`Langlands.TraceFormula.CuspidalCyclicLiftSpectralComparisonStatement` local instances with
`attribute [local instance]`:

- `liftComparisonRationalAddCommGroup`
- `liftComparisonContinuousAddCommGroup`
- `liftComparisonSmoothAddCommGroup`
- `liftComparisonFormsAddCommGroup`
- `liftComparisonLocalSpaceAddCommGroup`

So its hypotheses are elaborated with the same instance terms as those of that statement.

## Use

Together with Euler constituent recovery for cuspidal classes over `L`, this statement implies
`CuspidalCyclicStableWeakLiftStatement`. Euler constituent recovery is the proposition
`Langlands.Automorphic.Unramified.CuspidalEulerConstituentRecoveryStatement`, in the module
`Langlands.Automorphic.Unramified.CuspidalSpectralRigidityStatement`. Assume it, together with
the present statement and the hypotheses above:

1. For every finite place `v` of `K`, the present statement gives a lift `T_v` with a
   presentation `P_v`.
2. By clause 2, every `P_v` is an arithmetic weak base change of `D`. So at almost all places of
   `L`, the Satake parameters of any two of the `P_v` agree: both are the residue-degree powers
   of those of `D` at the place below. Their normalized Euler polynomials therefore agree at
   almost all places. Euler constituent recovery, applied to a list of one class on each side,
   shows that all the `T_v` have one cuspidal class.
3. Two presentations of one cuspidal class have equivalent irreducible local components at
   every finite place. For two presentations of the same realization this is
   `CuspidalSpectralPresentation.nonempty_localComponent_equiv` (module
   `Langlands.Automorphic.AssociatedPresentationComparison`). For presentations of two
   isomorphic realizations, first transport one presentation along an isomorphism of the
   realizations. Fix one of the lifts, `T` with presentation `P`. At every finite place `v`, the
   local components of `P` above `v` are then equivalent to those of `P_v`. Where clause 3
   applies, they have the residue-degree spherical spectra. Where clause 4 applies, they are
   equivalent to `π_v` through `K_v → L_w`.
4. Where clause 3 applies, the integral fixed space of each local component above `v` is
   nonzero. Choose spherical reference vectors in these fixed spaces, keeping the local
   components of `P`. This gives a presentation of `T` whose exceptional set excludes all these
   places, with the residue-degree Satake parameters as its own eigenvalues there. That is the
   form of clause 3 in `CuspidalCyclicStableWeakLiftStatement`. The other clauses concern the
   class of `T`, hold at almost all places, or concern local components up to equivalence, so
   the new presentation keeps them.

## Provenance

This is derived content: no source states this proposition in this form. It is the conclusion
of one comparison between two trace formulas: the simple trace formula for `GL_{r+1}` over `K`,
and the simple twisted trace formula for `GL_{r+1}` over `L` twisted by `σ`. The local test is
at the one place `v`.

The setting is that of J. Arthur and L. Clozel, *Simple Algebras, Base Change, and the Advanced
Theory of the Trace Formula*, Annals of Mathematics Studies 120 (1989), registered literature
ID `arthur-clozel-1989-base-change`. The comparison is Chapter 1, §6.3, Lemma 6.5 and identities
(6.2)–(6.3) (printed pp. 54–56). It is adapted to a supplied cuspidal `S` and to every cyclic
degree `l ≠ 1`, as described in the "Provenance" section of the Markdown of
`CuspidalCyclicStableWeakLiftStatement`.

### The comparison

On printed p. 55, the test functions are spherical at the finite places outside a fixed finite
set of places. The spectral sides are separated by their components at infinity and by their
Hecke eigenvalues at the finite places outside that set.

The twisted side of the separated identity (6.2) then consists of one representation. It is
the unique cuspidal representation `Π` over `L` determined by the Hecke eigenvalues of the
representation over `K` composed with the norm maps for Hecke algebras. So `Π` is pinned down
only by its Hecke eigenvalues outside the fixed set. Within one comparison, the set and these
eigenvalues stay fixed while the test functions at the places of the set vary.

The local properties of `Π` at a place of the set are read off from the separated identities
for suitable tests at that place. The present statement records the output of one such
comparison, with the one prescribed place `v` in the fixed set:

- **Clauses 1, 2, 5 and 6** are the global properties of `Π`: unitary central character, the
  residue-degree Satake parameters at almost all places, irreducible admissible finite
  components, and `σ`-stability.
- **Clause 7** comes from the tests at `v₁` and `v₂`. Lemmas 2.4 and 2.5 of Chapter 1, §2
  (printed pp. 13–14) show that both sides of the comparison involve only cuspidal spectra
  when the tests satisfy the following conditions at two distinct split places, here `v₁` and
  `v₂` in one order or the other. At a split place the upper group is a product of `l` copies
  of the lower one, and the upper test is a tensor product `φ₁ ⊗ ⋯ ⊗ φ_l` of `l` factors.
  - At the coefficient place, conditions (3) and (3′): the lower test is a coefficient of a
    supercuspidal representation, and the factors `φ_i` are all coefficients of one and the
    same supercuspidal representation.
  - At the elliptic place, conditions (4) and (4′): the lower test is supported on the regular
    elliptic elements whose image in `PGL_{r+1}` is regular. The product `Ω₁Ω₂⋯Ω_l` of the
    supports `Ω_i` of the factors `φ_i` consists of elements with regular elliptic image in
    `PGL_{r+1}`.

  In the first arrangement `v₁` is the coefficient place and `v₂` the elliptic place.
  - At `v₁`, every upper factor is the same function `ξ(g) = ⟨π_{v₁}(g⁻¹)e, e⟩`, for a smooth
    unit vector `e`. It is a coefficient of the contragredient of `π_{v₁}`, which is again
    supercuspidal. By Schur orthogonality, `ξ ∗ ξ = d⁻¹ξ` for the formal degree `d > 0`, so
    the matching lower test `ξ ∗ ⋯ ∗ ξ` is a nonzero multiple of `ξ`. The trace of `ξ` on
    `π_{v₁}` is `d⁻¹ ≠ 0`.
  - At `v₂`, the character of the supercuspidal `π_{v₂}` does not vanish identically on the
    regular elliptic set (printed p. 55, after Kazhdan's Theorem K). The lower test is the
    central average of the characteristic function of a small neighbourhood of a regular
    elliptic element with regular image in `PGL_{r+1}`, chosen so that the character is
    constant and nonzero on it. So its trace on `π_{v₂}` is nonzero. The upper test is this
    function followed by `l − 1` small-subgroup idempotents. The product of their supports
    stays in the same central saturation, which gives (4′).
  - With the tests at the other places of the fixed set chosen with nonzero lower traces, the
    separated lower side is nonzero, so the twisted trace of `Π` is nonzero.

  The upper test at `v₁` acts on the tensor product of the components of `Π` above `v₁` as the
  tensor product of the operators of `ξ` on these components. A nonzero twisted trace forces
  each of these operators to be nonzero. The operator of `ξ` vanishes on every irreducible
  admissible representation, with the same central character, that is not equivalent to the
  supercuspidal `π_{v₁}`. So each component of `Π` above `v₁` is equivalent to `π_{v₁}` through
  `K_{v₁} ≅ L_w`, and is supercuspidal.

  The second arrangement exchanges the roles of `v₁` and `v₂` and gives the same conclusion
  above `v₂`. Both arrangements use the same spherical places and the same separated Satake
  data: the residue-degree powers of those of `D` outside the fixed set. By strong
  multiplicity one these data determine the upper cuspidal class `Π`. So both arrangements
  concern the same `Π`, which therefore has supercuspidal components above both `v₁` and `v₂`.
  The Markdown of `CuspidalCyclicLiftSpectralComparisonStatement` (section "From the trace
  formula", steps 1–4) gives these tests with their measures and central conditions, and
  shows that the separated lower side is nonzero.
- **Clause 3** comes from spherical tests at `v`, when `v` is outside the exceptional set of
  `D` and unramified in `L`. Let `w₁, …, w_m` be the places of `L` above `v`, each of residue
  degree `f` over `v`.
  - For an unramified field extension of degree `f`, the base change homomorphism `b` of
    spherical Hecke algebras substitutes `z^f` for `z` in the Satake transform. A spherical
    function and its image under `b` have matching orbital integrals. This is Chapter 1,
    §4.2, "The base change identities" (printed p. 37), and Theorem 4.5 (printed p. 39).
  - Chapter 1, §5 (printed pp. 48–50) extends this to places that are not inert. An upper
    spherical test `φ₁ ⊗ ⋯ ⊗ φ_m` at `v` matches the lower test `b(φ₁ ∗ ⋯ ∗ φ_m)`. The
    convolution is taken on the first factor, and `b` is the homomorphism for one field
    factor, of degree `f`.

  First take every `φ_i` to be the spherical unit. Its lower match is the spherical unit at
  `v`. Since `v` lies outside the exceptional set of `D`, the integral fixed space of `π_v` is
  nonzero, so the trace of the spherical unit on `π_v` is nonzero. With nonzero lower traces at
  the other places of the fixed set, the separated lower side is nonzero. Hence the twisted
  trace of `Π` at this upper test is nonzero. On the tensor product of the components of `Π`
  above `v`, this upper test acts as the tensor product of the projections onto their integral
  fixed spaces. A nonzero twisted trace forces each projection to be nonzero, so the integral
  fixed space of each component above `v` is nonzero. This is the nonvanishing that
  `LocalRealization.HasSphericalHeckeSpectrum` requires.

  Then vary the test in one upper factor at a time, keeping the spherical unit in the others.
  The convolution `φ₁ ∗ ⋯ ∗ φ_m` is then that one factor. Divided by the nonzero identity for
  the spherical units, the separated identity gives the Hecke character of the corresponding
  component on its spherical Hecke algebra: the Satake parameters of `π_v` raised to the power
  `f`, by the substitution `z ↦ z^f`. The integral fixed space of an irreducible admissible
  representation is an irreducible module over the commutative spherical Hecke algebra, so it
  is a line on which this algebra acts by its Hecke character. So every standard spherical
  Hecke operator acts on the fixed space at `w_i` by the scalar of the Satake parameters of
  `π_v` raised to the power `f`. Here `f` is the residue degree
  `w_i.asIdeal.inertiaDeg (𝓞 K)` of the Lean statement.
- **Clause 4** concerns the case where `v` splits with cyclic shift action. The argument
  depends on whether `v` is one of the auxiliary places `v₁`, `v₂`.
  - If `v ∉ {v₁, v₂}`, the tests at `v` are free of the auxiliary conditions (3)–(4) and
    (3′)–(4′), which apply only at `v₁` and `v₂`. Take an arbitrary lower test `f` at `v`.
    The upper test is `f` followed by `l − 1` small-subgroup idempotents, and its split
    convolution is `f` again. Keep the tests at `v₁`, `v₂` and the other places of the fixed
    set as in the first arrangement. The separated identity then becomes the ordinary trace
    identity at `v` between a component of `Π` above `v` and `π_v`, with a nonzero constant.
    Linear independence of the characters of irreducible admissible representations gives the
    equivalence. At the split places the local identities are immediate (printed p. 56).
  - If `v` is `v₁` or `v₂`, the test at `v` must remain a coefficient test or an elliptic test,
    so it cannot vary freely. Here clause 4 is the equivalence from the arrangement with the
    coefficient test at `v`, given above under clause 7. Each component of `Π` above `v` is
    equivalent to `π_v` through `K_v ≅ L_w`.

  The Markdown of `CuspidalCyclicLiftSpectralComparisonStatement` (section "From the trace
  formula", steps 3, 5 and 6) treats the split places away from the auxiliary places and the
  auxiliary places themselves separately in the same way.

The Markdown of `CuspidalCyclicStableWeakLiftStatement` obtains its clause 3 by repeating the
spherical comparison at each place outside the exceptional set of `D` above which `L` is
unramified. The present statement records one such comparison, for each place `v` separately.

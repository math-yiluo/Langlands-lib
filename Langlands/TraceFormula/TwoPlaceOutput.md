# The two-place trace identity from the global comparison

Module: `Langlands.TraceFormula.TwoPlaceOutput`.

Setting: as in `Langlands.TraceFormula.TwoPlaceGlobalIdentity`, with `n = r + 1`. The module
turns the identity `twoPlaceGlobalIdentity` into the conclusion of the two-place trace identity
(`Langlands.JacquetLanglands.HasTwoPlaceTraceIdentity`) at the local model `E_{p₁}`, `Δ₁`. The
test `φ` at the auxiliary place `u` isolates a supercuspidal representation.

## The weight at the auxiliary place

Let `πu` be an admissible representation of `GL_n(E_u)` with scalar character `χu`. Let `φ` be a
test function with trace `1` on `πu` and trace `0` on every irreducible admissible representation
with scalar character `χu` inequivalent to `πu`, both traces taken for the measure
`(splitLocalHaar u).map (splitLocalChart u)`.

* `auxWeight_eq_one_or_zero`: for an irreducible admissible representation `σ` of the local points
  `GL_n(E_u)` of the group scheme on which the scalars act through `χu`, the trace of the pullback
  of `φ` along `splitLocalChart` (for `splitLocalHaar u`) is `1`, with `σ ≅ πu` in matrix
  coordinates, or `0`.
* `auxWeight_split`: the same conclusion (`0` or `1`) when `σ` is given with its central character
  `splitLocalCentral σ` equal to `χu`.
* `auxWeight_eq_one`: if `σ ≅ πu` in matrix coordinates, the trace is `1`.

Proofs: transport the character to matrix coordinates (`distribution_pullback_comp_symm`, the
chart being measure preserving by definition of the image measure), then apply
`distribution_eq_one_or_zero`, resp. `Character.distribution_eq_of_equiv`.

## Local components of the summands of `L²([GL_{r+1}])`

* `summandLocal_intertwine`: an equivariant map into `L²([GL_{r+1}])` for the action of the local
  points at `p` is equivariant, in matrix coordinates, for the action through
  `ofPlace ∘ localGLEquiv⁻¹`.
* `nonempty_unitaryCentralCharacter_summandLocal`: an irreducible admissible representation of
  `GL_{r+1}(E_p)` that embeds equivariantly in `L²([GL_{r+1}])` has a unitary central character in
  matrix coordinates. Proof: `nonempty_unitaryCentralCharacter_of_embedding` with the right regular
  representation, which acts by isometries (`norm_canonicalL2RightAction`).
* `SummandFactorization.isGeneric_local hgen hP hPc D p ψ`: for a summand `P` of `L²([GL_{r+1}])`
  which is irreducible and cuspidal, the local component at `p` of its factorization data `D`,
  in matrix coordinates, is generic for every nontrivial unitary additive character `ψ` of `E_p`.
  This is `GeneralLinearCanonicalCuspidalLocalGenericityStatement` (hypothesis `hgen`) applied to
  the embedding of the local component given by `D`.
* `SummandFactorization.nonempty_unitaryCentralCharacter_local D p`: the local component at `p`,
  in matrix coordinates, has a unitary central character.

## The output theorem

`twoPlaceTraceIdentity_of_global`. Assume:

* the hypotheses of `twoPlaceGlobalIdentity`, with `n = r + 1` and the local field structure on
  `E_{p₁}`;
* `finrank Δ₂ = n²`;
* the split summands `P₂ j` are irreducible and cuspidal, and their local components are generic
  (`hgen`);
* the division fibre of the base summand `i₀` is finite and the split fibre has at most one
  element;
* `φ` is a test on `GL_n(E_u)` with vanishing constant terms, isolating an admissible `πu` with
  scalar character `χu` as above;
* the local components of `i₀`, through the charts, are `πu` at `u` (`hbu`), an irreducible
  admissible `B` at `p₁` (`hb₁`), and the trivial representation at `p₂` (`hb₂`);
* the measurable structures on `Δ₁ˣ`, `Δ₂ˣ` are the Borel ones.

Then `HasTwoPlaceTraceIdentity (E_{p₁}) Δ₁ r B` holds. The witnesses are the following.

* The second local field is `E_{p₂}`, with division algebra `Δ₂`.
* `J` indexes the members of the split fibre that satisfy the isolation conditions of
  `twoPlaceGlobalIdentity` and have trace `1` at `u`. It has at most one element. `π₁ j`, `π₂ j`
  are their local components at `p₁`, `p₂` in matrix coordinates; they are generic for chosen
  nontrivial additive characters (`HarmonicAnalysis.nonempty_unitaryAdditiveCharacter`) and have
  unitary central characters.
* `I` indexes the members of the division fibre with the same conditions; it is finite. `τ i`,
  `σ i` are their local components at `p₁`, `p₂` through the charts. They are irreducible and
  admissible. All multiplicities are `1`.
* The base point is `i₀`: it satisfies the isolation conditions trivially, and its trace at `u` is
  `1` by `auxWeight_eq_one`. Its components are `B` and the trivial representation.
* The measures are `μ₁`, `μ'₁`, `μ₂`, `μ'₂` of the comparison.

*Proof of the identity.* By `hbu`, the central character at `u` of `i₀` is `χu`. Hence on the
central-character fibre of `i₀` the traces at `u` of all members are `0` or `1` (`auxWeight_split`).
The identity of `twoPlaceGlobalIdentity`, for all matching tests, has the form of
`exists_weightReindex`, with weights the traces at `u`; this gives the index sets `I`, `J` and the
identity of the sums of products of the characters at `p₁`, `p₂` over them. Finally, each
character is transported to the matrix and local-model coordinates by
`distribution_pullback_comp_symm`, using `μ_j = (splitLocalHaar p_j).map (splitLocalChart p_j)`
and `μ'_j = ν_j.map (chart_j)`, with `divisionLocalHaar p_j = ν_j`.

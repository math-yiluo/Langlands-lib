# Trace of a product of local integrated operators on an irreducible subspace

Module `Langlands.TraceFormula.L2Factorization.TraceInduction`. An abstract form of the trace
factorization over finitely many places, with no adelic types.

## Setting

A Hilbert space `H`; finite places indexed by `ι`, with locally profinite, second countable
groups `Gq q`, Haar measures `μq q` and unitary actions `αq q` with continuous orbits; an
archimedean group `Ginf` with a measure `μinf` and a unitary action `αinf` with continuous
orbits; the actions at different places commute (`hcomminf`, `hcommq`). Further:

* `P ≤ H` and a closed `αinf`-invariant `Winf ≤ P`, such that every closed nonzero
  `E ≤ P` without closed `αinf`-invariant subspaces other than `⊥` and `E` carries an action
  unitarily equivalent to the action on `Winf` (`hisoinf`);
* irreducible admissible `ρq q` such that every smooth irreducible representation of `Gq q` with
  a nonzero equivariant map into `P` is isomorphic to `ρq q` (`hisoq`);
* the occurrence hypothesis `hocc`: for `p ∉ l`, every closed nonzero `E ≤ P` invariant and
  irreducible under `gens αq αinf (p :: l)` (the operators of `αinf` and of `αq q`, `q ∈ p :: l`)
  contains the image of a nonzero equivariant map from an irreducible admissible representation
  of `Gq p`;
* `X∞ = ∫ finf(g) αinf(g) dμinf(g)` (`Analysis.integratedIsometricAction`) and operators `Xq q`
  with `Xq q x = ∫ fs q (y) • αq q y x dμq q(y)` for Schwartz–Bruhat functions `fs q`.

`IrredUnder E 𝒮` says that `E` has no closed subspaces invariant under every operator of `𝒮`
other than `⊥` and `E`.

## Results

* `mapsTo_of_commute_starProjection`: an operator commuting with the orthogonal projection onto
  `E` maps `E` into itself; `list_prod_mapsTo`: a product of operators mapping `E` into itself
  maps `E` into itself. The commutation of integrated operators with operators commuting with
  the action is the Library's `Analysis.commute_integratedIsometricAction`.
* `operatorTrace_conj`: for a trace-class operator `A`, the conjugate `U⁻¹ A U` by a linear
  isometric equivalence `U` is trace class with the same `operatorTrace` (cyclicity of the trace,
  `operatorTraceCyclicity`). The trace-class hypothesis is needed: for operators that are not
  trace class the chosen-basis value `operatorTrace` can change under conjugation.
* `trace_compression_nil`: on a closed nonzero `E ≤ P` irreducible under `αinf`, if the
  compression of `X∞` to `E` is trace class (`htc`), then its `operatorTrace` equals the
  `operatorTrace` of the compression of `X∞` to `Winf`. The unitary equivalence from `hisoinf`
  conjugates the two compressions, which are the integrated restricted actions
  (`IsotypicTrace.compression_integratedIsometricAction`), and `operatorTrace_conj`, applied to
  the trace-class compression to `E`, gives the equality.
* `trace_compression_list`: for a list `l` without repetitions and a closed nonzero `E ≤ P`
  invariant and irreducible under `gens αq αinf l`, if the compression of
  `X∞ ∘ ∏_{q ∈ l} Xq q` to `E` is trace class, then its `operatorTrace` is
  `operatorTrace (X∞ on Winf) · ∏_{q ∈ l} Θ_{ρq q}(fs q)`, where `Θ` is `Character.distribution`
  and `X∞ on Winf` is the compression of `X∞` to `Winf`. Here `operatorTrace` is the Library's
  diagonal sum in a chosen Hilbert basis, defined for every bounded operator and equal to the
  basis-independent trace on trace-class operators; the compression of `X∞` to `Winf` need not
  be trace class, and the identity then holds with this chosen-basis value.

  Proof by induction on `l`. For `p :: l`, `hocc` gives an occurrence `j` of an irreducible
  admissible `ρ'` in `E`; `hisoq` identifies `ρ'` with `ρq p`, so their characters agree
  (`Character.distribution_eq_of_equivariant`). The closure `W` of the range of `j` is
  irreducible (`closureRange_irreducible`). The compression `XW` of `Xq p` to `W` is trace class
  with `operatorTrace XW = Θ_{ρq p}(fs p)` (`trace_compression_closureRange`). With `ℬ` the
  operators of `αinf` and of the places of `l`, `operatorTrace_compression_comp` factors the
  `operatorTrace` on `E` as `operatorTrace XW` times the `operatorTrace` of the compression of
  `X∞ ∘ ∏_{q ∈ l} Xq q` to the multiplicity space. If the local character value
  `Θ_{ρq p}(fs p)` is `0`, both sides vanish. Otherwise `XW ≠ 0`, because
  `operatorTrace 0 = 0` (the Library's `operatorTrace_zero`), so the compression to the
  multiplicity space is trace class (`isTraceClass_compression_multiplicitySpace`); the
  multiplicity space is nonzero, contained in `P` and irreducible under `gens αq αinf l`
  (`multiplicitySpace_irreducible`), and the induction hypothesis applies to it.

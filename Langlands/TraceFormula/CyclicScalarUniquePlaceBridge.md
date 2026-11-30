# The place with one place above: completed tensor algebra coordinates

Module `Langlands.TraceFormula.CyclicScalarUniquePlaceBridge`, namespace
`Langlands.TraceFormula`.

## Setting

Let `E/F` be number fields in one universe, `σ` an `F`-automorphism of `E`, and `v` a
finite place of `F` with exactly one place `w` of `E` above it (`hw : ∀ w', w' = w`). Put
`n = r + 1`. There are two descriptions of the local situation at `v`.

* **Trace factor coordinates.** The Library's trace factors of the cyclic comparison
  (`CyclicScalarPresentationFactors`, `CyclicMatchedFiniteTests`) use:
  * the completed tensor algebra `E_v = LocalBaseChangeAlgebra F E (.inr v)` with its
    Library instances;
  * the automorphism `αv = localGalois F E σ (.inr v)`;
  * the normalized finite Haar measures `finiteIntegralHaar F n v` on `GL_n(F_v)` and
    `finiteWeilProductHaar F E n v` on `GL_n(E_v)`;
  * the representation `τw` of `GL_n(E_v)`: the component `Π_w` of a cuspidal presentation
    `P` at `w`, composed with the matrix equivalence `uniqueFiniteLocalMatrixEquiv F E n v w hw`
    onto `GL_n(E_w)`.
* **Statement coordinates.** The statements `CyclicStableCuspidalSpectralComparisonStatement`
  and `CyclicStableCuspidalHeckeExpansionStatement` use:
  * `F_v ⊗_F E` with its module topology over `F_v`;
  * `σv = id ⊗ σ`;
  * the representation `PiV`: `Π_w` composed with the matrix map induced by the
    `w`-coordinate of `finiteTensorMap v`.

## Results

`heckeExpansionConclusion_of_uniquePlace` has one hypothesis. It asks for an admissibility
proof `hτ` of `τw`, an `αv`-intertwiner `B` of `τw`, and `HasCuspidalHeckeTraceComparison`
at `v` with these data:

* the test family is `RegularNormConcordantPair αv l` for the normalized Haar measures;
* the lower test is the second component of each pair;
* the selected twisted trace is the twisted trace of `τw` against `B` for
  `finiteWeilProductHaar`.

From this it proves the conclusion of `CyclicStableCuspidalHeckeExpansionStatement` for
`PiV`. It uses the same admissibility proof and intertwiner, with
`μF = finiteIntegralHaar F n v` and `μE = finiteWeilProductHaar F E n v`. All the data agree definitionally:

* `E_v` is `F_v ⊗_F E`, with the same topology;
* `αv` is `σv`;
* `τw` is `PiV`, because `uniqueFiniteLocalMatrixEquiv` is the matrix map of the
  `w`-coordinate of `finiteTensorMap v`.

So the proof is one application of the hypothesis. The hypothesis writes
`RegularNormConcordantPair` and `SigmaIntertwiner` with the base field `F_v` named
explicitly. Without that, the base field would be read from `αv` as the bundled completion
`placeCompletion F (.inr v)`.

`UniquePlaceCyclicFiniteTestPairStatement`, proved by `uniquePlaceCyclicFiniteTestPair`,
assumes that some place `w` is the only place above `v`. It starts from a
`CyclicLocalHaarData` `H` whose measures at `v` are `finiteIntegralHaar F n v` and
`finiteWeilProductHaar F E n v`. Given Schwartz–Bruhat functions `φ` on `GL_n(E_v)` and `f` on `GL_n(F_v)` that are concordant for
`αv`, `l` and these measures, it constructs a `CyclicFiniteTestPair` `B` at `v` with
`B.lower = f` and `finiteWeilProductTest F E n v B.upper = φ`. The upper factor at `w` is
`φ` pulled back along the inverse of `uniqueFiniteLocalMatrixEquiv`. The product over the
places above `v` has the single factor at `w`, and `uniqueFiniteLocalMatrixEquiv_apply`
identifies the equivalence with the `w`-coordinate of `finiteTensorGLCoordinates`. The
proof follows the construction in the proof of `auxiliaryCuspFormTensor`.

## Use

The two results let a trace comparison assembled from the factored cyclic comparison work at
the distinguished place `v`:

* a concordant pair at `v` is inserted as a local test pair;
* the twisted trace factor of the stable upper summand at `v` is identified by
  `cyclicScalarUpperPresentationFactor`.

The bridge then puts the resulting Hecke-weighted comparison in the coordinates of
`CyclicStableCuspidalHeckeExpansionStatement`. With the cyclic cuspidal fibre theorem,
`cyclicStableCuspidalSpectralComparison_of_heckeExpansion` obtains from it the local trace
sum at `v`. That sum is the local comparison derived by factorization from the global
identity (6.5) of Arthur–Clozel (1989), Chapter 1, §6.3, printed p. 57, before the fibre is
collapsed. The local formula displayed after (6.5) on that page is at the Steinberg place
`v₃`, after Theorem III.3.1 collapses the fibre; this module does not concern it.

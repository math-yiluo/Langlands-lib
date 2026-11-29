# The local trace factor of a cuspidal summand of `GL_n` is the Library's local component (proof)

Module `Langlands.TraceFormula.GeneralLinearCuspidalLocalComponentTraceProof` contains one
theorem:

- `Langlands.TraceFormula.generalLinearCuspidalLocalComponentTrace :
  GeneralLinearCuspidalLocalComponentTraceStatement.{u, uV}`, with both universes `u` and `uV`
  left free.

The statement is in the module of the same name
([statement page](GeneralLinearCuspidalLocalComponentTraceStatement.md)). Write
`GLₙ := GroupScheme.GeneralLinear.groupScheme (Fin (r + 1)) (CommRingCat.of F)`,
`S` for the full almost-everywhere cuspidal subspace of `L²` of the positive rational quotient of
`GLₙ(𝔸_F)`, and `πc` for right translation on `S`. Let `P` be an irreducible complete invariant
subspace of `S`, and let `Φ : R.Space →ₗ[ℂ] S` send every form of the cuspidal operator
realization `R` to its `L²` class, with the closure of the range of `Φ` equal to `P`. Let
`A := D.localComponent v` be the local component at the finite place `v` of a spectral
presentation `D` of `R`, irreducible and admissible, and
`τ := localRealizationPlaceRepresentation A` its transport to `GLₙ(F_v)`. The statement says that
`τ` is admissible (`hτ`) and that its distribution character splits off the traces on `P`: there
is one functional `C : (GLₙ(𝔸_F) → ℂ) → ℂ`, fixed for all test-function pairs, such that for
every

- `fv : SchwartzBruhat GLₙ(F_v)` (locally constant with compact support),
- `fw : GLₙ(𝔸_F) → ℂ` that is right invariant under the local group at `v`, that is
  `fw (g * ofPlace F GLₙ (.inr v) x) = fw g` for all `g ∈ GLₙ(𝔸_F)` and `x ∈ GLₙ(F_v)`,

for which `f(g) = fv(g_v) · fw(g)` is `ν`-integrable and the compression
`P_P R_S(f) ι_P` to `P` of its integrated action is trace class,

  `operatorTrace (P_P R_S(f) ι_P) = Character.distribution μv τ hτ fv · C(fw)`.

The right invariance says that `fw` only depends on the component of `g` away from `v`.

The module also declares five `local instance`s of `AddCommGroup`, the same as in the statement's
module. They give the additive group structure on the form spaces
`Langlands.Automorphic.RationalInvariantFunctions`, `ContinuousRationalFunctions`,
`FiniteSmoothRationalFunctions`, `AutomorphicForms` and on the carrier of a `LocalRealization`.
They are not exported.

## The proof

The proof introduces the binders of the statement, including the `let`-bound `hG`, `S` and `πc`,
the summand `P` with its three hypotheses, `R`, `Φ` with its two hypotheses `hΦ` and `hcl`, the
presentation `D`, and the irreducibility `hI` and admissibility `hA` of `A`. Then:

1. **Instances for `GLₙ`.** The theorem of step 2 asks for `IsAffine GLₙ.X.left` and
   `LocallyOfFiniteType GLₙ.X.hom`. The first is
   `GroupScheme.GeneralLinear.isAffine_groupScheme`. The second follows by instance search from
   the smoothness `IsConnectedReductive.smooth hG` of the connected reductive group
   `hG = GroupScheme.isConnectedReductive_generalLinear F (Fin (r + 1))`. (The statement's module
   declares its `IsAffine` and `Smooth` instances as local instances, which are not visible
   here.)
2. **A local factor occurring in `P`.**
   `Langlands.TraceFormula.groupSchemeCuspidalIsotypicTraceFactorization` (module
   `Langlands.TraceFormula.GroupSchemeCuspidalIsotypicTraceFactorizationProof`) proves
   `GroupSchemeCuspidalIsotypicTraceFactorizationStatement`. Applied to `GLₙ`, `hPD`, `hG`, the
   central data, `v`, `μv`, `ν` and `P` with its hypotheses, it gives a carrier `V : Type u`, an
   admissible representation `ρ` of `GLₙ(F_v)` on `V` (`hρ`), irreducible (`hρI`), and:
   - clause 0: a nonzero linear map `j₀ : V →ₗ[ℂ] S` with range in `P` and
     `j₀ (ρ y x) = πc (ofPlace F GLₙ (.inr v) y) (j₀ x)`;
   - part 1: a functional `C` with
     `operatorTrace (P_P R_S(f) ι_P) = Character.distribution μv ρ hρ fv · C(fw)` for every
     pair with the same hypotheses as in the target: `fv` Schwartz–Bruhat on `GLₙ(F_v)`, `fw`
     right invariant under `ofPlace F GLₙ (.inr v)`, `f` `ν`-integrable and the compression
     trace class. In the proof of that theorem the right invariance is what splits the
     compression as the integrated local action of `fv` composed with an operator built from
     `fw` away from `v` (`IsotypicTrace.compression_split_eq`, module
     `Langlands.TraceFormula.IsotypicTrace.CuspidalOccurrenceReduction`).

   The isotypy clause 0' and the twisted part 2 of that conclusion are not used.
3. **The range of `Φ` lies in `P`.** The hypothesis `hcl` says that the topological closure of
   `LinearMap.range Φ` is `P`, and `Submodule.le_topologicalClosure` gives
   `LinearMap.range Φ ≤ P`.
4. **The local component is equivalent to `ρ`.**
   `Langlands.Automorphic.GroupSchemeFunctions.presentedLocalComponentEquivOfHilbertOccurrence`
   (module `Langlands.Automorphic.PresentedLocalComponentHilbertOccurrence`) takes `P` with its
   completeness, invariance and irreducibility, `R`, `Φ`, `hΦ`, the inclusion of step 3, `D`,
   `v`, `hI`, and an irreducible admissible `ρ` with a nonzero equivariant `j₀ : V → S` into `P`.
   These are the data of step 2. It returns an equivalence of representations `b : τ.Equiv ρ`.
   Its proof, in that module, does the following.
   - It forms `j := Φ ∘ a`, where `a` is the inclusion
     `R.realization.localSubspaceInclusion v A (D.localComponent_le_full v)` of the local
     component into `R` (module `Langlands.Automorphic.AssociatedPresentationComparison`).
   - `j` is injective by `localSubspaceInclusion_injective` and
     `RealizationSummand.classMap_injective` (module
     `Langlands.Automorphic.RealizationSummandClassMap`). The carrier `A.Space` is nontrivial
     because `A` is irreducible, so `j ≠ 0`.
   - Its range lies in the range of `Φ`, hence in `P`.
   - `j (τ y x) = πc (ofPlace F GLₙ (.inr v) y) (j x)`. This comes from
     `GeneralLinearGroupPoints.adelicHomeomorph_ofPlace` (module
     `Langlands.Global.GeneralLinearLocalInclusionComparison`), which identifies the adelic matrix
     of `ofPlace F GLₙ (.inr v) y` with the local inclusion at `v` of `localGLHomeomorph y`, and
     from `generalLinear_formClass_finiteRepresentation` (module
     `Langlands.Automorphic.GeneralLinearQuotientFormClassClosure`) for `L²` classes of
     translated forms.
   - `τ` is irreducible (`isIrreducible_comp_continuousMulEquiv_iff`, module
     `Langlands.Representation.CompactCoefficient.GroupTransport`) and smooth (`isSmooth_comp`,
     module `Langlands.Representation.Smooth.Transfer.PullbackProof`). The isotypy clause of
     `IsotypicTrace.cuspidalIsotypicTraceFactorization_of_occurrence` (module
     `Langlands.TraceFormula.IsotypicTrace.CuspidalOccurrenceReduction`), applied to the
     occurrence `(ρ, j₀)` and to `(τ, j)`, then gives the equivalence.
5. **Admissibility of `τ`.** `τ` is `A.representation` composed with the isomorphism of
   topological groups `localGLHomeomorph F (r + 1) (.inr v)`, and `hA` is the admissibility of
   `A.representation`. `isAdmissible_comp_continuousMulEquiv` (module
   `Langlands.Representation.CuspidalSupport.GroupTransport`) pulls admissibility back through
   that isomorphism. This gives the statement's `hτ`.
6. **Trace identity.** The proof takes the functional `C` of step 2, unchanged, as the target's
   functional. It then introduces the Schwartz–Bruhat function `fv`, the function `fw`, the
   right invariance `hfw : ∀ g x, fw (g * ofPlace F GLₙ (.inr v) x) = fw g`, the integrability
   `hf` of `f` and the trace class hypothesis on the compression.
   `Character.distribution_eq_of_equivariant` (module
   `Langlands.Representation.Character.Basic`), applied to the linear equivalence underlying `b`
   and its intertwining property, rewrites `Character.distribution μv τ hτ` as
   `Character.distribution μv ρ hρ`; both characters are taken with the same Haar measure `μv`.
   Part 1 of step 2, applied to the same `fv`, `fw`, right invariance `hfw`, `hf` and trace class
   hypothesis, is then exactly the goal.

The Lean proof needs no helper lemma of its own. The local instance `AddCommGroup A.Space` is
used in step 5: without it, elaborating `isAdmissible_comp_continuousMulEquiv` there times out
in instance search. The theorem's axioms are `propext`, `Classical.choice`
and `Quot.sound`.

## Dependencies

- `Langlands.TraceFormula.GeneralLinearCuspidalLocalComponentTraceStatement`: the statement
  proved and the definition `localRealizationPlaceRepresentation`.
- `Langlands.TraceFormula.GroupSchemeCuspidalIsotypicTraceFactorizationProof`:
  `groupSchemeCuspidalIsotypicTraceFactorization`.
- `Langlands.Automorphic.PresentedLocalComponentHilbertOccurrence`:
  `GroupSchemeFunctions.presentedLocalComponentEquivOfHilbertOccurrence`.
- `Langlands.Representation.CuspidalSupport.GroupTransport` (imported through the modules
  above): `isAdmissible_comp_continuousMulEquiv`.
- `Langlands.Representation.Character.Basic` (imported through the modules above):
  `Character.distribution_eq_of_equivariant`.
- `Langlands.GroupScheme.Reductive.Basic` (imported through the modules above):
  `IsConnectedReductive.smooth`.
- `Langlands.GroupScheme.GeneralLinear` (imported through the modules above):
  `GroupScheme.GeneralLinear.isAffine_groupScheme`.

## Correspondence with the sources

The statement page explains why the statement is true. `P` is a Hilbert tensor product
`π_v ⊗̂ π^v` because `GLₙ(F_v)` is of type I (G. B. Folland, *A course in abstract harmonic
analysis*, 2nd ed., 2015, Theorem 7.17, printed p. 237). The local component is identified with
the smooth vectors of `π_v` by the isotypy of the restriction to one factor (D. Flath,
*Decomposition of representations into tensor products*, 1979, registered
`flath-1979-tensor-products`, Theorem 1, printed pp. 179–180; the isotypy is the last sentence
of its proof, p. 180). In the literature this identification is part of the factorization of a
cuspidal automorphic representation (J. R. Getz and H. Hahn, *An introduction to automorphic
representations*, 2024, registered `getz-hahn-2024-automorphic-representations`: Theorem 9.7.3,
printed p. 265; Theorem 5.7.1 (Flath), printed p. 152; and (11.14), printed p. 300, which
decomposes the smooth vectors of a globally generic cuspidal representation of a quasi-split
reductive group `G`, realized on a closed subspace of `L²_cusp([G])`, as the tensor product of
the smooth vectors at the infinite places with the restricted tensor product of the local
factors at the finite places. Cuspidal automorphic representations of `GL_n` are globally
generic by the paragraph before Theorem 11.3.6, printed p. 298).

The implemented proof follows the shape of this argument without a Hilbert tensor product.
- The injective equivariant map `j` of step 4 realizes the local component inside `P` through
  the `L²` classes of the forms of `R`. This is the comparison of Getz–Hahn, Theorem 9.7.3,
  between automorphic forms and their classes in `L²_cusp`, restricted to the local action at
  `v`.
- The isotypy clause used in step 4 plays the part of Flath's isotypy: every smooth irreducible
  representation of `GLₙ(F_v)` occurring in `P` is equivalent to the local factor `ρ`. This
  matches the uniqueness of local factors up to isomorphism in Getz–Hahn, Theorem 5.7.1.
- (11.14) and Flath's theorem factor the representation itself. The Lean proof does not
  factor `P` as a tensor product, and it does not derive the trace identity from such a
  factorization. It takes the compressed trace identity, for split test functions with `fw`
  right invariant at `v`, from part 1 of
  `GroupSchemeCuspidalIsotypicTraceFactorizationStatement`, where the local factor is the
  representation `ρ` of step 2. The equivalence `τ ≃ ρ` of step 4 then identifies `ρ` with the
  Library's local component, and step 6 replaces the character of `ρ` by that of `τ`, because
  equivalent admissible representations have the same distribution character.

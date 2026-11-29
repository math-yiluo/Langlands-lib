# The local trace factor of a cuspidal summand of `Res_{L/K} GL_n` is the local tensor (proof)

Module `Langlands.TraceFormula.WeilGeneralLinearCuspidalLocalTensorTraceProof`, namespace
`Langlands.TraceFormula`. It contains two theorems and two private auxiliary definitions:

- `weilGeneralLinearCuspidalLocalTensorTrace :
  WeilGeneralLinearCuspidalLocalTensorTraceStatement.{u, uV}`, with the universes `u` and `uV`
  left free;
- `weilGeneralLinearCuspidalLocalTensorTrace_of_isotypic`: the same conclusion from the
  hypothesis `GroupSchemeCuspidalIsotypicTraceFactorizationStatement.{u}`.

The statement is in the module `Langlands.TraceFormula.WeilGeneralLinearCuspidalLocalTensorTraceStatement`
([statement page](WeilGeneralLinearCuspidalLocalTensorTraceStatement.md)). Let `L/K` be a finite
extension of number fields, `σ ∈ Aut(L/K)`, `W = Res_{L/K} GL_{r+1}`, `P` an irreducible
cuspidal summand of `L²` of `W`, realized through `Ψ` by a cuspidal operator realization `R`
over `L` with spectral presentation `D`, and `v` a finite place of `K` at which the local
components `D.localComponent w.1`, `w | v`, are irreducible and admissible. The statement says
that the local ordinary and twisted trace factors of `P` at `v` are the character and a twisted
character of the representation `ρv = ⨂_{w | v} D.localComponent w.1` of
`GL_{r+1}(K_v ⊗_K L)`, and that `ρv` is admissible.

`weilGeneralLinearCuspidalLocalTensorTrace` is
`weilGeneralLinearCuspidalLocalTensorTrace_of_isotypic` applied to the Library's
`groupSchemeCuspidalIsotypicTraceFactorization` (module
`Langlands.TraceFormula.GroupSchemeCuspidalIsotypicTraceFactorizationProof`). Its axioms are
`propext`, `Classical.choice` and `Quot.sound`.

## The proof of `weilGeneralLinearCuspidalLocalTensorTrace_of_isotypic`

The proof introduces all binders of the target and then argues as follows.

1. **Local structures.** It installs the local field structure on `K_v`
   (`CompletionPadic.topologicalData`), the module topology on `E_v = K_v ⊗_K L`, and the
   Hausdorff, locally compact, totally disconnected and Borel structures on `GL_{r+1}(E_v)`
   (`generalLinear_t2Space_of_finite` and its companions), exactly as the statement does. Let
   `φ = localPointsHomeomorph K L (r + 1) (.inr v) : W(K_v) ≃ₜ* GL_{r+1}(E_v)`. It transfers
   local compactness and total disconnectedness to `W(K_v)`. The Haar measure on `W(K_v)` is
   `μ₀ = φ⁻¹_* μv`, and `φ` is measure preserving from `μ₀` to `μv`.
2. **The local tensor.** `weilLocalTensor_admissible_irreducible` (module
   `Langlands.TraceFormula.WeilGeneralLinearCuspidalLocalTensorProperties`) shows that `ρv` is
   admissible and irreducible. This gives the admissibility witness `hP` of the conclusion.
   Its pullback `τ = ρv ∘ φ` to `W(K_v)` is admissible (`isAdmissible_comp_continuousMulEquiv`)
   and irreducible (`CuspidalSupport.isIrreducible_comp_of_surjective`).
3. **Occurrence.** `weilCuspidalLocalTensorOccurrence` (module
   `Langlands.TraceFormula.WeilGeneralLinearCuspidalLocalOccurrence`), applied to `Ψ`, `hΨ`,
   `P`, the closure hypothesis, `v`, `D` and `τ` with `hτ := rfl`, gives a nonzero linear map
   `j` from the tensor into `S`, with range in `P`, such that
   `j (τ y x) = πc (ofPlace K W (.inr v) y) (j x)`.
4. **Isotypic factorization.** The hypothesis
   `GroupSchemeCuspidalIsotypicTraceFactorizationStatement`, applied to the group `W`, the local
   Haar measure `μ₀`, the global measure `ν` and the summand `P`, gives a representation `ρ` of
   `W(K_v)` with admissibility `hρ`, the isotypy clause, an ordinary trace factorization and a
   twisted trace factorization. The isotypy clause, applied to the smooth irreducible `τ` and
   the occurrence `j` of step 3, gives a linear equivalence `E` from the tensor to the space of
   `ρ` with `E (τ y x) = ρ y (E x)`.
5. **Untwisted factor.** Take the functional `C` of the ordinary factorization. For a test
   function `fv` on `GL_{r+1}(E_v)`, apply that factorization to its pullback `fv ∘ φ`
   (`Hecke.TestFunction.pullback`); since `gv g = φ (atPlace K W (.inr v) g)`, the adelic test
   function is the same. The character of `ρ` equals that of `τ` by
   `Character.distribution_eq_of_equivariant` along `E`, and the character of `τ = ρv ∘ φ` at
   `fv ∘ φ` for `μ₀` equals the character of `ρv` at `fv` for `μv` by
   `character_pullback_groupIso` (module `Langlands.TraceFormula.LocalTraceGroupTransport`).
6. **Twisted factor.** Let `a = unitGaloisAut K L GL_{r+1} σ`, so that `Θ = adelicAut K a`, and
   let `θ = localAdelicAut K a (.inr v)` (module
   `Langlands.TraceFormula.AdelicLocalTwistTransport`). Then
   `φ (θ y) = entrywiseAut σv (r + 1) (φ y)`: unfold `θ y` as the projection of
   `Θ (ofPlace K W (.inr v) y)` and use `localPointsEquiv_atPlace_adelicAut` and
   `atPlace_ofPlace_same`. The lemmas `atPlace_adelicAut` and `adelicAut_ofPlace` are the
   compatibility hypotheses of the twisted factorization for `θ`. Given `hΘ`, `hΘμ` and the
   stability of `P` under `IΘ`, it yields a bijective `Av` on the space of `ρ` with
   `Av ∘ ρ(y) = ρ(θ y) ∘ Av` and a functional `C`. The private definition
   `transportTwistEquiv` builds from this the intertwiner `A = E⁻¹ ∘ Av ∘ E`, an isomorphism of
   `ρv` onto `ρv ∘ entrywiseAut σv (r + 1)`, that is a `SigmaIntertwiner σv (r + 1) ρv`. It
   satisfies `E ∘ A = Av ∘ E`, so `twistedDistribution_eq_of_equivariant` identifies the twisted
   distribution of `τ` with `A` and that of `ρ` with `Av`. Then
   `twistedDistribution_pullback_groupIso` moves it from `τ`, `μ₀` and `fv ∘ φ` to `ρv`, `μv`
   and `fv`, as in step 5.

Neither factor fixes a normalization of `C` or of the intertwiner: both come from the isotypic
factorization, and the Haar measure on `W(K_v)` is the transport of `μv`, so no rescaling
occurs.

## The two `run_tac` blocks

After specialization, the types of the occurrence theorem of step 3 and of the factorization
of step 4 contain auxiliary proof constants generated when those declarations were elaborated.
At the same positions, the types of `Ψ` and `P` in the target contain the constants
`WeilGeneralLinearCuspidalLocalTensorTraceStatement._proof_N` generated with the statement.
The propositions proved by the two kinds of constants are the same, so the terms are
definitionally equal by proof irrelevance, but the elaborator's unification of the full types
does not finish in reasonable time. Each `run_tac` block therefore does the following, in the
tactic framework (`Lean.Elab.Tactic`, `Lean.Meta`):

- it puts the type of the specialized hypothesis in weak head normal form and takes its first
  binder domain, and it takes the type of `Ψ` (respectively of `P`) with the `let`-bound `S`
  replaced by its value;
- the private function `diffAuxProofs` walks the two expressions in parallel and returns the
  pairs of subterms at which they differ and whose second component is an application of a
  constant `WeilGeneralLinearCuspidalLocalTensorTraceStatement._proof_N`;
- it replaces each such first component by the corresponding constant throughout the
  hypothesis type and adds the hypothesis with this new type and the original proof term
  (`MVarId.assert`).

The new type is definitionally equal to the old one by proof irrelevance, and the kernel checks
the final proof term. The blocks add no assumption and are not `#eval` or `run_cmd` commands.
The conditional theorem carries `set_option maxHeartbeats 6000000`, `maxRecDepth 4096` and
`linter.auxLemma false`.

## Sources

The statement models the local factor in Henniart–Lemaire, *Changement de base et induction
automorphe pour GL_n en caractéristique non nulle* (2011). In II.6.1, printed p. 118, the
algebra `E_v = E ⊗_F F_v` decomposes as `∏_{w | v} E_w`. In II.6.4, printed p. 120, the
spectral side of the twisted trace formula is a sum over representations of products, over the
places `v` of the base field, of local twisted traces of representations of `G(E_v)`, already
grouped over the places above `v`. The Proposition of
II.6.5, printed pp. 121–122, identifies the local intertwiners with the normalized ones; this
proof does not use that normalization. See the statement page for conventions. That the
grouped factor at `v` is the tensor of the given local components `D.localComponent w.1`,
`w | v`, is not taken from the source; it is the construction of steps 2–4 above.

Step 3 uses a finite stage of a restricted tensor product. Flath, *Decomposition of
representations into tensor products*, Proc. Sympos. Pure Math. 33, part 1 (1979), §2, printed
pp. 180–181, defines the restricted tensor product using finite stages and nonzero reference
vectors. Here `RestrictedTensor.reassemble` and a nonzero vector in the complementary restricted
tensor give the occurrence (module `Langlands.TraceFormula.WeilGeneralLinearCuspidalTensorOccurrence`).
Flath's Theorem 1, printed pp. 179–180, stated for two factors, is the source for the
admissibility and irreducibility of a finite tensor of irreducible admissible representations
used in step 2.

The local action of the Galois twist in step 6 is the general coordinate formula
`localPointsEquiv_atPlace_adelicAut`, valid at every place: the twist acts on
`GL_{r+1}(K_v ⊗_K L)` by `entrywiseAut σv (r + 1)`, that is by `id ⊗ σ` on the entries. Arthur–Clozel,
*Simple algebras, base change, and the advanced theory of the trace formula* (1989), Chapter 1,
§5, printed p. 48, writes its cyclic specialization: for `E = E_1 × ⋯ × E_1` the generator acts
on `G(E)` by the wrap-around formula used there to derive the σ-centralizer equations (5.1).

The proof follows steps 1–4 of "Why the statement is true" on the statement page. The isotypy
clause of `GroupSchemeCuspidalIsotypicTraceFactorizationStatement` replaces the comparison
through `id ⊗ λ` in step 3.

## Dependencies

- `Langlands.TraceFormula.WeilGeneralLinearCuspidalLocalTensorTraceStatement`: the statement
  proved.
- `Langlands.TraceFormula.GroupSchemeCuspidalIsotypicTraceFactorizationProof`:
  `groupSchemeCuspidalIsotypicTraceFactorization` (and its statement).
- `Langlands.TraceFormula.WeilGeneralLinearCuspidalLocalOccurrence`:
  `weilCuspidalLocalTensorOccurrence`; it imports
  `Langlands.TraceFormula.WeilGeneralLinearAdelicLocalCoordinates` and
  `Langlands.TraceFormula.WeilGeneralLinearCuspidalTensorOccurrence`.
- `Langlands.TraceFormula.WeilGeneralLinearCuspidalLocalTensorProperties`:
  `weilLocalTensor_admissible_irreducible`.
- `Langlands.TraceFormula.AdelicLocalTwistTransport`: `localAdelicAut`, `atPlace_adelicAut`,
  `adelicAut_ofPlace`.
- `Langlands.TraceFormula.LocalTraceGroupTransport`: `character_pullback_groupIso`,
  `twistedDistribution_pullback_groupIso`.
- `Langlands.BaseChange.PseudoCoefficient`: `twistedDistribution_eq_of_equivariant`; through the
  imports `Character.distribution_eq_of_equivariant` (module
  `Langlands.Representation.Character.Basic`), `localPointsHomeomorph` and
  `localPointsEquiv_atPlace_adelicAut` (module `Langlands.TraceFormula.GeneralLinearBaseChangeLocal`).

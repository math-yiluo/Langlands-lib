# The local trace factor of a cuspidal summand of `Res_{L/K} GL_n` at a place with one place above it (proof)

Module `Langlands.TraceFormula.WeilGeneralLinearCuspidalLocalTwistedTraceProof`, namespace
`Langlands.TraceFormula`. It contains two theorems, two private auxiliary definitions and five
`local instance`s:

- `weilGeneralLinearCuspidalLocalTwistedTrace :
  WeilGeneralLinearCuspidalLocalTwistedTraceStatement.{u, uV}`, with the universes `u` and `uV`
  left free;
- `weilGeneralLinearCuspidalLocalTwistedTrace_of_tensor`: the same conclusion from the
  hypothesis `WeilGeneralLinearCuspidalLocalTensorTraceStatement.{u, uV}`;
- the private definitions `singletonTensorRepresentationEquiv` and `compRepresentationEquiv`
  (below);
- `local instance`s of `AddCommGroup` on `RationalInvariantFunctions`,
  `ContinuousRationalFunctions`, `FiniteSmoothRationalFunctions`, `AutomorphicForms` and the
  carrier of a `LocalRealization`, each `Submodule.addCommGroup _`, as the statement modules
  declare them.
  They are not exported.

The statement is in the module
`Langlands.TraceFormula.WeilGeneralLinearCuspidalLocalTwistedTraceStatement`
([statement page](WeilGeneralLinearCuspidalLocalTwistedTraceStatement.md)). Let `L/K` be a finite
extension of number fields, `σ ∈ Aut(L/K)`, `W = Res_{L/K} GL_{r+1}`, `P` an irreducible
cuspidal summand of `L²` of `W`, realized through `Ψ` by a cuspidal operator realization `R`
over `L` with spectral presentation `D`, and `v` a finite place of `K` with exactly one place `w`
of `L` above it, at which `D.localComponent w.1` is irreducible and admissible. The statement says
that the pullback `PiV` of `D.localComponent w.1` to `GL_{r+1}(K_v ⊗_K L)`, along the
`w`-component of `finiteTensorMap v`, is admissible and that the local ordinary and twisted trace
factors of `P` at `v` are the character of `PiV` and the twisted character of `PiV` for some
`SigmaIntertwiner` for `σv = id ⊗ σ`.

`weilGeneralLinearCuspidalLocalTwistedTrace` is `weilGeneralLinearCuspidalLocalTwistedTrace_of_tensor`
applied to the Library's `weilGeneralLinearCuspidalLocalTensorTrace` (module
`Langlands.TraceFormula.WeilGeneralLinearCuspidalLocalTensorTraceProof`), which proves
`WeilGeneralLinearCuspidalLocalTensorTraceStatement`. Its axioms are `propext`,
`Classical.choice` and `Quot.sound`.

## The private definitions

- `singletonTensorRepresentationEquiv j n h ρ`: for a subsingleton index type `J` with an
  element `j`, ring maps `h i : B →+* C i` and representations `ρ i` of `GL_n(C i)` on `V i`, an
  equivalence of representations of `GL_n(B)` from `tensorPullbackRepresentation n h ρ` on
  `⨂[ℂ] i, V i` to `(ρ j).comp (Matrix.GeneralLinearGroup.map (h j))` on `V j`. Its linear
  equivalence is Mathlib's `PiTensorProduct.subsingletonEquiv j`, which sends a pure tensor
  `⨂ₜ i, x i` to `x j`. The intertwining identity is checked on pure tensors
  (`PiTensorProduct.ext`), where both sides are `ρ j (h j g) (x j)` by
  `PiTensorProduct.map_tprod` and `PiTensorProduct.subsingletonEquiv_apply_tprod`.
- `compRepresentationEquiv e θ`: an equivalence `e` of representations `ρ ≅ π` of a monoid `G`
  is also an equivalence `ρ ∘ θ ≅ π ∘ θ` for a monoid homomorphism `θ : H →* G`, with the same
  linear equivalence.

## The proof of `weilGeneralLinearCuspidalLocalTwistedTrace_of_tensor`

The proof unfolds both proposition definitions, introduces all binders of the target and argues
as follows.

1. **Local structures.** It installs on `K_v`, `E_v = K_v ⊗_K L` and `GL_{r+1}(E_v)` the same
   local field structure, module topology, Hausdorff, locally compact, totally disconnected and
   Borel structures as the target statement (`CompletionPadic.topologicalData`,
   `generalLinear_t2Space_of_finite` and its companions).
2. **The singleton.** Let `J = FinitePlacesAbove L v`, `V q` the space of
   `D.localComponent q.1`, `h q` the evaluation at `q` composed with `finiteTensorMap v`, and
   `ρ q` the representation of `D.localComponent q.1`. Then
   `ρv = tensorPullbackRepresentation (r + 1) h ρ` is the representation of
   `WeilGeneralLinearCuspidalLocalTensorTraceStatement`. The uniqueness hypothesis
   `∀ w', w' = w` makes `J` a subsingleton, so `singletonTensorRepresentationEquiv w` gives an
   equivalence of representations `E : ρv ≅ PiV`; its target is `PiV` by definition. The same
   hypothesis, by rewriting `q = w`, turns the irreducibility and admissibility of
   `D.localComponent w.1` into the hypothesis of the tensor statement that these hold at every
   place `q` above `v`.
3. **The tensor statement.** The hypothesis is applied to the same data as the target: the
   fields, `σ`, `r`, `hPD`, `hG`, the central data, the Haar measure `ν`, the summand `P` with its
   hypotheses, `R`, `Ψ`, `hΨ`, the closure hypothesis, `v`, the Haar measure `μv` on
   `GL_{r+1}(E_v)` and `D`. Before that, its type is re-asserted with the auxiliary proof
   constants of the target (next section). It gives the admissibility `hρ` of `ρv`, an ordinary
   factorization and a twisted factorization for `ρv`.
4. **Admissibility.** `Langlands.isAdmissible_of_equiv E hρ` (module
   `Langlands.Representation.Smooth.Admissibility.EquivalenceProof`) proves that `PiV` is
   admissible; this is the witness `hP` of the conclusion.
5. **Untwisted factor.** The functional `C` is the one of the ordinary factorization for `ρv`.
   For each pair `fv`, `fw` the traces are the same, and
   `Character.distribution_eq_of_equivariant` (module
   `Langlands.Representation.Character.Basic`), applied to the linear equivalence of `E` and its
   intertwining identity `E (ρv g x) = PiV g (E x)`, gives
   `Character.distribution μv ρv hρ = Character.distribution μv PiV hP`.
6. **Twisted factor.** Given `hΘ`, `hΘμ` and the stability of `P` under `IΘ`, the twisted
   factorization for `ρv` gives `A : SigmaIntertwiner σv (r + 1) ρv`, an isomorphism of `ρv`
   onto `ρv ∘ entrywiseAut σv (r + 1)`, and a functional `C`. The intertwiner for `PiV` is the
   composite `A' = E.symm.trans (A.trans (compRepresentationEquiv E θ))` with
   `θ = (entrywiseAut σv (r + 1)).toMonoidHom`, that is, `E ∘ A ∘ E⁻¹`. It is an isomorphism of
   `PiV` onto `PiV ∘ entrywiseAut σv (r + 1)`, that is, a `SigmaIntertwiner σv (r + 1) PiV`. It
   satisfies `E ∘ A = A' ∘ E`, so `Langlands.BaseChange.twistedDistribution_eq_of_equivariant`
   (module `Langlands.BaseChange.PseudoCoefficient`) gives
   `twistedDistribution μv ρv hρ A = twistedDistribution μv PiV hP A'`. The functional `C` is
   unchanged.

In both factors the Haar measures `ν` and `μv`, the test functions `fv` and `fw`, the
compressions to `P` and their trace-class hypotheses are those of the target; only the local
representation is replaced by the equivalent `PiV`. No normalization of `C` or of the
intertwiner is chosen.

## The `run_tac` block

After specialization to the global data, the type of the tensor hypothesis contains auxiliary
proof constants `WeilGeneralLinearCuspidalLocalTensorTraceStatement._proof_N`, generated when
that statement was elaborated. At the same positions, the target's types contain the constants
`WeilGeneralLinearCuspidalLocalTwistedTraceStatement._proof_N` generated with the target. The
corresponding constants prove the same propositions, so the terms are definitionally equal by
proof irrelevance. The `run_tac` block makes the two types agree syntactically, so that the
hypothesis applies to the target's data without unifying the large dependent types up to proof
irrelevance. In the tactic framework (`Lean.Elab.Tactic`, `Lean.Meta`), the block puts the type
of the specialized hypothesis in weak head normal form, replaces each constant
`WeilGeneralLinearCuspidalLocalTensorTraceStatement._proof_N` by
`WeilGeneralLinearCuspidalLocalTwistedTraceStatement._proof_N` with the same suffix, and adds the
hypothesis with this new type and the original proof term (`MVarId.assert`). The kernel checks
the definitional equality of the two types when it checks the proof term. The block adds no
assumption and changes no data; it is not an `#eval` or `run_cmd` command. The conditional
theorem carries `set_option maxHeartbeats 1500000` and `set_option linter.auxLemma false`.

## Sources

The singleton specialization is internal to the Library: it derives the statement at a place
with one place above it from the statement for all places, through the canonical isomorphism of
a tensor product over a one-element index set with its factor. The mathematical source context
of the two statements is the following.

- Henniart–Lemaire, *Changement de base et induction automorphe pour GL_n en caractéristique non
  nulle* (2011), §II.6. The setting (II.6.1, printed p. 118) is a cyclic extension `E/F` of
  global function fields of degree `d` with generator `σ` of `Gal(E/F)`, `G = GL_n`, and
  `E_v = E ⊗ F_v = ∏_{w | v} E_w` for each place `v` of `F`. In II.6.4, printed p. 120, the
  space `L⁰_χ(G, E)` consists of the cuspidal automorphic forms on `G(𝔸_E)` that transform by
  the fixed central character `χ` under `Z(𝔸_E)`, and `I_σ ξ (g) = ξ(g^σ)`. The trace of
  `R⁰_χ(φ) ∘ I_σ` is a sum over the cuspidal `Π` in `L⁰_χ(G, E)` with `Π^σ = Π` of products
  over the places `v` of `F` of local twisted traces `tr(Π_v(φ_v) ∘ A_{Π_v})`, where the
  isomorphism `A_Π` of `Π` onto `Π^σ` induced by `I_σ` decomposes as a tensor product of local
  isomorphisms of the `σ`-stable local components, representations of `G(E_v)`. For a
  `σ`-stable generic smooth irreducible representation, II.4.1, printed p. 82, defines the
  normalized intertwiner `I_σ(Π_v)` by `λ ∘ I_σ(Π_v) = λ` for the Whittaker functionals `λ`. The
  Proposition of II.6.5, printed pp. 121–122, whose proof starts from a `σ`-stable cuspidal `Π`
  in `L⁰_χ(G, E)`, shows that the restriction `I_σ(Π)` of `I_σ` is the restricted tensor product
  over the places `v` of `F` of the Whittaker-normalized local intertwiners `I_σ(Π_v)`, so that
  one can take `A_{Π_v} = I_σ(Π_v)`. This is source context for the two Library statements,
  which are formulated over number fields on the cuspidal subspace of `L²` of
  `PositiveRationalQuotient K W T i` rather than with a fixed central character, split off one
  place `v` of the base field with an arbitrary complementary functional, assume the stability
  of `P` under `IΘ` in the twisted part and assert an unnormalized intertwiner (a
  `SigmaIntertwiner`). This proof uses no normalization.
- D. Flath, *Decomposition of representations into tensor products*, Proc. Sympos. Pure Math.
  33, part 1 (1979), Theorem 1, printed pp. 179–180: for locally compact totally disconnected
  groups `G_1`, `G_2`, the tensor product of admissible irreducible representations of `G_1` and
  `G_2` is an admissible irreducible representation of `G_1 × G_2`, and every admissible
  irreducible representation of `G_1 × G_2` is of this form. With one place above `v` the
  local group `GL_{r+1}(E_v)` has a single factor `GL_{r+1}(L_w)`, and the tensor
  decomposition reduces to the identification of a one-factor tensor product with its factor.

The statement page argues through the isotypic comparison with `id ⊗ λ` in its step 3; this
proof instead specializes the tensor statement, whose proof is described on its own page.

## Dependencies

- `Langlands.TraceFormula.WeilGeneralLinearCuspidalLocalTwistedTraceStatement`: the statement
  proved.
- `Langlands.TraceFormula.WeilGeneralLinearCuspidalLocalTensorTraceProof`:
  `weilGeneralLinearCuspidalLocalTensorTrace`, and through it the statement
  `WeilGeneralLinearCuspidalLocalTensorTraceStatement` with `tensorPullbackRepresentation`.
- `Langlands.BaseChange.PseudoCoefficient`: `twistedDistribution_eq_of_equivariant`; through
  the imports `Character.distribution_eq_of_equivariant` (module
  `Langlands.Representation.Character.Basic`) and `SigmaIntertwiner` (module
  `Langlands.BaseChange.TwistedCharacter`).
- `Langlands.Representation.Smooth.Admissibility.EquivalenceProof`: `isAdmissible_of_equiv`.
- Mathlib: `PiTensorProduct.subsingletonEquiv` and `PiTensorProduct.subsingletonEquiv_apply_tprod`.

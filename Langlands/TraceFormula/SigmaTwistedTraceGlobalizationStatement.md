# A σ-stable cusp with nonzero twisted trace at a given test function (statement)

Module `Langlands.TraceFormula.SigmaTwistedTraceGlobalizationStatement`, namespace
`Langlands.TraceFormula`. It contains one proposition definition and no proof:

- `Langlands.TraceFormula.SigmaTwistedTraceGlobalizationStatement.{uF, uE, uR, uW}`.

In words: let `E/F` be a cyclic extension of number fields of degree `l` (any `l ≥ 1`) with
generator `σ`, in which every infinite place of `F` splits completely. Let `v` be a finite place
of `F` with only one place `w` of `E` above it, and let `v₁, v₂, v₃` be three distinct finite
places of `F`, all different from `v`, that split completely in `E`. Let `n = r + 1`, let `μ` be
a Haar measure on `GL_n(F_v ⊗_F E)` and `φ` a smooth compactly supported function on
`GL_n(F_v ⊗_F E)`. Suppose that some irreducible admissible representation `τ` of
`GL_n(F_v ⊗_F E)` and some isomorphism `A` of `τ` onto its `σ`-conjugate have
`tr(τ(φ) ∘ A) ≠ 0`. Then there is a cuspidal automorphic representation `Π` of `GL_n(𝔸_E)` with
unitary central character, isomorphic to its `σ`-conjugate, whose local components at all
places above `v₁` and above `v₂` are supercuspidal, and whose local component `Π_w` is
irreducible, admissible and has `tr(Π_w(φ) ∘ A') ≠ 0` for some isomorphism `A'` of `Π_w` onto
its `σ`-conjugate (`Π_w` read on `GL_n(F_v ⊗_F E)` through `F_v ⊗_F E ≅ E_w`).

Neither a central character nor a condition on the orbital integrals of `φ` appears. The
statement is the Library's `Langlands.TraceFormula.SigmaEllipticTwistedTraceGlobalizationStatement`
(module `Langlands.TraceFormula.SigmaEllipticTwistedTraceGlobalizationStatement`) without its
character `χ` of the centre, without the hypotheses `‖χ z‖ = 1`,
`SigmaOrbitalIntegralsVanishOffElliptic σv l μ ⇑φ` and `HasCentralCharacterRep τ χ`, and without
the conclusion `HasCentralCharacterRep PiV χ`. It is the form of the global trace-formula step of
Henniart–Lemaire 2011, II.6.16 (printed pp. 131–132), and Arthur–Clozel 1989, Chapter 1,
Lemma 2.5 and §6.3 (printed pp. 13–15, 54–57), that the simple twisted trace formula on
`GL_n(E) A⁺ \ GL_n(𝔸_E)` gives directly, where no central character is fixed. It is derived
content, formulated for this Library; see "Provenance".

The module declares five `local instance`s of `AddCommGroup`: on the Library's form spaces
`Langlands.Automorphic.RationalInvariantFunctions`, `ContinuousRationalFunctions`,
`FiniteSmoothRationalFunctions` and `AutomorphicForms`, and on the carrier `A.Space` of a
`LocalRealization`. They are `Submodule.addCommGroup _`, as in the Library's
`Langlands.Automorphic.SupercuspidalComponent`. They are not exported.

## Setting and notation

The global data (`F`, `E`, `σ`, `l`, `IsCyclicAlgebra`, `IsCyclicShiftSplit`, `v`, `w`, `v₁`,
`v₂`, `v₃`, `CuspidalOperatorRealization`, `CuspidalSpectralPresentation`,
`HasUnitaryCentralCharacter`, `IsGaloisStable`, `LocalRealization.IsSupercuspidal`,
`IsIrreducible`, `IsAdmissible`) and the local data at `v` (`F_v := v.adicCompletion F` with the
local field structure of `CompletionPadic.topologicalData v`, `E_v := F_v ⊗[F] E` with its module
topology over `F_v`, `σv := Algebra.TensorProduct.congr AlgEquiv.refl σ`, and the map
`h := (Pi.evalRingHom _ w).comp (finiteTensorMap v).toRingHom : E_v → E_w`, a ring isomorphism
because `w` is the only place above `v`) are those of
`SigmaEllipticTwistedTraceGlobalizationStatement`, written in the Lean in the same way; its
Markdown and that of `Langlands.TraceFormula.SigmaDiscreteTwistedGlobalizationStatement`
describe them. In addition:

- `GL_{r+1}(E_v)` carries the topology from `E_v` and the Borel σ-algebra; it is Hausdorff,
  locally compact and totally disconnected (`generalLinear_t2Space_of_finite`,
  `generalLinear_locallyCompactSpace_of_finite`,
  `generalLinear_totallyDisconnectedSpace_of_finite`, module
  `Langlands.Group.GL.LocalFieldTopology`).
- `μ` is a Haar measure on `GL_{r+1}(E_v)` (`μ.IsHaarMeasure`), and
  `φ : SchwartzBruhat (GeneralLinear (r + 1) E_v)` (module `Langlands.HarmonicAnalysis.Basic`)
  is a locally constant compactly supported complex function.
- `τ : Representation ℂ (GeneralLinear (r + 1) E_v) W` on `W : Type uR`, with `IsAdmissible τ`
  and `τ.IsIrreducible`.
- `A : SigmaIntertwiner σv (r + 1) τ` (module `Langlands.BaseChange.TwistedCharacter`): an
  isomorphism of `τ` onto `τ ∘ entrywiseAut σv (r + 1)`.
- `twistedDistribution μ τ hτ A.toLinearMap φ` (module
  `Langlands.BaseChange.TwistedCharacter.Basic`): the trace of the finite-rank operator
  `τ(φ) ∘ A`, where `τ(φ) = ∫ φ(g) τ(g) dμ(g)`.
- `PiV := (P.localComponent w.1).representation.comp (Matrix.GeneralLinearGroup.map h)`: the
  component `Π_w` read on `GL_{r+1}(E_v)`.

## Statement

For all `F`, `E`, `σ`, `l`, `v`, `w`, `v₁`, `v₂`, `v₃`, `r` with the hypotheses of
`SigmaEllipticTwistedTraceGlobalizationStatement` (`IsCyclicAlgebra σ l`; every infinite place
of `F` split by `IsCyclicShiftSplit`; `w` the only place above `v`; `v₁, v₂, v₃` pairwise
distinct and different from `v`; `IsCyclicShiftSplit F E (vᵢ.adicCompletion F) σ l` for
`i = 1, 2, 3`), and for all `μ`, `φ`, `W`, `τ`, `hτ`, `A` as above with `τ.IsIrreducible` and
`twistedDistribution μ τ hτ A.toLinearMap φ ≠ 0`, there are
`T : CuspidalOperatorRealization E r` and `P : CuspidalSpectralPresentation.{uE, uW} T` such that

- `ClassFieldTheory.Global.RelativeWeilGroup.HasUnitaryCentralCharacter T`;
- `T.isoClass.IsGaloisStable σ`;
- `(P.localComponent w₁.1).IsSupercuspidal` for every `w₁ : FinitePlacesAbove E v₁`, and
  `(P.localComponent w₂.1).IsSupercuspidal` for every `w₂ : FinitePlacesAbove E v₂`;
- `(P.localComponent w.1).IsIrreducible` and `(P.localComponent w.1).IsAdmissible`;
- there are `hP : IsAdmissible PiV` and `A' : SigmaIntertwiner σv (r + 1) PiV` with
  `twistedDistribution μ PiV hP A'.toLinearMap φ ≠ 0`.

The binders appear in the Lean in the order of `SigmaEllipticTwistedTraceGlobalizationStatement`
with the four removed items left out: up to `r` and the local data at `v`, then `μ` with
`[μ.IsHaarMeasure]`, `φ`, `W` with its instances, `τ`, `hτ`, irreducibility, `A` and the
nonvanishing. The universe `uR` of `W` and the universe `uW` of the local spaces of `P` are
independent.

Remarks on the form.

- **No central character.** The simple twisted trace formula proved in the Library
  (`Langlands.TraceFormula.GeneralLinearSimpleTwistedTraceFormulaStatement` and its rational
  `σ`-elliptic form `GeneralLinearRationalEllipticTwistedTraceFormulaStatement`) is an identity on
  `L²(GL_n(E) A⁺ \ GL_n(𝔸_E))`, with no fixed central character. The cuspidal spectrum there
  consists of the cuspidal representations whose central characters are trivial on `A⁺`, hence
  unitary, and the formula is applied to compactly supported test functions, `φ` itself at `v`.
  This statement records what that formula gives. A central character `χ` at `w` is fixed
  afterwards, by a central average of `φ` against `χ` and an unramified `σ`-invariant twist of the
  cusp; that is how `SigmaEllipticTwistedTraceGlobalizationStatement` is obtained from this one.
- **No condition on the orbital integrals of `φ`.** In the sources the function at `v` has
  `σ`-orbital integrals vanishing at every `σ`-regular element that is not `σ`-elliptic (the
  Library's `SigmaOrbitalIntegralsVanishOffElliptic` says exactly this; nothing is required at
  elements that are not `σ`-regular), and the argument uses a `σ`-elliptic `δ₀` with nonzero
  orbital integral. Here the nonvanishing `tr(τ(φ) ∘ A) ≠ 0` gives, through the
  local integrability of the twisted character of `τ` and the twisted Weyl integration formula,
  a `σ`-regular `δ₀` (not necessarily `σ`-elliptic) at which the `σ`-orbital integral of `φ` is
  nonzero, and by local constancy of twisted orbital integrals on the `σ`-regular set the same
  holds on an open neighbourhood of `δ₀`. The global element is then `σ`-elliptic because of the
  conditions at `v₁` and `v₃`, as in Arthur–Clozel. Dropping the condition makes the statement
  stronger, and it is what the central averaging above needs: the averaged function is a finite
  combination of central translates of slices of `φ`, and the condition on orbital integrals is
  not available for the slices.
- **Three split places.** As in `SigmaEllipticTwistedTraceGlobalizationStatement`: `v₁` and `v₂`
  carry functions that detect supercuspidal components (in Arthur–Clozel, condition (3′),
  printed p. 14, these are matrix coefficients of a supercuspidal representation; step 2 below
  uses a different split tensor), and `v₃` carries supports with regular elliptic images in
  `PGL_n` (condition (4′)) and the restriction that isolates one term of the geometric side.
- **What is not claimed.** Nothing is said about `Π` at `v₃` or at the other places, about the
  central character of `Π_w`, about the normalization of `A'`, or about uniqueness of `Π`.

## Why the statement is true

The argument is that of Henniart–Lemaire II.6.16 (printed pp. 131–132) up to the existence of the
cusp `Π'`, with split auxiliary places as in Arthur–Clozel, Chapter 1, Lemma 2.5 and the proof of
Proposition 2.7 (printed pp. 13–17), and with the trace formula without central character.

1. **The function at `v`.** From `tr(τ(φ) ∘ A) ≠ 0`, the local integrability of the twisted
   character of `τ` and the twisted Weyl integration formula (Henniart–Lemaire II.2.10, formula
   (1), printed p. 72), some `σ`-regular `δ₀ ∈ GL_n(E_v)` has `Φ(φ, δ₀) ≠ 0`; by local constancy of
   twisted orbital integrals on the `σ`-regular set (Arthur–Clozel, Chapter 1, printed p. 17), the
   same holds on an open neighbourhood `U` of `δ₀`.
2. **Split places.** At `v₁` and `v₂` write `GL_n(F_{vᵢ} ⊗_F E) ≅ GL_n(F_{vᵢ})^l`, with `σ`
   acting by the cyclic shift of the factors. The function there is a split tensor
   `f ⊗ e ⊗ ⋯ ⊗ e`. The first factor `f` is a compactly supported smooth function on
   `GL_n(F_{vᵢ})` with vanishing constant terms along all proper parabolics, such that
   `π(f) ≠ 0` forces an irreducible admissible `π` to be supercuspidal, and whose orbital integrals
   are nonzero on a nonempty open set of regular elliptic elements. Each of the other `l − 1`
   factors is the normalized indicator `e` of a compact open subgroup `K` under which `f` is
   right invariant. Then the convolution product of the factors is `f * e * ⋯ * e = f`. At a
   `σ`-regular element the `σ`-orbital integral of the split tensor is the ordinary orbital
   integral of this convolution product at the norm (Arthur–Clozel, Chapter 1, §5, printed
   pp. 48–49). So the `σ`-orbital integrals vanish at every `σ`-regular element whose norm is not
   elliptic, by the vanishing constant terms of `f`; this says nothing at elements that are not
   `σ`-regular. They are also nonzero on a nonempty open set of `σ`-elliptic elements. A
   representation `ρ₁ ⊗ ⋯ ⊗ ρ_l` with nonzero twisted trace against this tensor has
   `ρⱼ(f) ≠ 0` for every `j`, so all its factors are supercuspidal. This replaces Arthur–Clozel's
   condition (3′) (printed p. 14), in which each of the `l` factors at the split place is a matrix
   coefficient of one and the same supercuspidal representation `π`. Here only the first factor
   detects supercuspidality, the others are idempotents, and no supercuspidal representation is
   prescribed. At `v₃` the function is a split tensor whose factor supports have product inside
   the set of elements with regular elliptic image in `PGL_n(F_{v₃})`, as in condition (4′)
   (printed p. 14), supported near an element with regular elliptic norm.
3. **The global element and isolation.** By weak approximation there is `δ ∈ GL_n(E)` close to
   `δ₀` at `v` and to the chosen elements at `v₁, v₂, v₃`. It is `σ`-elliptic (the Library's
   `Langlands.TraceFormula.WeilGeneralLinearRationalSigmaEllipticity`), and shrinking the
   supports at `v₃` and at finitely many further places leaves only the class of `δ` on the
   geometric side, with a nonzero coefficient.
4. **The trace formula.** The rational `σ`-elliptic form of the simple twisted trace formula then
   gives a `σ`-stable cuspidal `Π'` of `GL_n(𝔸_E)` with central character trivial on `A⁺` and a
   nonzero twisted trace of the global test function, hence `tr(Π'_w(φ) ∘ A_{Π'_w}) ≠ 0` and
   supercuspidal components above `v₁` and `v₂`.
5. **The presentation.** A presentation `P` of `Π'` with local spaces in the universe `uW` and
   irreducible admissible components is obtained in three steps from the Library:
   `Langlands.Automorphic.cuspidalIrreducibleAdmissibleFiniteSliceExistence` (module
   `Langlands.Automorphic.CuspidalAdmissible.Existence`) gives an irreducible admissible finite
   slice of the realization; `CuspidalOperatorRealization.exists_presentation_of_finiteSlice`
   (module `Langlands.Automorphic.CuspidalSlicePresentation`) assembles a spectral presentation
   from it whose local components are all irreducible and admissible; and
   `CuspidalSpectralPresentation.exists_small` (module
   `Langlands.Automorphic.CuspidalPresentationUniverse`) moves its local spaces to the universe
   `uW`, keeping irreducibility and admissibility.

## Provenance

This is derived content, formulated for this Library. It is the part of the proof of
Henniart–Lemaire, *Changement de base et induction automorphe pour `GL_n` en caractéristique
non nulle*, Mém. SMF 124 (2011), II.6.16 (printed pp. 131–132), that produces, from a function at
`v₀` with a nonzero twisted orbital integral, a `σ`-stable cuspidal `Π'` with
`tr(Π'_{v₀}(φ_{v₀}) ∘ A_{Π'_{v₀}}) ≠ 0`, for the trace formula without central character. The split
auxiliary places follow Arthur–Clozel, *Simple algebras, base change, and the advanced theory of
the trace formula*, Annals of Mathematics Studies 120 (1989), Chapter 1, Lemmas 2.4–2.6 (printed
pp. 13–15), the proof of Proposition 2.7 (printed pp. 16–17) and §6.3 (b) (printed pp. 56–57).
The PDF page is the printed page plus 8 for Henniart–Lemaire and plus 14 for Arthur–Clozel.

Differences from the sources, none of which changes the content of the argument: no central
character is fixed; the function at `v` is any Schwartz–Bruhat function with nonzero twisted
trace on some irreducible admissible `σ`-stable representation, rather than a pseudo-coefficient
or a function whose orbital integrals vanish off the `σ`-elliptic set; the auxiliary places are
split as in Arthur–Clozel; and the degree `l` is arbitrary.

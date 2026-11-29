# Coordinates of the Weil adelic comparison at the places of the extension

Module `Langlands.TraceFormula.WeilGeneralLinearAdelicLocalCoordinates`, namespace
`Langlands.TraceFormula`. It contains one definition, five public theorems and five private
lemmas:

- `weilGeneralLinearAdelicMap K L n`;
- `weilGeneralLinearAdelicMap_surjective`;
- `weilGeneralLinearAdelicMap_finite`;
- `weilGeneralLinearAdelicMap_ofPlace_infinite`;
- `weilGeneralLinearAdelicMap_ofPlace_finite_of_ne`;
- `weilGeneralLinearAdelicMap_ofPlace_ofFinite`.

## Setting

`L/K` is a finite extension of number fields and `W = Res_{L/K} GL_n` is the Library's Weil
restriction `weilGroup K L GL_n`. `AdelicGroupPoints K W` is `W(𝔸_K)`, `AdelicGL L n` is
`GL_n(𝔸_L)`, with finite part `FiniteAdelicGL L n` and local projections
`FiniteAdelicGL.localProjection L n w` at finite places `w` of `L`. For a place `i` of `K`,
`atPlace K W i` and `ofPlace K W i` are the projection to and the insertion from `W(K_i)`, and
`localPointsEquiv K L n i : W(K_i) ≃* GL_n(K_i ⊗_K L)` is the Library's identification of the
local points. For a finite place `v` of `K`, `finiteTensorMap v : K_v ⊗_K L → ∏_{w | v} L_w` is
the completed tensor comparison and `FinitePlacesAbove L v` the type of finite places of `L`
above `v`.

## Statements

- `weilGeneralLinearAdelicMap K L n : W(𝔸_K) →* GL_n(𝔸_L)` is the composite of
  `AdelicGaloisUnit.weilAdelicEquiv`, the adelic point map of the base-change isomorphism
  `GroupScheme.GeneralLinear.baseChangeIso (Fin n) (Spec.algebraMap K L)` and
  `GeneralLinearGroupPoints.adelicHomeomorph L n`. It is, as a group homomorphism, the map `Φ`
  used in `Langlands.TraceFormula.GeneralLinearWeilAdelicTwistStatement` and in
  `IsWeilFormClass` (module
  `Langlands.TraceFormula.WeilGeneralLinearCuspidalSummandRealizationStatement`).
- `weilGeneralLinearAdelicMap_surjective`: it is surjective.
- `weilGeneralLinearAdelicMap_finite`: for a finite place `v` of `K`, a place `w` above `v` and
  `x ∈ W(𝔸_K)`, the `w`-component of the finite part of the image of `x` is the matrix obtained
  by applying the `w`-component of `finiteTensorMap v` to the entries of
  `localPointsEquiv K L n (.inr v) (atPlace K W (.inr v) x)`.
- `weilGeneralLinearAdelicMap_ofPlace_infinite`: for `y ∈ W(K_v)`, `v` finite, the infinite part
  of the image of `ofPlace K W (.inr v) y` is `1`.
- `weilGeneralLinearAdelicMap_ofPlace_finite_of_ne`: at a finite place `w` of `L` not above `v`,
  the `w`-component of the image of `ofPlace K W (.inr v) y` is `1`.
- `weilGeneralLinearAdelicMap_ofPlace_ofFinite`: hence the image of `ofPlace K W (.inr v) y`
  lies in the finite adelic subgroup: it equals `AdelicGL.ofFinite` of its finite part.

So a point inserted at a finite place `v` of `K` becomes, in `GL_n(𝔸_L)`, the finite adele
with components given by `finiteTensorMap v` at the places above `v` and `1` everywhere else.

## Proof

Surjectivity: the base-change isomorphism has an inverse, and the adelic point map of the
inverse is a right inverse of the adelic point map (`AdelicGroupAutomorphism.map_comp_apply`,
`AdelicGroupAutomorphism.map_id_apply`); the other two factors are equivalences.

For the coordinates, the base-change isomorphism preserves every matrix entry
(`GroupScheme.GeneralLinear.baseChangeIso_hom_entry`), which gives the private lemma
`affineMatrix_baseChange`. Hence (private `adelicMap_eq_map_tensor`) the image of `x` is the
matrix obtained by applying `numberFieldAdeleTensorMap K L : L ⊗_K 𝔸_K → 𝔸_L` to the
`L ⊗_K 𝔸_K`-valued entries of the Weil point of `x`. On the side of `W(K_i)`, the Weil point at
`i` is obtained from the adelic one by projecting the entries to `L ⊗_K K_i`, by the naturality
of `AffineWeil.pointsEquiv` and `affinePointsBaseChangeMulEquiv` (private
`groundPoints_atPlace`). The private lemma `adelicMap_local_of_factor` combines the two: if a
ring map `a` from the local algebra at `i` to `L_j` satisfies the coordinate identity
`adeleProjection L j ∘ numberFieldAdeleTensorMap = a ∘ localSwap ∘ (id ⊗ adeleProjection K i)`
on `L ⊗_K 𝔸_K`, then the `j`-component of the image of `x` is `a` applied to the entries of
`localPointsEquiv K L n i (atPlace K W i x)`. At a finite place `w` above `v`, the coordinate
identity for the `w`-component of `finiteTensorMap v` is checked on pure tensors with
`numberFieldAdeleTensorMap_tmul_finite`, `finiteTensorMap_tmul` and `completionMap_under_eq`,
and extended by additivity; this gives `weilGeneralLinearAdelicMap_finite`. At an infinite place
`w` of `L` the same argument with `infiniteTensorMap` gives the private
`weilGeneralLinearAdelicMap_infinite`. Since `ofPlace K W (.inr v) y` has coordinate `1` at
every place other than `v` (`atPlace_ofPlace_of_ne`), these two formulas give the identity at
all infinite places and at all finite places not above `v`. The last theorem follows from
`AdelicGL.pair_projections`.

The module sets `backward.isDefEq.respectTransparency false` for the whole file, and
`weilGeneralLinearAdelicMap_ofPlace_infinite` carries `synthInstance.maxHeartbeats 400000` and
`maxRecDepth 16384`, which instance synthesis for the identity of the archimedean local
matrix groups needs.

## Provenance

This is derived content: the identification `𝔸_K ⊗_K L = 𝔸_L`, applied to matrix entries,
restricted to one place of `K`, where it becomes `K_v ⊗_K L = ∏_{w | v} L_w`. It is the
compatibility used in step 2 of "Why the statement is true" in the Markdown of
`Langlands.TraceFormula.WeilGeneralLinearCuspidalLocalTensorTraceStatement`; the restriction of
scalars `Res_{E/F} GL_n(𝔸_F) = GL_n(𝔸_E)` is Getz–Hahn, *An introduction to automorphic
representations* (2024), §13.4, printed p. 350. The decomposition `E_v = ∏_{w | v} E_w` of
`E ⊗_F F_v` over the places above `v` is stated in Henniart–Lemaire, *Changement de base et
induction automorphe pour GL_n en caractéristique non nulle* (2011), II.6.1, printed p. 118.
Arthur–Clozel, *Simple algebras, base change, and the advanced theory of the trace formula*
(1989), Chapter 1, §5, printed p. 48, gives the corresponding coordinates in the cyclic case,
`E = E_1 × ⋯ × E_1`, with the generator acting on `G(E)` by the wrap-around formula. For the
spectral application, the factorization of the global twisting operator into local
intertwiners, see the proof of Theorem I.6.2 there, printed pp. 56–57. The module computes
coordinates only; it makes no cyclicity or Galois assumption and chooses no Haar measure.

## Dependencies

- `Langlands.TraceFormula.GeneralLinearWeilAdelicTwistStatement`: the setting of the comparison
  map `Φ`.
- `Langlands.TraceFormula.GeneralLinearBaseChangeLocal`: `localPointsEquiv`.
- `Langlands.Global.FiniteAdelicGL.LocalFactor`: `FiniteAdelicGL.localProjection`.
- `Langlands.Global.AdelicLocalInclusion`: `ofPlace`, `atPlace_ofPlace_of_ne`.
- `Langlands.Global.AdelicFunctoriality.IdeleNormLift`: `completionMap_under_eq`.
- `Langlands.GroupScheme.IntegralModel.GeneralLinearStandardPoints`:
  `GroupScheme.GeneralLinear.baseChangeIso_hom_entry`.
- Reached through the imports above: `weilGroup`, `AdelicGaloisUnit.weilAdelicEquiv` (module
  `Langlands.Global.AdelicGaloisTwistMap`), `GeneralLinearGroupPoints.adelicHomeomorph` (module
  `Langlands.Global.AdelicGroupPointTopology`), `numberFieldAdeleTensorMap` and its formulas on pure
  tensors (module `Langlands.Global.AdelicTensorBaseChange`), `finiteTensorMap` and
  `infiniteTensorMap` (module `Langlands.Global.AdelicFunctoriality.Norm`).

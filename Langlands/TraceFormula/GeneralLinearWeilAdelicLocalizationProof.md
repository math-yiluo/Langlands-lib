# Localization of the adelic comparison for the Weil restriction of GLₙ: proof

`Langlands.TraceFormula.generalLinearWeilAdelicLocalization.{u}` proves
`GeneralLinearWeilAdelicLocalizationStatement.{u}` (module
`Langlands.TraceFormula.GeneralLinearWeilAdelicLocalizationStatement`). Let `L/K` be a finite
extension of number fields, `n : ℕ` and `W = Res_{L/K} GL_n`. Let `g` be an adelic point of
`W` and `i` a place of `K`. Write `r : 𝔸_L → K_i ⊗_K L` for the composite of the inverse of
`numberFieldAdeleTensorEquiv K L`, the map `1 ⊗ adeleProjection K i` and `localSwap K L i`.
Applying `r` entrywise to `Φ g ∈ GL_n(𝔸_L)` gives `localPointsEquiv K L n i (atPlace K W i g)`.

## Idea

Both sides come from one invertible matrix over `L ⊗_K 𝔸_K`. Let

```text
p = AffineWeil.unitGroundPointsEquiv K L GLₙ (𝔸_K) g   (a point of GL_n over K with values in L ⊗_K 𝔸_K),
M = GeneralLinear.affinePointsEquiv (Fin n) K (L ⊗_K 𝔸_K) p ∈ GL_n(L ⊗_K 𝔸_K).
```

The proof shows two identities:

* `Φ g` is `M` with `numberFieldAdeleTensorMap K L : L ⊗_K 𝔸_K → 𝔸_L` applied to its entries
  (`hΦ`).
* `localPointsEquiv K L n i (atPlace K W i g)` is `M` with `localSwap K L i ∘ (1 ⊗ adeleProjection
  K i)` applied to its entries (`hloc`).

The underlying map of `numberFieldAdeleTensorEquiv K L` is `numberFieldAdeleTensorMap K L`.
So `r ∘ numberFieldAdeleTensorMap K L` agrees with `localSwap K L i ∘ (1 ⊗ adeleProjection K i)`
on every element, by `AlgEquiv.symm_apply_apply`. This gives the equality entry by entry.

## Helper lemmas

The namespace `Langlands.TraceFormula.GeneralLinearWeilAdelicLocalization` holds four lemmas.

* `affinePointsEquiv_entry`: for a point `x` of `GL_n` over `R` with values in an
  `R`-algebra `A`, entry `(i, j)` of `GeneralLinear.affinePointsEquiv (Fin n) R A x` is the image
  under `Scheme.ΓSpecIso A` of the global section of `x` at the coordinate function
  `GeneralLinear.entrySection (Fin n) R i j`. The proof combines
  `Corepresented.map_affineSectionsIso_pointsEquiv` and
  `Corepresented.affineSectionsIso_hom_ringHom` (module
  `Langlands.GroupScheme.CorepresentedAffineComparison`) with
  `GeneralLinear.pointsEquiv_apply_apply` (module `Langlands.GroupScheme.GeneralLinear`).
* `baseChange_affine_entry`: the same computation for a point of the base change of `GL_n`
  along `b : Spec S → Spec R`, read through `GeneralLinear.baseChangeIso (Fin n) b`. Entry
  `(i, j)` is the coordinate function `entrySection` evaluated on the point composed with the
  first pullback projection. It unfolds `GeneralLinear.baseChangeIso` and
  `GeneralLinear.baseChangeGLPointsEquiv` (module `Langlands.GroupScheme.Reductive.GeneralLinear`)
  using `comp_isoOfPoints_hom` (module `Langlands.GroupScheme.Multiplicative`), and it uses
  `baseChangePointsEquiv_left` (module `Langlands.AbelianScheme.KernelBaseChange`) and the two
  results named for the previous lemma. The module
  `Langlands.TraceFormula.GeneralLinearWeilAdelicTwistProof` has a private lemma with the same
  statement. Private declarations cannot be used from another module, so the lemma is proved
  again here, by the same argument.
* `affinePointsEquiv_baseChange`: let `T` be an `L`-algebra and `p` a point of `GL_n` over
  `K` with values in `T`. Take the corresponding point `affinePointsBaseChangeMulEquiv K L T GLₙ p`
  of the base change and pass it through `GeneralLinear.baseChangeIso`. Its matrix is the matrix
  of `p`. By `affinePointsBaseChangeMulEquiv_symm_left` (module
  `Langlands.GroupScheme.AffinePointBaseChangeSmooth`), the base-changed point composed with the
  first pullback projection is `p`. The two entry lemmas then compare the entries.
* `unitGroundPointsEquiv_naturality`: `AffineWeil.unitGroundPointsEquiv` (module
  `Langlands.GroupScheme.AffineWeilUnitGalois`) is natural in the `K`-algebra. A `K`-algebra map
  `a : A → B` acts on the right as `1 ⊗ a : L ⊗_K A → L ⊗_K B`. The comparison is the composite
  of `AffineWeil.pointsEquiv` and the inverse of `affinePointsBaseChangeMulEquiv`. The proof
  combines their naturality results: `AffineWeil.pointsEquiv_naturality` (module
  `Langlands.GroupScheme.AffineWeilRestriction`) and `affinePointsBaseChangeMulEquiv_naturality`
  (module `Langlands.GroupScheme.AffineWeilUnit`). The module
  `Langlands.TraceFormula.RationalLocalGeneralLinear` has a private lemma with the same
  statement, proved again here for the same reason.

## The main proof

**Adelic side (`hΦ`).** `AdelicGaloisUnit.weilAdelicEquiv_eq` and
`AdelicGaloisUnit.tensorAdelicEquiv_apply` (module `Langlands.Global.AdelicGaloisTwistMap`) give
`weilAdelicEquiv K L GLₙ g` as follows: base change the point `p` with
`affinePointsBaseChangeMulEquiv`, then push it forward along `numberFieldAdeleTensorMap K L`
(module `Langlands.Global.AdelicTensorBaseChange`). After `AdelicGroupPoints.map` with
`GeneralLinear.baseChangeIso` and `GeneralLinearGroupPoints.adelicHomeomorph L n`, the left side
is definitionally `GeneralLinear.affinePointsEquiv` of that composite. The proof moves the
pushforward outside with `GeneralLinear.affinePointsEquiv_naturality` (module
`Langlands.GroupScheme.GeneralLinear`). Then `affinePointsEquiv_baseChange` gives
`numberFieldAdeleTensorMap K L` applied to the entries of `M`.

**Local side (`hloc`).** Unfolding `localPointsEquiv` (module
`Langlands.TraceFormula.GeneralLinearBaseChangeLocal`) and `atPlace` (module
`Langlands.Global.AdelicGroupLocalPoints`) gives a composite. It is `localSwap K L i` applied to
the entries of `GeneralLinear.affinePointsEquiv` of the point
`unitGroundPointsEquiv K L GLₙ (K_i)` of `g` pushed forward along `adeleProjection K i`. The
lemma `unitGroundPointsEquiv_naturality` rewrites this point as `p` pushed forward along
`1 ⊗ adeleProjection K i`. Then `GroupScheme.affinePointMap_apply` (module
`Langlands.GroupScheme.AffinePoints`) and `GeneralLinear.affinePointsEquiv_naturality` give the
map `1 ⊗ adeleProjection K i` on the entries of `M`.

**Conclusion.** After rewriting with `hΦ` and `hloc`, both sides apply ring maps to the entries
of `M`. `Units.ext` and `Matrix.ext` reduce the goal to one entry. There the left side is
`localSwap K L i ((1 ⊗ adeleProjection K i) (e⁻¹ (e (M a b))))` with
`e = numberFieldAdeleTensorEquiv K L` (module `Langlands.Global.NumberFieldAdeleTensorComparison`).
`AlgEquiv.symm_apply_apply` cancels `e⁻¹ ∘ e`.

The theorem uses `set_option maxRecDepth 4000`, as the statement does, to elaborate the
statement's composite types. The module repeats the statement's local instances: `GL_n` over `K`
is affine (`GeneralLinear.isAffine_groupScheme`) and smooth (`GeneralLinear.smoothStatement`).
It also repeats the local notations `GLₙ` and `Wₙ`.

## Relation to the sources

The statement is a derived compatibility between the Library's adelic comparison and its local
comparisons. Its page, `GeneralLinearWeilAdelicLocalizationStatement.md`, gives its mathematical
origin and the literature it relates to (Getz and Hahn, *An Introduction to Automorphic
Representations*, 2024, §2.3). The proof uses only the Library results named on this page and
follows the route through `AffineWeil.unitGroundPointsEquiv` that the statement page describes.

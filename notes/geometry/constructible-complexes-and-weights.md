# Constructible complexes, duality and weights over finite fields

This note identifies the Lean declarations that connect the scheme category to the Weil category used for weights. The applications are the pure direct images in Ngô, *Le lemme fondamental pour les algèbres de Lie*, pp. 109 and 113, and the separation of traces in §8.5.

The versions checked are `weil-conjectures` at `a25955cde4f85f67bef3149a6efc3efe20c22132` and the Library at `42dca420b356bd283040bfc6803e5827f0ca6552`. The import paths below omit the prefix `WeilConjectures.` for the package. For the declarations named in the tables, `#check` gave the signatures summarized here and `#print axioms` returned only `propext`, `Classical.choice` and `Quot.sound`. This checks the indicated declarations individually. A theorem stated using a defined proposition has the scope of that proposition, including its typeclass parameters.

## Which category?

For `X : Scheme.{u}` and a prime `ℓ`, write $D(X)$ for

```lean
ProEtale.BoundedConstructible
  (ProEtale.condensedRingObj (Profinite.padicAlgClRingObj ℓ) X)
```

in the `AlgebraicGeometry` namespace. The type equality with `Langlands.Geometry.LambdaAdicRealization.Realized ℓ X` holds by `rfl`. This is the full subcategory of the derived category of module objects on the small pro-étale site cut out by bounded constructibility. The coefficient is the condensed algebraic closure of $\mathbf Q_\ell$. In particular, `PadicIntegersRingObj` below describes a different coefficient.

For a scheme over a finite field `k` with `ringChar k ≠ ℓ`, `AlgebraicGeometry.WeilComplex k ℓ X` in `WeilSheaf.Category` is a full subcategory of the **derived category of pro-étale Weil sheaves**. Its defining property is boundedness and constructibility of the underlying sheaves of the cohomology objects on the geometric fibre. A pair consisting of a geometric derived object and a single isomorphism in its derived category would require a separate comparison. The order of taking Weil structures and passing to a derived category matters for morphisms.

## Scheme operations

The first row uses the `AlgebraicGeometry.ProEtale` namespace. All other rows in this table use `AlgebraicGeometry.ProEtale.CondensedRing`. The common scope for the operations is a field `k : Type u` of prime characteristic distinct from `ℓ`, with schemes presented as `Over (Spec (.of k))`. Each structure map is locally of finite type, quasi-compact and separated. This includes the case of an algebraic closure of a finite field. The operations in these signatures do **not** cover an arbitrary nonseparated scheme of finite type. That distinction matters when proving a truncation theorem by gluing over open subschemes.

| Declaration | Import or source module | Content |
|---|---|---|
| `isTriangulated_boundedConstructible_padicAlgClRingObj` | `ConstructibleSheaf.ProEtaleModule.DerivedCategory` | The subcategory is triangulated for `NoetherianSpace X`, without a base field hypothesis. |
| `boundedConstructibleUpperStar`, `boundedConstructibleOpenImmersionLowerShriekUpperStarAdjunction` | `SixFunctors.ProEtale.ModuleObject.Derived.BoundedConstructible` | Pullback and $j_!\dashv j^*$ for open immersions, with a commutative condensed ring parameter. |
| `boundedConstructibleUpperStarLowerStarAdjunction` | `SixFunctors.ProEtale.ModuleObject.Derived.BoundedConstructibleLowerStarDeligne` | $f^*\dashv Rf_*$ on $D$. |
| `boundedConstructibleUpperShriekAdjunction` | `SixFunctors.ProEtale.ModuleObject.Derived.UpperShriek` | $Rf_!\dashv f^!$ for the chosen compactification construction. |
| `boundedConstructibleTensorHomAdjunction₂` | `SixFunctors.ProEtale.ModuleObject.Derived.BoundedConstructibleLowerStar` | Derived tensor and internal Hom on $D$. |
| `isIso_boundedConstructibleLowerShriekBaseChange_padicAlgCl` | `SixFunctors.ProEtale.ModuleObject.BaseChangeTheorems.LowerShriek.CompactlySupported` | Invertibility of the compact-support exchange map for a pullback square. |
| `verdierDual`, `isIso_verdierExchange` | `PoincareDuality.Verdier` | $D_XK=R\mathcal Hom(K,a_X^!1)$ for the structure map $a_X$, and $Rf_*R\mathcal Hom(K,f^!L)\simeq R\mathcal Hom(Rf_!K,L)$. |
| `isIso_verdierBiduality` | `PoincareDuality.Biduality.Constructible` | The canonical $K\to D_XD_XK$ is invertible for every $K$ in $D(X)$. |
| `boundedConstructibleSmoothPurityIso`, `trace`, `isIso_poincareMap` | `PoincareDuality.Poincare` | For $p$ smooth of relative dimension $d$, $p^!1\simeq 1(d)[2d]$, a trace $Rp_!1(d)[2d]\to1$ and invertibility of the Poincaré map. |
| `isIso_kunnethVerdierMap`, `isIso_exceptionalKunnethMap` | `TraceFormula.KunnethVerdierTheorem`, `TraceFormula.ExceptionalKunnethIsIso` | For the product projections, $M\boxtimes D_YN\simeq R\mathcal Hom(p_Y^*N,p_X^!M)$ and $M\boxtimes\omega_Y\simeq p_X^!M$. |
| `PadicIntegersRingObj.boundedConstructibleVerdierDual` | `TraceFormula.ExternalProductCoefficients` | Relative dual with **integral** coefficients attached to a finite extension of $\mathbf Q_\ell$ inside its algebraic closure. Use `verdierDual` above for the absolute rational construction. |

## Comparison over a finite field

In the next table the modules begin with `Langlands.`. `Geometry` names are relative to `Langlands.Geometry`. The `Correspondence.Laumon` modules use the namespace `Langlands.Henniart.Laumon`. For these latter results take `[Fintype k]` and separated finite type schemes over `k`. The prime is distinct from the characteristic throughout.

| Declaration | Module | What can be transported |
|---|---|---|
| `LambdaAdicRealization.lambdaAdicComparison` | `Geometry.LambdaAdicComparisonProof` | `ComparisonData` for a coefficient presentation and a chosen algebraic closure. The integral ring is a complete characteristic-zero DVR with finite residue field of characteristic `ℓ`. |
| `LambdaAdicWeilSheaf.lambdaAdicWeilSheaf` | `Geometry.LambdaAdicWeilSheafProof` | For a lisse reduction system on a separated finite type scheme, Weil data compatible with stalk and closed-point Frobenius, and cohomological Frobenius under the properness and derived category hypotheses. |
| `EtaleSmoothProperPurity.constantSystemPurity`, `EtaleSmoothProperPurity.smoothProperLisseSystemPurity` | `Geometry.EtaleSmoothProperConstantPurity`, `Geometry.EtaleSmoothProperPurityProof` | The constant and lisse system purity statements for smooth proper schemes. See the [coefficient and Frobenius comparisons](lambda-adic-weil-sheaf-bridge.md). |
| `weilRealization`, `weilRealizationFullyFaithful` | `Correspondence.Laumon.FourierRealization`, `Correspondence.Laumon.WeilRealizationFullyFaithfulProof` | The functor $D(X)\to\mathrm{WeilComplex}(X)$ is full and faithful. This allows a Weil morphism between images to be lifted uniquely. Essential surjectivity would be an additional assertion. |
| `weilRealizationShiftIso`, `weilRealizationUpperStarIso`, `weilRealizationLowerShriekIso`, `weilRealizationOpenImmersionIso` | `Correspondence.Laumon.WeilRealizationOperations` | Compatibility with shifts and pullback, with $Rf_!$ for a specified compactification of a separated finite type morphism, and with extension by zero for a quasi-compact open immersion. |
| `weilRealizationTateTwist` | `Correspondence.Laumon.WeilRealizationTateTwistProof` | For every integer $d$ a natural isomorphism exists between realization after tensoring on the right by $1(d)$ and the Weil twist of realization. |
| `curvePerverseLissity` | `Correspondence.Laumon.CurvePerverseLissity` | Rank, conductor and lissity conclusions on a smooth integral curve, assuming `WeilComplex.IsCurvePerverse` on the image. This has no arbitrary-dimensional truncation conclusion. |

The package also has `AlgebraicGeometry.ProEtale.CondensedRing.boundedConstructibleLowerShriekGeometricFiberWeilIso` in `WeilSheaf.CondensedModelBoundedConstructible`. It compares the chosen $Rf_!$ with the Weil operation after inclusion and the derived geometric fibre Weil functor, in the ambient categories. The Laumon statements above give comparisons directly in the constructible categories.

## Weights and the limits of trace comparison

Here the namespace is `AlgebraicGeometry`, the base field is finite and $\iota:\overline{\mathbf Q}_\ell\to\mathbf C$ is fixed. In `DeligneLaumon.Reduction.Weights`, `WeilSheaf.IsMixedOfWeightsAtMost` requires a **finite filtration** with punctually pure quotients of real weights $v\le w$. A pointwise upper bound alone does not furnish this filtration.

| Declaration | Package module | Content |
|---|---|---|
| `WeilComplex.cohomology` | `WeilSheaf.Cohomology` | A Frobenius module for any integer degree on a quasi-compact, quasi-separated scheme locally of finite type. |
| `WeilComplex.isMixedOfWeightsAtMost_iff`, `WeilComplex.isMixedOfWeightsAtMost_shift_iff` | `WeilSheaf.ComplexWeights` | On a scheme locally of finite type the upper bound $w$ means the sheaf bound $w+j$ on every ordinary $H^j$. The bound on $K[n]$ is $w+n$. |
| `WeilComplex.IsMixedOfWeightsAtMost.derivedLowerShriek` | `DeligneLaumon.Reduction.DirectImage` | $Rf_!$ preserves the upper bound for a separated finite type map over a separated finite type base scheme. |
| `WeilComplex.verdierDual`, `WeilComplex.nonempty_iso_verdierDual_rightOp_comp_verdierDual`, `WeilComplex.nonempty_dualizingComplex_iso` | `WeilSheaf.VerdierDual` | On a separated finite type scheme with `WeilComplex.HasUpperShriek` for its structure map, there is a contravariant duality and a natural bidual isomorphism. For smooth relative dimension $d$ the dualizing complex is isomorphic to the constant complex twisted by $d$ and shifted by $2d$. |
| `WeilSheaf.isPureOfWeightOver_cohomology_of_isLisse` | `ZetaFunction.LissePurity` | On a smooth proper scheme of relative dimension $d$, degree $i$ cohomology of a punctually pure lisse sheaf of weight $w$ has weight $w+i$. |
| `WeilSheaf.smooth_proper_relative_purity` | `ZetaFunction.RelativePurity` | For a proper smooth map of relative dimension $d$ to a separated finite type scheme, the higher direct image in natural degree $i$ is lisse and punctually pure of weight $w+i$ under the same sheaf hypotheses. |
| `WeilGroup.dense_frobenius` | `EtaleCohomology.Purity.RealSheaves.Chebotarev` | For a smooth geometrically connected curve the **normal subgroup generated by** the indicated Frobenius elements is dense in the Weil group. |

For BBD weights one must distinguish the ordinary cohomological test above from the perverse conclusion. The dual lower bound at $w$ tests the upper bound at $-w$ on the Verdier dual. The exchange map and proper identification of $Rf_!$ with $Rf_*$ must be compatible with the realization used for these tests. Even after proving purity of a proper direct image, the claims that ${}^pH^i$ has weight $w+i$ and splits geometrically into simple middle extensions require the perverse formalism. The small étale predicates `IsPerverseLE` and `IsPerverseGE` in `SixFunctors.Etale.Perverse.Basic` have a different sheaf category in their signatures. To apply the pointwise support test to $D(X)$ one uses all scheme points and bounds $i+\dim\overline{\{x\}}$ at a nonzero geometric stalk of $H^i$. Orthogonality determines the other half once truncation triangles exist. See Beilinson, Bernstein and Deligne, *Faisceaux pervers*, §§1.3, 2.2 and (4.0.1).

For the trace argument a trace is a class function but need not be a group homomorphism. Equality on a generating set gives no general equality on its products. Consequently the last density theorem alone cannot justify a trace test on all elements, even on a curve. One needs a density or character argument for the actual Frobenius conjugacy classes and a passage from lisse sheaves on strata to the simple perverse constituents. Traces are additive on extensions, so an arithmetic identification by traces must retain semisimplification. The weight separation step also requires the weights of the summands, with the shifts specified above.

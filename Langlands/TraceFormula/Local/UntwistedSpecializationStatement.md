# The untwisted specialization of the p-adic weighted orbital integrals

The module `Langlands.TraceFormula.Local.UntwistedSpecializationStatement`
states `UntwistedSpecializationStatement`: over a nonarchimedean local field,
when the automorphism of `G` is the identity and the character `ω` is trivial,
the equisingular integral `ParabolicHeights.equisingularJ` of the module
`EquisingularJ` and Arthur's limit `ArthurData.arthurWeightedJ` of the module
`ArthurWeighted` are written with ordinary conjugation `x⁻¹ γ x`, the ordinary
centralizer and the ordinary discriminant factor of the module
`UntwistedSpecialization`. The module states the result and does not prove it.

## Statement

`UntwistedSpecializationStatement` quantifies over a nonarchimedean local field
`F`, affine group schemes `G`, `M` over `F` that are locally of finite type, and
an automorphism `τ` of `M`. With `θ = Iso.refl G` it asserts the conjunction of:

1. `rationalTwist (Iso.refl G) = TwistedSpace.ordinary (rationalPoints G)`: the
   twisted space of the identity automorphism is `G(F)` acting on itself by
   conjugation, so twisted conjugation is `x⁻¹ y x`.
2. `sqrtDiscriminant (Iso.refl G) = ordinarySqrtDiscriminant`: the twisted
   discriminant factor of the identity automorphism is the ordinary factor
   `sqrtMovingDet (Ad(y))`.
3. The equisingular case. For parabolic heights
   `D : ParabolicHeights (Iso.refl G) τ I V` with a finite index type `I` and a
   finite-dimensional real space `V`, a Haar measure `dV` on `V`, a point `p` of
   `M(F)` with a Jordan decomposition `J : D.Jordan p` (`p = u s`), a model
   `C : PointCentralizer (Iso.refl G) (D.point p)` of the full centralizer of
   the image `γ = D.point p` with an equisingularity proof `hs`, an orbit
   measure `m` on the neutral points of `C` for a measure `dg` on `G(F)`, and a
   Schwartz–Bruhat function `f`,

   `D.equisingularJ dV J C hs m 1 f = |D^G(σ)|^{1/2} ∫ f(x⁻¹ γ x) v(x) dm.ν(x)`,

   where `σ = D.point J.s` is the image of the semisimple part,
   `|D^G(σ)|^{1/2}` is `ordinarySqrtDiscriminant σ`, the integrand
   `f(x⁻¹ γ x)` is `conjugationOrbit γ _ f` on the quotient by the neutral
   points of `C`, and `v = D.centralizerWeight dV C hs` is the hull volume of
   the heights.
4. The general case. For Euclidean root data `R ⊆ E`, `a ≤ E`, a finite type
   `T`, Arthur data `X : ArthurData (Iso.refl G) τ R a T`, a point `p` of `M(F)`
   with a Jordan decomposition `J : X.A.Jordan p`, correction data
   `Q : ArthurCorrection J R a`, a model `C : PointCentralizer τ p` of the full
   centralizer of `p` in `M`, an orbit measure `m` on `X.stabilizer C` and a
   Schwartz–Bruhat function `f`, `X.arthurWeightedJ J Q C m 1 f` is the value
   of `limUnder` along `𝓝[offRootWalls R a F X.χ] 1` of

   `t ↦ ∑_L r^Art_L(t) · |D^G(σ_t)|^{1/2} ∫ f(x⁻¹ γ_t x) v_L(x) dm.ν(x)`,

   where `L` runs over `leviSpaces R a`,
   `r^Art_L(t) = leviCorrection R a L (X.arthurFamily Q t)`, `γ_t` and `σ_t`
   are the images under `X.A.point` of the perturbed points `X.cen t * p` and
   `X.cen t * J.s`, the integrand is `conjugationOrbit γ_t _ f` and
   `v_L = X.quotientWeight C L`.

In clauses 3 and 4 the subgroup proofs given to `conjugationOrbit` are the
inclusions of the neutral centralizer in the twisted centralizer
(`schemeCentralizer … .2.1`, `X.perturbation_le C t`) composed with
`rationalTwist_refl_centralizer_le`.

Clauses 3 and 4 follow from clauses 1 and 2 by unfolding the definitions: with
`ω = 1` the condition of `weightedOrbit` that `ω` be trivial on the subgroup
holds, and twisted conjugation at `θ = 1` is ordinary conjugation. Clause 4 is
an equality of the values of `limUnder`: it does not assert that the limit
exists.

## Mathematical origin

MW II.1.2 (Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 1, printed pp. 185–186) defines, for `G̃`-equisingular `γ`,
`J^{G̃}_{M̃}(γ, ω, f) = D^{G̃}(γ)^{1/2} ∫_{M_γ(F)\G(F)} ω(g) f(g⁻¹ γ g) v^{G̃}_{M̃}(g) dg`,
and in general Arthur's `J^{G̃,Art}_{M̃}(γ, ω, f)` as the limit as `a → 1` of
the function II.1.2(2), `a ↦ ∑_{L̃} r^{L̃,Art}_{M̃}(γ, a) J^{G̃}_{L̃}(aγ, ω, f)`.
For `G̃ = G` (identity twist) and `ω = 1` these are the weighted orbital
integrals of J. Arthur, *The local behaviour of weighted orbital integrals*,
Duke Math. J. 56 (1988), which treats `ω = 1`. The statement makes this
specialization explicit for the Library's p-adic objects. It is the p-adic
counterpart of
`Langlands.Stabilization.Local.WeightedReal.OrdinarySpecializationStatement`.

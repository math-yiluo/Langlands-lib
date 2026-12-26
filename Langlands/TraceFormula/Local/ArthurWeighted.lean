import Langlands.TraceFormula.Local.EquisingularJ
import Langlands.Stabilization.Local.Weighted.CorrectionLimit
import Langlands.Stabilization.Local.Weighted.ModifiedRho
import Langlands.Stabilization.Local.Weighted.RootIntervalsStatement
import Langlands.LinearAlgebra.GMFamilyOrthogonalSetLimitStatement

/-! # Arthur's weighted orbital integrals at arbitrary points

The general case of Mœglin–Waldspurger II.1.2 over a nonarchimedean local
field: the weighted orbital integral at an arbitrary point `γ = uη` of a
twisted Levi space is the limit, as `a → 1` off the root walls of the split
component, of the finite sum over the Levi spaces `L ⊇ M` of Arthur's
correction coefficients `r^{L,Art}_M(γ,a)` times the equisingular integrals
`J^G_L(aγ)`. -/

noncomputable section

set_option autoImplicit false

open CategoryTheory AlgebraicGeometry MeasureTheory Filter Topology Classical
open scoped CategoryTheory.MonObj

namespace Langlands.TraceFormula.Local

open GroupScheme Endoscopy Endoscopy.Weighted Endoscopy.SimultaneousTransfer
open QuotientIntegration HarmonicAnalysis GMFamily LocalField
open Stabilization.Local.Weighted
open Endoscopy.Weighted.LogGerm (Torus eval)
open scoped Endoscopy.SimultaneousTransfer.PointInstances

attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

universe u v w

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {G M : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  [IsAffine M.X.left] [LocallyOfFiniteType M.X.hom]
  {θ : G ≅ G} {τ : M ≅ M}
  {E : Type w} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Projected heights indexed by all chambers of a Levi space `a` of a root set
`R`, with values in the relative space `a ∩ 𝔞_Gᗮ`. Every rational parabolic
with the given Levi coordinates occurs, the compact open subgroup is maximal,
the projection is onto and only sees `τ`-invariant characters, and the heights
of adjacent chambers differ by a nonnegative multiple of the separating root. -/
structure ArthurHeights (θ : G ≅ G) (τ : M ≅ M) (R : Finset E) (a : Submodule ℝ E) extends
    ParabolicHeights θ τ ↥(parabolics R a) ↥(relativeSpace R a) where
  roots : IsRootSet R
  flat : IsLeviSpace R a
  covers : ∀ P : LeviCoordinates θ τ, P.chart.i = (parabolic base).chart.i →
    P.chart.j = (parabolic base).chart.j →
    ∃ S, ∃ e : (parabolic S).P ≅ P.P, e.hom ≫ P.incl = (parabolic S).incl
  maximal : ∀ L : Subgroup (rationalPoints G), IsCompact (L : Set (rationalPoints G)) →
    (parabolic base).chart.K ≤ L → L ≤ (parabolic base).chart.K
  onto : Function.Surjective project
  invariant : ∀ x y : rationalCharacters M →+ ℝ,
    (∀ χ, characterRestrict τ.hom χ = χ → x χ = y χ) → project x = project y
  positive : ∀ g S T (v : a), IsAdjacentAlong R a S.val T.val v →
    ∃ r : ℝ, 0 ≤ r ∧ Submodule.inclusion inf_le_left (height T g - height S g) = r • v

/-- A twisted Levi `L` containing `M`, with heights for the chambers of the Levi
space `L`. Its embedding, origin and compact open subgroup restrict to those
of `M`. -/
structure LargerLevi {R : Finset E} {a : Submodule ℝ E} (A : ArthurHeights θ τ R a)
    (L : Submodule ℝ E) where
  group : GroupScheme (Spec (CommRingCat.of F))
  [affine : IsAffine group.X.left]
  [finite : LocallyOfFiniteType group.X.hom]
  twist : group ≅ group
  incl : M ⟶ group
  intertwine : τ.hom ≫ incl = incl ≫ twist.hom
  heights : ArthurHeights θ twist R L
  sameLevi : ∀ m, (heights.parabolic heights.base).chart.i (rationalPoints.map incl m) =
    (A.parabolic A.base).chart.i m
  samePoint : ∀ m, (heights.parabolic heights.base).chart.j (rationalPoints.map incl m) =
    A.point m
  sameCompact : (heights.parabolic heights.base).chart.K = (A.parabolic A.base).chart.K

attribute [instance] LargerLevi.affine LargerLevi.finite

/-- The data for Arthur's limit at the points of a twisted Levi space: heights for
`M` and for every larger Levi, and a central split torus `t ↦ cen t` fixed by
`τ`, with integral characters `χ α` in split coordinates for the restricted
roots `α`, normalized by `⟨α, H_M(cen t)⟩ = log |χ_α(t)|_F`. -/
structure ArthurData (θ : G ≅ G) (τ : M ≅ M) (R : Finset E) (a : Submodule ℝ E)
    (T : Type) [Fintype T] where
  A : ArthurHeights θ τ R a
  larger : ∀ L : leviSpaces R a, LargerLevi A L.val
  cen : Torus F T →* rationalPoints M
  continuous_cen : Continuous cen
  injective : Function.Injective cen
  central : ∀ t x, x * cen t = cen t * x
  fixed : ∀ t, rationalPoints.map τ.hom (cen t) = cen t
  χ : a → T → ℤ
  root : ∀ t, ∀ α ∈ (restrictedRoots a R).erase 0,
    inner ℝ (α : E) (A.project (localHeight M (cen t)).toAdd : E) =
      Real.log (residueNormalizedAbsoluteValue F (eval (χ α) t : F))

/-- The base of the points with values in a field extension `K` of `F`. -/
abbrev extensionTest (F : Type u) [Field F] (K : Type u) [Field K] [Algebra F K] :
    Over (Spec (CommRingCat.of F)) :=
  Over.mk (Spec.map (CommRingCat.ofHom (algebraMap F K)))

namespace ParabolicHeights.Jordan

variable {I : Type v} [Finite I]
  {V : Type w} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {D : ParabolicHeights θ τ I V} {p : rationalPoints M} (J : D.Jordan p)
  (K : Type u) [Field K] [Algebra F K]

/-- The `K`-points of the neutral ambient centralizer `G_η` of the semisimple part. -/
abbrev extensionGroup := extensionTest F K ⟶ (identityComponent J.ambient.Z).X

/-- The image of the `K`-points of the neutral Levi centralizer `M_η`. -/
def extensionLevi : Subgroup (J.extensionGroup K) :=
  (SubgroupFunctor.range J.j).carrier (extensionTest F K)

/-- The unipotent part `u` as a `K`-point of `M_η`. -/
def extensionUnipotent : J.extensionLevi K :=
  let x := (identityComponent J.levi.Z).constantPoint J.u (extensionTest F K)
  ⟨x ≫ J.j.hom.hom, x, rfl⟩

end ParabolicHeights.Jordan

/-- Arthur's rank-one data for a Jordan decomposition `p = us`. The roots of the
split centre of `M_η` in `G_η` are vectors of the common Euclidean space and
restrict to `0` or to roots of `R` on `a`. Root subgroups and rank-one tests
live in the points of `G_η` over an algebraically closed extension `K`. -/
structure ArthurCorrection {I : Type v} [Finite I]
    {V : Type w} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {D : ParabolicHeights θ τ I V} {p : rationalPoints M} (J : D.Jordan p)
    (R : Finset E) (a : Submodule ℝ E) where
  K : Type u
  [field : NontriviallyNormedField K]
  [algebra : Algebra F K]
  [closed : IsAlgClosed K]
  roots : Finset E
  nonzero : 0 ∉ roots
  restrict : ∀ β ∈ roots, restrictedRoot a β ≠ 0 → restrictedRoot a β ∈ restrictedRoots a R
  U : E → Subgroup (J.extensionGroup K)
  W : ↥roots → Type u
  [normW : ∀ β, NormedAddCommGroup (W β)]
  [spaceW : ∀ β, NormedSpace K (W β)]
  [finiteW : ∀ β, FiniteDimensional K (W β)]
  tests : ∀ β : roots, RankOneTest K (multipleGroup (J.extensionLevi K) roots U β.val) E (W β)

attribute [instance] ArthurCorrection.field ArthurCorrection.algebra ArthurCorrection.closed
  ArthurCorrection.normW ArthurCorrection.spaceW ArthurCorrection.finiteW

namespace ArthurCorrection

variable {I : Type v} [Finite I]
  {V : Type w} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {D : ParabolicHeights θ τ I V} {p : rationalPoints M} {J : D.Jordan p}
  {R : Finset E} {a : Submodule ℝ E} (C : ArthurCorrection J R a)

/-- Arthur's number `ρ^Art(β,u)`, computed in the rank-one group `G_β`; zero off
the roots. -/
def rho (β : E) : ℝ :=
  if hb : β ∈ C.roots then
    let H := multipleGroup (J.extensionLevi C.K) C.roots C.U β
    let m : (J.extensionLevi C.K).subgroupOf H :=
      ⟨⟨(J.extensionUnipotent C.K).val,
        (show J.extensionLevi C.K ≤ H from le_sup_left) (J.extensionUnipotent C.K).property⟩,
        (J.extensionUnipotent C.K).property⟩
    rhoArt ((J.extensionLevi C.K).subgroupOf H)
      ((oppositeRootGroup C.roots C.U β).subgroupOf H)
      (C.tests ⟨β, hb⟩).cocharacter (C.tests ⟨β, hb⟩).representation
      (C.tests ⟨β, hb⟩).vector (C.tests ⟨β, hb⟩).weight (C.tests ⟨β, hb⟩).coroot m
  else 0

/-- The coroot `β̌` of the rank-one test; zero off the roots. -/
def coroot (β : E) : E :=
  if hb : β ∈ C.roots then (C.tests ⟨β, hb⟩).coroot else 0

omit [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType M.X.hom] in
/-- The product `ρ^Art(β,u) β̌` is the rank-one leading vector. -/
theorem rho_smul_coroot (β : E) :
    C.rho β • C.coroot β =
      rankOneLeading (J.extensionLevi C.K) C.roots C.U C.tests (J.extensionUnipotent C.K) β := by
  by_cases hb : β ∈ C.roots
  · simp only [rho, coroot, rankOneLeading, hb, ↓reduceDIte]
  · simp only [rho, coroot, rankOneLeading, hb, ↓reduceDIte, smul_zero]

end ArthurCorrection

namespace ArthurData

variable {R : Finset E} {a : Submodule ℝ E} {T : Type} [Fintype T] (X : ArthurData θ τ R a T)

/-- The rational points of the neutral Levi centralizer of `p`, in the ambient group. -/
def stabilizer {p : rationalPoints M} (C : PointCentralizer τ p) : Subgroup (rationalPoints G) :=
  (neutralPoints C.i).map (X.A.parabolic X.A.base).chart.i.toMonoidHom

omit [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType M.X.hom] in
/-- The Levi chart intertwines twisted conjugation. -/
theorem point_conj (x y : rationalPoints M) :
    X.A.point ((rationalTwist τ).conj x y) =
      (rationalTwist θ).conj ((X.A.parabolic X.A.base).chart.i x) (X.A.point y) := by
  unfold ParabolicHeights.point TwistedSpace.conj
  rw [(X.A.parabolic X.A.base).chart.right, (X.A.parabolic X.A.base).chart.left, map_inv]

omit [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType M.X.hom] in
/-- Multiplying by a central element commutes with twisted conjugation. -/
theorem conj_cen_mul (x p : rationalPoints M) (t : Torus F T) :
    (rationalTwist τ).conj x (X.cen t * p) = X.cen t * (rationalTwist τ).conj x p := by
  change x⁻¹ * (X.cen t * p) * rationalPoints.map τ.hom x =
    X.cen t * (x⁻¹ * p * rationalPoints.map τ.hom x)
  rw [← mul_assoc, X.central]
  simp only [mul_assoc]

omit [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType M.X.hom] in
/-- The neutral Levi centralizer of `p` centralizes every perturbation `cen t * p`. -/
theorem perturbation_le {p : rationalPoints M} (C : PointCentralizer τ p) (t : Torus F T) :
    X.stabilizer C ≤ (rationalTwist θ).centralizer (X.A.point (X.cen t * p)) := by
  rintro _ ⟨x, hx, rfl⟩
  have hx' : (rationalTwist τ).conj x p = p :=
    (schemeCentralizer M τ p C.Z C.i C.represents).2.1 hx
  change (rationalTwist θ).conj ((X.A.parabolic X.A.base).chart.i x)
    (X.A.point (X.cen t * p)) = _
  rw [← X.point_conj, X.conj_cen_mul, hx']

variable [MeasurableSpace E] [BorelSpace E]

/-- The hull volume for the Levi space `L`, from the heights of `M` when `L = a`
and from those of the larger Levi otherwise. -/
def weight (L : leviSpaces R a) (g : rationalPoints G) : ℝ :=
  if L.val = a then arthurWeight volume (fun S => -X.A.height S g)
  else arthurWeight volume (fun S => -(X.larger L).heights.height S g)

omit [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType M.X.hom] in
/-- Every weight is left invariant under the rational points of `M`. -/
theorem weight_mul (L : leviSpaces R a) (x : rationalPoints M) (g : rationalPoints G) :
    X.weight L ((X.A.parabolic X.A.base).chart.i x * g) = X.weight L g := by
  unfold weight
  split
  · have ht : (fun S => -X.A.height S ((X.A.parabolic X.A.base).chart.i x * g)) =
        fun S => -X.A.project (localHeight M x).toAdd + -X.A.height S g := by
      funext S
      rw [X.A.height_levi_mul, neg_add]
    rw [ht, arthurWeight_add_const]
  · let B := (X.larger L).heights
    have hx : (X.A.parabolic X.A.base).chart.i x =
        (B.parabolic B.base).chart.i (rationalPoints.map (X.larger L).incl x) :=
      ((X.larger L).sameLevi x).symm
    have ht : (fun S => -B.height S ((X.A.parabolic X.A.base).chart.i x * g)) =
        fun S => -B.project (localHeight _ (rationalPoints.map (X.larger L).incl x)).toAdd +
          -B.height S g := by
      funext S
      rw [hx, B.height_levi_mul, neg_add]
    rw [ht, arthurWeight_add_const]

/-- The weight for `L` on the common quotient by the neutral Levi centralizer. -/
def quotientWeight {p : rationalPoints M} (C : PointCentralizer τ p) (L : leviSpaces R a) :
    LeftQuotient (X.stabilizer C) → ℝ :=
  descend _ (X.weight L) (by
    intro h g
    obtain ⟨x, _, hx⟩ := h.property
    rw [← hx]
    exact X.weight_mul L x g)

/-- The character-weighted orbit of the perturbed point times the weight for `L`. -/
def density (ω : rationalPoints G →* ℂˣ) {p : rationalPoints M} (C : PointCentralizer τ p)
    (f : rationalPoints G → ℂ) (t : Torus F T) (L : leviSpaces R a)
    (q : LeftQuotient (X.stabilizer C)) : ℂ :=
  weightedOrbit (rationalTwist θ) (X.A.point (X.cen t * p)) (X.perturbation_le C t) ω f q *
    (X.quotientWeight C L q : ℂ)

/-- The integral `J^G_L(aγ, ω, f)` at the perturbation `a = cen t`, on the
quotient by the neutral Levi centralizer of `γ`. The discriminant is that of the
semisimple part `aη`. -/
def perturbedJ [IsAffineHom G.X.hom] {p : rationalPoints M} (J : X.A.Jordan p)
    (C : PointCentralizer τ p) {dg : Measure (rationalPoints G)}
    (m : OrbitMeasure dg (X.stabilizer C)) (ω : rationalPoints G →* ℂˣ)
    (f : SchwartzBruhat (rationalPoints G)) (t : Torus F T) (L : leviSpaces R a) : ℂ :=
  sqrtDiscriminant θ (X.A.point (X.cen t * J.s)) * ∫ q, X.density ω C f t L q ∂m.ν

/-- Arthur's `(G, M)`-family `r^Art_P(γ, a; λ)` at the perturbation `a = cen t`. -/
def arthurFamily {p : rationalPoints M} {J : X.A.Jordan p} (Q : ArthurCorrection J R a)
    (t : Torus F T) : Finset E → StrongDual ℝ a → ℂ :=
  arthurCorrectionFamily a (indivisibleRoots Q.roots) Q.rho Q.coroot (perturbationBase a F X.χ t)

/-- Arthur's perturbation sum, MW II.1.2(2). -/
def arthurSum [IsAffineHom G.X.hom] {p : rationalPoints M} (J : X.A.Jordan p)
    (Q : ArthurCorrection J R a) (C : PointCentralizer τ p) {dg : Measure (rationalPoints G)}
    (m : OrbitMeasure dg (X.stabilizer C)) (ω : rationalPoints G →* ℂˣ)
    (f : SchwartzBruhat (rationalPoints G)) (t : Torus F T) : ℂ :=
  ∑ L : leviSpaces R a, leviCorrection R a L.val (X.arthurFamily Q t) * X.perturbedJ J C m ω f t L

/-- MW II.1.2, general case: Arthur's weighted orbital integral, the limit of the
perturbation sum as `t → 1` off the root walls, evaluated when it exists. -/
def arthurWeightedJ [IsAffineHom G.X.hom] {p : rationalPoints M} (J : X.A.Jordan p)
    (Q : ArthurCorrection J R a) (C : PointCentralizer τ p) {dg : Measure (rationalPoints G)}
    (m : OrbitMeasure dg (X.stabilizer C)) (ω : rationalPoints G →* ℂˣ)
    (f : SchwartzBruhat (rationalPoints G)) : ℂ :=
  limUnder (𝓝[offRootWalls R a F X.χ] 1) (X.arthurSum J Q C m ω f)

end ArthurData

end Langlands.TraceFormula.Local

import Langlands.Stabilization.TwistedElliptic.AdelicPrenorm

/-! # Adelic points of the homogeneous space of a stable centralizer -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj NumberField NumberField.AdeleRing

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Adelic Centralizer QuotientIntegration

universe u

variable {F : Type u} [Field F] [NumberField F]
  {I G : GroupScheme (Spec (CommRingCat.of F))}

/-- The test scheme for adelic points. -/
abbrev adelicSpec (F : Type u) [Field F] [NumberField F] :=
  (algSpec (CommRingCat.of F)).obj (Opposite.op (CommAlgCat.of F 𝔸[F]))

/-- A point of the fppf quotient `I ∖ G` over the adelic ring. The sets of
local representatives form a locally nonempty left coset subsheaf. -/
@[ext]
structure AdelicCoset (i : I ⟶ G) where
  sections : ∀ (U : Over (Spec (CommRingCat.of F))), (U ⟶ adelicSpec F) → Set (U ⟶ G.X)
  localSection : ∃ (U : Over (Spec (CommRingCat.of F))) (u : U ⟶ adelicSpec F),
    Flat u.left ∧ Surjective u.left ∧ LocallyOfFinitePresentation u.left ∧
    (sections U u).Nonempty
  pull : ∀ {U V} (u : U ⟶ adelicSpec F) (a : V ⟶ U) (x : U ⟶ G.X),
    x ∈ sections U u → a ≫ x ∈ sections V (a ≫ u)
  descend : ∀ {U V} (u : U ⟶ adelicSpec F) (a : V ⟶ U) (x : U ⟶ G.X),
    Flat a.left → Surjective a.left → LocallyOfFinitePresentation a.left →
    a ≫ x ∈ sections V (a ≫ u) → x ∈ sections U u
  coset : ∀ {U} (u : U ⟶ adelicSpec F) (x y : U ⟶ G.X), x ∈ sections U u →
    (y ∈ sections U u ↔ y * x⁻¹ ∈ (SubgroupFunctor.range i).carrier U)

namespace AdelicCoset

variable {i : I ⟶ G} (c : AdelicCoset i)

/-- The twisted conjugate `x⁻¹ p θ(x)` determined by the local representatives. -/
def HasEndpoint (θ : G ≅ G) (p : rationalPoints G) (δ : Lie.AffinePoints G 𝔸[F]) : Prop :=
  ∀ (U : Over (Spec (CommRingCat.of F))) (u : U ⟶ adelicSpec F) (x : U ⟶ G.X),
    x ∈ c.sections U u → u ≫ δ = x⁻¹ * (u ≫ adelicPoint p) * (x ≫ θ.hom.hom.hom)

end AdelicCoset

variable [Smooth I.X.hom] [IsAffineHom I.X.hom] {i : I ⟶ G}

/-- A connected central enlargement for a rational pair with its chosen torus resolution.
`j` embeds the original ambient group and `a` embeds the enlarged stabilizer. -/
structure AdelicPair (R : TorusResolution i) where
  H : GroupScheme (Spec (CommRingCat.of F))
  reductive : IsConnectedReductive H
  Z : CommGroupScheme (Spec (CommRingCat.of F))
  torus : IsTorus Z.toGrp
  j : G ⟶ H
  z : Z.toGrp ⟶ H
  closedJ : IsClosedSubgroup j
  closedZ : IsClosedSubgroup z
  central : SubgroupFunctor.range z ≤ center H
  overlap : (SubgroupFunctor.range z).comap j = center G ⊓ SubgroupFunctor.range i
  flat : Flat (subgroupMultiplication z j).left
  surjective : Surjective (subgroupMultiplication z j).left
  presentation : LocallyOfFinitePresentation (subgroupMultiplication z j).left
  A : GroupScheme (Spec (CommRingCat.of F))
  connected : IsConnectedReductive A
  a : A ⟶ H
  closedA : IsClosedSubgroup a
  contains : SubgroupFunctor.range z ≤ SubgroupFunctor.range a
  restrict : (SubgroupFunctor.range a).comap j = SubgroupFunctor.range i
  T : CommGroupScheme (Spec (CommRingCat.of F))
  t : T.toGrp ⟶ H
  maxT : IsMaximalTorus t
  incl : R.T.toGrp ⟶ T.toGrp
  incl_spec : incl ≫ t = R.t ≫ j
  restrictT : (SubgroupFunctor.range t).comap j = SubgroupFunctor.range R.t
  S : CommGroupScheme (Spec (CommRingCat.of F))
  s : S.toGrp ⟶ T.toGrp
  torusS : IsTorus S.toGrp
  closedS : IsClosedSubgroup s
  intersection : SubgroupFunctor.range s = (SubgroupFunctor.range a).comap t
  v : T.toGrp ⟶ R.V.toGrp
  quotient : RelativeRoot.IsFppfQuotient (SubgroupFunctor.range s) v
  v_spec : incl ≫ v = R.v

namespace AdelicPair

variable {R : TorusResolution i} (P : AdelicPair R)

/-- `Spec (F̄ ⊗ 𝔸) → Spec 𝔸`. -/
def scalarExtension (F : Type u) [Field F] [NumberField F] :
    (algSpec (CommRingCat.of F)).obj (Opposite.op (CommAlgCat.of F (GeomAdeles F))) ⟶
      adelicSpec F :=
  (algSpec (CommRingCat.of F)).map
    (CommAlgCat.ofHom (Algebra.TensorProduct.includeRight : 𝔸[F] →ₐ[F] GeomAdeles F)).op

/-- `x` represents the pullback of `c` in the enlarged homogeneous space. -/
def Presents (c : AdelicCoset i) (x : WidePoints P.H) : Prop :=
  ∀ (U : Over (Spec (CommRingCat.of F))) (u : U ⟶ (algSpec (CommRingCat.of F)).obj
      (Opposite.op (CommAlgCat.of F (GeomAdeles F))))
    (g : U ⟶ G.X), g ∈ c.sections U (u ≫ scalarExtension F) ↔
      (g ≫ P.j.hom.hom) * (u ≫ x)⁻¹ ∈ (SubgroupFunctor.range P.a).carrier U

/-- The descent condition on representatives in the connected model. -/
def Invariant (x : WidePoints P.H) : Prop :=
  ∀ σ : Gal F, x * (action P.H σ x)⁻¹ ∈ (wideMap P.a).range

/-- The space of Galois-fixed geometric adelic cosets in the connected model. -/
abbrev Fixed := {d : LeftQuotient (wideMap P.a).range //
  ∀ x : WidePoints P.H, Quotient.mk _ x = d → P.Invariant x}

/-- The comparison is specified after arbitrary change of test scheme over the
geometric adeles, including the case where there is no original global lift. -/
def Comparison : Prop :=
  ∃ e : AdelicCoset i ≃ P.Fixed, ∀ (c : AdelicCoset i) (x : WidePoints P.H),
    (e c).val = Quotient.mk _ x ↔ P.Presents c x

end AdelicPair

/-- Connected computation of the adelic homogeneous space and descent of the endpoint. -/
def AdelicCosetStatement : Prop :=
  ∀ {F : Type u} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    (hG : IsConnectedReductive G) (θ : G ≅ G) (p : rationalPoints G),
    IsQuasiSemisimple θ p →
    (∀ c : AdelicCoset (stableι hG θ p), ∃! δ, c.HasEndpoint θ p δ) ∧
    ∀ R : TorusResolution (stableι hG θ p),
      Nonempty (AdelicPair R) ∧ ∀ P : AdelicPair R, P.Comparison

end Langlands.Stabilization.TwistedElliptic

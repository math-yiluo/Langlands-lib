import Langlands.Stabilization.TwistedElliptic.ObstructionClass

/-! # Geometric inputs for the class of an adelic prenorm transporter

Structural facts about an enlargement `P : Enlargement M R` and its simply connected
covers, used in Labesse, *Stable twisted trace formula*, IV.2, pp. 513–514, to
construct the class of a transporter. This file states them and does not prove them. -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Adelic

universe u

/-- The kernels of the two simply connected covers in the enlargement are central,
also modulo the centralizer of the connected stable group, and an ambient lift
centralizing that group centralizes the stable cover. -/
def EnlargementCoverKernelStatement : Prop :=
  ∀ {F : Type u} [Field F] [NumberField F] {L : QuasiSplitChart F} {q : Geom L.group}
    {M : StableModel L q} {R : TorusResolution M.i} (P : Enlargement M R)
    (W : Over (Spec (CommRingCat.of F))),
    (∀ g : W ⟶ R.CI.X, g ≫ P.stableCover.hom.hom ∈
        (SubgroupFunctor.range P.i).centralizer.carrier W → g ∈ (center R.CI).carrier W) ∧
    (∀ g : W ⟶ R.CG.X, g ≫ P.ambientCover.hom.hom ∈ (center P.H).carrier W →
        g ∈ (center R.CG).carrier W) ∧
    (∀ g : W ⟶ R.CG.X, g ≫ P.ambientCover.hom.hom ∈
        (SubgroupFunctor.range P.i).centralizer.carrier W →
        g ∈ (SubgroupFunctor.range R.lift).centralizer.carrier W)

/-- After an fppf cover, a geometric adelic point of the stable torus `S` is the
image of a point of `Ssc` modulo the centralizer of the connected stable group, and a
point of the maximal torus `T` is the image of a point of `Tsc` modulo the centre. -/
def EnlargementToralLiftStatement : Prop :=
  ∀ {F : Type u} [Field F] [NumberField F] {L : QuasiSplitChart F} {q : Geom L.group}
    {M : StableModel L q} {R : TorusResolution M.i} (P : Enlargement M R),
    (∀ s : WidePoints P.S.toGrp, ∃ (U : Over (Spec (CommRingCat.of F)))
      (p : U ⟶ (algSpec (CommRingCat.of F)).obj (Opposite.op (CommAlgCat.of F (GeomAdeles F))))
      (k : U ⟶ R.Ssc.toGrp.X),
      Flat p.left ∧ Surjective p.left ∧ LocallyOfFinitePresentation p.left ∧
      (p ≫ wideMap P.stableTorus s) * ((k ≫ R.s.hom.hom) ≫ P.stableCover.hom.hom)⁻¹ ∈
        (SubgroupFunctor.range P.i).centralizer.carrier U) ∧
    (∀ τ : WidePoints P.T.toGrp, ∃ (U : Over (Spec (CommRingCat.of F)))
      (p : U ⟶ (algSpec (CommRingCat.of F)).obj (Opposite.op (CommAlgCat.of F (GeomAdeles F))))
      (k : U ⟶ R.Tsc.toGrp.X),
      Flat p.left ∧ Surjective p.left ∧ LocallyOfFinitePresentation p.left ∧
      (p ≫ wideMap P.t τ) * ((k ≫ R.tsc.hom.hom) ≫ P.ambientCover.hom.hom)⁻¹ ∈
        (center P.H).carrier U)

/-- A geometric adelic point of the stable simply connected cover whose image lies
in the maximal torus `T` comes from its maximal torus `Ssc`. -/
def EnlargementStablePreimageStatement : Prop :=
  ∀ {F : Type u} [Field F] [NumberField F] {L : QuasiSplitChart F} {q : Geom L.group}
    {M : StableModel L q} {R : TorusResolution M.i} (P : Enlargement M R)
    (g : WidePoints R.CI),
    wideMap P.stableCover g ∈ (wideMap P.t).range → g ∈ (wideMap R.s).range

/-- Central geometric points stay central in the enlargement, and the centre `Z_J`
lies in the maximal torus `R.T` and centralizes the connected stable group. -/
def EnlargementCentreStatement : Prop :=
  ∀ {F : Type u} [Field F] [NumberField F] {L : QuasiSplitChart F} {q : Geom L.group}
    {M : StableModel L q} {R : TorusResolution M.i} (P : Enlargement M R),
    (∀ z : Geom L.group, IsCentralPoint z → P.constantPoint z ∈ (center P.H).carrier
      ((algSpec (CommRingCat.of F)).obj (Opposite.op (CommAlgCat.of F (GeomAdeles F))))) ∧
    (∀ b ∈ L.centerJ q, ∃ b' : Geom R.T.toGrp,
      affinePointsTarget R.T.toGrp R.t (CommAlgCat.of F (AlgebraicClosure F)) b' = b) ∧
    (∀ b ∈ L.centerJ q, P.constantPoint b ∈ (SubgroupFunctor.range P.i).centralizer.carrier
      ((algSpec (CommRingCat.of F)).obj (Opposite.op (CommAlgCat.of F (GeomAdeles F)))))

/-- The Galois action on geometric adelic points of the two simply connected covers
has locally constant orbit maps. -/
def CoverGaloisContinuityStatement : Prop :=
  ∀ {F : Type u} [Field F] [NumberField F] {L : QuasiSplitChart F} {q : Geom L.group}
    {M : StableModel L q} (R : TorusResolution M.i),
    (∀ c : WidePoints R.CI, IsLocallyConstant fun σ : Gal F => action R.CI σ c) ∧
    (∀ c : WidePoints R.CG, IsLocallyConstant fun σ : Gal F => action R.CG σ c)

/-- A geometric point of the quasi-split group is the image of a point of the
simply connected cover of its derived group times a central point. -/
def GeometricCoverFactorizationStatement : Prop :=
  ∀ {F : Type u} [Field F] [NumberField F] {L : QuasiSplitChart F} {q : Geom L.group}
    {M : StableModel L q} (R : TorusResolution M.i) (g : Geom L.group),
    ∃ (U : Geom R.CG) (z : Geom L.group), IsCentralPoint z ∧
      g = R.CG.affinePointsTarget (R.πG ≫ R.dG) (CommAlgCat.of F (AlgebraicClosure F)) U * z

/-- Geometric adelic points of the enlargement are products of images of the
ambient simply connected cover and of the maximal torus, and points of the connected
stable group are products of images of its simply connected cover and of `S`. -/
def EnlargementAdelicFactorizationStatement : Prop :=
  ∀ {F : Type u} [Field F] [NumberField F] {L : QuasiSplitChart F} {q : Geom L.group}
    {M : StableModel L q} {R : TorusResolution M.i} (P : Enlargement M R),
    (∀ x : WidePoints P.H, ∃ (X : WidePoints R.CG) (t : WidePoints P.T.toGrp),
      x = wideMap P.ambientCover X * wideMap P.t t) ∧
    (∀ c : WidePoints P.I, ∃ (k : WidePoints R.CI) (s : WidePoints P.S.toGrp),
      wideMap P.i c = wideMap P.stableCover k * wideMap P.stableTorus s)

end Langlands.Stabilization.TwistedElliptic

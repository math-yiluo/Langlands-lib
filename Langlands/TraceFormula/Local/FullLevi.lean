import Langlands.TraceFormula.Local.Equisingular
import Langlands.GroupScheme.Rational.IdentityParabolic
import Langlands.Endoscopy.SimultaneousTransfer.SemisimpleOrbitProperReduction

/-! # Identity parabolic for the local geometric weight -/

noncomputable section

set_option autoImplicit false

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj NNReal

namespace Langlands.TraceFormula.Local

open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer HarmonicAnalysis
open scoped Endoscopy.SimultaneousTransfer.PointInstances

universe u v

/-- The radical of the full group is trivial. The product coordinate is
the projection off a singleton. -/
def fullChart {A : Type u} [Group A] [TopologicalSpace A] [IsTopologicalGroup A]
    [MeasurableSpace A] [BorelSpace A] [T2Space A]
    {X : Type v} [TopologicalSpace X] (B : TwistedSpace A X) (hB : B.IsTopological)
    (K : Subgroup A) (hc : IsCompact (K : Set A)) : ParabolicChart B B := by
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hc
  let U : Subgroup A := ⊥
  have hu (x : U) : x.val = 1 := Subgroup.mem_bot.mp x.property
  letI : Unique U := ⟨⟨1⟩, fun x => Subtype.ext (hu x)⟩
  exact {
    ambient := hB
    levi := hB
    i := ContinuousMonoidHom.id A
    inj := Function.injective_id
    j := id
    left := fun _ _ => rfl
    right := fun _ _ => rfl
    U := U
    closed := by change IsClosed ({1} : Set A); exact isClosed_singleton
    product := by
      change Topology.IsClosedEmbedding (fun q : X × U => B.right q.1 q.2.val)
      simp_rw [hu, B.right_one]
      exact (Homeomorph.prodUnique X U).isClosedEmbedding
    K := K
    compact := hc
    du := Measure.haar
    dk := Measure.haar
    adU := fun _ => ContinuousMulEquiv.refl U
    restrict := by
      intro y x
      change x.val = B.ad y x.val
      rw [hu, map_one]
    root := fun _ => 1
    positive := fun _ => one_pos
    smooth := IsLocallyConstant.const 1
    modulus := by
      intro y
      change Measure.map id _ = _
      simp
  }

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]

/-- Coordinates for the whole twisted space as its own Levi, based at one. -/
def fullLevi (hG : IsConnectedReductive G) (θ : G ≅ G) (hθ : FiniteGeometricOuterOrder θ)
    (K : Subgroup (rationalPoints G)) (hc : IsCompact (K : Set (rationalPoints G))) :
    LeviCoordinates θ θ where
  reductive := hG
  finiteOrder := hθ
  leviOrder := hθ
  P := G
  U := Grp.trivial _
  affineU := inferInstanceAs (IsAffineHom (𝟙 (Spec (CommRingCat.of F))))
  finiteU := inferInstanceAs (LocallyOfFiniteType (𝟙 (Spec (CommRingCat.of F))))
  incl := 𝟙 G
  levi := 𝟙 G
  radical := kernelUnit G
  parabolic := hG.isParabolicSubgroup_id
  rational := hG.isRationalLeviSubgroup_id
  unipotent := hG.isGeometricUnipotentRadical_kernelUnit
  decomposition := isIso_subgroupMultiplication_id_kernelUnit
  z := 1
  twist := by simp only [adjointAt, Iso.trans_hom, innerIso_one_hom, Category.comp_id,
    Category.id_comp]
  chart := fullChart _ (rationalTwist_isTopological θ) K hc
  points := by
    intro m
    rw [Category.id_comp]
    change m = m ≫ 𝟙 G.X
    rw [Category.comp_id]
  origin := fun m => (mul_one m).symm
  range := by
    change (⊥ : Subgroup (rationalPoints G)) = _
    rw [Category.comp_id]
    refine le_antisymm bot_le ?_
    rintro _ ⟨y, rfl⟩
    change y ≫ (kernelUnit G).hom.hom = 1
    rw [CartesianMonoidalCategory.toUnit_unique y (CartesianMonoidalCategory.toUnit _)]
    rfl
  action := fun _ => Iso.refl _
  square := fun _ => Subsingleton.elim _ _

/-- The one parabolic with Levi the whole group, with the zero height space. -/
def fullParabolicHeights (hG : IsConnectedReductive G) (θ : G ≅ G)
    (hθ : FiniteGeometricOuterOrder θ) (K : Subgroup (rationalPoints G))
    (hc : IsCompact (K : Set (rationalPoints G))) (ho : IsOpen (K : Set (rationalPoints G))) :
    ParabolicHeights θ θ Unit (Fin 0 → ℝ) where
  base := ()
  parabolic := fun _ => fullLevi hG θ hθ K hc
  sameLevi := fun _ => rfl
  sameSpace := fun _ => rfl
  sameCompact := fun _ => rfl
  openCompact := ho
  factor := fun _ g => ⟨g, 1, 1, by change g = g * 1 * 1; simp⟩
  project := 0
  height := fun _ _ => 0
  height_eq := fun _ _ _ _ => rfl

/-- Specialization of the weighted integral to the whole group, using the
product measure on zero coordinates. The Levi factorization of the connected
centralizer is the inclusion itself. -/
def fullSemisimpleJ [CharZero F] [IsAffineHom G.X.hom]
    (hG : IsConnectedReductive G) (θ : G ≅ G) (hθ : FiniteGeometricOuterOrder θ)
    (K : Subgroup (rationalPoints G)) (hc : IsCompact (K : Set (rationalPoints G)))
    (ho : IsOpen (K : Set (rationalPoints G)))
    {p : rationalPoints G} (S : SemisimpleModel θ p)
    {dg : Measure (rationalPoints G)} (m : OrbitMeasure dg (neutralPoints S.i))
    (ω : rationalPoints G →* ℂˣ) (f : SchwartzBruhat (rationalPoints G)) : ℂ :=
  (fullParabolicHeights hG θ hθ K hc ho).semisimpleJ volume (p := p) S
    (by
      refine ⟨identityComponentι S.Z ≫ S.i, ?_⟩
      change (identityComponentι S.Z ≫ S.i) ≫ 𝟙 G ≫ 𝟙 G = _
      simp only [Category.comp_id]) m ω f

end Langlands.TraceFormula.Local

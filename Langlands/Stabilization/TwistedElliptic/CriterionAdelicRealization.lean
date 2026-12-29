import Langlands.Stabilization.TwistedElliptic.CriterionCocycleRestriction
import Langlands.Stabilization.TwistedElliptic.CriterionAdelicTorsor
import Langlands.GroupScheme.Rational.SimplyConnectedRealPlacesSurjectivityProof
import Langlands.GroupScheme.InnerCocycleDescent
import Langlands.GroupScheme.Reductive.GeometricSimplyConnected

/-! # Realization of simply connected adelic cocycles over the number field -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.AlgebraicGeometry.PointTopology

namespace Langlands.Stabilization.TwistedElliptic.Adelic

open GroupScheme Langlands.Global

set_option backward.isDefEq.respectTransparency false

variable {F L : Type u} [Field F] [NumberField F] [Field L] [Algebra F L]
    {G : GroupScheme (Spec (CommRingCat.of F))}

local notation "bA" => Spec.algebraMap F (Adeles F)
private abbrev vA (w : RealPlaceIndex F) := Spec.map (CommRingCat.ofHom (infiniteProjection F w.1))

private theorem real_comp (w : RealPlaceIndex F) : realPlaceBaseMap w = vA w ≫ bA := by
  change Spec.map _ = Spec.map _ ≫ Spec.map _
  rw [← Spec.map_comp]
  rfl

/-- The real components of an adelic cocycle expressed on the pullbacks
of the original cover of the number field. -/
def realComponents {U : Over (Spec (CommRingCat.of F))}
    (ζ : Cocycle ((baseChange bA).obj G) ((Over.pullback bA).obj U)) :
    RealPlaceCocycles G U :=
  fun w => restrictVia bA (vA w) (realPlaceBaseMap w) (real_comp w) ζ

/-- An adelic cocycle on the cover pulled back from a field extension and a
rational cocycle on the same extension represent the same adelic class as
soon as they agree at every real place. -/
theorem cohomologous_of_real (hG : IsSimplyConnected G) (ξ : Cocycle G (ringTest F L))
    (ζ : Cocycle ((baseChange bA).obj G) ((Over.pullback bA).obj (ringTest F L)))
    (hreal : ∀ w : RealPlaceIndex F, (ξ.localizeReal w).Cohomologous (realComponents ζ w)) :
    (ξ.baseChangePullback bA).Cohomologous ζ := by
  let U := ringTest F L
  let V := (Over.pullback bA).obj U
  obtain ⟨hs, hf, _⟩ := fieldExtension_fpqc F L
  have : Surjective U.hom := hs
  have : Flat U.hom := hf
  have : IsAffine U.left := inferInstanceAs (IsAffine (Spec (CommRingCat.of L)))
  have : Surjective V.hom := inferInstanceAs (Surjective (pullback.snd U.hom bA))
  have : Flat V.hom := inferInstanceAs (Flat (pullback.snd U.hom bA))
  have : IsAffine V.left := inferInstanceAs (IsAffine (pullback U.hom bA))
  have hGL := isSimplyConnectedFieldExtension F L G hG
  let : IsAffineHom ((baseChange U.hom).obj G).X.hom :=
    hGL.isSemisimple.isConnectedReductive.isAffineHom
  have hA : IsAffine ((baseChange U.hom).obj G).X.left :=
    isAffine_of_isAffineHom ((baseChange U.hom).obj G).X.hom
  let D := ξ.innerTwist hA hf hs
  let e := ξ.innerTwistIso hA hf hs
  have hD : IsSimplyConnected D.obj :=
    (isSimplyConnected_fieldExtension_iff (K := L) D.obj).mp
      ((isSimplyConnected_iff_of_iso e).mpr hGL)
  let DA := D.baseChange bA V ((Over.mapPullbackAdj bA).counit.app U)
  apply (DA.cohomologous_iff_difference_isTrivial ζ).mpr
  apply isTrivial_of_real_of_simplyConnected hD (DA.difference ζ)
  intro v hv
  let w : RealPlaceIndex F := ⟨v, hv⟩
  apply DA.baseChange_difference_isTrivial ζ (vA w) _ ((Over.mapPullbackAdj (vA w)).counit.app V)
  apply cohomologous_of_restrictVia bA (vA w) (realPlaceBaseMap w) (real_comp w)
  change (restrictVia bA _ _ _ (ξ.baseChangePullback bA)).Cohomologous _
  rw [restrictVia_baseChangePullback]
  exact hreal w

/-- An adelic cocycle for a simply connected semisimple group on a cover
obtained by pulling back a finite extension of the number field is cohomologous
to a rational cocycle after a finite refinement of that extension. -/
theorem exists_rational_cocycle [FiniteDimensional F L] (hG : IsSimplyConnected G)
    (ζ : Cocycle ((baseChange bA).obj G) ((Over.pullback bA).obj (ringTest F L))) :
    ∃ (E : Type u) (_ : Field E) (_ : Algebra F E) (_ : FiniteDimensional F E)
      (e : L →ₐ[F] E) (ξ : Cocycle G (ringTest F E)),
      (ξ.baseChangePullback bA).Cohomologous
        (ζ.refine ((Over.pullback bA).map (ringTestMap F e))) := by
  obtain ⟨E, _, _, _, _, e, ξ, hξ⟩ :=
    simplyConnectedRealPlacesSurjectivity F G hG L (realComponents ζ)
  refine ⟨E, inferInstance, inferInstance, inferInstance, e, ξ, cohomologous_of_real hG ξ _ ?_⟩
  intro w
  unfold realComponents
  rw [restrictVia_refine]
  exact hξ w

end Langlands.Stabilization.TwistedElliptic.Adelic

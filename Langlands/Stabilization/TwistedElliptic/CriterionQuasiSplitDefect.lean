import Langlands.Stabilization.TwistedElliptic.CriterionDefectTransfer
import Langlands.Stabilization.TwistedElliptic.CriterionQuasiSplitChoice

/-! # Central defect realization using tori in quasi-split groups -/

noncomputable section
universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic.Adelic

open GroupScheme GaloisCocycle GaloisPoint

set_option backward.isDefEq.respectTransparency false

set_option maxHeartbeats 800000 in
/-- The torus with prescribed local conditions is needed only on the
quasi-split form of the given simply connected group. -/
theorem realization_of_quasiSplitTorusChoice (h : QuasiSplitTorusChoiceStatement.{u}) :
    CentralDefectRealizationStatement.{u} := by
  apply realization_of_quasiSplit
  intro F _ _ H hH hq z hz m hm hd
  let K := AlgebraicClosure F
  obtain ⟨L, hl⟩ := central_arguments hH.isSemisimple z m hm hd
  obtain ⟨n, D, hn, ht, hD⟩ := central_level hH.isSemisimple
  obtain ⟨E, hDE, hLE, hs⟩ := h H hH hq L D
  let : Algebra L E := (IntermediateField.inclusion hLE).toAlgebra
  have : IsScalarTower F L E := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower L E K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : NumberField L := NumberField.of_module_finite F L
  have : NumberField E := NumberField.of_module_finite F E
  obtain ⟨T, t, hmax, hT, hX⟩ := hs
  let B := pointRepresentation (k := F) (L := E) (G := T.toGrp)
  let i := affinePointsTarget T.toGrp t (CommAlgCat.of F E)
  let p : Multiplicative B →* Geom H := (relativeExtend F E K H).comp i
  have := hH.isSemisimple.isConnectedReductive.isAffineHom
  have : IsAffine H.X.left := isAffine_of_isAffineHom H.X.hom
  refine realize_on_module L E B p ?_ ?_ (solves_torus T hT hX) z ?_
    (central_cocycle hH.isSemisimple z hz m hd) hl hn (fun σ τ => ht _ (hz σ τ))
  · have : Mono t.hom.hom := hmax.2.1.mono_overHom
    intro a b hab
    exact (cancel_mono t.hom.hom).mp (relativeExtend_injective F E K H hab)
  · intro σ x
    let y : Lie.AffinePoints T.toGrp E := @Additive.toMul (Lie.AffinePoints T.toGrp E) x
    refine Eq.trans ?_ (relativeExtend_conjugate F E K H σ (i y))
    exact congrArg (relativeExtend F E K H) (Category.assoc (arrow F E (σ.restrictNormal E)) y t.hom.hom)
  · intro σ τ
    obtain ⟨y, hy⟩ := hD E hDE T t hmax (z σ τ) (hz σ τ)
    exact ⟨Multiplicative.ofAdd (Additive.ofMul y), hy⟩

end Langlands.Stabilization.TwistedElliptic.Adelic

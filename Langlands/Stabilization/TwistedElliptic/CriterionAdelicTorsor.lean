import Langlands.Stabilization.TwistedElliptic.CriterionAdelicLifting
import Langlands.GroupScheme.Rational.NumberFieldTorsorHasseReduction
import Langlands.GroupScheme.SimplyConnected.LocalCocycleVanishingProof
import Langlands.GroupScheme.SimplyConnected.SimplyConnectedFieldExtensionProof
import Langlands.GroupScheme.CocycleCohomology
import Langlands.GroupScheme.Reductive.AlmostAllPlacesTorsorPoints
import Langlands.AlgebraicGeometry.SmoothFiniteGaloisPoint
import Langlands.Global.FiniteCompletionLocalField

/-! # Triviality of adelic cocycles from the real components -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic.Adelic

open Langlands.GroupScheme Langlands.Global

set_option backward.isDefEq.respectTransparency false

section Field

variable {K : Type u} [Field K] {G : GroupScheme (Spec (CommRingCat.of K))}
  [IsAffineHom G.X.hom] [Smooth G.X.hom]
  {U : Over (Spec (CommRingCat.of K))} [IsAffine U.left] [Flat U.hom] [Surjective U.hom]

/-- Vanishing on finite Galois field covers suffices for arbitrary affine fpqc
covers of a field when the group is smooth and affine. -/
theorem isTrivial_of_finiteGalois (ξ : Cocycle G U)
    (h : ∀ (L : Type u) [Field L] [Algebra K L] [FiniteDimensional K L] [IsGalois K L]
      (c : Cocycle G (Over.mk (Spec.algebraMap K L))), c.IsTrivial) : ξ.IsTrivial := by
  let X := CocycleTorsor.torsor ξ
  let : ModObj G.X X := CocycleTorsor.modObj ξ
  have hX : IsIso (ModObj.leftSMul G.X X) := CocycleTorsor.isIso_leftSMul ξ
  have : Smooth X.hom := CocycleTorsor.smooth_hom ξ
  have : IsAffine X.left := inferInstanceAs (IsAffine (CocycleTorsor.torsor ξ).left)
  have : Nonempty X.left := by
    obtain ⟨x, _⟩ := (CocycleTorsor.surjective_hom ξ).surj (IsLocalRing.closedPoint K)
    exact ⟨x⟩
  obtain ⟨L, _, _, _, _, x, hx⟩ := Langlands.AlgebraicGeometry.exists_finiteGalois_point_of_smooth
    K X.hom
  let V := Over.mk (Spec.algebraMap K L)
  let v : V ⟶ X := Over.homMk x hx
  obtain ⟨hs, hf, hqc⟩ := fieldExtension_fpqc K L
  have : Surjective V.hom := hs
  have : Flat V.hom := hf
  have : QuasiCompact V.hom := hqc
  obtain ⟨s, hs⟩ := exists_section_of_isTrivial hX v (h L (torsorCocycle hX v))
  exact ξ.isTrivial_of_torsor_section hX (CocycleTorsor.point ξ)
    (fun a b => CocycleTorsor.toFun_smul_point ξ a b) s hs

/-- At an algebraically closed field every finite Galois cover has a section. -/
theorem isTrivial_of_algClosed [IsAlgClosed K] (ξ : Cocycle G U) : ξ.IsTrivial := by
  apply isTrivial_of_finiteGalois ξ
  intro L _ _ _ _ c
  let i : L →ₐ[K] K := IsAlgClosed.lift
  apply c.isTrivial_of_section
  refine Over.homMk (Spec.map (CommRingCat.ofHom i.toRingHom)) ?_
  change _ ≫ Spec.map (CommRingCat.ofHom (algebraMap K L)) = 𝟙 _
  rw [← Spec.map_comp, ← Spec.map_id]
  congr 1
  ext x
  exact i.commutes x

end Field

section Base

variable {S : Scheme.{u}} [IsAffine S] {G : GroupScheme S} [IsAffineHom G.X.hom]
    {U : Over S} [IsAffine U.left] [Flat U.hom] [Surjective U.hom]

/-- The cocycle on the pulled back cover over a field-valued point. -/
abbrev atPoint (ξ : Cocycle G U) {K : Type u} [Field K] (b : Spec (CommRingCat.of K) ⟶ S) :=
  ξ.baseChange b _ ((Over.mapPullbackAdj b).counit.app U)

/-- A trivialization on a pulled back cover yields a point of the torsor. -/
theorem point_of_trivial (ξ : Cocycle G U) {K : Type u} [Field K]
    (b : Spec (CommRingCat.of K) ⟶ S) (h : (atPoint ξ b).IsTrivial) :
    ∃ x, x ≫ (CocycleTorsor.torsor ξ).hom = b := by
  let := CocycleTorsor.modObj ξ
  let V := (Over.pullback b).obj U
  have : QuasiCompact U.hom := inferInstance
  have : Surjective V.hom := inferInstanceAs (Surjective (pullback.snd U.hom b))
  have : Flat V.hom := inferInstanceAs (Flat (pullback.snd U.hom b))
  have : QuasiCompact V.hom := inferInstanceAs (QuasiCompact (pullback.snd U.hom b))
  exact ξ.exists_point_of_baseChange_isTrivial (CocycleTorsor.point ξ)
    (fun a c => CocycleTorsor.toFun_smul_point ξ a c) b V ((Over.mapPullbackAdj b).counit.app U) h

end Base

section Adeles

variable {F : Type u} [Field F] [NumberField F]
    {G : GroupScheme (Spec (CommRingCat.of (Adeles F)))}
    [IsAffineHom G.X.hom] [Smooth G.X.hom] [GeometricallyConnected G.X.hom]
    {U : Over (Spec (CommRingCat.of (Adeles F)))}
    [IsAffine U.left] [Flat U.hom] [Surjective U.hom]

/-- Only real places have to be tested when the finite fibres are semisimple
and simply connected. -/
theorem isTrivial_of_real (ξ : Cocycle G U)
    (hsc : ∀ v, IsSimplyConnected
      ((baseChange (Spec.map (CommRingCat.ofHom (finiteProjection F v)))).obj G))
    (hreal : ∀ v : NumberField.InfinitePlace F, v.IsReal →
      (atPoint ξ (Spec.map (CommRingCat.ofHom (infiniteProjection F v)))).IsTrivial) :
    ξ.IsTrivial := by
  let X := CocycleTorsor.torsor ξ
  let : ModObj G.X X := CocycleTorsor.modObj ξ
  have hX : IsIso (ModObj.leftSMul G.X X) := CocycleTorsor.isIso_leftSMul ξ
  have : Smooth X.hom := CocycleTorsor.smooth_hom ξ
  have : IsAffine X.left := inferInstanceAs (IsAffine (CocycleTorsor.torsor ξ).left)
  have : GeometricallyConnected X.hom :=
    AlmostAllPlacesTorsorPoints.geometricallyConnected_of_isIso_leftSMul
      G X (CocycleTorsor.surjective_hom ξ) hX
  have hloc : LocallySoluble X.hom := by
    constructor
    · intro v
      apply point_of_trivial ξ
      by_cases hv : v.IsReal
      · exact hreal v hv
      let e := NumberField.InfinitePlace.Completion.ringEquivComplexOfIsComplex
        (NumberField.InfinitePlace.not_isReal_iff_isComplex.mp hv)
      let : IsAlgClosed (InfiniteCompletion F v) :=
        ⟨fun f => Polynomial.Splits.of_splits_map e.toRingHom (IsAlgClosed.splits _)
          (fun x _ => e.surjective x)⟩
      let b := Spec.map (CommRingCat.ofHom (infiniteProjection F v))
      have : IsAffine ((Over.pullback b).obj U).left := inferInstanceAs (IsAffine (pullback U.hom b))
      have : Flat ((Over.pullback b).obj U).hom := inferInstanceAs (Flat (pullback.snd U.hom b))
      have : Surjective ((Over.pullback b).obj U).hom :=
        inferInstanceAs (Surjective (pullback.snd U.hom b))
      have : Smooth ((baseChange b).obj G).X.hom :=
        inferInstanceAs (Smooth (pullback.snd G.X.hom b))
      exact isTrivial_of_algClosed (atPoint ξ b)
    · intro v
      let b := Spec.map (CommRingCat.ofHom (finiteProjection F v))
      let K := FiniteCompletion F v
      let : ValuativeRel K := FiniteCompletion.valuativeRel v
      let : IsNonarchimedeanLocalField K := FiniteCompletion.isNonarchimedeanLocalField v
      have : IsAffine ((Over.pullback b).obj U).left := inferInstanceAs (IsAffine (pullback U.hom b))
      have : Flat ((Over.pullback b).obj U).hom := inferInstanceAs (Flat (pullback.snd U.hom b))
      have : Surjective ((Over.pullback b).obj U).hom :=
        inferInstanceAs (Surjective (pullback.snd U.hom b))
      have : Smooth ((baseChange b).obj G).X.hom :=
        inferInstanceAs (Smooth (pullback.snd G.X.hom b))
      apply point_of_trivial ξ
      apply isTrivial_of_finiteGalois (atPoint ξ b)
      intro L _ _ _ _ c
      exact localSimplyConnectedCocycleVanishing K ((baseChange b).obj G) (hsc v) L c
  obtain ⟨s, hs⟩ := hloc.exists_section
  exact ξ.isTrivial_of_torsor_section hX (CocycleTorsor.point ξ)
    (fun a b => CocycleTorsor.toFun_smul_point ξ a b) s hs

end Adeles

section Global

variable {F : Type u} [Field F] [NumberField F]
    {C : GroupScheme (Spec (CommRingCat.of F))}
    {U : Over (Spec (CommRingCat.of (Adeles F)))}
    [IsAffine U.left] [Flat U.hom] [Surjective U.hom]

/-- The real-place criterion for a group coming from the number field. -/
theorem isTrivial_of_real_of_simplyConnected (hC : IsSimplyConnected C)
    (ξ : Cocycle ((baseChange (Spec.algebraMap F (Adeles F))).obj C) U)
    (hreal : ∀ v : NumberField.InfinitePlace F, v.IsReal →
      (atPoint ξ (Spec.map (CommRingCat.ofHom (infiniteProjection F v)))).IsTrivial) :
    ξ.IsTrivial := by
  let b := Spec.algebraMap F (Adeles F)
  have h := hC.isSemisimple.isConnectedReductive
  have : Smooth C.X.hom := h.smooth
  have : IsAffineHom C.X.hom := h.isAffineHom
  have : ConnectedSpace C.X.left := h.connectedSpace
  have : GeometricallyConnected C.X.hom := C.geometricallyConnected_of_connected
  have : IsAffineHom ((baseChange b).obj C).X.hom :=
    inferInstanceAs (IsAffineHom (pullback.snd C.X.hom b))
  have : Smooth ((baseChange b).obj C).X.hom := inferInstanceAs (Smooth (pullback.snd C.X.hom b))
  have : GeometricallyConnected ((baseChange b).obj C).X.hom :=
    inferInstanceAs (GeometricallyConnected (pullback.snd C.X.hom b))
  refine isTrivial_of_real ξ ?_ hreal
  intro v
  let c := Spec.map (CommRingCat.ofHom (finiteProjection F v))
  apply IsSimplyConnected.of_iso (baseChangeCompIso b c C).symm
  have hcb : c ≫ b = Spec.algebraMap F (FiniteCompletion F v) := by
    unfold c b Spec.algebraMap
    rw [← Spec.map_comp]
    congr 1
  rw [hcb]
  exact isSimplyConnectedFieldExtension F _ C hC

end Global

end Langlands.Stabilization.TwistedElliptic.Adelic

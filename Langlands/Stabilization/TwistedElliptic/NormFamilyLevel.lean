import Langlands.GroupScheme.Descent.FiniteStageLocalIsoRecovery
import Langlands.GroupScheme.IsomorphismPresheaf
import Langlands.Endoscopy.Rigid.AnisotropicTorusH2
import Langlands.Stabilization.TwistedElliptic.ClassLevels
import Langlands.Stabilization.TwistedElliptic.RationalTransport

/-! # A common finite level for a geometric isomorphism and correction terms -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Opposite
open scoped TensorProduct NumberField NumberField.AdeleRing CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic.Adelic

open GroupScheme TorusResolution GaloisH1 QuasiSplitInnerForm

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 750000
set_option maxRecDepth 2000

variable {F : Type u} [Field F] {G H : GroupScheme (Spec (CommRingCat.of F))}

private def tensorTest (F E A : Type u) [Field F] [Field E] [Algebra F E]
    [CommRing A] [Algebra F A] :
    (algSpec (CommRingCat.of F)).obj (op (CommAlgCat.of F (E ⊗[F] A))) ⟶
      Over.mk (algebraBaseMap F E) :=
  Over.homMk (algebraBaseMap E (E ⊗[F] A)) (by
    change Spec.map (CommRingCat.ofHom (algebraMap E (E ⊗[F] A))) ≫
      Spec.map (CommRingCat.ofHom (algebraMap F E)) =
        Spec.map (CommRingCat.ofHom (algebraMap F (E ⊗[F] A)))
    rw [← Spec.map_comp]
    rfl)

local notation "AC" => AlgebraicClosure F
local notation "Level" => FiniteGaloisIntermediateField F AC

variable (E : IntermediateField F (AlgebraicClosure F))

private theorem test_comp (A : Type u) [CommRing A] [Algebra F A] :
    (algSpec (CommRingCat.of F)).map (CommAlgCat.ofHom (Elliptic.levelMap (A := A) E)).op ≫
      tensorTest F E A = tensorTest F AC A ≫ coverRefinement E.val := by
  apply Over.OverMorphism.ext
  change Spec.map (CommRingCat.ofHom (Elliptic.levelMap (A := A) E).toRingHom) ≫
    Spec.map (CommRingCat.ofHom (algebraMap E (E ⊗[F] A))) =
    Spec.map (CommRingCat.ofHom (algebraMap AC (AC ⊗[F] A))) ≫ Spec.map (CommRingCat.ofHom E.val.toRingHom)
  rw [← Spec.map_comp, ← Spec.map_comp]
  congr 1

variable [NumberField F]

private theorem recover_points (c : overClosure G ≅ overClosure H)
    (d : GaloisPointComparison.baseChanged F E G ≅ GaloisPointComparison.baseChanged F E H)
    (hd : (LocalGroupIso.ofBaseChangeIso (U := Over.mk (algebraBaseMap F E)) d).refine
      (coverRefinement E.val) = LocalGroupIso.ofBaseChangeIso c)
    (x : Lie.AffinePoints (GaloisPointComparison.baseChanged F E G) (E ⊗[F] 𝔸[F])) :
    Lie.affineMap H (Elliptic.levelMap E)
        (Lie.affineBaseChangeEquiv F E H (E ⊗[F] 𝔸[F]) (x ≫ d.hom.hom.hom)) =
      atWide c.hom (Lie.affineMap G (Elliptic.levelMap E)
        (Lie.affineBaseChangeEquiv F E G (E ⊗[F] 𝔸[F]) x)) := by
  let a := tensorTest F E 𝔸[F]
  let b := tensorTest F AC 𝔸[F]
  let f : CommAlgCat.of F (E ⊗[F] 𝔸[F]) ⟶ CommAlgCat.of F (GeomAdeles F) :=
    CommAlgCat.ofHom (Elliptic.levelMap (A := 𝔸[F]) E)
  let t := (algSpec (CommRingCat.of F)).map f.op
  let D := LocalGroupIso.ofBaseChangeIso (U := Over.mk (algebraBaseMap F E)) d
  let C := LocalGroupIso.ofBaseChangeIso (U := Over.mk (algebraBaseMap F AC)) c
  let y := Lie.affineBaseChangeEquiv F E G (E ⊗[F] 𝔸[F]) x
  have he : D.toFun a y = Lie.affineBaseChangeEquiv F E H (E ⊗[F] 𝔸[F])
      (x ≫ d.hom.hom.hom) := by
    change LocalGroupIso.coverPointsEquiv H a
      ((LocalGroupIso.coverPointsEquiv G a).symm (LocalGroupIso.coverPointsEquiv G a x) ≫
        d.hom.hom.hom) = _
    rw [MulEquiv.symm_apply_apply]
    rfl
  change t ≫ Lie.affineBaseChangeEquiv F E H (E ⊗[F] 𝔸[F]) (x ≫ d.hom.hom.hom) =
    C.toFun b (t ≫ y)
  rw [← he, ← D.naturality, show t ≫ a = b ≫ coverRefinement E.val from test_comp E 𝔸[F]]
  exact congrArg (fun e => e.toFun b (t ≫ y)) hd

open Endoscopy.Rigid.AnisotropicTorusH2

theorem exists_norm_level {T U : CommGroupScheme (Spec (CommRingCat.of F))}
    (ht : IsTorus T.toGrp) (hu : IsTorus U.toGrp)
    (c : overClosure T.toGrp ≅ overClosure U.toGrp)
    {Y Z : Type*} {v : Gal F → Y} {w : Gal F → Gal F → Z}
    (hv : IsLocallyConstant v) (hw : IsLocallyConstant fun p : Gal F × Gal F => w p.1 p.2) :
    ∃ (L : Level) (d : GaloisPointComparison.baseChanged F L T.toGrp ≅
                        GaloisPointComparison.baseChanged F L U.toGrp),
      IsSplitTorus (GaloisPointComparison.baseChanged F L T.toGrp) ∧
      IsSplitTorus (GaloisPointComparison.baseChanged F L U.toGrp) ∧
      (∀ σ τ : Gal F, σ.restrictNormal L = τ.restrictNormal L →
        v σ = v τ ∧ ∀ ρ, w ρ σ = w ρ τ) ∧
      ∀ x : Lie.AffinePoints (GaloisPointComparison.baseChanged F L T.toGrp) (L ⊗[F] 𝔸[F]),
        Lie.affineMap U.toGrp (Elliptic.levelMap L.1)
          (Lie.affineBaseChangeEquiv F L U.toGrp (L ⊗[F] 𝔸[F]) (x ≫ d.hom.hom.hom)) =
        atWide c.hom (Lie.affineMap T.toGrp (Elliptic.levelMap L.1)
          (Lie.affineBaseChangeEquiv F L T.toGrp (L ⊗[F] 𝔸[F]) x)) := by
  have := ht.quasiCompact
  have := ht.quasiSeparated
  have := hu.smooth
  let D := Descent.FiniteStage.isoModel F AC c
  have := D.fieldOfDefinition.2
  obtain ⟨I,hI⟩ := exists_finiteGalois_le F AC D.fieldOfDefinition.1
  have hDI : D.fieldOfDefinition.1 ≤ I.1 := by
    rw [← InfiniteGalois.fixedField_fixingSubgroup D.fieldOfDefinition.1,
      ← InfiniteGalois.fixedField_fixingSubgroup I.1]
    exact IntermediateField.fixedField_le hI
  obtain ⟨J,hJ⟩ := exists_finiteGalois_isSplitTorus T ht
  obtain ⟨K,hK⟩ := exists_finiteGalois_isSplitTorus U hu
  obtain ⟨M,hM⟩ := exists_finiteGalois_rightInvariant₂ F AC
    ((hv.comp_continuous (continuous_snd (X := Gal F))).prodMk hw)
  let L := (I ⊔ J) ⊔ (K ⊔ M)
  have hDL : D.fieldOfDefinition.1 ≤ L.1 := hDI.trans
    (show I ≤ L from le_sup_of_le_left le_sup_left)
  let r := coverRefinement (IntermediateField.inclusion hDL)
  let d := (D.localIso.refine r).toBaseChangeIso
  refine ⟨L, d, hJ L (le_sup_of_le_left le_sup_right), hK L (le_sup_of_le_right le_sup_left), ?_, ?_⟩
  · intro σ τ he
    have hn := GaloisCohomology.Local.inv_mul_mem_fixingSubgroup F AC (E := L.1) he
    have hm := IntermediateField.fixingSubgroup_le (show M ≤ L from le_sup_of_le_right le_sup_right) hn
    have hp (ρ : Gal F) : (v σ, w ρ σ) = (v τ, w ρ τ) := by
      simpa using (hM ρ σ _ hm).2.symm
    exact ⟨congrArg Prod.fst (hp 1), fun ρ => congrArg Prod.snd (hp ρ)⟩
  · apply recover_points L.1 c d
    unfold d
    rw [LocalGroupIso.ofBaseChangeIso_toBaseChangeIso, LocalGroupIso.refine_comp]
    have he : coverRefinement L.1.val ≫ r = coverRefinement D.fieldOfDefinition.1.val := by
      apply Over.OverMorphism.ext
      change Spec.map _ ≫ Spec.map _ = Spec.map _
      rw [← Spec.map_comp]
      rfl
    rw [he, D.localIso_refine]

end Langlands.Stabilization.TwistedElliptic.Adelic

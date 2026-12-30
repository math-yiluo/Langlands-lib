import Langlands.Stabilization.TwistedElliptic.SpecialPrenormRealField
import Langlands.Stabilization.TwistedElliptic.SpecialPrenormInner
import Langlands.AlgebraicGeometry.PointTopology.RationalDensityExt
import Langlands.AlgebraicGeometry.PointTopology.SmoothSeparablyClosedDensity
import Langlands.GroupScheme.Descent.AffineEffectivityProof
import Langlands.GroupScheme.Descent.SemilinearSolution
import Langlands.GroupScheme.Dynamic.CentralizerReductiveTransport
import Langlands.GroupScheme.IntegralModel.SemilinearExtension
import Langlands.GroupScheme.Reductive.PinnedGaloisDatum
import Langlands.GroupScheme.Reductive.SemisimpleFieldReflectionProof

/-! # Real descent with a prescribed action on geometric points

The section argument follows the construction for compact forms in
`GroupScheme.Rational.RealCompactFormExistenceProof`. Here the field is the
chosen algebraic closure and the result records the action on all points.
-/

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.AlgebraicGeometry.PointTopology

namespace Langlands.Stabilization.TwistedElliptic.SpecialPrenormRealization

open GroupScheme GroupScheme.Descent GroupScheme.GaloisPointComparison
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

variable {k K : Type} [Field k] [Field K] [Algebra k K]
local notation "S" => Spec (CommRingCat.of K)
local notation "b" => galoisBaseMap k K
local notation "Γ₀" => K ≃ₐ[k] K

private theorem map_comp {A B C : GroupScheme S} (f : A ⟶ B) (g : B ⟶ C)
    (x : rationalPoints A) :
    rationalPoints.map (f ≫ g) x = rationalPoints.map g (rationalPoints.map f x) := by
  simp only [rationalPoints.map_apply, Grp.comp_hom_hom, Category.assoc]

private theorem naturality {A B : GroupScheme S} (c : S ⟶ S) (i : A ⟶ B)
    (x : rationalPoints A) :
    rationalPoints.map ((GroupScheme.baseChange c).map i) (baseChangeSectionHom c A x) =
      baseChangeSectionHom c B (rationalPoints.map i x) :=
  (baseChangeSectionHom_naturality c i x).symm

private theorem compare_sections (V : GroupScheme S) {a c d : S ⟶ S}
    (h : a ≫ c = d) (x : rationalPoints V) :
    rationalPoints.map (pullbackComparison c a d h V).hom
        (baseChangeSectionHom a ((GroupScheme.baseChange c).obj V) (baseChangeSectionHom c V x)) =
      baseChangeSectionHom d V x := by
  apply (baseChangeBasePointsEquiv d V).injective
  apply Over.OverMorphism.ext
  simp only [baseChangeBasePointsEquiv_left, rationalPoints.map_apply, Over.comp_left,
    Category.assoc, pullbackComparison_hom_fst]
  rw [section_tower_fst, baseChangeSectionHom_fst, h]

variable {V : GroupScheme (Spec (CommRingCat.of K))}

private theorem cocycle_of_sections {a c d : S ⟶ S} [IsIso a] [IsIso c]
    [IsSeparated V.X.hom] [IsReduced ((GroupScheme.baseChange a).obj
      ((GroupScheme.baseChange c).obj V)).X.left] (h : a ≫ c = d)
    (hd : HasDenseRationalPoints K ((GroupScheme.baseChange a).obj
      ((GroupScheme.baseChange c).obj V)).X)
    (ea : (GroupScheme.baseChange a).obj V ≅ V) (ec : (GroupScheme.baseChange c).obj V ≅ V)
    (ed : (GroupScheme.baseChange d).obj V ≅ V)
    (hm : ∀ x, rationalPoints.map ed.hom (baseChangeSectionHom d V x) =
      rationalPoints.map ea.hom (baseChangeSectionHom a V
        (rationalPoints.map ec.hom (baseChangeSectionHom c V x)))) :
    pullbackComparison c a d h V ≪≫ ed = (GroupScheme.baseChange a).mapIso ec ≪≫ ea := by
  apply Iso.ext
  apply Grp.hom_ext
  refine hom_ext_of_denseRationalPoints hd ?_
  intro p
  obtain ⟨y, rfl⟩ := baseChangeSectionHom_surjective a ((GroupScheme.baseChange c).obj V) p
  obtain ⟨x, rfl⟩ := baseChangeSectionHom_surjective c V y
  change rationalPoints.map ((pullbackComparison c a d h V).hom ≫ ed.hom) _ =
    rationalPoints.map (((GroupScheme.baseChange a).mapIso ec).hom ≫ ea.hom) _
  rw [map_comp, map_comp, compare_sections, Functor.mapIso_hom, naturality]
  exact hm x

/-- The action on rational sections of a group over the algebraic closure. -/
def act (σ : Γ₀) (f : (GroupScheme.baseChange (b σ)).obj V ≅ V) (x : rationalPoints V) :
    rationalPoints V :=
  rationalPoints.map f.hom (baseChangeSectionHom (b σ) V x)

variable (hV : IsConnectedReductive V)
  (f : ∀ σ : K ≃ₐ[k] K, (GroupScheme.baseChange (galoisBaseMap k K σ)).obj V ≅ V)
  (hm : ∀ (σ τ : K ≃ₐ[k] K) (x : rationalPoints V),
    act (σ * τ) (f (σ * τ)) x = act σ (f σ) (act τ (f τ) x))

variable [IsAlgClosed K]

include hV hm in
private theorem cocycle (σ τ υ : Γ₀) (hu : σ * τ = υ) (h : b σ ≫ b τ = b υ) :
    pullbackComparison (b τ) (b σ) (b υ) h V ≪≫ f υ =
      (GroupScheme.baseChange (b σ)).mapIso (f τ) ≪≫ f σ := by
  have := hV.smooth
  have := hV.isAffineHom
  have := SpecialPrenormInner.smooth_baseChange (b τ) V
  let W := (GroupScheme.baseChange (b τ)).obj V
  let U := (GroupScheme.baseChange (b σ)).obj W
  have := SpecialPrenormInner.smooth_baseChange (b σ) W
  have : IsReduced U.X.left :=
    Langlands.AlgebraicGeometry.SmoothReducedProof.isReduced_of_smooth_over_field K _ U.X.hom
  refine cocycle_of_sections h (hasDenseRationalPoints_of_smooth_of_isSepClosed K U.X)
    (f σ) (f τ) (f υ) ?_
  intro x
  have hx := hm σ τ x
  rw [hu] at hx
  exact hx

omit [IsAlgClosed K] in
private theorem map_section {A : GroupScheme S} (τ : Γ₀)
    (e : A ⟶ V) (u : (GroupScheme.baseChange (b τ)).obj A ⟶ A)
    (h : (GroupScheme.baseChange (b τ)).map e ≫ (f τ).hom = u ≫ e)
    (x y : rationalPoints A) (hy : rationalPoints.map u (baseChangeSectionHom (b τ) A x) = y) :
    rationalPoints.map e y = act τ (f τ) (rationalPoints.map e x) := by
  have he := congrArg (fun g => rationalPoints.map g (baseChangeSectionHom (b τ) A x)) h
  rw [map_comp, map_comp, naturality, hy] at he
  exact he.symm

omit [IsAlgClosed K] in
private theorem point_law {G : GroupScheme (Spec (CommRingCat.of k))}
    (e : baseChanged k K G ≅ V)
    (τ : Γ₀) (h : (GroupScheme.baseChange (b τ)).map e.hom ≫ (f τ).hom =
      (galoisDescentIso k K G τ).hom ≫ e.hom)
    (x : rationalPoints (baseChanged k K G)) :
    rationalPoints.map e.hom (rationalConjugate k K G τ x) =
      act τ (f τ) (rationalPoints.map e.hom x) :=
  map_section f (A := baseChanged k K G) τ e.hom
    (galoisDescentIso k K G τ).hom h x (rationalConjugate k K G τ x)
    ((DFunLike.congr_fun (IntegralModel.galoisDescentIso_map_eq k G τ) _).trans
      (rationalConjugate_eq_transport k K G τ x))

variable [FiniteDimensional k K] [IsGalois k K]

include hV hm in
private theorem datum_exists :
    ∃ D : Datum (fieldMap k K) V, ∀ i, pullIso (finiteGaloisComponent k K i)
      (finiteGaloisComponent_fst k K i) (finiteGaloisComponent_snd k K i) D.overlap =
        semilinearComponent V (f (galoisIndexEquiv k K i)) := by
  refine ⟨SemilinearComponents.datumOfSemilinear (fieldMap k K)
    (finiteGaloisComponent k K) (fun i => b (galoisIndexEquiv k K i))
    (finiteGaloisComponent_fst k K) (finiteGaloisComponent_snd k K)
    (finiteGaloisIndexMul k K) (finiteGaloisBaseMap_comp k K) V
    (fun i => f (galoisIndexEquiv k K i))
    (fun i j => cocycle hV f hm _ _ _ (galoisIndexEquiv_mul k K i j).symm
      (finiteGaloisBaseMap_comp k K i j)), ?_⟩
  intro i
  exact SemilinearComponents.pullIso_datumOfSemilinear _ _ _ _ _ _ _ _ _ _ _

include hV hm in
/-- Descent to the base field, with the precise Galois action in the supplied chart. -/
theorem real_form :
    ∃ (G : GroupScheme (Spec (CommRingCat.of k))) (_ : IsConnectedReductive G)
      (e : baseChanged k K G ≅ V), ∀ (σ : Γ₀) (x : rationalPoints (baseChanged k K G)),
        rationalPoints.map e.hom (rationalConjugate k K G σ x) =
          act σ (f σ) (rationalPoints.map e.hom x) := by
  have := hV.isAffineHom
  obtain ⟨D, hd⟩ := datum_exists hV f hm
  obtain ⟨s, _⟩ := affineGroupSchemeFiniteGaloisObjectDescent k K V inferInstance D
  refine ⟨s.obj, IsConnectedReductive.of_fieldExtension (IsConnectedReductive.of_iso s.iso hV),
    s.iso, ?_⟩
  intro σ x
  obtain ⟨i, rfl⟩ := (galoisIndexEquiv k K).surjective σ
  let τ := galoisIndexEquiv k K i
  refine point_law f s.iso τ ?_ x
  rw [IntegralModel.galoisDescentIso_hom_eq]
  exact s.semilinear (b τ) (galoisBaseMap_over k K τ) (finiteGaloisComponent k K i)
    (finiteGaloisComponent_fst k K i) (finiteGaloisComponent_snd k K i) (f τ) (hd i)

end Langlands.Stabilization.TwistedElliptic.SpecialPrenormRealization

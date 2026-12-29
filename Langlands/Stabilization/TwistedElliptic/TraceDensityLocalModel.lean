import Langlands.Stabilization.TwistedElliptic.InnerStabilizerLocal
import Langlands.GroupScheme.AffinePointBaseChangeSmooth
import Langlands.GroupScheme.AffinePointClosedImmersion
import Langlands.GroupScheme.MatrixRepresentation.Pullback
import Langlands.GroupScheme.Torus.GaloisNormUnit

/-! # Local models for the subgroups supported at one place -/

noncomputable section

open CategoryTheory AlgebraicGeometry Topology
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic.TraceDensity

open GroupScheme Global Adelic AdelicGroupPoints

universe u

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

private theorem equiv_of_range {A B : Type*} [Group A] [Group B]
    [TopologicalSpace A] [TopologicalSpace B] (j : A →* B) (hj : IsEmbedding j)
    (S : Subgroup B) (h : j.range = S) :
    ∃ e : A ≃ₜ* S, ∀ x, (e x).val = j x := by
  subst S
  let a := MonoidHom.ofInjective (f := j) hj.injective
  have ha : Continuous a.symm := by
    apply hj.continuous_iff.mpr
    have he : j ∘ a.symm = Subtype.val := by
      funext x
      exact congrArg Subtype.val (a.apply_symm_apply x)
    rw [he]
    exact continuous_subtype_val
  exact ⟨{ toMulEquiv := a
           continuous_toFun := hj.continuous.subtype_mk _
           continuous_invFun := ha }, fun _ => rfl⟩

variable {F : Type u} [Field F] {H I : GroupScheme (Spec (CommRingCat.of F))}

private local instance (priority := high) pointsTopology {R K : Type u} [CommRing R] [CommRing K]
    [Algebra R K] [t : TopologicalSpace K] (G : GroupScheme (Spec (CommRingCat.of R))) :
    TopologicalSpace (Lie.AffinePoints G K) :=
  @GroupScheme.affinePointsTopologicalSpace _ G (CommAlgCat.of R K) t

section Coefficients

variable (K : Type u) [CommRing K] [Algebra F K]
  {J : GroupScheme (Spec (CommRingCat.of K))}

local notation "b" => algebraBaseMap F K

/-- The point map of a model over the coefficient ring viewed in the
original group over the ground field. -/
def modelMap (i : J ⟶ (GroupScheme.baseChange b).obj H) :
    Lie.AffinePoints J K →* Lie.AffinePoints H K :=
  (Lie.affineBaseChangeEquiv F K H K).toMonoidHom.comp
    (J.affinePointsTarget i (CommAlgCat.of K K))

theorem modelMap_matrix {n : ℕ} (i : J ⟶ (GroupScheme.baseChange b).obj H)
    (ρ : MatrixRepresentation H (Fin n)) (x : Lie.AffinePoints J K) :
    ρ.affineMatrix (CommAlgCat.of F K) (modelMap K i x) =
      ((ρ.pullAlong b).restrict i).affineMatrix (CommAlgCat.of K K) x := by
  rw [MatrixRepresentation.affineMatrix_restrict,
    MatrixRepresentation.affineMatrix_pullAlong]
  rfl

variable [TopologicalSpace K] [IsTopologicalRing K] [IsAffine H.X.left]

theorem isEmbedding_affineBaseChangeEquiv :
    IsEmbedding (Lie.affineBaseChangeEquiv F K H K) := by
  let e := affinePointsBaseChangeContinuousMulEquiv F K K H
  have he : ⇑(Lie.affineBaseChangeEquiv F K H K) = ⇑e.symm := by
    funext x
    obtain ⟨y, rfl⟩ := e.surjective x
    rw [e.symm_apply_apply]
    exact affineBaseChangeEquiv_affinePointsBaseChangeMulEquiv F K K H y
  rw [he]
  exact e.symm.toHomeomorph.isEmbedding

theorem isEmbedding_modelMap [IsAffine J.X.left] (i : J ⟶ (GroupScheme.baseChange b).obj H)
    (hi : IsClosedSubgroup i) : IsEmbedding (modelMap K i) := by
  have : IsClosedImmersion i.hom.hom.left := hi
  have : IsAffine ((GroupScheme.baseChange b).obj H).X.left := by
    change IsAffine (Limits.pullback H.X.hom b)
    infer_instance
  let : TopologicalSpace (CommAlgCat.of K K) := inferInstanceAs (TopologicalSpace K)
  exact (isEmbedding_affineBaseChangeEquiv (H := H) K).comp
    (J.isEmbedding_affinePointsTarget _ (CommAlgCat.of K K) i)

end Coefficients

variable [NumberField F] [IsAffine H.X.left]
  {S : Subgroup (AdelicGroupPoints F H)}
  {T : ∀ p : Place F, Subgroup (PlaceGroupPoints F H p)}
  (p : Place F)

local notation "K" => placeCompletion F p
local notation "b" => algebraBaseMap F (placeCompletion F p)

theorem IsPlacewise.atOnly_of_model (h : IsPlacewise S T)
    {J : GroupScheme (Spec (CommRingCat.of K))} [IsAffine J.X.left]
    (i : J ⟶ (GroupScheme.baseChange b).obj H) (hi : IsClosedSubgroup i)
    (hr : (modelMap K i).range = T p) :
    ∃ e : Lie.AffinePoints J K ≃ₜ* atOnly S p, ∀ x,
      atPlace F H p (e x).val = modelMap K i x := by
  obtain ⟨a, ha⟩ := equiv_of_range _ (isEmbedding_modelMap K i hi) _ hr
  refine ⟨a.trans (h.atOnlyEquiv p), fun x => ?_⟩
  exact (atPlace_ofPlace_same F H p (a x)).trans (ha x)

theorem atOnly_image [IsAffine I.X.left] (i : I ⟶ H) (hi : IsClosedSubgroup i) :
    ∃ e : Lie.AffinePoints ((GroupScheme.baseChange b).obj I) K ≃ₜ* atOnly (adelicImage i) p,
      ∀ x, atPlace F H p (e x).val =
        I.affinePointsTarget i K (Lie.affineBaseChangeEquiv F K I K x) := by
  have : IsClosedImmersion i.hom.hom.left := hi
  let a := Lie.affineBaseChangeEquiv F K I K
  let f := (I.affinePointsTarget i K).comp a.toMonoidHom
  have hf : IsEmbedding f := (I.isEmbedding_affinePointsTarget H K i).comp
    (isEmbedding_affineBaseChangeEquiv (H := I) K)
  have hr : f.range = (I.affinePointsTarget i K).range := by
    ext x
    constructor
    · rintro ⟨y, rfl⟩
      exact ⟨a y, rfl⟩
    · rintro ⟨y, rfl⟩
      obtain ⟨z, rfl⟩ := a.surjective y
      exact ⟨z, rfl⟩
  obtain ⟨c, hc⟩ := equiv_of_range f hf _ hr
  refine ⟨c.trans ((adelicImage_isPlacewise i hi).atOnlyEquiv p), fun x => ?_⟩
  exact (atPlace_ofPlace_same F H p (c x)).trans (hc x)

end Langlands.Stabilization.TwistedElliptic.TraceDensity

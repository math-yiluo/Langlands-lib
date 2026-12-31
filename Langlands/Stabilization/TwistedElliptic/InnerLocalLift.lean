import Langlands.Stabilization.Elliptic.FirstObstructionHasse
import Langlands.Stabilization.TwistedElliptic.SpecialTransport
import Langlands.GroupScheme.Torus.SelfCentralizingConjugacyUniversallyClosedReduction
import Langlands.GroupScheme.AffinePointPiProducts
import Langlands.GroupScheme.Torus.WeightBaseChange
import Langlands.Global.GeometricLocalTensor

/-! # Lifting points over the full geometric local tensor product -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj TensorProduct

namespace Langlands.Stabilization.TwistedElliptic.GeometricTransport

open GroupScheme Global

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

section Algebra

variable {k : Type u} [Field k] {G H : GroupScheme (Spec (CommRingCat.of k))}
  (π : G ⟶ H) [Surjective π.hom.hom.left] [LocallyOfFiniteType π.hom.hom.left]

private theorem lift_field {L : Type u} [Field L] [Algebra k L] [IsAlgClosed L]
    (h : Lie.AffinePoints H L) : ∃ g : Lie.AffinePoints G L, g ≫ π.hom.hom = h := by
  obtain ⟨x, hx⟩ := SelfCentralizingConjugacyUniversallyClosedReduction.exists_algClosedPoint_lift
    (Ω := L) π.hom.hom.left h.left
  refine ⟨Over.homMk x ?_, Over.OverMorphism.ext hx⟩
  rw [← Over.w π.hom.hom, ← Category.assoc, hx, Over.w]

variable [IsAffine G.X.left] [IsAffine H.X.left]

omit [Surjective π.hom.hom.left] [LocallyOfFiniteType π.hom.hom.left] in
private theorem lift_product {J : Type u} (D : J → Type u) [∀ j, CommRing (D j)]
    [∀ j, Algebra k (D j)]
    (hd : ∀ j, ∀ x : Lie.AffinePoints H (D j), ∃ y : Lie.AffinePoints G (D j), y ≫ π.hom.hom = x)
    (h : Lie.AffinePoints H (∀ j, D j)) :
    ∃ g : Lie.AffinePoints G (∀ j, D j), g ≫ π.hom.hom = h := by
  let T := fun j => CommAlgCat.of k (D j)
  choose y hy using fun j => hd j (H.affinePointsEval T j h)
  refine ⟨G.affinePointPi T y, (H.affinePointsPiEquiv T).injective ?_⟩
  funext j
  rw [affinePointsPiEquiv_apply, affinePointsPiEquiv_apply, ← hy j,
    ← G.affinePointsEval_pi T y j]
  simp only [affinePointsEval, affinePointMap_apply, Category.assoc]

omit [Surjective π.hom.hom.left] [LocallyOfFiniteType π.hom.hom.left]
  [IsAffine G.X.left] [IsAffine H.X.left] in
private theorem map_target {R S : Type u} [CommRing R] [CommRing S] [Algebra k R] [Algebra k S]
    (f : R →ₐ[k] S) (g : Lie.AffinePoints G R) :
    Lie.affineMap H f (g ≫ π.hom.hom) = Lie.affineMap G f g ≫ π.hom.hom := by
  rw [Lie.affineMap_apply, Lie.affineMap_apply, Category.assoc]

private theorem lift_artin (Ω : Type u) [Field Ω] [IsAlgClosed Ω]
    {R : Type u} [CommRing R] [Algebra k R] [Algebra Ω R] [Module.Finite Ω R] [IsReduced R]
    (h : Lie.AffinePoints H R) : ∃ g : Lie.AffinePoints G R, g ≫ π.hom.hom = h := by
  have : IsArtinianRing R := IsArtinianRing.of_finite Ω R
  let D := fun m : MaximalSpectrum R => R ⧸ m.asIdeal
  let e := (IsArtinianRing.equivPi R).restrictScalars k
  have hd (m : MaximalSpectrum R) (x : Lie.AffinePoints H (D m)) :
      ∃ g : Lie.AffinePoints G (D m), g ≫ π.hom.hom = x := by
    let : Field (D m) := Ideal.Quotient.field m.asIdeal
    let f := (IsAlgClosed.lift : D m →ₐ[Ω] Ω)
    have hf : Function.Bijective f := ⟨f.injective, fun a => ⟨algebraMap Ω _ a, f.commutes a⟩⟩
    have : IsAlgClosed (D m) := IsAlgClosed.of_ringEquiv Ω _
      (AlgEquiv.ofBijective f hf).symm.toRingEquiv
    exact lift_field π x
  obtain ⟨g, hg⟩ := lift_product π D hd (Lie.affineMap H e.toAlgHom h)
  refine ⟨Lie.affineMap G e.symm.toAlgHom g, ?_⟩
  rw [← map_target, hg, ← Lie.affineMap_comp,
    show e.symm.toAlgHom.comp e.toAlgHom = AlgHom.id k R by ext; simp, Lie.affineMap_id]

/-- A point over a finite unramified algebra lifts after mapping to any
coefficient algebra admitting a map from each finite field extension. -/
theorem lift_finite_algebra [CharZero k] [LocallyOfFiniteType G.X.hom]
    {B W : Type u} [CommRing B] [Algebra k B] [Module.Finite k B]
    [Algebra.FormallyUnramified k B] [CommRing W] [Algebra k W]
    (hw : ∀ (L : Type u) [Field L] [Algebra k L] [FiniteDimensional k L], Nonempty (L →ₐ[k] W))
    (i : B →ₐ[k] W) (h : Lie.AffinePoints H B) :
    ∃ g : Lie.AffinePoints G W, g ≫ π.hom.hom = Lie.affineMap H i h := by
  let Ω := AlgebraicClosure k
  have : IsGalois k Ω := ⟨⟩
  have : IsReduced (Ω ⊗[k] B) := Algebra.FormallyUnramified.isReduced_of_field Ω _
  obtain ⟨g, hg⟩ := lift_artin π Ω
    (Lie.affineMap H (Algebra.TensorProduct.includeRight : B →ₐ[k] Ω ⊗[k] B) h)
  obtain ⟨L, _, _, y, hy⟩ := Elliptic.exists_levelMap_eq G g
  have he : y ≫ π.hom.hom = Lie.affineMap H Algebra.TensorProduct.includeRight h := by
    apply CocharacterDatum.affineMap_injective (Elliptic.levelMap L) (Elliptic.levelMap_injective L)
    rw [map_target, hy, hg, ← Lie.affineMap_comp, Elliptic.levelMap_comp_includeRight]
  obtain ⟨j⟩ := hw L
  let f : L ⊗[k] B →ₐ[k] W := Algebra.TensorProduct.lift j i (fun _ _ => Commute.all _ _)
  refine ⟨Lie.affineMap G f y, ?_⟩
  rw [← map_target, he, ← Lie.affineMap_comp,
    show f.comp Algebra.TensorProduct.includeRight = i by ext; simp [f]]

end Algebra

section Tensor

variable {F : Type u} [Field F] [CharZero F]
    {G H : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]
    [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType H.X.hom]
    (π : G ⟶ H) [Surjective π.hom.hom.left] [LocallyOfFiniteType π.hom.hom.left]

local notation "K" => AlgebraicClosure F

omit [CharZero F] [LocallyOfFiniteType H.X.hom] in
private theorem lift_baseChange {V : Type u} [Field V] [Algebra F V] [CharZero V]
    {B W : Type u} [CommRing B] [CommRing W] [Algebra V B] [Algebra V W]
    [Algebra F B] [Algebra F W] [IsScalarTower F V B] [IsScalarTower F V W]
    [Module.Finite V B] [Algebra.FormallyUnramified V B]
    (hw : ∀ (L : Type u) [Field L] [Algebra V L] [FiniteDimensional V L], Nonempty (L →ₐ[V] W))
    (i : B →ₐ[V] W) (h : Lie.AffinePoints H B) :
    ∃ g : Lie.AffinePoints G W, g ≫ π.hom.hom = Lie.affineMap H (i.restrictScalars F) h := by
  let b := algebraBaseMap F V
  let C := (GroupScheme.baseChange b).obj G
  let D := (GroupScheme.baseChange b).obj H
  let f := (GroupScheme.baseChange b).map π
  have hp := (baseChange_map_isPullback b π).flip
  have : Surjective f.hom.hom.left := MorphismProperty.of_isPullback hp inferInstance
  have : LocallyOfFiniteType f.hom.hom.left := MorphismProperty.of_isPullback hp inferInstance
  have : IsAffineHom C.X.hom := inferInstanceAs (IsAffineHom (Limits.pullback.snd G.X.hom b))
  have : IsAffineHom D.X.hom := inferInstanceAs (IsAffineHom (Limits.pullback.snd H.X.hom b))
  have : IsAffine C.X.left := isAffine_of_isAffineHom C.X.hom
  have : IsAffine D.X.left := isAffine_of_isAffineHom D.X.hom
  have : LocallyOfFiniteType C.X.hom :=
    inferInstanceAs (LocallyOfFiniteType (Limits.pullback.snd G.X.hom b))
  obtain ⟨g, hg⟩ := lift_finite_algebra f hw i ((Lie.affineBaseChangeEquiv F V H B).symm h)
  refine ⟨Lie.affineBaseChangeEquiv F V G W g, ?_⟩
  rw [← Lie.affineBaseChangeEquiv_target, hg, Lie.affineBaseChangeEquiv_naturality,
    MulEquiv.apply_symm_apply]

theorem lift_tensor {V : Type u} [Field V] [Algebra F V] [CharZero V]
    (hw : ∀ (L : Type u) [Field L] [Algebra V L] [FiniteDimensional V L],
      Nonempty (L →ₐ[V] V ⊗[F] K))
    (h : Lie.AffinePoints H (K ⊗[F] V)) :
    ∃ g : Lie.AffinePoints G (K ⊗[F] V), g ≫ π.hom.hom = h := by
  have : IsAffine H.X.left := isAffine_of_isAffineHom H.X.hom
  have : IsGalois F K := ⟨⟩
  obtain ⟨E, _, _, h₀, he⟩ := Elliptic.exists_levelMap_eq H h
  have : Algebra.FormallyUnramified F E := Algebra.FormallyUnramified.of_isSeparable F E
  let i : V ⊗[F] E →ₐ[V] V ⊗[F] K := Algebra.TensorProduct.lTensor V E.val
  let j := (Algebra.TensorProduct.comm F E V).toAlgHom
  let k := (Algebra.TensorProduct.comm F V K).toAlgHom
  have hk : (k.comp (i.restrictScalars F)).comp j = Elliptic.levelMap E := by
    apply Algebra.TensorProduct.ext'
    intro a b
    simp [i, j, k, Elliptic.levelMap]
  obtain ⟨g, hg⟩ := lift_baseChange π hw i (Lie.affineMap H j h₀)
  refine ⟨Lie.affineMap G k g, ?_⟩
  rw [← map_target, hg, ← Lie.affineMap_comp, ← Lie.affineMap_comp, hk, he]

end Tensor

/-- A surjection of affine algebraic groups induces a surjection on points
over the full local tensor product with the global algebraic closure. -/
theorem localMap_surjective {F : Type u} [Field F] [NumberField F]
    {G H : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]
    [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType H.X.hom]
    (π : G ⟶ H) [Surjective π.hom.hom.left] [LocallyOfFiniteType π.hom.hom.left]
    (p : Place F) : Function.Surjective (localMap π p) := by
  cases p with
  | inl v => exact lift_tensor (V := InfiniteCompletion F v) π (GeometricLocalTensor.infinite v)
  | inr v => exact lift_tensor (V := FiniteCompletion F v) π (GeometricLocalTensor.finite v)

variable {F : Type u} [Field F] [NumberField F]
    {G H : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]
    [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType H.X.hom]
    (π : G ⟶ H) [Surjective π.hom.hom.left] [LocallyOfFiniteType π.hom.hom.left]
    (p : Place F)

/-- Choose a lift at one place, independently of any other place. -/
def localLift (w : Lie.AffinePoints H (LocalCoefficients p)) :
    Lie.AffinePoints G (LocalCoefficients p) :=
  (localMap_surjective π p w).choose

theorem localMap_localLift (w : Lie.AffinePoints H (LocalCoefficients p)) :
    localMap π p (localLift π p w) = w :=
  (localMap_surjective π p w).choose_spec

end Langlands.Stabilization.TwistedElliptic.GeometricTransport

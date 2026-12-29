import Langlands.GroupScheme.ZExtension
import Langlands.GroupScheme.CocycleKernelTwist
import Langlands.GroupScheme.Rational.DerivedQuotientHasseKernel
import Langlands.GroupScheme.Rational.FppfQuotientSmooth
import Langlands.GroupScheme.Rational.SimplyConnectedHasseAlmostSimple
import Langlands.AbelianScheme.KernelBaseChange

/-! # Reflection of local triviality through a z-extension -/

noncomputable section
universe u

open CategoryTheory AlgebraicGeometry
open CategoryTheory.Limits hiding kernel
open scoped CategoryTheory.MonObj TensorProduct

namespace Langlands.Stabilization.TwistedElliptic.Adelic

open GroupScheme

set_option backward.isDefEq.respectTransparency false

/-- Descent of a trivialization through an affine faithfully flat quotient
when kernel cocycles on affine faithfully flat covers vanish. -/
theorem isTrivial_of_quotient {S : Scheme.{u}} {H G : GroupScheme S}
    (p : H ⟶ G) [IsAffineHom p.hom.hom.left] [Flat p.hom.hom.left] [Surjective p.hom.hom.left]
    (hk : ∀ (V : Over S) [IsAffineHom V.hom] [Flat V.hom] [Surjective V.hom],
      ∀ ζ : Cocycle (kernel p) V, ζ.IsTrivial)
    {U : Over S} [IsAffineHom U.hom] [Flat U.hom] [Surjective U.hom]
    (ξ : Cocycle H U) (hξ : (ξ.map p).IsTrivial) : ξ.IsTrivial := by
  obtain ⟨y, hy⟩ := hξ
  let V : Over S := Over.mk (pullback.snd p.hom.hom.left y.left ≫ U.hom)
  let r : V ⟶ U := Over.homMk (pullback.snd p.hom.hom.left y.left) rfl
  let g : V ⟶ H.X := Over.homMk (pullback.fst p.hom.hom.left y.left) (by
    change _ = pullback.snd p.hom.hom.left y.left ≫ U.hom
    rw [← Over.w p.hom.hom, ← Category.assoc, pullback.condition, Category.assoc, Over.w y])
  have hg : g ≫ p.hom.hom = r ≫ y := by
    apply Over.OverMorphism.ext
    exact pullback.condition
  have : MorphismProperty.IsStableUnderBaseChange (@IsAffineHom : MorphismProperty Scheme.{u}) :=
    isAffineHom_isStableUnderBaseChange
  have : IsAffineHom (pullback.snd p.hom.hom.left y.left) :=
    MorphismProperty.pullback_snd _ _ inferInstance
  have : IsAffineHom V.hom := inferInstanceAs
    (IsAffineHom (pullback.snd p.hom.hom.left y.left ≫ U.hom))
  have : Flat V.hom := inferInstanceAs (Flat (pullback.snd p.hom.hom.left y.left ≫ U.hom))
  have : Surjective V.hom := inferInstanceAs
    (Surjective (pullback.snd p.hom.hom.left y.left ≫ U.hom))
  apply Cocycle.IsTrivial.of_refine_fpqcCover r
  refine Cocycle.isTrivial_of_kernelTwist (ξ.refine r) p g ?_ (hk V _)
  intro Z a b
  rw [hg]
  change (ξ.map p).toFun (a ≫ r) (b ≫ r) = (a ≫ r ≫ y) * (b ≫ r ≫ y)⁻¹
  rw [hy, Category.assoc, Category.assoc]

variable {F : Type u} [Field F] {G : GroupScheme (Spec (CommRingCat.of F))}
    (z : ZExtension G) (K : Type u) [Field K] [Algebra F K]

local notation "bc" => GroupScheme.baseChange (algebraBaseMap F K)

/-- The kernel over an extension field is the scalar extension of the
induced torus in the z-extension. -/
def zKernelIso : kernel ((bc).map z.p) ≅ (bc).obj z.Z.toGrp :=
  (kernelBaseChangeIso (algebraBaseMap F K) z.p).symm ≪≫
    (bc).mapIso (z.isZExtension.quotient.kernelIso
      (z := z.i) ⟨z.isZExtension.closed.mono_overHom, rfl⟩).symm

private theorem zKernel_weil (B : Type u) [CommRing B] [Algebra F B]
    [Module.Finite F B] [Module.Projective F B]
    (e : z.Z.toGrp ≅ WeilGm.groupScheme (CommRingCat.of F) B)
    {V : Over (Spec (CommRingCat.of K))}
    [IsAffineHom V.hom] [Flat V.hom] [Surjective V.hom]
    (ξ : Cocycle (kernel ((bc).map z.p)) V) : ξ.IsTrivial := by
  let φ : kernel ((bc).map z.p) ≅ WeilGm.groupScheme (CommRingCat.of K) (K ⊗[F] B) :=
    zKernelIso z K ≪≫ (bc).mapIso e ≪≫
      WeilGm.algebraBaseChangeIso (CommRingCat.of F) (CommRingCat.of K) B
  exact Cocycle.isTrivial_of_weilPresentation_of_semilocal
    (A := CommRingCat.of K) (B := CommRingCat.of (K ⊗[F] B)) ξ φ

private theorem zKernel_trivial {V : Over (Spec (CommRingCat.of K))}
    [IsAffineHom V.hom] [Flat V.hom] [Surjective V.hom]
    (ξ : Cocycle (kernel ((bc).map z.p)) V) : ξ.IsTrivial := by
  have h := z.isZExtension.induced
  obtain ⟨E, _, _, _, _, hE, _⟩ := h
  obtain ⟨n, M, ⟨e⟩⟩ := inducedTorusWeilDecomposition F E z.Z hE z.isZExtension.induced
  exact zKernel_weil z K (∀ i, M i) (Langlands.CommGroupScheme.groupIso e) ξ

/-- Reflection of triviality after extending scalars to an arbitrary field. -/
theorem zExtension_isTrivial {V : Over (Spec (CommRingCat.of K))}
    [IsAffineHom V.hom] [Flat V.hom] [Surjective V.hom]
    (ξ : Cocycle ((bc).obj z.H) V) (hξ : (ξ.map ((bc).map z.p)).IsTrivial) :
    ξ.IsTrivial := by
  have : IsAffineHom z.H.X.hom := z.isZExtension.source_reductive.isAffineHom
  have : IsAffineHom G.X.hom := z.isZExtension.target_reductive.isAffineHom
  have : IsAffine z.H.X.left := isAffine_of_isAffineHom z.H.X.hom
  have : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  have : IsAffineHom z.p.hom.hom.left := isAffineHom_of_isAffine _
  have : MorphismProperty.IsStableUnderBaseChange (@IsAffineHom : MorphismProperty Scheme.{u}) :=
    isAffineHom_isStableUnderBaseChange
  have : IsAffineHom ((bc).map z.p).hom.hom.left :=
    MorphismProperty.overPullbackMap (P := @IsAffineHom) _ z.p.hom.hom inferInstance
  have : Flat ((bc).map z.p).hom.hom.left :=
    MorphismProperty.overPullbackMap (P := @Flat) _ z.p.hom.hom z.isZExtension.quotient.1
  have : Surjective ((bc).map z.p).hom.hom.left :=
    MorphismProperty.overPullbackMap (P := @Surjective) _ z.p.hom.hom z.isZExtension.quotient.2.1
  exact isTrivial_of_quotient ((bc).map z.p) (fun _ _ _ _ => zKernel_trivial z K) ξ hξ

private theorem zExtension_baseChange {U : Over (Spec (CommRingCat.of F))}
    [IsAffineHom U.hom] [Flat U.hom] [Surjective U.hom]
    (ξ : Cocycle z.H U) (hξ : ((ξ.map z.p).baseChangePullback (algebraBaseMap F K)).IsTrivial) :
    (ξ.baseChangePullback (algebraBaseMap F K)).IsTrivial := by
  let b := algebraBaseMap F K
  let V := (Over.pullback b).obj U
  have : MorphismProperty.IsStableUnderBaseChange (@IsAffineHom : MorphismProperty Scheme.{u}) :=
    isAffineHom_isStableUnderBaseChange
  have : IsAffineHom V.hom :=
    MorphismProperty.pullback_snd U.hom b (P := @IsAffineHom) inferInstance
  have : Flat V.hom := inferInstanceAs (Flat (pullback.snd U.hom b))
  have : Surjective V.hom := inferInstanceAs (Surjective (pullback.snd U.hom b))
  apply zExtension_isTrivial z K (V := V)
  obtain ⟨y, hy⟩ := hξ
  refine ⟨y, fun a c => ?_⟩
  rw [Cocycle.baseChangePullback, ← Cocycle.baseChange_map_toFun]
  exact hy a c

/-- A cocycle on an affine faithfully flat cover is everywhere locally
trivial if its projection through a z-extension is. -/
theorem zExtension_locallyTrivial [NumberField F] {U : Over (Spec (CommRingCat.of F))}
    [IsAffineHom U.hom] [Flat U.hom] [Surjective U.hom]
    (ξ : Cocycle z.H U) (hξ : (ξ.map z.p).LocallyTrivial) : ξ.LocallyTrivial := by
  rintro (v | v)
  · exact zExtension_baseChange z v.Completion ξ (hξ (.inl v))
  · exact zExtension_baseChange z (Global.FiniteCompletion F v) ξ (hξ (.inr v))

end Langlands.Stabilization.TwistedElliptic.Adelic

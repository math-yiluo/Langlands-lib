import Langlands.Stabilization.TwistedElliptic.AdelicModelLie
import Langlands.Stabilization.TwistedElliptic.EnlargementIndependenceReductionProof
import Langlands.GroupScheme.Lie.SmoothDifferential

/-! # Exactness of tangent maps for a central refinement -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj TensorProduct NumberField NumberField.AdeleRing

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme GroupScheme.Lie Global Adelic Centralizer AdelicPair

universe u

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000

variable {F : Type u} [Field F]

namespace CentralSequence

variable {B H : GroupScheme (Spec (CommRingCat.of F))}
  {T : CommGroupScheme (Spec (CommRingCat.of F))} {k : T.toGrp ⟶ B} {π : B ⟶ H}
  [IsAffineHom B.X.hom] [IsAffineHom H.X.hom] [IsAffineHom T.toGrp.X.hom]
  {E : Type u} [CommRing E] [Algebra F E]

theorem lie_exact_algebra (h : CentralSequence k π) :
    LinearMap.ker (targetMapLinear π E) = LinearMap.range (targetMapLinear k E) := by
  ext y
  rw [LinearMap.mem_ker, mem_targetMapLinear_iff h.1]
  change targetMapLinear π E y = 0 ↔ y.toMul.val ∈ (SubgroupFunctor.range k).carrier _
  rw [← h.2.2.2.2.2, mem_range_kernelι_iff]
  exact ⟨fun e => congrArg (fun z : Additive (lieKernel H E) => z.toMul.val) e,
    fun e => Additive.toMul.injective (Subtype.ext e)⟩

omit [IsAffineHom T.toGrp.X.hom] in
theorem lie_surjective_algebra (h : CentralSequence k π) (ht : IsTorus T.toGrp) :
    Function.Surjective (targetMapLinear π E) := by
  have hrep : (SubgroupFunctor.range k).IsRepresentedBy k := ⟨h.1.mono_overHom, rfl⟩
  exact targetMapLinear_surjective_of_smooth π E
    (h.2.2.smooth_of_smooth_kernel hrep ht.isConnectedReductive_of_fieldSplitting.smooth)

omit [IsAffineHom H.X.hom] in
theorem adjoint_kernel (h : CentralSequence k π) (g : Lie.AffinePoints B E)
    (x : Additive (lieKernel T.toGrp E)) :
    adjoint B E g (targetMapLinear k E x) = targetMapLinear k E x := by
  apply Additive.toMul.injective
  apply Subtype.ext
  rw [adjoint_val]
  have hc := commute_of_mem_center (h.2.1 _ (SubgroupFunctor.mem_range.mpr
    ⟨x.toMul.val,rfl⟩)) (Lie.constant B g)
  rw [lieKernelHomLinear_val, hc.symm.eq, mul_inv_cancel_right]

end CentralSequence

namespace AdelicPair.Refinement

variable [NumberField F] {I G : GroupScheme (Spec (CommRingCat.of F))}
  [Smooth I.X.hom] [IsAffineHom I.X.hom] {i : I ⟶ G} {R S : TorusResolution i}
  {P : AdelicPair R} {Q : AdelicPair S} (r : Q.Refinement P)
  {K : Type u} [Field K] [Algebra F K] (x : Q.Rep) (p : 𝔸[F] →ₐ[F] K)

local notation "E" => K ⊗[F] AlgebraicClosure F

theorem modelPoint_rep : Q.modelPoint x p ≫ r.π.hom.hom = P.modelPoint (r.rep x) p := by
  unfold modelPoint
  rw [affineMap_apply, affineMap_apply, Category.assoc]
  rfl

/-- The infinitesimal preimage property descends to the local models. -/
theorem modelLie_preimage (U : Q.LocalModel x p) (V : P.LocalModel (r.rep x) p)
    [IsAffineHom U.J.X.hom] [IsAffineHom V.J.X.hom]
    [IsAffineHom Q.H.X.hom] [IsAffineHom P.H.X.hom] :
    LinearMap.range (modelLie U.j K) =
      (LinearMap.range (modelLie V.j K)).comap (targetMapLinear r.π K) := by
  have := Q.connected.isAffineHom
  have := P.connected.isAffineHom
  ext y
  rw [Submodule.mem_comap, mem_modelLie_untwist U.closed Q.closedA _ _ U.compare,
    mem_modelLie_untwist V.closed P.closedA _ _ V.compare, r.mem_preimage]
  change (targetMapLinear r.π (E) (adjoint Q.H (E) (Q.modelPoint x p)
    (lieKernelMapLinear Q.H ((Algebra.ofId K (E)).restrictScalars F) y))).toMul.val ∈ _ ↔ _
  rw [lieKernelHomLinear_adjoint, lieKernelHomLinear_map, modelPoint_rep]

end AdelicPair.Refinement

end Langlands.Stabilization.TwistedElliptic

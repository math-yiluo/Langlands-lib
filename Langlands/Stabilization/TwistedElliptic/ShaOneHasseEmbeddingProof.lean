import Langlands.Stabilization.TwistedElliptic.ShaOneHasseEmbedding
import Langlands.Stabilization.Elliptic.FirstObstructionHasse

/-! # Embedding adelically trivial Galois classes into the torsor Hasse kernel -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj TensorProduct NumberField NumberField.AdeleRing

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Global Endoscopy Adelic

universe u

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 100000
set_option maxRecDepth 3000

variable {F : Type u} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}

namespace ShaOne

open GaloisCocycle

/-- Recover a scheme cocycle on the algebraic closure cover with the given
Galois values. Its local triviality comes from the finite level of the adelic point. -/
theorem exists_locallyTrivial_cocycle [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
    (z : GaloisZ1 G) (x : Lie.AffinePoints G (GeomAdeles F))
    (hx : ∀ σ : Gal F, diagonal G (z.val.val σ) = x * (action G σ x)⁻¹) :
    ∃ ξ : Cocycle G (cover F (AlgebraicClosure F)), ξ.LocallyTrivial ∧
      TwistedConjugacy.schemeValues ξ = z.val := by
  have hdiag : Function.Injective (Lie.affineMap G (Algebra.TensorProduct.includeLeft :
      AlgebraicClosure F →ₐ[F] AlgebraicClosure F ⊗[F] 𝔸[F])) :=
    CocharacterDatum.affineMap_injective _ (Algebra.TensorProduct.includeLeft_injective
      (S := F) (NumberField.AdeleRing.algebraMap_injective (𝓞 F) F))
  obtain ⟨E, hfin, hgal, y, hy⟩ := Elliptic.exists_levelMap_eq (A := 𝔸[F]) G x
  have hcoc : ∀ σ τ : Gal F, z.val.val (σ * τ) =
      z.val.val σ * GaloisPoint.conjugate F (AlgebraicClosure F) G σ (z.val.val τ) :=
    z.val.property
  have hE := Elliptic.eq_one_of_mem_fixingSubgroup G x z.val.val hdiag hx E y hy
  let b := GaloisCocycleFiniteRecovery.value G z.val.val hcoc E hE
  have hb := GaloisCocycleFiniteRecovery.value_mul G z.val.val hcoc E hE
  have hby := Elliptic.affineMap_includeLeft_value G x z.val.val hx hcoc E hE y hy
  have hloc : (ofValues b hb).LocallyTrivial := by
    rintro (w | v)
    · let : CharZero w.Completion :=
        charZero_of_injective_algebraMap (algebraMap F w.Completion).injective
      exact Elliptic.isTrivial_baseChange_ofValues G b hb y hby (Kv := w.Completion)
        (adeleProjection F (.inl w))
    · let : CharZero (v.adicCompletion F) :=
        charZero_of_injective_algebraMap (algebraMap F (v.adicCompletion F)).injective
      exact Elliptic.isTrivial_baseChange_ofValues G b hb y hby (Kv := v.adicCompletion F)
        (adeleProjection F (.inr v))
  let r := coverMap F E (AlgebraicClosure F)
  refine ⟨(ofValues b hb).refine r, hloc.refine r, Subtype.ext ?_⟩
  funext σ
  change value ((ofValues b hb).refine (coverMap F E (AlgebraicClosure F))) σ = z.val.val σ
  rw [value_refine, value_ofValues]
  exact GaloisCocycleFiniteRecovery.extend_value G z.val.val hcoc E hE σ

/-- A scheme cohomology relation already witnesses equality of the locally
constant classes represented by its Galois values. -/
theorem eq_of_mk_eq {ξ ξ₂ : Cocycle G (cover F (AlgebraicClosure F))}
    {hξ : ξ.LocallyTrivial} {hξ₂ : ξ₂.LocallyTrivial} {z t : GaloisZ1 G}
    (hz : TwistedConjugacy.schemeValues ξ = z.val)
    (ht : TwistedConjugacy.schemeValues ξ₂ = t.val)
    (h : NumberFieldHasseKernel.mk ξ hξ = NumberFieldHasseKernel.mk ξ₂ hξ₂) :
    (Quotient.mk _ z : GaloisH1 G) = Quotient.mk _ t := by
  have hc : ξ.Cohomologous ξ₂ := Quotient.exact h
  have he : (Quotient.mk _ ξ : Quotient (Cocycle.cohomologySetoid G _)) =
      Quotient.mk _ ξ₂ := Quotient.sound hc
  have hv := congrArg TwistedConjugacy.schemeClasses he
  change (Quotient.mk _ (TwistedConjugacy.schemeValues ξ) :
    TwistedConjugacy.H1 (Gal F) (Geom G)) = Quotient.mk _ (TwistedConjugacy.schemeValues ξ₂) at hv
  rw [hz, ht] at hv
  have hr := Quotient.exact hv
  exact Quotient.sound hr

end ShaOne

/-- The representative-preserving embedding for affine groups of finite type. -/
theorem shaOneHasseEmbedding : ShaOneHasseEmbeddingStatement.{u} := by
  intro F _ _ G _ _
  choose z x hz hx using fun c : ShaOne G => c.property
  choose ξ hξ hv using fun c : ShaOne G =>
    ShaOne.exists_locallyTrivial_cocycle (z c) (x c) (hx c)
  let f (c : ShaOne G) := NumberFieldHasseKernel.mk (ξ c) (hξ c)
  have hf : Function.Injective f := by
    intro c d h
    apply Subtype.ext
    rw [← hz c, ← hz d]
    exact ShaOne.eq_of_mk_eq (hv c) (hv d) h
  exact ⟨⟨f, hf⟩, fun c => ⟨ξ c, hξ c, z c, rfl, hz c, hv c⟩⟩

/-- Finiteness of the torsor Hasse kernel implies finiteness of the geometric
adelic kernel of a connected reductive group in the same universe. -/
theorem finite_shaOne_of_finite_hasseKernel (hG : IsConnectedReductive G)
    (hfin : Finite (NumberFieldHasseKernel F G)) : Finite (ShaOne G) := by
  let : IsAffineHom G.X.hom := hG.isAffineHom
  let : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  let : Smooth G.X.hom := hG.smooth
  obtain ⟨e, _⟩ := shaOneHasseEmbedding (G := G)
  exact Finite.of_injective e e.injective

end Langlands.Stabilization.TwistedElliptic

import Langlands.TraceFormula.GeometricKernel.JordanProof
import Langlands.TraceFormula.GeometricKernel.UnipotentLift
import Langlands.TraceFormula.TwistedOrbital
import Langlands.GroupScheme.IdentityComponentPowers
import Langlands.GroupScheme.Torus.BaseChange

/-! # Strongly regular coarse classes are single rational orbits -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.TraceFormula.GeometricKernel

open GroupScheme GroupScheme.GaloisPointComparison Endoscopy.SimultaneousTransfer
  Global AdelicGroupPoints TwistedParabolic

variable {F : Type} [Field F] {G : GroupScheme (Spec (CommRingCat.of F))}

section Field

variable [CharZero F] (hG : IsConnectedReductive G)

include hG in
set_option maxHeartbeats 900000 in
/-- A unipotent point lying in the image of a torus is trivial. -/
theorem unipotent_eq_one_of_torus_image {T : GroupScheme (Spec (CommRingCat.of F))}
    (hT : IsTorus T) (j : T ⟶ G) (t : rationalPoints T)
    (hu : IsUnipotentSection (rationalPoints.map j t)) : rationalPoints.map j t = 1 := by
  let K := AlgebraicClosure F
  have hGK := connectedReductiveFieldExtensionStatement F K G hG
  have : IsAffineHom (baseChanged F K G).X.hom := hGK.isAffineHom
  have : Smooth (baseChanged F K G).X.hom := hGK.smooth
  have : IsAffineHom G.X.hom := hG.isAffineHom
  have : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  have ht : IsSemisimpleSection (rationalExtend F K G (rationalPoints.map j t)) := by
    rw [GaloisPointComparison.rationalExtend_map]
    apply IsSemisimpleSection.map
    exact isSemisimpleSection_of_isSplitTorus
      ((hT.baseChange (K := K)).isSplitTorus_of_finiteGaloisSplitting torusFiniteGaloisSplitting) _
  have hx := isUnipotentSection_rationalExtend hG hu
  have he : rationalExtend F K G (rationalPoints.map j t) = 1 :=
    (semisimple_unipotent_unique ht IsUnipotentSection.one (by simp)
      isSemisimpleSection_one hx (by simp) (by simp [K])).1
  apply (rationalCoeffEquiv F G).injective
  apply GaloisPoint.extend_injective F K G
  simpa only [baseChangeCoeffEquiv_rationalExtend,map_one] using
    congrArg (baseChangeCoeffEquiv F K G) he

include hG in
/-- The neutral torus condition suffices even for disconnected centralizers. -/
theorem unipotent_eq_one_of_torus_component {Z : GroupScheme (Spec (CommRingCat.of F))}
    [Smooth Z.X.hom] [IsAffineHom Z.X.hom] (hZ : IsTorus (identityComponent Z))
    (j : Z ⟶ G) (z : rationalPoints Z) (hu : IsUnipotentSection (rationalPoints.map j z)) :
    rationalPoints.map j z = 1 := by
  let n := IdentityComponent.positivePowerExponent Z z
  have hn : 0 < n := IdentityComponent.positivePowerExponent_pos Z z
  let t : rationalPoints (identityComponent Z) := IdentityComponent.positivePowerPoint Z z
  have ht : rationalPoints.map (identityComponentι Z) t = z ^ n :=
    IdentityComponent.positivePowerPoint_inclusion Z z
  have he : rationalPoints.map (identityComponentι Z ≫ j) t = rationalPoints.map j z ^ n := by
    rw [rationalPoints_map_comp,ht,map_pow]
  have hp : rationalPoints.map j z ^ n = 1 := by
    rw [← he]
    exact unipotent_eq_one_of_torus_image hG hZ _ _ (he.symm ▸ hu.pow' n)
  have : IsAffineHom G.X.hom := hG.isAffineHom
  have : Smooth G.X.hom := hG.smooth
  exact (existsUnique_unipotent_root (G := G) IsUnipotentSection.one hn).unique
    ⟨hu,hp⟩ ⟨IsUnipotentSection.one,one_pow _⟩

include hG in
theorem eq_of_regular_semisimplePart {θ : G ≅ G} {s d : rationalPoints G}
    (m : RegularModel θ s) (h : IsSemisimplePart θ d s) : d = s := by
  obtain ⟨_,u,hu,h₁,h₂⟩ := h
  have hfix : rationalPoints.map (adjointAt θ s).hom u = u := by
    rw [rationalPoints_map_adjointAt_hom,← h₂,h₁,mul_inv_cancel_right]
  have hr : u ∈ (SubgroupFunctor.range m.i).carrier (Over.mk (𝟙 _)) := by
    rw [m.represents.2,mem_endomorphismFixedSubgroup]
    exact hfix
  obtain ⟨z,hz⟩ := SubgroupFunctor.mem_range.mp hr
  change rationalPoints.map m.i z = u at hz
  have he := unipotent_eq_one_of_torus_component hG m.torus m.i z (hz.symm ▸ hu)
  rw [h₁,← hz,he,one_mul]

end Field

variable [NumberField F] {θ : G ≅ G}

/-- The coarse class attached to a strongly regular rational element. -/
def regularClass (s : Endoscopy.SimultaneousTransfer.Regular θ) : Classes θ :=
  ⟨coarseClass θ s.val,s.val,s.property.some.semisimple,rfl⟩

/-- No additional unipotent orbit occurs in a strongly regular coarse class. -/
theorem regularClass_eq_twistedClass (hG : IsConnectedReductive G)
    (s : Endoscopy.SimultaneousTransfer.Regular θ) :
    (regularClass s).val = twistedClass (rationalSubgroup F G) (adelicPointsIso F θ)
      (principal F G s.val) := by
  ext x
  constructor
  · rintro ⟨d,g,rfl,hd⟩
    have h := hd.conj g⁻¹
    rw [inv_inv,map_inv,← mul_assoc,mul_inv_cancel_left,mul_inv_cancel_right] at h
    have he := eq_of_regular_semisimplePart hG s.property.some h
    refine ⟨principal F G g,mem_rationalSubgroup_iff_principal.mpr ⟨g,rfl⟩,?_⟩
    rw [adelicPointsIso_principal,← map_inv,← map_mul,← map_mul,← he]
    congr 1
    group
  · rintro ⟨a,ha,rfl⟩
    obtain ⟨g,rfl⟩ := mem_rationalSubgroup_iff_principal.mp ha
    rw [adelicPointsIso_principal,← map_inv,← map_mul,← map_mul]
    exact ⟨_,g,rfl,IsSemisimplePart.self (TwistedSemisimple.conj s.property.some.semisimple g)⟩

end Langlands.TraceFormula.GeometricKernel

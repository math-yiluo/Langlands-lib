import Langlands.Stabilization.TwistedElliptic.PairTateSquare
import Langlands.Stabilization.TwistedElliptic.SpecialTorusProof
import Langlands.GroupScheme.Torus.GaloisInvariantLatticesProof
import Langlands.GroupScheme.Torus.SplitLatticeBaseChange

/-! # Vanishing of the invariant kernel for elliptic aligned resolutions -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Global TorusClass Elliptic Elliptic.AdelicLocalization

universe u

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 100000
set_option maxRecDepth 3000

variable {F : Type} [Field F] [NumberField F]

/-- Descend a fixed geometric cocharacter in a kernel to the same kernel over the base. -/
theorem TorusClass.exists_rational_kernel {S V : CommGroupScheme (Spec (CommRingCat.of F))}
    (f : S.toGrp ⟶ V.toGrp) (hS : IsTorus S.toGrp) (x : Adelic.X S)
    (hx : ∀ σ, geometricAction F S σ x = x) (hf : cocharacterMap f x = 0) :
    ∃ ν : cocharacterLattice S, cocharacterLattice.baseChange (algebraBaseMap F (AlgebraicClosure F)) S ν = x ∧
      CommGroupScheme.groupHom ν ≫ f = 0 := by
  let : IsAffineHom S.toGrp.X.hom := hS.isConnectedReductive_of_fieldSplitting.isAffineHom
  obtain ⟨ν, hν⟩ := (galoisInvariantLattices F (AlgebraicClosure F) S).2.2 ⟨x, hx⟩
  have h : cocharacterLattice.baseChange (algebraBaseMap F (AlgebraicClosure F)) S ν = x :=
    congrArg Subtype.val hν
  refine ⟨ν, h, ?_⟩
  change ν ≫ (Additive.ofMul f : S ⟶ V) = 0
  apply cocharacterLattice.baseChangeToInvariants_injective F (AlgebraicClosure F) V
  rw [map_zero]
  apply Subtype.ext
  rw [cocharacterLattice.coe_baseChangeToInvariants, cocharacterLattice.baseChange_comp, h]
  exact hf

namespace EndoscopicTorus

variable {L : QuasiSplitChart F} {T : EndoscopicTorus L}

omit [NumberField F] in
/-- A rational cocharacter killed in the quotient factors through an anisotropic torus. -/
theorem Elliptic.kernel_zero (hT : T.Elliptic) (u : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ T.R.Tsc.toGrp)
    (hu : u ≫ T.R.r ≫ T.R.v = 0) : u = 0 := by
  let : IsAffineHom T.Usc.toGrp.X.hom := T.torusUsc.isConnectedReductive_of_fieldSplitting.isAffineHom
  have hgm := isSplitTorus_gm (S := Spec (CommRingCat.of F))
  obtain ⟨g, hg⟩ := T.factor_fixed_of_quotient_zero hgm.isTorus u hu
  rw [← hg, IsAnisotropic.hom_eq_zero_of_isSplitTorus hT hgm g, Limits.zero_comp]

variable {I G : GroupScheme (Spec (CommRingCat.of F))}
  [Smooth I.X.hom] [IsAffineHom I.X.hom] {i : I ⟶ G} {R : TorusResolution i}

/-- The invariant kernel is zero for any isomorphic pair of tori. -/
theorem Elliptic.fixed_kernel_zero (hT : T.Elliptic)
    (e : T.R.Tsc.toGrp ≅ R.Tsc.toGrp) (c : T.R.V.toGrp ≅ R.V.toGrp)
    (he : (T.R.r ≫ T.R.v) ≫ c.hom = e.hom ≫ R.r ≫ R.v) (x : Adelic.X R.Tsc)
    (hx : ∀ σ, geometricAction F R.Tsc σ x = x) (hf : cocharacterMap (R.r ≫ R.v) x = 0) :
    x = 0 := by
  obtain ⟨ν, rfl, hν⟩ := exists_rational_kernel (R.r ≫ R.v) R.maxTsc.1 x hx hf
  have hz : ν = 0 := by
    change CommGroupScheme.groupHom ν = 0
    apply (cancel_mono e.inv).mp
    rw [Limits.zero_comp]
    apply hT.kernel_zero
    apply (cancel_mono c.hom).mp
    rw [Limits.zero_comp, Category.assoc, Category.assoc, he, Iso.inv_hom_id_assoc, hν]
  rw [hz, map_zero]

open Coefficient Endoscopy.Data Endoscopy.Parameter Endoscopy.Generic RelativeCentre

/-- For an elliptic aligned pair, two compatible integral presentations suffice. -/
def Elliptic.latticeSquare {W : Type u} [Group W] [TopologicalSpace W]
    {H : TwistedMatrixLGroup W} {a : W → ComplexGL H.n} {D : EndoscopicDatum H a}
    {A : GlobalData F D} (hT : T.Elliptic)
    (e : T.R.Tsc.toGrp ≅ R.Tsc.toGrp) (c : T.R.V.toGrp ≅ R.V.toGrp)
    (he : (T.R.r ≫ T.R.v) ≫ c.hom = e.hom ≫ R.r ≫ R.v)
    (P : LatticePresentation R.r A.G.ρ)
    (Q : LatticePresentation (R.r ≫ R.v) (relative A).toRepresentation)
    (h : ∀ x, Q.proj (cocharacterMap R.v x) = RelativeCentre.difference A (P.proj x)) :
    LatticeSquare R A where
  ambient := P
  pair := Q
  commutes := h
  lift x hx hf := ⟨1, one_ne_zero, 0, by rw [hT.fixed_kernel_zero e c he x hx hf, map_zero, one_smul]⟩

end EndoscopicTorus

end Langlands.Stabilization.TwistedElliptic

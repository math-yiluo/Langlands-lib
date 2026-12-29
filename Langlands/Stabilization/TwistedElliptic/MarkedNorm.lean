import Langlands.Stabilization.TwistedElliptic.MarkedConjugation
import Langlands.Stabilization.TwistedElliptic.FixedTateGeometry

/-! # Transport of the coinvariant torus -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic.MarkedIndex

open GroupScheme GaloisH1 GeometricRoot TorusResolution Adelic EndoscopicTorus

universe u

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {F : Type u} [Field F] {L : QuasiSplitChart F} {T S : EndoscopicTorus L}
  {U : CommGroupScheme (Spec (CommRingCat.of F))}

local notation "bc" => (GroupScheme.baseChange (toAlgebraicClosure F))

theorem factor_norm (f : geometric T.R.T ⟶ geometric U)
    (hf : geomTorusMap T.twistT.hom ≫ f = f) :
    ∃ e : geometric T.coinv ⟶ geometric U, geomTorusMap T.norm ≫ e = f := by
  let g := CommGroupScheme.groupHom f
  have hg : (bc).map T.twistT.hom ≫ g = g := congrArg CommGroupScheme.groupHom hf
  have h0 : (bc).map T.image ≫ g = 0 := by
    refine FppfQuotientComparison.hom_ext (T.R.quotient.baseChange (toAlgebraicClosure F)) ?_
    rw [Limits.comp_zero, ← Category.assoc, ← Functor.map_comp]
    apply Grp.hom_ext
    have h := T.difference_geom (𝟙 _)
    rw [Category.id_comp, Category.id_comp] at h
    rw [Grp.comp_hom_hom,h,MonObj.mul_comp,GrpObj.inv_comp,Category.id_comp,
      ← Grp.comp_hom_hom,hg,mul_inv_cancel]
    rfl
  have hq := T.norm_geom_quotient
  have := hq.1
  have := hq.2.1
  have := T.quasiCompact_norm_geom
  have hk : kernelι ((bc).map T.norm) ≫ g = 0 := by
    apply Grp.hom_ext
    have hm := SubgroupFunctor.mem_range.mpr
      (show ∃ y, y ≫ (kernelι ((bc).map T.norm)).hom.hom = (kernelι ((bc).map T.norm)).hom.hom
       from ⟨𝟙 _,Category.id_comp _⟩)
    rw [hq.2.2.2, ← SubgroupFunctor.range_baseChangeHom] at hm
    obtain ⟨y,hy⟩ := SubgroupFunctor.mem_range.mp hm
    rw [Grp.comp_hom_hom, ← hy, Category.assoc, ← Grp.comp_hom_hom,h0]
    change y ≫ (1 : _ ⟶ _) = 1
    exact MonObj.comp_one _
  exact ⟨Additive.ofMul (FpqcHomDescent.hom _ g hk),
    congrArg Additive.ofMul (FpqcHomDescent.fac _ g hk)⟩

theorem norm_factor (t : geometric T.R.T ≅ geometric S.R.T)
    (ht : geomTorusMap T.twistT.hom ≫ t.hom = t.hom ≫ geomTorusMap S.twistT.hom) :
    ∃ e : geometric T.coinv ⟶ geometric S.coinv,
      geomTorusMap T.norm ≫ e = t.hom ≫ geomTorusMap S.norm := by
  apply factor_norm
  have h : geomTorusMap S.twistT.hom ≫ geomTorusMap S.norm = geomTorusMap S.norm := by
    apply congrArg Additive.ofMul
    change (bc).map S.twistT.hom ≫ (bc).map S.norm = (bc).map S.norm
    rw [← Functor.map_comp,S.twist_norm]
  rw [← Category.assoc, ht, Category.assoc, h]

theorem norm_fac_inv (t : geometric T.R.T ≅ geometric S.R.T)
    (e : geometric T.coinv ⟶ geometric S.coinv) (d : geometric S.coinv ⟶ geometric T.coinv)
    (he : geomTorusMap T.norm ≫ e = t.hom ≫ geomTorusMap S.norm)
    (hd : geomTorusMap S.norm ≫ d = t.inv ≫ geomTorusMap T.norm) : e ≫ d = 𝟙 _ := by
  have hh : geomTorusMap T.norm ≫ e ≫ d = geomTorusMap T.norm ≫ 𝟙 _ := by
    rw [← Category.assoc, he, Category.assoc, hd, Iso.hom_inv_id_assoc,Category.comp_id]
  exact congrArg Additive.ofMul (FppfQuotientComparison.hom_ext T.norm_geom_quotient
    (congrArg CommGroupScheme.groupHom hh))

theorem norm_iso (t : geometric T.R.T ≅ geometric S.R.T)
    (ht : geomTorusMap T.twistT.hom ≫ t.hom = t.hom ≫ geomTorusMap S.twistT.hom) :
    ∃ e : geometric T.coinv ≅ geometric S.coinv,
      geomTorusMap T.norm ≫ e.hom = t.hom ≫ geomTorusMap S.norm := by
  obtain ⟨e,he⟩ := norm_factor t ht
  have hi : geomTorusMap S.twistT.hom ≫ t.inv = t.inv ≫ geomTorusMap T.twistT.hom := by
    rw [Iso.comp_inv_eq,Category.assoc,ht,Iso.inv_hom_id_assoc]
  obtain ⟨d,hd⟩ := norm_factor t.symm hi
  exact ⟨⟨e,d,norm_fac_inv t e d he hd,norm_fac_inv t.symm d e hd he⟩,he⟩

end Langlands.Stabilization.TwistedElliptic.MarkedIndex

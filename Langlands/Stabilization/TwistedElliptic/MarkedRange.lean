import Langlands.Stabilization.TwistedElliptic.MarkedCharacters
import Langlands.Stabilization.TwistedElliptic.EndoscopicWeylTwist
import Langlands.GroupScheme.Rational.RelativeWeylRootKernel
import Langlands.GroupScheme.HomDescent
import Langlands.GroupScheme.Torus.ConnectedReductive

/-! # Integral characters on the marked torus and its coinvariant quotient -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj NumberField

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme

universe u

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {F : Type u} [Field F] {G : GroupScheme (Spec (CommRingCat.of F))}
  {θ : G ≅ G} {L : QuasiSplitChart F}

namespace MarkedCharacters

theorem mem_fixed_iff (χ : rationalCharacters G) :
    χ ∈ Fixed θ ↔ characterRestrict θ.hom χ = χ := by
  rw [Fixed, LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero]
  rfl

variable (T : EndoscopicTorus L)

theorem norm_fixed (χ : rationalCharacters T.coinv.toGrp) :
    characterRestrict T.norm χ ∈ Fixed T.twistT := by
  rw [mem_fixed_iff, ← AddMonoidHom.comp_apply, ← characterRestrict_comp,
    T.twistT_comp_norm]

/-- Pulling back an invariant character along the image of the difference
map gives zero. The quotient onto this image is an epimorphism of schemes. -/
theorem image_zero (χ : rationalCharacters T.R.T.toGrp) (hχ : χ ∈ Fixed T.twistT) :
    characterRestrict T.image χ = 0 := by
  let _ := T.R.quotient.1
  let _ := T.R.quotient.2.1
  let _ := T.R.quotient.2.2.1
  let _ : Epi T.R.v.hom.hom.left := Flat.epi_of_flat_of_surjective _
  apply characterRestrict_injective_of_scheme_epi T.R.v
  rw [map_zero]
  apply rationalCharacters.ext_characterEval
  intro U x
  rw [characterEval_characterRestrict, characterEval_characterRestrict,
    Category.assoc, T.difference, map_mul, map_inv, ← characterEval_characterRestrict,
    (mem_fixed_iff χ).mp hχ, mul_inv_cancel, characterEval_zero]

/-- Descent through the full scheme kernel preserves the integral lattice. -/
theorem norm_range (χ : rationalCharacters T.R.T.toGrp) :
    χ ∈ (characterRestrict T.norm).range ↔ χ ∈ Fixed T.twistT := by
  constructor
  · rintro ⟨ψ,rfl⟩
    exact norm_fixed T ψ
  intro hχ
  have hk : kernelι T.norm ≫ χ.toMul = 0 := by
    apply Grp.hom_ext
    change (kernelι T.norm).hom.hom ≫ χ.toMul.hom.hom = 1
    have h : (kernelι T.norm).hom.hom ∈
        (SubgroupFunctor.range T.image).carrier (kernel T.norm).X := by
      rw [← T.quotient.2.2.2]
      exact SubgroupFunctor.mem_range.mpr ⟨𝟙 _, Category.id_comp _⟩
    obtain ⟨x,hx⟩ := SubgroupFunctor.mem_range.mp h
    rw [← hx, Category.assoc, ← Grp.comp_hom_hom, ← characterRestrict_apply,
      image_zero T χ hχ, rationalCharacters.comp_zero]
  let _ := T.quotient.1
  let _ := T.quotient.2.1
  let _ := T.torusCoinv.isConnectedReductive_of_fieldSplitting.isAffineHom
  have : IsAffineHom (T.norm.hom.hom.left ≫ T.coinv.toGrp.X.hom) := by
    rw [Over.w]
    exact T.isTorus.isConnectedReductive_of_fieldSplitting.isAffineHom
  have : IsAffineHom T.norm.hom.hom.left := IsAffineHom.of_comp _ T.coinv.toGrp.X.hom
  exact ⟨Additive.ofMul (FpqcHomDescent.hom T.norm χ.toMul hk),
    congrArg Additive.ofMul (FpqcHomDescent.fac T.norm χ.toMul hk)⟩

variable [NumberField F] (A : EllipticEndoscopy L) (D : TwistedInnerForm θ L)

/-- Base changes of the rational characters fixed by the twist of the marked torus. -/
def torus : Fixed A.E.torus.twistT →+ Lattice A :=
  (rationalCharacters.baseChange (toAlgebraicClosure F)).comp
    (Fixed A.E.torus.twistT).subtype.toAddMonoidHom

theorem endoscopic_le : (endoscopic A).range ≤ (torus A).range := by
  rintro _ ⟨χ,rfl⟩
  refine ⟨⟨_, norm_fixed A.E.torus (characterRestrict A.H.i χ)⟩, ?_⟩
  rw [endoscopic, characterRestrict_comp]
  rfl

theorem endoscopic_eq_iff : (endoscopic A).range = (torus A).range ↔
    Function.Surjective (characterRestrict A.H.i) := by
  constructor
  · intro h ψ
    have hψ : rationalCharacters.baseChange (toAlgebraicClosure F)
        (characterRestrict A.E.torus.norm ψ) ∈ (endoscopic A).range := by
      rw [h]
      exact ⟨⟨_, norm_fixed A.E.torus ψ⟩, rfl⟩
    obtain ⟨χ,hχ⟩ := hψ
    refine ⟨χ, ?_⟩
    let _ := A.E.torus.quotient.1
    let _ := A.E.torus.quotient.2.1
    let _ := A.E.torus.quotient.2.2.1
    let _ : Epi A.E.torus.norm.hom.hom.left := Flat.epi_of_flat_of_surjective _
    apply characterRestrict_injective_of_scheme_epi A.E.torus.norm
    apply rationalCharacters.algebraBaseChange_injective F (AlgebraicClosure F)
      A.E.torus.R.T.toGrp
    rw [endoscopic, characterRestrict_comp] at hχ
    exact hχ
  · intro h
    refine le_antisymm (endoscopic_le A) ?_
    rintro _ ⟨⟨χ,hχ⟩,rfl⟩
    obtain ⟨ψ,rfl⟩ := (norm_range A.E.torus χ).mpr hχ
    obtain ⟨ξ,rfl⟩ := h ψ
    refine ⟨ξ, ?_⟩
    rw [endoscopic, characterRestrict_comp]
    rfl

section

omit [NumberField F]

/-- Pullback of a rational character through the geometric inner isomorphism. -/
def transferred : rationalCharacters G →+ rationalCharacters (overClosure L.group) :=
  (characterRestrict D.groupIso.inv).comp (rationalCharacters.baseChange (toAlgebraicClosure F))

/-- Descent for the two groups before taking any twist invariants. -/
def InnerDescent : Prop :=
  (transferred D).range =
    (rationalCharacters.baseChange (toAlgebraicClosure F) (G := L.group)).range

theorem transferred_injective : Function.Injective (transferred D) := by
  intro χ ψ he
  have H := congrArg (characterRestrict D.groupIso.hom) he
  simp only [transferred, AddMonoidHom.comp_apply, ← AddMonoidHom.comp_apply
    (characterRestrict D.groupIso.hom) (characterRestrict D.groupIso.inv),
    ← characterRestrict_comp, D.groupIso.hom_inv_id, characterRestrict_id] at H
  exact rationalCharacters.algebraBaseChange_injective F (AlgebraicClosure F) G H

/-- Conjugation by the image of the rational origin disappears on characters. -/
theorem transferred_twist (χ : rationalCharacters G) :
    transferred D (characterRestrict θ.hom χ) =
      characterRestrict ((GroupScheme.baseChange (toAlgebraicClosure F)).map L.twist.hom)
        (transferred D χ) := by
  let b := GroupScheme.baseChange (toAlgebraicClosure F)
  let ψ := transferred D χ
  have he : b.map θ.hom ≫ D.groupIso.hom = D.groupIso.hom ≫ b.map L.twist.hom ≫
      ((overClosure L.group).innerIso ((geomEquiv L.group).symm D.origin)).hom :=
    congrArg Iso.hom D.compatible
  have he' : D.groupIso.hom ≫ ψ.toMul =
      (rationalCharacters.baseChange (toAlgebraicClosure F) χ).toMul := by
    change D.groupIso.hom ≫ D.groupIso.inv ≫ _ = _
    rw [Iso.hom_inv_id_assoc]
  apply Additive.toMul.injective
  change D.groupIso.inv ≫
    (rationalCharacters.baseChange (toAlgebraicClosure F) (characterRestrict θ.hom χ)).toMul =
      b.map L.twist.hom ≫ ψ.toMul
  rw [rationalCharacters.baseChange_characterRestrict, characterRestrict_apply, ← he',
    ← Category.assoc _ D.groupIso.hom, he, Category.assoc, Category.assoc,
    rationalCharacters.comp_innerIso_hom, Iso.inv_hom_id_assoc]

/-- Rationality of the transferred character suffices to compare the two twists. -/
theorem transfer_fixed_iff (χ : rationalCharacters G) (ψ : rationalCharacters L.group)
    (he : transferred D χ = rationalCharacters.baseChange (toAlgebraicClosure F) ψ) :
    χ ∈ Fixed θ ↔ ψ ∈ Fixed L.twist := by
  rw [mem_fixed_iff, mem_fixed_iff, ← (transferred_injective D).eq_iff,
    transferred_twist, he, ← rationalCharacters.baseChange_characterRestrict]
  exact (rationalCharacters.algebraBaseChange_injective F (AlgebraicClosure F) L.group).eq_iff

theorem restriction_fixed_iff (ψ : rationalCharacters L.group) :
    characterRestrict T.R.t ψ ∈ Fixed T.twistT ↔ ψ ∈ Fixed L.twist := by
  have h := injective_of_center L.quasiSplit.isConnectedReductive T.R.t (by
    rw [← maximalTorusCentralizer _ _ L.quasiSplit.isConnectedReductive _ T.R.t T.R.maxT]
    exact center_le_torusCentralizer _)
  rw [mem_fixed_iff, mem_fixed_iff, ← AddMonoidHom.comp_apply, ← characterRestrict_comp,
    T.restricts, characterRestrict_comp, AddMonoidHom.comp_apply, h.eq_iff]

end

theorem ambient_apply (χ : Fixed θ) (ψ : rationalCharacters L.group)
    (he : transferred D χ = rationalCharacters.baseChange (toAlgebraicClosure F) ψ) :
    ambient A D χ = rationalCharacters.baseChange (toAlgebraicClosure F)
      (characterRestrict A.E.torus.R.t ψ) := by
  rw [ambient, characterRestrict_comp, rationalCharacters.baseChange_characterRestrict, ← he]
  rfl

/-- Only the invariant rational characters of the original torus need to extend. -/
def Extension : Prop :=
  ∀ χ ∈ Fixed T.twistT, χ ∈ (characterRestrict T.R.t).range

theorem ambient_eq (hd : InnerDescent D) (hx : Extension A.E.torus) :
    (ambient A D).range = (torus A).range := by
  apply le_antisymm
  · rintro _ ⟨χ,rfl⟩
    have hm : transferred D χ ∈ (transferred D).range := ⟨_,rfl⟩
    rw [hd] at hm
    obtain ⟨ψ,hψ⟩ := hm
    have hf := (transfer_fixed_iff D χ ψ hψ.symm).mp χ.2
    exact ⟨⟨_, (restriction_fixed_iff A.E.torus ψ).mpr hf⟩, (ambient_apply A D χ ψ hψ.symm).symm⟩
  · rintro _ ⟨⟨χ,hχ⟩,rfl⟩
    obtain ⟨ψ,rfl⟩ := hx χ hχ
    have hm : rationalCharacters.baseChange (toAlgebraicClosure F) ψ ∈ (transferred D).range := by
      rw [hd]
      exact ⟨_,rfl⟩
    obtain ⟨ξ,hξ⟩ := hm
    have hf := (restriction_fixed_iff A.E.torus ψ).mp hχ
    let e : Fixed θ := ⟨ξ,(transfer_fixed_iff D ξ ψ hξ).mpr hf⟩
    exact ⟨e, ambient_apply A D e ψ hξ⟩

theorem comparison (hd : InnerDescent D) (hx : Extension A.E.torus)
    (hh : Function.Surjective (characterRestrict A.H.i)) :
    (endoscopic A).range = (ambient A D).range :=
  ((endoscopic_eq_iff A).mpr hh).trans (ambient_eq A D hd hx).symm

end MarkedCharacters

open MarkedCharacters in
/-- Equality on the same geometric torus, as integral additive subgroups. -/
def MarkedRangeStatement : Prop :=
  ∀ {F : Type u} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))},
    IsConnectedReductive G → ∀ {θ : G ≅ G} {L : QuasiSplitChart F}
      (D : TwistedInnerForm θ L) (A : EllipticEndoscopy L),
      (endoscopic A).range = (ambient A D).range

end Langlands.Stabilization.TwistedElliptic

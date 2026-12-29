import Langlands.Stabilization.TwistedElliptic.FixedTateGeometry
import Langlands.GroupScheme.Torus.GaloisCocharacterRealizationProof
import Langlands.GroupScheme.Torus.LatticeGaloisContinuityProof
import Langlands.Stabilization.Elliptic.DualRealization.WeylTransport

/-! # Twisting the cocharacter action by a geometric cocycle -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic.WeylLift

open GroupScheme GaloisH1 GeometricRoot TorusResolution FixedTate WeylPoints Adelic

universe u

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {F : Type u} [Field F] {C U : CommGroupScheme (Spec (CommRingCat.of F))}

local notation "K" => AlgebraicClosure F

theorem open_trivial (hC : IsSplitTorus (geometric C).toGrp) :
    ∃ H : Subgroup (Gal F), IsOpen (H : Set (Gal F)) ∧ ∀ σ ∈ H, latticeAction C σ = 1 := by
  obtain ⟨L,hL,he⟩ := torusLatticeGaloisContinuity F K C hC
  exact ⟨L.fixingSubgroup, IntermediateField.fixingSubgroup_isOpen L,
    fun σ hσ => (he σ ((IntermediateField.mem_fixingSubgroup_iff _ _).mp hσ)).2⟩

theorem open_equivariant (hU : IsSplitTorus (geometric U).toGrp)
    (hC : IsSplitTorus (geometric C).toGrp) (f : geometric U ≅ geometric C) :
    ∃ H : Subgroup (Gal F), IsOpen (H : Set (Gal F)) ∧ ∀ σ ∈ H, ∀ a,
      σ • geomIso (CommGroupScheme.groupIso f) a = geomIso (CommGroupScheme.groupIso f) (σ • a) := by
  obtain ⟨V,hV,eV⟩ := open_trivial hU
  obtain ⟨W,hW,eW⟩ := open_trivial hC
  refine ⟨V ⊓ W,hV.inter hW,fun σ hσ a => ?_⟩
  have e : conjugate σ f.hom = f.hom := by
    apply hU.hom_ext_of_cocharacters_over_field
    intro x
    have h := action_comp σ x f.hom
    rw [eV σ hσ.1, eW σ hσ.2] at h
    exact h.symm
  have ha := conjugate_at σ f.hom a
  rw [e] at ha
  exact ha.symm

variable (d : Gal F → (geometric C ≅ geometric C))
    (h1 : (d 1).hom = 𝟙 _) (hm : ∀ σ τ, (d (σ * τ)).hom = conjugate σ (d τ).hom ≫ (d σ).hom)

def twistedAction (h1 : (d 1).hom = 𝟙 _)
    (hm : ∀ σ τ, (d (σ * τ)).hom = conjugate σ (d τ).hom ≫ (d σ).hom) : Representation ℤ (Gal F) (X C) where
  toFun σ := ((AddMonoidHom.mk' (fun x : X C => x ≫ (d σ).hom)
    (fun _ _ => Preadditive.add_comp _ _ _ _ _ _)).toIntLinearMap).comp (latticeAction C σ)
  map_one' := by
    apply LinearMap.ext
    intro x
    change latticeAction C 1 x ≫ (d 1).hom = x
    rw [h1, map_one, Category.comp_id, Module.End.one_apply]
  map_mul' σ τ := by
    apply LinearMap.ext
    intro x
    change latticeAction C (σ * τ) x ≫ (d (σ * τ)).hom =
      latticeAction C σ (latticeAction C τ x ≫ (d τ).hom) ≫ (d σ).hom
    rw [hm, map_mul, Module.End.mul_apply, action_comp, Category.assoc]

theorem twistedAction_apply (σ : Gal F) (x : X C) :
    twistedAction d h1 hm σ x = latticeAction C σ x ≫ (d σ).hom := rfl

theorem open_ker (hC : IsSplitTorus (geometric C).toGrp)
    (H : Subgroup (Gal F)) (hH : IsOpen (H : Set (Gal F))) (he : ∀ σ ∈ H, (d σ).hom = 𝟙 _) :
    IsOpen ((twistedAction d h1 hm).asGroupHom.ker : Set (Gal F)) := by
  obtain ⟨V,hV,eV⟩ := open_trivial hC
  apply Subgroup.isOpen_mono (H₁ := V ⊓ H) _ (hV.inter hH)
  intro σ hσ
  rw [MonoidHom.mem_ker]
  apply Units.ext
  rw [Representation.asGroupHom_apply, Units.val_one]
  apply LinearMap.ext
  intro x
  rw [twistedAction_apply, eV σ hσ.1, he σ hσ.2, Category.comp_id]

/-- An isomorphism of the cocharacter lattices of two split tori is induced by an isomorphism
of the tori. -/
private theorem exists_iso_of_cocharacterEquiv {k : Type u} [Field k] {A C : CommGroupScheme (Spec (CommRingCat.of k))}
    (hA : IsSplitTorus A.toGrp) (hC : IsSplitTorus C.toGrp)
    (f : cocharacterLattice A ≃+ cocharacterLattice C) :
    ∃ e : A ≅ C, ∀ ν, ν ≫ e.hom = f ν := by
  obtain ⟨h, hh⟩ := hA.exists_hom_of_cocharacterMap f.toIntLinearEquiv.toLinearMap
  obtain ⟨h', hh'⟩ := hC.exists_hom_of_cocharacterMap f.symm.toIntLinearEquiv.toLinearMap
  refine ⟨⟨h, h', ?_, ?_⟩, fun ν => hh ν⟩
  · apply hA.hom_ext_of_cocharacters_over_field
    intro ν
    rw [← Category.assoc, hh, hh', Category.comp_id]
    simp
  · apply hC.hom_ext_of_cocharacters_over_field
    intro ν
    rw [← Category.assoc, hh', hh, Category.comp_id]
    simp


include h1 hm in
theorem exists_twist [NumberField F] (hC : IsTorus C.toGrp)
    (H : Subgroup (Gal F)) (hH : IsOpen (H : Set (Gal F))) (he : ∀ σ ∈ H, (d σ).hom = 𝟙 _) :
    ∃ (T : CommGroupScheme (Spec (CommRingCat.of F))) (_ : IsTorus T.toGrp)
      (f : geometric T ≅ geometric C), ∀ (σ : Gal F) t,
      torusMulAut (d σ) (σ • geomIso (CommGroupScheme.groupIso f) t) =
        geomIso (CommGroupScheme.groupIso f) (σ • t) := by
  have hs := Elliptic.DualRealization.isSplitTorus_algebraicClosure _ hC
  have ho := open_ker d h1 hm hs H hH he
  obtain ⟨hfree,hfin⟩ := hs.free_finite_cocharacterLattice
  obtain ⟨T,_,e,hT,hrep,_⟩ := torusGaloisCocharacterRealization F K _
    (twistedAction d h1 hm) ho C hC 0 (fun σ m => by simp)
  have ht := Elliptic.DualRealization.isSplitTorus_algebraicClosure _ hT
  obtain ⟨f,hf⟩ := exists_iso_of_cocharacterEquiv ht hs e.symm
  refine ⟨T,hT,f,fun σ t => ?_⟩
  have eq : conjugate σ f.hom ≫ (d σ).hom = f.hom := by
    apply ht.hom_ext_of_cocharacters_over_field
    intro x
    obtain ⟨y,rfl⟩ : ∃ y, latticeAction T σ y = x := ⟨latticeAction T σ⁻¹ x, by
      rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply]⟩
    rw [← Category.assoc, ← action_comp, hf, hf, ← twistedAction_apply d h1 hm]
    apply e.injective
    rw [hrep, AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply]
  change atGeom (CommGroupScheme.groupHom (d σ).hom)
    (σ • atGeom (CommGroupScheme.groupHom f.hom) t) = atGeom (CommGroupScheme.groupHom f.hom) (σ • t)
  rw [← conjugate_at, ← atGeom_comp', ← show CommGroupScheme.groupHom (conjugate σ f.hom ≫ (d σ).hom) =
    CommGroupScheme.groupHom (conjugate σ f.hom) ≫ CommGroupScheme.groupHom (d σ).hom from rfl,eq]

end Langlands.Stabilization.TwistedElliptic.WeylLift

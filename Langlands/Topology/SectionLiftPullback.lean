import Langlands.Topology.OrdinaryPullbackStalk
import Langlands.Topology.SectionLiftPresheaf

/-! # The lift after pulling back to the space of germs -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits Filter TopologicalSpace Opposite
open scoped Topology

namespace TopCat.Presheaf

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {X Y : TopCat.{u}} {R : Type u} [CommRing R]

variable {A B : Y.Sheaf (ModuleCat.{u} R)} (g : A ⟶ B) (s : B.obj.obj (op (⊤ : Opens Y)))

/-- The projection of the space of germs of lifts to the base space. -/
def sectionLiftProjection : TopCat.of (sectionLiftPresheaf g.hom s).EtaleSpace ⟶ Y :=
  TopCat.ofHom ⟨EtaleSpace.base, EtaleSpace.continuous_base _⟩

/-- A map into the space of germs of lifts supplies a global lift on the source
after ordinary pullback along its composite with the projection. -/
theorem exists_pullbackSectionLift (q : X ⟶ TopCat.of (sectionLiftPresheaf g.hom s).EtaleSpace) :
    let f := q ≫ sectionLiftProjection g s
    ∃ a : ((TopCat.Sheaf.pullback (ModuleCat.{u} R) f).obj A).obj.obj (op (⊤ : Opens X)),
      ((TopCat.Sheaf.pullback (ModuleCat.{u} R) f).map g).hom.app (op (⊤ : Opens X)) a =
        TopCat.Sheaf.pullbackOpenSection f B (⊤ : Opens Y) s := by
  let P := sectionLiftPresheaf g.hom s
  let f := q ≫ sectionLiftProjection g s
  let A' := (TopCat.Sheaf.pullback (ModuleCat.{u} R) f).obj A
  let B' := (TopCat.Sheaf.pullback (ModuleCat.{u} R) f).obj B
  let g' : A' ⟶ B' := (TopCat.Sheaf.pullback (ModuleCat.{u} R) f).map g
  let s' : B'.obj.obj (op (⊤ : Opens X)) := TopCat.Sheaf.pullbackOpenSection f B ⊤ s
  let a' (x : X) : A'.presheaf.stalk x :=
    (Langlands.DeligneFormalSpace.inverseImageStalkIso f A x).hom
      ((sectionLiftFiberEquiv g.hom s (f x)) (q x).germ).val
  have hloc (x : X) : ∃ (W : Opens X), x ∈ W ∧ ∃ b : A'.obj.obj (op W),
      (∀ y (hy : y ∈ W), A'.presheaf.germ W y hy b = a' y) ∧
      (∀ y (hy : y ∈ W), B'.presheaf.germ W y hy (g'.hom.app (op W) b) = B'.presheaf.Γgerm y s') := by
    obtain ⟨U, _, b, hb⟩ := EtaleSpace.exists_section_of_tendsto
      (F := P) (q.hom.continuous.continuousAt (x := x).tendsto)
    obtain ⟨V, hV, hVo, hxV⟩ := mem_nhds_iff.mp hb
    let W : Opens X := ⟨V, hVo⟩
    let U' := (Opens.map f).obj U
    let i : W ⟶ U' := homOfLE (fun y hy => (hV hy).choose)
    let j : U ⟶ (⊤ : Opens Y) := homOfLE le_top
    let b' := TopCat.Sheaf.pullbackOpenSection f A U b.val
    let c := A'.obj.map i.op b'
    refine ⟨W, hxV, c, ?_, ?_⟩
    · intro y hy
      obtain ⟨hyU, h⟩ := hV hy
      change (q y).germ = P.germ U (f y) hyU b at h
      change A'.presheaf.germ W y hy (A'.obj.map i.op b') = a' y
      rw [A'.presheaf.germ_res_apply]
      show _ = (Langlands.DeligneFormalSpace.inverseImageStalkIso f A y).hom
        ((sectionLiftFiberEquiv g.hom s (f y)) (q y).germ).val
      rw [h, sectionLiftFiberEquiv_germ]
      exact (ConcreteCategory.congr_hom (TopCat.Sheaf.pullbackOpenSection_germ f A U y hyU) b.val)
    · intro y hy
      have hm : g'.hom.app (op W) c = B'.obj.map i.op
          (TopCat.Sheaf.pullbackOpenSection f B U (B.obj.map j.op s)) := by
        change (A'.obj.map i.op ≫ g'.hom.app (op W)) b' = _
        rw [g'.hom.naturality, ModuleCat.comp_apply]
        congr 1
        rw [show g'.hom.app (op U') b' = TopCat.Sheaf.pullbackOpenSection f B U
            (g.hom.app (op U) b.val) from (ConcreteCategory.congr_hom
              (TopCat.Sheaf.pullbackOpenSection_naturality f g U) b.val).symm, b.property]
        rfl
      rw [hm, B'.presheaf.germ_res_apply]
      have hn := ConcreteCategory.congr_hom (TopCat.Sheaf.pullbackOpenSection_restrict f B j) s
      change TopCat.Sheaf.pullbackOpenSection f B U (B.obj.map j.op s) =
        B'.obj.map ((Opens.map f).map j).op s' at hn
      rw [hn, B'.presheaf.germ_res_apply]
      rfl
  obtain ⟨a, ha⟩ := TopCat.Sheaf.exists_globalSection_of_locally_represented_germs A' a'
    (fun x => by obtain ⟨W, hx, b, hr, _⟩ := hloc x; exact ⟨W, hx, b, hr⟩)
  refine ⟨a, section_ext B' ⊤ _ _ (fun x _ => ?_)⟩
  obtain ⟨W, hx, b, haW, hbW⟩ := hloc x
  change B'.presheaf.germ ⊤ x True.intro (g'.hom.app (op ⊤) a) = B'.presheaf.Γgerm x s'
  have he : A'.presheaf.germ ⊤ x True.intro a = A'.presheaf.germ W x hx b := (ha x).trans (haW x hx).symm
  rw [← stalkFunctor_map_germ_apply, he, stalkFunctor_map_germ_apply]
  exact hbW x hx

end TopCat.Presheaf

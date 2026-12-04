import Langlands.Topology.ConstantModuleSheaf
import Langlands.Topology.SectionLiftPresheaf
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Zero
import Mathlib.CategoryTheory.Sites.LeftExact
import Mathlib.Topology.Connected.LocallyConnected
import Mathlib.Topology.Sheaves.Abelian
import Mathlib.Topology.Sheaves.LocallySurjective

/-! # The covering of lifts of a prescribed section -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits Function TopologicalSpace Opposite
open scoped Topology

namespace TopCat.Presheaf

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {T : TopCat.{u}} {R : Type u} [CommRing R]

private def fiberTranslation (S : ShortComplex (ModuleCat.{u} R))
    (hS : S.Exact) (hm : Mono S.f) {s : S.X₃} (a : {b : S.X₂ // S.g b = s}) :
    S.X₁ ≃ {b : S.X₂ // S.g b = s} :=
  Equiv.ofBijective
    (fun b => ⟨S.f b + a.val, by rw [map_add, S.moduleCat_zero_apply, zero_add, a.property]⟩)
    ⟨fun _ _ h => (ModuleCat.mono_iff_injective S.f).mp hm
        (add_right_cancel (congrArg Subtype.val h)),
      fun b => by
        have hgb : S.g (b.val - a.val) = 0 := by rw [map_sub, b.property, a.property, sub_self]
        obtain ⟨r, hr⟩ := (S.moduleCat_exact_iff.mp hS) _ hgb
        exact ⟨r, Subtype.ext (by change S.f r + a.val = b.val; rw [hr, sub_add_cancel])⟩⟩

@[simp]
private theorem fiberTranslation_apply_val (S : ShortComplex (ModuleCat.{u} R))
    (hS : S.Exact) (hm : Mono S.f) {s : S.X₃} (a : {b : S.X₂ // S.g b = s}) (b : S.X₁) :
    (fiberTranslation S hS hm a b).val = S.f b + a.val := rfl

variable (K : ShortComplex (T.Sheaf (ModuleCat.{u} R)))
  (s : K.X₃.obj.obj (op (⊤ : Opens T)))

private theorem exists_localLift (hK : K.ShortExact) (x : T) :
    ∃ (U : Opens T), x ∈ U ∧ Nonempty ((sectionLiftPresheaf K.g.hom s).obj (op U)) := by
  have hloc := (TopCat.Sheaf.isLocallySurjective_iff_epi K.g).2 hK.epi_g
  obtain ⟨U, _, ⟨a, ha⟩, hx⟩ := (isLocallySurjective_iff K.g.hom).1 hloc ⊤ s x True.intro
  exact ⟨U, hx, ⟨⟨a, ha⟩⟩⟩

private theorem bijective_germ_sectionLift (hK : K.ShortExact) (U : Opens T) (x : T) (hx : x ∈ U)
    (a : (sectionLiftPresheaf K.g.hom s).obj (op U))
    (h : Bijective (K.X₁.presheaf.germ U x hx)) :
    Bijective ((sectionLiftPresheaf K.g.hom s).germ U x hx) := by
  let M := ModuleCat.{u} R
  let P := sectionLiftPresheaf K.g.hom s
  let Γ := (sheafSections (Opens.grothendieckTopology T) M).obj (op U)
  have : PreservesFiniteLimits Γ := inferInstanceAs (PreservesFiniteLimits
    (sheafToPresheaf (Opens.grothendieckTopology T) M ⋙ (evaluation _ M).obj (op U)))
  have : Γ.Additive := Functor.additive_of_preserves_binary_products Γ
  let St := TopCat.Sheaf.forget M T ⋙ stalkFunctor M x
  have : Mono K.f := hK.mono_f
  have hΓ : (K.map Γ).Exact := hK.exact.map_of_mono_of_preservesKernel Γ inferInstance inferInstance
  have hSt : (K.map St).Exact := hK.exact.map_of_mono_of_preservesKernel St inferInstance inferInstance
  let e : Γ.obj K.X₁ ≃ P.obj (op U) := fiberTranslation (K.map Γ) hΓ (Γ.map_mono K.f) a
  let j := sectionLiftFiberEquiv K.g.hom s x
  let e' := fiberTranslation (K.map St) hSt (St.map_mono K.f) (j (P.germ U x hx a))
  have he : j ∘ (P.germ U x hx) ∘ e = e' ∘ K.X₁.presheaf.germ U x hx := by
    funext b
    apply Subtype.ext
    have h1 : (j (P.germ U x hx (e b))).val =
        K.X₂.presheaf.germ U x hx (K.f.hom.app (op U) b + a.val) :=
      sectionLiftFiberEquiv_germ K.g.hom s U x hx (e b)
    have h2 : (e' (K.X₁.presheaf.germ U x hx b)).val =
        K.X₂.presheaf.germ U x hx (K.f.hom.app (op U) b + a.val) := by
      rw [map_add]
      exact congrArg₂ (fun u v : (stalkFunctor M x).obj K.X₂.obj => u + v)
        (stalkFunctor_map_germ_apply U x hx K.f.hom b)
        (sectionLiftFiberEquiv_germ K.g.hom s U x hx a)
    exact h1.trans h2.symm
  apply (e.bijective.of_comp_iff (P.germ U x hx)).mp
  apply (j.bijective.of_comp_iff' (P.germ U x hx ∘ e)).mp
  rw [he]
  exact e'.bijective.comp h

private theorem bijective_germ_of_iso_constant (M : ModuleCat.{u} R)
    (e : K.X₁ ≅ (constantSheaf (Opens.grothendieckTopology T) (ModuleCat.{u} R)).obj M)
    (U : Opens T) [PreconnectedSpace U] (y : T) (hy : y ∈ U) :
    Bijective (K.X₁.presheaf.germ U y hy) := by
  let F := ModuleCat.{u} R
  let a := (TopCat.Sheaf.forget F T).mapIso e
  let b := (stalkFunctor F y).mapIso a
  apply (((ConcreteCategory.isIso_iff_bijective b.hom).mp inferInstance).of_comp_iff' _).mp
  change Bijective ((K.X₁.presheaf.germ U y hy ≫ b.hom) : _ ⟶ _)
  rw [show K.X₁.presheaf.germ U y hy ≫ b.hom =
    a.hom.app (op U) ≫ germ ((constantSheaf (Opens.grothendieckTopology T) F).obj M).obj U y hy from
      stalkFunctor_map_germ U y hy a.hom]
  exact (TopCat.bijective_constantModuleGerm T R M U y hy).comp
    ((ConcreteCategory.isIso_iff_bijective (a.hom.app (op U))).mp inferInstance)

/-- The germs of local lifts form a covering when the kernel is constant on a
locally connected space. -/
theorem isCoveringMap_sectionLifts [LocallyConnectedSpace T] (hK : K.ShortExact)
    (M : ModuleCat.{u} R)
    (e : K.X₁ ≅ (constantSheaf (Opens.grothendieckTopology T) (ModuleCat.{u} R)).obj M) :
    IsCoveringMap (EtaleSpace.base (F := sectionLiftPresheaf K.g.hom s)) := by
  apply EtaleSpace.isCoveringMap_base
  intro x
  obtain ⟨V, hxV, ⟨a⟩⟩ := exists_localLift K s hK x
  obtain ⟨W, ⟨hWo, hxW, hWc⟩, hWV⟩ :=
    (LocallyConnectedSpace.open_connected_basis x).mem_iff.mp (V.isOpen.mem_nhds hxV)
  let U : Opens T := ⟨W, hWo⟩
  have : ConnectedSpace U := isConnected_iff_connectedSpace.mp hWc
  let b := (sectionLiftPresheaf K.g.hom s).map (homOfLE (show U ≤ V from hWV)).op a
  exact ⟨U, hxW, fun y hy => bijective_germ_sectionLift K s hK U y hy b
    (bijective_germ_of_iso_constant K M e U y hy)⟩

/-- The germ covering projects onto the whole base space. -/
theorem sectionLifts_surjective (hK : K.ShortExact) :
    Surjective (EtaleSpace.base (F := sectionLiftPresheaf K.g.hom s)) := by
  intro x
  obtain ⟨U, hx, ⟨a⟩⟩ := exists_localLift K s hK x
  exact ⟨⟨x, (sectionLiftPresheaf K.g.hom s).germ U x hx a⟩, rfl⟩

private def etaleSpaceFiberEquivStalk (P : T.Presheaf (Type u)) (x : T) :
    {a : P.EtaleSpace // a.base = x} ≃ P.stalk x where
  toFun a := a.property ▸ a.val.germ
  invFun a := ⟨⟨x, a⟩, rfl⟩
  left_inv := by
    rintro ⟨⟨y, a⟩, h⟩
    change y = x at h
    subst y
    rfl
  right_inv _ := rfl

/-- Every fiber of the covering is finite when the constant kernel is finite. -/
theorem finite_fiber_sectionLifts [LocallyConnectedSpace T] (hK : K.ShortExact)
    (M : ModuleCat.{u} R) [Finite M]
    (e : K.X₁ ≅ (constantSheaf (Opens.grothendieckTopology T) (ModuleCat.{u} R)).obj M)
    (x : T) : Finite {a : (sectionLiftPresheaf K.g.hom s).EtaleSpace // a.base = x} := by
  obtain ⟨W, ⟨hWo, hxW, hWc⟩, _⟩ :=
    (LocallyConnectedSpace.open_connected_basis x).mem_iff.mp (Filter.univ_mem : Set.univ ∈ 𝓝 x)
  let U : Opens T := ⟨W, hWo⟩
  have : ConnectedSpace U := isConnected_iff_connectedSpace.mp hWc
  let Γ := (sheafSections (Opens.grothendieckTopology T) (ModuleCat.{u} R)).obj (op U)
  let i := Γ.mapIso (e ≪≫ TopCat.constantModuleSheafIso T R M)
  let toLC : K.X₁.presheaf.obj (op U) → LocallyConstant U M := fun a => i.hom a
  have hfin : Finite (K.X₁.presheaf.obj (op U)) := Finite.of_injective
    (fun a => toLC a ⟨x, hxW⟩) (by
      intro a b hab
      apply (ModuleCat.mono_iff_injective i.hom).mp inferInstance
      have h : toLC a = toLC b := LocallyConstant.ext fun y =>
        ((toLC a).apply_eq_of_preconnectedSpace y ⟨x, hxW⟩).trans
          (hab.trans ((toLC b).apply_eq_of_preconnectedSpace ⟨x, hxW⟩ y))
      exact h)
  have hstalk : Finite (K.X₁.presheaf.stalk x) := Finite.of_surjective (K.X₁.presheaf.germ U x hxW)
    (bijective_germ_of_iso_constant K M e U x hxW).surjective
  let P := sectionLiftPresheaf K.g.hom s
  let St := TopCat.Sheaf.forget (ModuleCat.{u} R) T ⋙ stalkFunctor (ModuleCat.{u} R) x
  have : Mono K.f := hK.mono_f
  have hSt : (K.map St).Exact := hK.exact.map_of_mono_of_preservesKernel St inferInstance inferInstance
  have : Finite (K.map St).X₁ := hstalk
  obtain ⟨V, hxV, ⟨c⟩⟩ := exists_localLift K s hK x
  let k := sectionLiftFiberEquiv K.g.hom s x
  let l := fiberTranslation (K.map St) hSt (St.map_mono K.f) (k (P.germ V x hxV c))
  exact Finite.of_injective ((etaleSpaceFiberEquivStalk P x).trans (k.trans l.symm))
    ((etaleSpaceFiberEquivStalk P x).trans (k.trans l.symm)).injective

end TopCat.Presheaf

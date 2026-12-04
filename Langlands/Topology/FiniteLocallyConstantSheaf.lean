import Langlands.Geometry.ModuleConstantSheaf
import Langlands.Topology.OrdinaryPullbackStalk
import Mathlib.Topology.Connected.LocallyConnected
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Topology.Sheaves.EtaleSpace

/-! # Finite locally constant sheaves of modules and their frame coverings -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits Function TopologicalSpace Opposite
open scoped Topology

namespace TopCat.Sheaf

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

variable {T : TopCat.{u}} {R : Type u} [CommRing R]

/-- A sheaf of `R`-modules is finite locally constant if every point has an open
neighbourhood `V` and a finite module `N` with a linear map `φ : N → G(V)` whose
composite with the germ map at every point of `V` is bijective. -/
def IsFiniteLocallyConstant (G : T.Sheaf (ModuleCat.{u} R)) : Prop :=
  ∀ t : T, ∃ (V : Opens T) (_ : t ∈ V) (N : ModuleCat.{u} R) (_ : Finite N)
    (φ : N ⟶ G.obj.obj (op V)), ∀ y (hy : y ∈ V), Bijective (φ ≫ G.presheaf.germ V y hy)

private theorem coe_comp' {A B C : ModuleCat.{u} R} (a : A ⟶ B) (b : B ⟶ C) :
    (⇑(a ≫ b) : A → C) = ⇑b ∘ ⇑a :=
  funext fun x => ConcreteCategory.comp_apply a b x

/-- Ordinary pullback preserves finite local constancy. -/
theorem IsFiniteLocallyConstant.pullback {X Y : TopCat.{u}} (f : X ⟶ Y)
    {G : Y.Sheaf (ModuleCat.{u} R)} (hG : IsFiniteLocallyConstant G) :
    IsFiniteLocallyConstant ((TopCat.Sheaf.pullback (ModuleCat.{u} R) f).obj G) := by
  intro x
  obtain ⟨V, hV, N, hN, φ, hφ⟩ := hG (f x)
  refine ⟨(Opens.map f).obj V, hV, N, hN, φ ≫ pullbackOpenSection f G V, fun y hy => ?_⟩
  rw [Category.assoc, pullbackOpenSection_germ f G V y hy, ← Category.assoc, coe_comp']
  exact (ConcreteCategory.bijective_of_isIso _).comp (hφ (f y) hy)

private theorem exists_preconnected_open [LocallyConnectedSpace T] {W : Opens T} {x : T}
    (hx : x ∈ W) : ∃ W' : Opens T, x ∈ W' ∧ W' ≤ W ∧ IsPreconnected (W' : Set T) := by
  obtain ⟨S, ⟨hSo, hxS, hSc⟩, hSW⟩ :=
    (LocallyConnectedSpace.open_connected_basis x).mem_iff.mp (W.isOpen.mem_nhds hx)
  exact ⟨⟨S, hSo⟩, hxS, hSW, hSc.isPreconnected⟩

section LocalModel

variable {G : T.Sheaf (ModuleCat.{u} R)} {V : Opens T} {N : ModuleCat.{u} R}
  {φ : N ⟶ G.obj.obj (op V)}

private theorem restrict_germ {W : Opens T} (i : W ⟶ V) (z : T) (hz : z ∈ W) :
    (φ ≫ G.obj.map i.op) ≫ G.presheaf.germ W z hz = φ ≫ G.presheaf.germ V z (i.le hz) := by
  rw [Category.assoc, G.presheaf.germ_res]

variable (hφ : ∀ y (hy : y ∈ V), Bijective (φ ≫ G.presheaf.germ V y hy))
include hφ

/-- On a preconnected open subset of `V` containing a point, the restriction of the
local model is bijective onto the sections. -/
private theorem bijective_restrict {W : Opens T} (i : W ⟶ V) (hW : IsPreconnected (W : Set T))
    {y : T} (hy : y ∈ W) : Bijective (φ ≫ G.obj.map i.op) := by
  let ψ := φ ≫ G.obj.map i.op
  have hψ : ∀ z (hz : z ∈ W), Bijective (ψ ≫ G.presheaf.germ W z hz) := fun z hz => by
    rw [restrict_germ i z hz]
    exact hφ z (i.le hz)
  refine ⟨fun a b hab => (hψ y hy).1 ?_, fun s => ?_⟩
  · change G.presheaf.germ W y hy (ψ a) = G.presheaf.germ W y hy (ψ b)
    rw [hab]
  have : PreconnectedSpace W := isPreconnected_iff_preconnectedSpace.mp hW
  let n : W → N := fun z => surjInv (hψ z.1 z.2).2 (G.presheaf.germ W z.1 z.2 s)
  have hn : ∀ z : W, G.presheaf.germ W z.1 z.2 (ψ (n z)) = G.presheaf.germ W z.1 z.2 s :=
    fun z => surjInv_eq (hψ z.1 z.2).2 _
  have hlc : IsLocallyConstant n := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro z
    obtain ⟨O, hzO, iU, iV, he⟩ :=
      G.presheaf.germ_eq z.1 z.2 z.2 s (ψ (n z)) (hn z).symm
    have hO : (Subtype.val ⁻¹' (O : Set T) : Set W) ∈ 𝓝 z :=
      (O.isOpen.preimage continuous_subtype_val).mem_nhds hzO
    filter_upwards [hO] with z' hz'
    apply (hψ z'.1 z'.2).1
    change G.presheaf.germ W z'.1 z'.2 (ψ (n z')) = G.presheaf.germ W z'.1 z'.2 (ψ (n z))
    rw [hn z', ← G.presheaf.germ_res_apply iU z'.1 hz' s, he, G.presheaf.germ_res_apply]
  refine ⟨n ⟨y, hy⟩, TopCat.Presheaf.section_ext G W _ _ fun z hz => ?_⟩
  rw [hlc.apply_eq_of_preconnectedSpace ⟨y, hy⟩ ⟨z, hz⟩]
  exact hn ⟨z, hz⟩

/-- On a preconnected open subset of `V`, every germ map of sections is bijective. -/
private theorem bijective_germ_of_isPreconnected {W : Opens T} (i : W ⟶ V)
    (hW : IsPreconnected (W : Set T)) {z : T} (hz : z ∈ W) :
    Bijective (G.presheaf.germ W z hz) := by
  have h1 := bijective_restrict hφ i hW hz
  have h2 : Bijective ((φ ≫ G.obj.map i.op) ≫ G.presheaf.germ W z hz) := by
    rw [restrict_germ i z hz]
    exact hφ z (i.le hz)
  rw [coe_comp'] at h2
  exact (Bijective.of_comp_iff _ h1).mp h2

/-- Restriction between preconnected open subsets of `V` sharing a point is bijective. -/
private theorem bijective_map_of_isPreconnected {W W' : Opens T} (i : W ⟶ V) (j : W' ⟶ W)
    (hW : IsPreconnected (W : Set T)) (hW' : IsPreconnected (W' : Set T)) {y : T}
    (hy : y ∈ W') : Bijective (G.obj.map j.op) := by
  have h1 := bijective_restrict hφ i hW (j.le hy)
  have h2 := bijective_restrict hφ (j ≫ i) hW' hy
  rw [op_comp, G.obj.map_comp, ← Category.assoc, coe_comp'] at h2
  exact (Bijective.of_comp_iff _ h1).mp h2

end LocalModel

/-- Around every point there is an open neighbourhood with finite sections on which
every germ map is bijective, and whose restriction maps to smaller preconnected
neighbourhoods of its points are bijective. -/
private theorem exists_goodNeighborhood [LocallyConnectedSpace T]
    {G : T.Sheaf (ModuleCat.{u} R)} (hG : IsFiniteLocallyConstant G) (x : T) :
    ∃ U : Opens T, x ∈ U ∧ Finite (G.obj.obj (op U)) ∧
      (∀ y (hy : y ∈ U), Bijective (G.presheaf.germ U y hy)) ∧
      ∀ (W' : Opens T) (j : W' ⟶ U) (y : T), y ∈ W' → IsPreconnected (W' : Set T) →
        Bijective (G.obj.map j.op) := by
  obtain ⟨V, hxV, N, hN, φ, hφ⟩ := hG x
  obtain ⟨U, hxU, hUV, hU⟩ := exists_preconnected_open hxV
  let i : U ⟶ V := homOfLE hUV
  refine ⟨U, hxU, Finite.of_surjective _ (bijective_restrict hφ i hU hxU).2,
    fun y hy => bijective_germ_of_isPreconnected hφ i hU hy,
    fun W' j y hy hW' => bijective_map_of_isPreconnected hφ i j hU hW' hy⟩

variable (G : T.Sheaf (ModuleCat.{u} R)) (M : ModuleCat.{u} R)

/-- Frames of `G` modelled on `M` over an open set: linear maps from `M` to the
sections whose composites with all germ maps are bijective. -/
def framePresheaf : T.Presheaf (Type u) where
  obj U := {s : M ⟶ G.obj.obj U //
    ∀ y (hy : y ∈ U.unop), Bijective (s ≫ G.presheaf.germ U.unop y hy)}
  map {U V} i := TypeCat.ofHom fun s => ⟨s.val ≫ G.obj.map i, fun y hy => by
    rw [Category.assoc, G.presheaf.germ_res' i y hy]
    exact s.property y (i.unop.le hy)⟩
  map_id U := ConcreteCategory.hom_ext _ _ fun s => Subtype.ext (by
    change s.val ≫ G.obj.map (𝟙 U) = s.val
    rw [G.obj.map_id, Category.comp_id])
  map_comp i j := ConcreteCategory.hom_ext _ _ fun s => Subtype.ext (by
    change s.val ≫ G.obj.map (i ≫ j) = (s.val ≫ G.obj.map i) ≫ G.obj.map j
    rw [G.obj.map_comp, Category.assoc])

/-- The projection of the space of germs of frames to the base space. -/
def frameProjection : TopCat.of (framePresheaf G M).EtaleSpace ⟶ T :=
  TopCat.ofHom ⟨Presheaf.EtaleSpace.base, Presheaf.EtaleSpace.continuous_base _⟩

/-- The linear map into a stalk determined by a germ of frames. -/
def frameAt {y : T} (g : (framePresheaf G M).stalk y) : M ⟶ G.presheaf.stalk y :=
  let h := (framePresheaf G M).exists_germ_eq g
  h.choose_spec.choose_spec.choose.val ≫ G.presheaf.germ h.choose y h.choose_spec.choose

theorem frameAt_germ (U : Opens T) (y : T) (hy : y ∈ U) (s : (framePresheaf G M).obj (op U)) :
    frameAt G M ((framePresheaf G M).germ U y hy s) = s.val ≫ G.presheaf.germ U y hy := by
  let P := framePresheaf G M
  let h := P.exists_germ_eq (P.germ U y hy s)
  obtain ⟨W, hW, iU, iV, he⟩ := P.germ_eq y h.choose_spec.choose hy
    h.choose_spec.choose_spec.choose s h.choose_spec.choose_spec.choose_spec
  have he' := congrArg Subtype.val he
  change h.choose_spec.choose_spec.choose.val ≫ G.obj.map iU.op = s.val ≫ G.obj.map iV.op at he'
  change h.choose_spec.choose_spec.choose.val ≫ G.presheaf.germ h.choose y h.choose_spec.choose = _
  rw [← G.presheaf.germ_res iU y hW, ← Category.assoc, he', Category.assoc, G.presheaf.germ_res]

theorem bijective_frameAt {y : T} (g : (framePresheaf G M).stalk y) : Bijective (frameAt G M g) := by
  obtain ⟨U, hy, s, rfl⟩ := (framePresheaf G M).exists_germ_eq g
  rw [frameAt_germ]
  exact s.property y hy

private theorem bijective_frameGerm [LocallyConnectedSpace T] (hG : IsFiniteLocallyConstant G)
    [Finite M] (x : T) :
    ∃ U : Opens T, x ∈ U ∧ Finite ((framePresheaf G M).obj (op U)) ∧
      ∀ y (hy : y ∈ U), Bijective ((framePresheaf G M).germ U y hy) := by
  let P := framePresheaf G M
  obtain ⟨U, hxU, hfin, hgerm, hres⟩ := exists_goodNeighborhood hG x
  have hPfin : Finite (P.obj (op U)) := Finite.of_injective (fun s : P.obj (op U) => ⇑s.val)
    (fun a b h => Subtype.ext (ConcreteCategory.hom_ext _ _ (congrFun h)))
  refine ⟨U, hxU, hPfin, fun y hy => ⟨fun s₁ s₂ h => ?_, fun g => ?_⟩⟩
  · obtain ⟨W, hyW, i₁, i₂, he⟩ := P.germ_eq y hy hy s₁ s₂ h
    obtain ⟨W', hyW', hW'W, hW'⟩ := exists_preconnected_open hyW
    let k : W' ⟶ W := homOfLE hW'W
    have hi : i₂ = i₁ := Subsingleton.elim _ _
    have he' := congrArg Subtype.val he
    change s₁.val ≫ G.obj.map i₁.op = s₂.val ≫ G.obj.map i₂.op at he'
    have hk : s₁.val ≫ G.obj.map (k ≫ i₁).op = s₂.val ≫ G.obj.map (k ≫ i₁).op := by
      have h2 := congrArg (· ≫ G.obj.map k.op) he'
      simp only [Category.assoc, ← Functor.map_comp, ← op_comp] at h2
      rw [hi] at h2
      exact h2
    apply Subtype.ext
    refine ConcreteCategory.hom_ext _ _ fun m => (hres W' (k ≫ i₁) y hyW' hW').1 ?_
    exact ConcreteCategory.congr_hom hk m
  · obtain ⟨W, hyW, s, rfl⟩ := P.exists_germ_eq g
    obtain ⟨W', hyW', hW'W, hW'⟩ := exists_preconnected_open (show y ∈ W ⊓ U from ⟨hyW, hy⟩)
    let k : W' ⟶ W := homOfLE (hW'W.trans inf_le_left)
    let j : W' ⟶ U := homOfLE (hW'W.trans inf_le_right)
    let e := LinearEquiv.ofBijective (G.obj.map j.op).hom (hres W' j y hyW' hW')
    let t : M ⟶ G.obj.obj (op U) := s.val ≫ G.obj.map k.op ≫ ModuleCat.ofHom e.symm.toLinearMap
    have ht : t ≫ G.obj.map j.op = s.val ≫ G.obj.map k.op := by
      ext m
      change e (e.symm _) = _
      rw [LinearEquiv.apply_symm_apply]
      rfl
    have htb : Bijective t := by
      have h1 : Bijective (t ≫ G.presheaf.germ U y hy) := by
        rw [← G.presheaf.germ_res j y hyW', ← Category.assoc, ht, Category.assoc,
          G.presheaf.germ_res]
        exact s.property y hyW
      rw [coe_comp'] at h1
      exact ((hgerm y hy).of_comp_iff' _).mp h1
    let t' : P.obj (op U) := ⟨t, fun z hz => by
      rw [coe_comp']
      exact (hgerm z hz).comp htb⟩
    refine ⟨t', ?_⟩
    have hP : P.map j.op t' = P.map k.op s := Subtype.ext ht
    exact (P.germ_res_apply j y hyW' t').symm.trans
      ((congrArg (P.germ W' y hyW') hP).trans (P.germ_res_apply k y hyW' s))

/-- Germs of frames form a covering space of the base. -/
theorem isCoveringMap_frameProjection [LocallyConnectedSpace T] (hG : IsFiniteLocallyConstant G)
    [Finite M] : IsCoveringMap (frameProjection G M) := by
  apply Presheaf.EtaleSpace.isCoveringMap_base
  intro x
  obtain ⟨U, hxU, _, hU⟩ := bijective_frameGerm G M hG x
  exact ⟨U, hxU, hU⟩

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

/-- The fibres of the covering of germs of frames are finite. -/
theorem finite_fiber_frameProjection [LocallyConnectedSpace T] (hG : IsFiniteLocallyConstant G)
    [Finite M] (x : T) : Finite {e : TopCat.of (framePresheaf G M).EtaleSpace //
      frameProjection G M e = x} := by
  obtain ⟨U, hxU, _, hU⟩ := bijective_frameGerm G M hG x
  have : Finite ((framePresheaf G M).stalk x) := Finite.of_surjective _ (hU x hxU).2
  exact Finite.of_injective (etaleSpaceFiberEquivStalk (framePresheaf G M) x)
    (etaleSpaceFiberEquivStalk (framePresheaf G M) x).injective

/-- On a connected space, if there is a frame germ at one point there is one at every point. -/
theorem surjective_frameProjection [LocallyConnectedSpace T] [PreconnectedSpace T]
    (hG : IsFiniteLocallyConstant G) [Finite M] (t₀ : T)
    (g₀ : (framePresheaf G M).stalk t₀) : Surjective (frameProjection G M) := by
  let P := framePresheaf G M
  let A : Set T := {y | Nonempty (P.stalk y)}
  have hloc (x : T) : ∃ U : Opens T, x ∈ U ∧ ∀ y ∈ U, y ∈ A ↔ Nonempty (P.obj (op U)) := by
    obtain ⟨U, hxU, _, hU⟩ := bijective_frameGerm G M hG x
    refine ⟨U, hxU, fun y hy => ⟨fun ⟨g⟩ => ⟨((hU y hy).2 g).choose⟩, fun ⟨s⟩ => ⟨P.germ U y hy s⟩⟩⟩
  have hA : IsClopen A := by
    constructor
    · rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
      intro x hx
      obtain ⟨U, hxU, hU⟩ := hloc x
      refine ⟨U, fun y hy hyA => hx ((hU x hxU).mpr ((hU y hy).mp hyA)), U.isOpen, hxU⟩
    · rw [isOpen_iff_forall_mem_open]
      intro x hx
      obtain ⟨U, hxU, hU⟩ := hloc x
      exact ⟨U, fun y hy => (hU y hy).mpr ((hU x hxU).mp hx), U.isOpen, hxU⟩
  have hAu : A = Set.univ := hA.eq_univ ⟨t₀, ⟨g₀⟩⟩
  intro y
  have hy : y ∈ A := hAu ▸ Set.mem_univ y
  obtain ⟨g⟩ := hy
  exact ⟨⟨y, g⟩, rfl⟩

/-- A family of linear maps into stalks, locally given by linear maps into sections,
glues to a linear map into global sections. -/
private theorem exists_global_of_local {Z : TopCat.{u}} (H : Z.Sheaf (ModuleCat.{u} R))
    (a : ∀ z : Z, M ⟶ H.presheaf.stalk z)
    (h : ∀ z : Z, ∃ (O : Opens Z), z ∈ O ∧ ∃ b : M ⟶ H.obj.obj (op O),
      ∀ z' (hz' : z' ∈ O), b ≫ H.presheaf.germ O z' hz' = a z') :
    ∃ ψ : M ⟶ H.obj.obj (op ⊤), ∀ z, ψ ≫ H.presheaf.Γgerm z = a z := by
  have hm (m : M) := exists_globalSection_of_locally_represented_germs H (fun z => a z m)
    (fun z => by
      obtain ⟨O, hzO, b, hb⟩ := h z
      exact ⟨O, hzO, b m, fun z' hz' => ConcreteCategory.congr_hom (hb z' hz') m⟩)
  choose ψ₀ hψ₀ using hm
  let ψ : M ⟶ H.obj.obj (op ⊤) := ModuleCat.ofHom
    { toFun := ψ₀
      map_add' := fun m n => TopCat.Presheaf.section_ext H ⊤ _ _ fun z _ => by
        change H.presheaf.Γgerm z (ψ₀ (m + n)) = H.presheaf.Γgerm z (ψ₀ m + ψ₀ n)
        rw [map_add, hψ₀, hψ₀, hψ₀, map_add]
      map_smul' := fun r m => TopCat.Presheaf.section_ext H ⊤ _ _ fun z _ => by
        change H.presheaf.Γgerm z (ψ₀ (r • m)) = H.presheaf.Γgerm z (r • ψ₀ m)
        rw [map_smul, hψ₀, hψ₀, map_smul] }
  exact ⟨ψ, fun z => ConcreteCategory.hom_ext _ _ fun m => hψ₀ m z⟩

/-- Pulling back along a map into the space of germs of frames gives a global frame. -/
theorem exists_pullbackFrame {Z : TopCat.{u}} (q : Z ⟶ TopCat.of (framePresheaf G M).EtaleSpace) :
    let f := q ≫ frameProjection G M
    ∃ ψ : M ⟶ ((TopCat.Sheaf.pullback (ModuleCat.{u} R) f).obj G).obj.obj (op ⊤),
      ∀ z, Bijective (ψ ≫ ((TopCat.Sheaf.pullback (ModuleCat.{u} R) f).obj G).presheaf.Γgerm z) := by
  let P := framePresheaf G M
  let f := q ≫ frameProjection G M
  let G' := (TopCat.Sheaf.pullback (ModuleCat.{u} R) f).obj G
  let a (z : Z) : M ⟶ G'.presheaf.stalk z :=
    frameAt G M (q z).germ ≫ (Langlands.DeligneFormalSpace.inverseImageStalkIso f G z).hom
  obtain ⟨ψ, hψ⟩ := exists_global_of_local M G' a (fun z => by
    obtain ⟨U, _, s, hs⟩ := Presheaf.EtaleSpace.exists_section_of_tendsto
      (F := P) (q.hom.continuous.continuousAt (x := z)).tendsto
    obtain ⟨O, hO, hOo, hzO⟩ := mem_nhds_iff.mp hs
    let W : Opens Z := ⟨O, hOo⟩
    let U' := (Opens.map f).obj U
    let i : W ⟶ U' := homOfLE (fun y hy => (hO hy).choose)
    refine ⟨W, hzO, s.val ≫ TopCat.Sheaf.pullbackOpenSection f G U ≫ G'.obj.map i.op,
      fun z' hz' => ?_⟩
    obtain ⟨hz'U, hz'⟩ := hO hz'
    change (q z').germ = P.germ U (f z') hz'U s at hz'
    have e1 : frameAt G M (q z').germ = s.val ≫ G.presheaf.germ U (f z') hz'U := by
      rw [hz']
      exact frameAt_germ G M U (f z') hz'U s
    change _ = frameAt G M (q z').germ ≫ _
    rw [e1, Category.assoc, Category.assoc, G'.presheaf.germ_res,
      TopCat.Sheaf.pullbackOpenSection_germ f G U z' hz'U, Category.assoc])
  refine ⟨ψ, fun z => ?_⟩
  rw [hψ z, coe_comp']
  exact (ConcreteCategory.bijective_of_isIso _).comp (bijective_frameAt G M _)

/-- A sheaf with a global linear map from `M` whose composites with all germ maps are
bijective is isomorphic to the constant sheaf with value `M`. -/
theorem nonempty_iso_constantSheaf {Z : TopCat.{u}} (H : Z.Sheaf (ModuleCat.{u} R))
    (ψ : M ⟶ H.obj.obj (op ⊤)) (hψ : ∀ z, Bijective (ψ ≫ H.presheaf.Γgerm z)) :
    Nonempty (H ≅ (constantSheaf (Opens.grothendieckTopology Z) (ModuleCat.{u} R)).obj M) := by
  let J := Opens.grothendieckTopology Z
  let hT : IsTerminal (⊤ : Opens Z) :=
    IsTerminal.ofUniqueHom (fun U => homOfLE le_top) (fun _ _ => Subsingleton.elim _ _)
  let adj := constantSheafAdj J (ModuleCat.{u} R) hT
  let χ : (constantSheaf J (ModuleCat.{u} R)).obj M ⟶ H := (adj.homEquiv M H).symm ψ
  have hunit : adj.unit.app M = (toSheafify J ((Functor.const (Opens Z)ᵒᵖ).obj M)).app (op ⊤) := by
    simp [adj, constantSheafAdj, Adjunction.comp_unit_app]
  have hχ : (toSheafify J ((Functor.const (Opens Z)ᵒᵖ).obj M)).app (op ⊤) ≫ χ.hom.app (op ⊤) = ψ := by
    rw [← hunit]
    have := adj.homEquiv_unit M H χ
    rw [Equiv.apply_symm_apply] at this
    exact this.symm
  have hstalk (z : Z) : Langlands.ModuleSheaf.constantSheafGerm M z ≫
      (Presheaf.stalkFunctor (ModuleCat.{u} R) z).map χ.hom = ψ ≫ H.presheaf.Γgerm z := by
    unfold Langlands.ModuleSheaf.constantSheafGerm
    rw [Category.assoc, Presheaf.Γgerm, Presheaf.stalkFunctor_map_germ, ← Category.assoc, hχ]
    rfl
  have : ∀ z : Z, IsIso ((Presheaf.stalkFunctor (ModuleCat.{u} R) z).map χ.hom) := fun z => by
    have h := hψ z
    rw [← hstalk z, coe_comp'] at h
    have hc : Bijective (Langlands.ModuleSheaf.constantSheafGerm M z) :=
      ⟨Injective.of_comp h.1, Langlands.ModuleSheaf.constantSheafGerm_surjective M z⟩
    exact (ConcreteCategory.isIso_iff_bijective _).mpr ((Bijective.of_comp_iff _ hc).mp h)
  have : IsIso χ := Presheaf.isIso_of_stalkFunctor_map_iso χ
  exact ⟨(asIso χ).symm⟩

/-- A finite locally constant sheaf of modules on a connected, locally connected space
becomes constant with finite value after ordinary pullback along any map into a
surjective covering space with finite fibres. -/
theorem exists_trivializing_finiteCovering [LocallyConnectedSpace T] [ConnectedSpace T]
    {G : T.Sheaf (ModuleCat.{u} R)} (hG : IsFiniteLocallyConstant G) :
    ∃ (M : ModuleCat.{u} R) (_ : Finite M) (E : TopCat.{u}) (π : E ⟶ T),
      IsCoveringMap π ∧ Surjective π ∧ (∀ t, Finite {e : E // π e = t}) ∧
      ∀ (Z : TopCat.{u}) (q : Z ⟶ E),
        Nonempty ((TopCat.Sheaf.pullback (ModuleCat.{u} R) (q ≫ π)).obj G ≅
          (constantSheaf (Opens.grothendieckTopology Z) (ModuleCat.{u} R)).obj M) := by
  let t₀ : T := Classical.choice inferInstance
  obtain ⟨V, hV, M, hM, φ, hφ⟩ := hG t₀
  let g₀ : (framePresheaf G M).stalk t₀ := (framePresheaf G M).germ V t₀ hV ⟨φ, hφ⟩
  refine ⟨M, hM, _, frameProjection G M, isCoveringMap_frameProjection G M hG,
    surjective_frameProjection G M hG t₀ g₀, finite_fiber_frameProjection G M hG,
    fun Z q => ?_⟩
  obtain ⟨ψ, hψ⟩ := exists_pullbackFrame G M q
  exact nonempty_iso_constantSheaf M _ ψ hψ

end TopCat.Sheaf

import Langlands.Stabilization.TwistedElliptic.EndoscopicCharacters
import Langlands.Stabilization.TwistedElliptic.CoinducedGroupTopology
import Langlands.Global.AdelicGroupPointTopology
import Langlands.GroupScheme.Torus.Geometry
import Langlands.GroupScheme.Torus.SplittingAssembly

/-! # Formal topological properties of degree-zero abelianized cohomology

The topologies on `H⁰ab(𝔸_F, I \ G)` and `H⁰ab(𝔸_F/F, I \ G)` are coinduced by the
adelic points of the degree-zero torus. This file proves the parts of the topology and
duality statement that follow formally from that definition. -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped NumberField NumberField.AdeleRing

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Adelic

universe u

section PontryaginQuotient

/-- The Pontryagin dual of a quotient `A ⧸ H` of a locally compact commutative group is
the group of characters of `A` trivial on `H`, with the compact-open topology. -/
theorem exists_pontryaginDual_quotient {A : Type*} [CommGroup A] [TopologicalSpace A]
    [IsTopologicalGroup A] [LocallyCompactSpace A] (H : Subgroup A)
    (K : Subgroup (PontryaginDual A)) (hK : ∀ χ, χ ∈ K ↔ ∀ h ∈ H, χ h = 1) :
    ∃ e : PontryaginDual (A ⧸ H) ≃ₜ* K,
      ∀ (χ : PontryaginDual (A ⧸ H)) (x : A), (e χ).val x = χ (QuotientGroup.mk' H x) := by
  let mkC : ContinuousMonoidHom A (A ⧸ H) :=
    ⟨QuotientGroup.mk' H, (QuotientGroup.isQuotientMap_mk H).continuous⟩
  let toK : PontryaginDual (A ⧸ H) →* K :=
    { toFun := fun χ => ⟨χ.comp mkC, (hK _).mpr fun h hh => by
        change χ (QuotientGroup.mk' H h) = 1
        rw [show QuotientGroup.mk' H h = 1 from (QuotientGroup.eq_one_iff h).mpr hh, map_one]⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  let ofK : K → PontryaginDual (A ⧸ H) := fun ψ =>
    ⟨QuotientGroup.lift H ψ.val.toMonoidHom (fun h hh => (hK _).mp ψ.2 h hh),
      (QuotientGroup.isQuotientMap_mk H).continuous_iff.mpr ψ.val.continuous⟩
  refine ⟨{ toFun := toK
            invFun := ofK
            left_inv := ?_
            right_inv := ?_
            map_mul' := toK.map_mul'
            continuous_toFun := ?_
            continuous_invFun := ?_ }, fun χ x => rfl⟩
  · intro χ
    ext q
    induction q using QuotientGroup.induction_on
    rfl
  · intro ψ
    rfl
  · exact (mkC.continuous_comp_left).subtype_mk _
  · apply ContinuousMonoidHom.continuous_of_continuous_uncurry
    rw [← (IsOpenQuotientMap.id.prodMap QuotientGroup.isOpenQuotientMap_mk).continuous_comp_iff]
    have : ContinuousEval (PontryaginDual A) A Circle :=
      ContinuousMonoidHom.instContinuousEval A Circle
    exact (continuous_subtype_val.comp continuous_fst).eval continuous_snd

end PontryaginQuotient

variable {F : Type u} [Field F] [NumberField F]

namespace Adelic

variable {T : CommGroupScheme (Spec (CommRingCat.of F))}

/-- Adelic points of a torus form a topological group. -/
theorem isTopologicalGroup_points (hT : IsTorus T.toGrp) :
    IsTopologicalGroup (Points T 𝔸[F]) := by
  have := SplittingAssembly.isAffine_of_isTorus T.toGrp hT
  exact inferInstanceAs (IsTopologicalGroup (Global.AdelicGroupPoints F T.toGrp))

/-- Adelic points of a torus form a locally compact space. -/
theorem locallyCompactSpace_points (hT : IsTorus T.toGrp) :
    LocallyCompactSpace (Points T 𝔸[F]) := by
  have := SplittingAssembly.isAffine_of_isTorus T.toGrp hT
  have := hT.smooth
  exact inferInstanceAs (LocallyCompactSpace (Global.AdelicGroupPoints F T.toGrp))

end Adelic

namespace CoeffComplex.Map

variable {Γ : Type u} [Group Γ] [TopologicalSpace Γ] {D E : CoeffComplex Γ} (φ : D.Map E)

/-- A cochain map carries the edge class of `z` to the edge class of its image. -/
theorem onH0_edge {P : Type u} [CommGroup P] (j : P →* D.C) (hj : ∀ σ x, D.γ σ (j x) = j x)
    (x : P) :
    φ.onH0 (D.edge j hj x) =
      E.edge (φ.c.comp j) (fun σ y => by simp only [MonoidHom.coe_comp,
        Function.comp_apply, ← φ.actC, hj]) x := by
  change E.classOf (φ.cycles _) = E.classOf _
  congr 1
  apply Subtype.ext
  change ((φ.a ∘ (1 : Γ × Γ → D.A), φ.b ∘ (1 : Γ → D.B), φ.c (j x)) : E.Triples) =
    (1, 1, φ.c (j x))
  ext <;> simp

end CoeffComplex.Map

namespace ThreeTori

variable (D : ThreeTori F)

/-- The adelic edge map is open. -/
theorem isOpenMap_adelicEdge : IsOpenMap D.adelicEdge := by
  have := isTopologicalGroup_points D.torusC
  exact CoinducedGroupTopology.isOpenMap D.adelicEdge rfl

/-- The adelic-class edge map is open. -/
theorem isOpenMap_classEdge : IsOpenMap D.classEdge := by
  have := isTopologicalGroup_points D.torusC
  exact CoinducedGroupTopology.isOpenMap D.classEdge rfl

/-- The adelic edge map is continuous. -/
theorem continuous_adelicEdge : Continuous D.adelicEdge :=
  CoinducedGroupTopology.continuous_map D.adelicEdge rfl

/-- The adelic-class edge map is continuous. -/
theorem continuous_classEdge : Continuous D.classEdge :=
  CoinducedGroupTopology.continuous_map D.classEdge rfl

/-- The coefficient projection is continuous on degree-zero classes. -/
theorem continuous_projection_onH0 : Continuous D.projection.onH0 :=
  CoinducedGroupTopology.continuous_of_continuous_comp D.adelicEdge rfl _ D.continuous_classEdge

/-- Degree-zero adelic classes form a locally compact group. -/
theorem locallyCompactSpace_adelic : LocallyCompactSpace D.adelic.H0 := by
  have := isTopologicalGroup_points D.torusC
  have := locallyCompactSpace_points D.torusC
  exact CoinducedGroupTopology.locallyCompactSpace D.adelicEdge rfl

/-- Degree-zero adelic-class classes form a locally compact group. -/
theorem locallyCompactSpace_classes : LocallyCompactSpace D.classes.H0 := by
  have := isTopologicalGroup_points D.torusC
  have := locallyCompactSpace_points D.torusC
  exact CoinducedGroupTopology.locallyCompactSpace D.classEdge rfl

/-- The adelic group is Hausdorff exactly when the adelic edge kernel is closed. -/
theorem t2Space_adelic_iff :
    T2Space D.adelic.H0 ↔ IsClosed (D.adelicEdge.ker : Set (Points D.C 𝔸[F])) := by
  have := isTopologicalGroup_points D.torusC
  exact CoinducedGroupTopology.t2Space_iff D.adelicEdge rfl

/-- The adelic-class group is Hausdorff exactly when the class edge kernel is closed. -/
theorem t2Space_classes_iff :
    T2Space D.classes.H0 ↔ IsClosed (D.classEdge.ker : Set (Points D.C 𝔸[F])) := by
  have := isTopologicalGroup_points D.torusC
  exact CoinducedGroupTopology.t2Space_iff D.classEdge rfl

end ThreeTori

namespace TorusResolution

variable {I G : GroupScheme (Spec (CommRingCat.of F))} [Smooth I.X.hom] [IsAffineHom I.X.hom]
  {i : I ⟶ G} (R : TorusResolution i)

/-- On edge classes, the map from the ambient group to adelic classes is induced by `v`. -/
theorem ambientToClasses_ambientEdge (x : Points R.T 𝔸[F]) :
    R.ambientToClasses (R.ambientEdge x) =
      R.tori.classEdge
        (GroupScheme.affinePointsTarget R.T.toGrp R.v (CommAlgCat.of F 𝔸[F]) x) := by
  change R.tori.projection.onH0 (R.fromAmbient.onH0 (R.ambientEdge x)) =
    R.tori.projection.onH0 (R.tori.adelicEdge _)
  congr 1

/-- The map from the ambient group to adelic classes is continuous. -/
theorem continuous_ambientToClasses : Continuous R.ambientToClasses := by
  refine CoinducedGroupTopology.continuous_of_continuous_comp R.ambientEdge rfl _ ?_
  have h : R.ambientToClasses ∘ R.ambientEdge =
      R.tori.classEdge ∘ GroupScheme.affinePointsTarget R.T.toGrp R.v (CommAlgCat.of F 𝔸[F]) :=
    funext R.ambientToClasses_ambientEdge
  rw [h]
  let _ : TopologicalSpace (CommAlgCat.of F 𝔸[F]) := inferInstanceAs (TopologicalSpace 𝔸[F])
  exact R.tori.continuous_classEdge.comp
    (GroupScheme.continuous_affinePointsTarget R.T.toGrp (CommAlgCat.of F 𝔸[F]) R.v)

/-- The dual of `E(I,G;𝔸_F/F)` is the group of endoscopic characters trivial on the
ambient image. -/
theorem exists_pontryaginDual_E :
    ∃ e : PontryaginDual R.E ≃ₜ* R.K₁,
      ∀ (χ : PontryaginDual R.E) (x : R.ClassH0),
        (e χ).val x = χ (QuotientGroup.mk' R.ambientToClasses.range x) := by
  have := R.tori.locallyCompactSpace_classes
  exact exists_pontryaginDual_quotient _ R.K₁ fun χ =>
    ⟨fun h _ ⟨x, hx⟩ => hx ▸ h x, fun h x => h _ ⟨x, rfl⟩⟩

/-- The topology and duality conclusions reduce to closedness of the two edge kernels and
of the ambient image, and to compactness of `E(I,G;𝔸_F/F)`. -/
theorem characterProperties_of
    (hC : IsClosed (R.tori.classEdge.ker : Set (Points R.tori.C 𝔸[F])))
    (hA : IsClosed (R.tori.adelicEdge.ker : Set (Points R.tori.C 𝔸[F])))
    (hR : IsClosed (R.ambientToClasses.range : Set R.ClassH0)) (hE : CompactSpace R.E) :
    R.CharacterProperties :=
  ⟨R.tori.t2Space_classes_iff.mpr hC, R.tori.locallyCompactSpace_classes,
    R.tori.t2Space_adelic_iff.mpr hA, R.tori.locallyCompactSpace_adelic,
    R.tori.isOpenMap_classEdge, R.tori.isOpenMap_adelicEdge,
    R.tori.continuous_projection_onH0, R.continuous_ambientToClasses, hR, hE,
    R.exists_pontryaginDual_E⟩

end TorusResolution

end Langlands.Stabilization.TwistedElliptic

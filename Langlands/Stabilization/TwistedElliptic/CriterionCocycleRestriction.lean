import Langlands.GroupScheme.CocycleBaseChangeTriviality
import Langlands.GroupScheme.CocycleCohomology
import Langlands.AbelianScheme.Tate.BaseChangeCoherence

/-! # Restriction of a cocycle through an intermediate base -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic.Adelic

open GroupScheme

set_option backward.isDefEq.respectTransparency false

variable {S T R : Scheme.{u}} {G : GroupScheme S} {U V : Over S}

private theorem cocycle_ext {ξ ζ : Cocycle G U}
    (h : ∀ {Z : Over S} (x y : Z ⟶ U), ξ.toFun x y = ζ.toFun x y) : ξ = ζ := by
  cases ξ
  cases ζ
  congr
  funext Z x y
  exact h x y

private theorem undo_transport {H : GroupScheme S} (e : G ≅ H) (r : V ≅ U)
    (ξ : Cocycle H U) : (((ξ.map e.inv).refine r.hom).map e.hom).refine r.inv = ξ := by
  have he : e.inv.hom.hom ≫ e.hom.hom.hom = 𝟙 _ :=
    congrArg (fun f : H ⟶ H => f.hom.hom) e.inv_hom_id
  apply cocycle_ext
  intro Z x y
  simp only [Cocycle.refine_toFun, Cocycle.map, Category.assoc, Iso.inv_hom_id,
    Category.comp_id, he]

variable (b : T ⟶ S) (c : R ⟶ T) (d : R ⟶ S) (h : d = c ≫ b)

/-- Pull back from the intermediate base along `c` and use the composite `d`
for both the group and the cover. -/
def restrictVia (b : T ⟶ S) (c : R ⟶ T) (d : R ⟶ S) (h : d = c ≫ b)
    (ξ : Cocycle ((baseChange b).obj G) ((Over.pullback b).obj U)) :
    Cocycle ((baseChange d).obj G) ((Over.pullback d).obj U) := by
  subst d
  exact ((ξ.baseChangePullback c).map (baseChangeCompIso b c G).inv).refine
    ((Over.pullbackComp c b).hom.app U)

/-- A comparison in the composite coordinates gives one in the iterated coordinates. -/
theorem cohomologous_of_restrictVia
    {ξ ζ : Cocycle ((baseChange b).obj G) ((Over.pullback b).obj U)}
    (hc : (restrictVia b c d h ξ).Cohomologous (restrictVia b c d h ζ)) :
    (ξ.baseChangePullback c).Cohomologous (ζ.baseChangePullback c) := by
  subst d
  have hh := (hc.map (baseChangeCompIso b c G).hom).refine ((Over.pullbackComp c b).inv.app U)
  exact (undo_transport (baseChangeCompIso b c G) ((Over.pullbackComp c b).app U)
    (ξ.baseChangePullback c)) ▸ (undo_transport (baseChangeCompIso b c G)
      ((Over.pullbackComp c b).app U) (ζ.baseChangePullback c)) ▸ hh

theorem restrictVia_refine (ξ : Cocycle ((baseChange b).obj G) ((Over.pullback b).obj U))
    (r : V ⟶ U) :
    restrictVia b c d h (ξ.refine ((Over.pullback b).map r)) =
      (restrictVia b c d h ξ).refine ((Over.pullback d).map r) := by
  subst d
  apply cocycle_ext
  intro Z x y
  have hn := (Over.pullbackComp c b).hom.naturality r
  have hm := (Over.mapPullbackAdj c).counit.naturality ((Over.pullback b).map r)
  simp only [restrictVia, Cocycle.refine_toFun, Cocycle.map, Cocycle.baseChangePullback,
    Cocycle.baseChange, Category.assoc, hn, Functor.comp_map, Functor.map_comp]
  simp only [Functor.comp_map, Functor.id_map] at hm
  simp only [hm]

private theorem cover_comp (Z : Over R) (x : Z ⟶ (Over.pullback (c ≫ b)).obj U) :
    (Over.map b).map ((Over.map c).map (x ≫ (Over.pullbackComp c b).hom.app U) ≫
        (Over.mapPullbackAdj c).counit.app ((Over.pullback b).obj U)) ≫
        (Over.mapPullbackAdj b).counit.app U =
    (Over.mapComp c b).inv.app Z ≫ (Over.map (c ≫ b)).map x ≫
        (Over.mapPullbackAdj (c ≫ b)).counit.app U := by
  have hi : ((Over.pullbackComp c b).inv.app U).left ≫ pullback.fst U.hom (c ≫ b) =
      pullback.fst (pullback.snd U.hom b) c ≫ pullback.fst U.hom b := by
    simp [Over.pullbackComp, conjugateIsoEquiv, Adjunction.comp_counit_app]
  apply Over.OverMorphism.ext
  change ((x.left ≫ _) ≫ pullback.fst (pullback.snd U.hom b) c) ≫ pullback.fst U.hom b =
    ((Over.mapComp c b).inv.app Z).left ≫ x.left ≫ pullback.fst U.hom (c ≫ b)
  simp only [Category.assoc, ← hi]
  have hh := congrArg (fun f : (Over.pullback (c ≫ b)).obj U ⟶
      (Over.pullback (c ≫ b)).obj U => f.left) ((Over.pullbackComp c b).hom_inv_id_app U)
  simp only [Over.comp_left, Over.id_left] at hh
  simp [← Category.assoc ((Over.pullbackComp c b).hom.app U).left, hh]

/-- A cocycle coming from the original base restricts directly along the composite. -/
theorem restrictVia_baseChangePullback (ξ : Cocycle G U) :
    restrictVia b c d h (ξ.baseChangePullback b) = ξ.baseChangePullback d := by
  subst d
  apply cocycle_ext
  intro Z x y
  apply (baseChangePointsEquiv (c ≫ b) G Z).injective
  apply (cancel_epi ((Over.mapComp c b).inv.app Z)).mp
  unfold restrictVia Cocycle.baseChangePullback
  simp only [Cocycle.refine_toFun, Cocycle.map, ← baseChangePointsEquiv_base_comp,
    Cocycle.baseChange_toFun, cover_comp, ξ.naturality]

end Langlands.Stabilization.TwistedElliptic.Adelic

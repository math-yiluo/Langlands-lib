import Langlands.Stabilization.TwistedElliptic.InnerComparison
import Langlands.Stabilization.TwistedElliptic.InnerFormCochain
import Langlands.Stabilization.TwistedElliptic.StableIndexCount
import Langlands.GroupScheme.Rational.MinimalPseudoParabolicRangeReduction
import Langlands.GroupScheme.Rational.SplitRankTransport

/-! # The isomorphism of stable subgroups of an inner comparison -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme GaloisH1

universe u

namespace InnerComparison

variable {F : Type u} [Field F] {G H I J : GroupScheme (Spec (CommRingCat.of F))}

local notation "B" => GroupScheme.baseChange (toAlgebraicClosure F)

/-- Reverse an inner discrepancy by taking the inverse image of its
inverse conjugator. -/
theorem reverse_discrepancy (e : overClosure G ≅ overClosure H)
    (h : ∀ σ : Gal F, ∃ c : Geom H, ∀ g : Geom G,
      geomIso e (σ • g) = c * (σ • geomIso e g) * c⁻¹) :
    ∀ σ : Gal F, ∃ c : Geom G, ∀ g : Geom H,
      geomIso e.symm (σ • g) = c * (σ • geomIso e.symm g) * c⁻¹ := by
  intro σ
  obtain ⟨c, hc⟩ := h σ
  refine ⟨(geomIso e).symm (c⁻¹), fun g => ?_⟩
  apply (geomIso e).injective
  simp only [InnerFormCochain.geomIso_symm_apply, MulEquiv.apply_symm_apply, map_mul,
    map_inv, hc]
  group

/-- A commuting square over the closure commutes in geometric coordinates. -/
theorem square {i : I ⟶ G} {j : J ⟶ H} {e : overClosure G ≅ overClosure H}
    {f : overClosure I ≅ overClosure J} (h : f.hom ≫ (B).map j = (B).map i ≫ e.hom)
    (x : Geom I) : onPoints j (geomIso f x) = geomIso e (onPoints i x) := by
  have nat {X Y : GroupScheme (Spec (CommRingCat.of F))} (a : X ⟶ Y)
      (y : rationalPoints (overClosure X)) :
      geomEquiv Y (rationalPoints.map ((B).map a) y) = onPoints a (geomEquiv X y) :=
    GaloisPointComparison.baseChangeCoeffEquiv_map F (AlgebraicClosure F) a y
  let y := (geomEquiv I).symm x
  have hx : (geomEquiv G).symm (onPoints i x) = rationalPoints.map ((B).map i) y := by
    apply (geomEquiv G).injective
    rw [MulEquiv.apply_symm_apply, nat]
    exact (congrArg (onPoints i) ((geomEquiv I).apply_symm_apply x)).symm
  change onPoints j (geomEquiv J (rationalPoints.map f.hom y)) =
    geomEquiv H (rationalPoints.map e.hom ((geomEquiv G).symm (onPoints i x)))
  rw [← nat, hx]
  apply congrArg (geomEquiv H)
  simpa only [rationalPoints.map_apply, Grp.comp_hom_hom, Category.assoc] using
    congrArg (fun a => rationalPoints.map a y) h

variable [NumberField F] {L : QuasiSplitChart F} {q : Geom L.group}

/-- Lift a point of the geometric stable subgroup to the descended group. -/
theorem lift_mem (M : StableModel L q) {c : Geom L.group} (hc : c ∈ L.I q) :
    ∃ y : Geom M.I, onPoints M.i y = c := by
  obtain ⟨_, ⟨r, rfl⟩, rfl⟩ := hc
  have hmem : rationalPoints.map (L.stableInclusion q) r ∈
      (SubgroupFunctor.range ((B).map M.i)).carrier (Over.mk (𝟙 _)) := by
    rw [M.geometric]
    exact ⟨r, rfl⟩
  obtain ⟨r', hr'⟩ := SubgroupFunctor.mem_range.1 hmem
  refine ⟨geomEquiv M.I r', ?_⟩
  change onPoints M.i (geomEquiv M.I r') =
    geomEquiv L.group (rationalPoints.map (L.stableInclusion q) r)
  rw [← hr']
  exact (GaloisPointComparison.baseChangeCoeffEquiv_map F (AlgebraicClosure F) M.i r').symm

/-- The geometric comparison restricts to an isomorphism of the closed
subgroups with inner discrepancy in the subgroup itself. -/
theorem subgroupIso {i : I ⟶ G} {e : overClosure G ≅ overClosure L.group}
    (h : InnerComparison i q e) (hi : IsClosedSubgroup i) (M : StableModel L q) :
    ∃ f : overClosure I ≅ overClosure M.I, f.hom ≫ (B).map M.i = (B).map i ≫ e.hom ∧
      ∀ σ : Gal F, ∃ c : Geom M.I, ∀ x : Geom I,
        geomIso f (σ • x) = c * (σ • geomIso f x) * c⁻¹ := by
  have hi' := (hi.baseChange (toAlgebraicClosure F)).comp_iso e
  have hj := M.closed.baseChange (toAlgebraicClosure F)
  have hr := h.2.1.trans M.geometric.symm
  let f := hi'.sourceIsoOfRangeEq hj hr
  have hf : f.hom ≫ (B).map M.i = (B).map i ≫ e.hom :=
    hi'.sourceIsoOfRangeEq_hom_comp hj hr
  refine ⟨f, hf, fun σ => ?_⟩
  obtain ⟨c, _, hmem, hc⟩ := h.2.2.2
  obtain ⟨y, hy⟩ := lift_mem M (hmem σ)
  refine ⟨y, fun x => ?_⟩
  have : Mono M.i.hom.hom := M.closed.mono_overHom
  apply StableIndexCount.onPoints_injective M.i
  rw [square hf, map_mul, map_mul, map_inv, hy, onPoints_smul, onPoints_smul, square hf]
  exact hc σ (onPoints i x) ⟨x, rfl⟩

end InnerComparison

end Langlands.Stabilization.TwistedElliptic

import Langlands.Stabilization.TwistedElliptic.ZCocenter
import Langlands.GroupScheme.Rational.NumberFieldCocycleRealTriviality
import Langlands.GroupScheme.Rational.FppfQuotientSmooth
import Langlands.GroupScheme.CocycleKernelTwist

/-! # Real places and the lifting of cocenter classes -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NumberField
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Langlands.AlgebraicGeometry.PointTopology
open Langlands.Geometry.Building.Kottwitz

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 150000
set_option maxRecDepth 4000

section Local

variable {K : Type} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] {G Q : GroupScheme (Spec (CommRingCat.of K))}

/-- Apply local vanishing on a finite Galois point of the torsor attached to
an algebraic-closure cocycle. -/
theorem local_trivial_of_simplyConnected (h : IsSimplyConnected G)
    (ξ : Cocycle G (ringTest K (AlgebraicClosure K))) : ξ.IsTrivial := by
  let hG := h.isSemisimple.isConnectedReductive
  have := hG.smooth
  have := hG.isAffineHom
  let U := ringTest K (AlgebraicClosure K)
  obtain ⟨hs, hf, hq⟩ := fieldExtension_fpqc K (AlgebraicClosure K)
  have : Surjective U.hom := hs
  have : Flat U.hom := hf
  have : QuasiCompact U.hom := hq
  have : IsAffine U.left := inferInstanceAs (IsAffine (Spec (CommRingCat.of (AlgebraicClosure K))))
  let X := CocycleTorsor.torsor ξ
  let : ModObj G.X X := CocycleTorsor.modObj ξ
  let hX := CocycleTorsor.isIso_leftSMul ξ
  let p := CocycleTorsor.point ξ
  have : Smooth X.hom := CocycleTorsor.smooth_hom ξ
  have : Nonempty X.left := ⟨p.left (IsLocalRing.closedPoint (AlgebraicClosure K))⟩
  obtain ⟨L, _, _, _, _, x, hx⟩ := Langlands.AlgebraicGeometry.exists_finiteGalois_point_of_smooth
    K X.hom
  let q : ringTest K L ⟶ X := Over.homMk x hx
  obtain ⟨hsL, hfL, hqL⟩ := fieldExtension_fpqc K L
  have : Surjective (ringTest K L).hom := hsL
  have : Flat (ringTest K L).hom := hfL
  have : QuasiCompact (ringTest K L).hom := hqL
  obtain ⟨s, hsec⟩ := exists_section_of_isTrivial hX q
    (localSimplyConnectedCocycleVanishing K G h L (torsorCocycle hX q))
  exact ξ.isTrivial_of_torsor_section hX p (CocycleTorsor.toFun_smul_point ξ) s hsec

/-- Over a nonarchimedean local field the neutral fibre is trivial for a
quotient with simply connected kernel. -/
theorem local_trivial_of_quotient (q : G ⟶ Q) [Surjective q.hom.hom.left]
    [LocallyOfFinitePresentation q.hom.hom.left]
    (h : GroupScheme.IsSimplyConnected (GroupScheme.kernel q))
    {V : Over (Spec (CommRingCat.of K))} (ξ : Cocycle G V)
    (r : ringTest K (AlgebraicClosure K) ⟶ V) (hξ : (ξ.map q).IsTrivial) : ξ.IsTrivial := by
  let U := ringTest K (AlgebraicClosure K)
  obtain ⟨hs, hf, hq⟩ := fieldExtension_fpqc K (AlgebraicClosure K)
  have : Surjective U.hom := hs
  have : Flat U.hom := hf
  have : QuasiCompact U.hom := hq
  apply Cocycle.IsTrivial.of_refine_fpqcCover r
  obtain ⟨f, htr⟩ := hξ.refine r
  obtain ⟨u, hu⟩ := exists_rationalPoint_lift_of_mem_range (k := AlgebraicClosure K)
    q.hom.hom.left f.left (q.hom.hom.left.surjective _)
  let g : U ⟶ G.X := Over.homMk u (by rw [← Over.w q.hom.hom, ← Category.assoc, hu, Over.w])
  have hg : g ≫ q.hom.hom = f := Over.OverMorphism.ext hu
  apply Cocycle.isTrivial_of_kernelTwist (ξ.refine r) q g _
  · exact local_trivial_of_simplyConnected h _
  · rw [hg]
    exact fun a b => htr a b

end Local

section Global

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}

local notation "U" => Over.mk (algebraBaseMap F (AlgebraicClosure F))

/-- A geometric point of the pullback cover over a completion. -/
def completionCoverPoint (F K : Type) [Field F] [Field K] [Algebra F K] :
    ringTest K (AlgebraicClosure K) ⟶
      (Over.pullback (algebraBaseMap F K)).obj (ringTest F (AlgebraicClosure F)) :=
  let b := algebraBaseMap F K
  let j : AlgebraicClosure F →ₐ[F] AlgebraicClosure K := IsAlgClosed.lift
  let p : (Over.map b).obj (ringTest K (AlgebraicClosure K)) ⟶ ringTest F (AlgebraicClosure K) :=
    Over.homMk (𝟙 _) (by
      change 𝟙 (Spec (CommRingCat.of (AlgebraicClosure K))) ≫ algebraBaseMap F (AlgebraicClosure K) =
        algebraBaseMap K (AlgebraicClosure K) ≫ algebraBaseMap F K
      unfold algebraBaseMap
      rw [Category.id_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
        IsScalarTower.algebraMap_eq F K (AlgebraicClosure K)])
  (Over.mapPullbackAdj b).homEquiv _ _ (p ≫ ringTestMap F j)

theorem locallyTrivial_of_real_cocenter (c : Cocenter F G) (h : HasSimplyConnectedDerivedGroup G)
    (ξ : Cocycle G U) (hr : ξ.RealLocallyTrivial) (hc : (ξ.map c.quotient).LocallyTrivial) :
    ξ.LocallyTrivial := by
  rintro (w | v)
  · by_cases hw : w.IsReal
    · exact hr w hw
    let K := w.Completion
    let e := InfinitePlace.Completion.ringEquivComplexOfIsComplex
      (InfinitePlace.not_isReal_iff_isComplex.mp hw)
    have : IsAlgClosed K := by
      apply IsAlgClosed.of_exists_root
      intro p _ hp
      obtain ⟨x, hx⟩ := IsAlgClosed.exists_eval₂_eq_zero e.toRingHom p
        (ne_of_gt (Polynomial.degree_pos_of_irreducible hp))
      refine ⟨e.symm x, e.injective ?_⟩
      change e.toRingHom (p.eval (e.symm x)) = e.toRingHom 0
      rw [← Polynomial.eval₂_at_apply, map_zero]
      simpa using hx
    let b := algebraBaseMap F K
    let j : AlgebraicClosure F →ₐ[F] K := IsAlgClosed.lift
    let p : (Over.map b).obj (Over.mk (𝟙 (Spec (CommRingCat.of K)))) ⟶ ringTest F K :=
      Over.homMk (𝟙 _) (by simp [ringTest, b, algebraBaseMap])
    let r := (Over.mapPullbackAdj b).homEquiv _ U (p ≫ ringTestMap F j)
    exact (ξ.baseChangePullback b).isTrivial_of_section r
  · let K := Global.FiniteCompletion F v
    let b := algebraBaseMap F K
    let : ValuativeRel K := Global.FiniteCompletion.valuativeRel v
    let : IsNonarchimedeanLocalField K := Global.FiniteCompletion.isNonarchimedeanLocalField v
    let q := (GroupScheme.baseChange b).map c.quotient
    obtain ⟨D, d, hd, hsc⟩ := h
    have hq := c.isQuotient.baseChange b
    have : Surjective q.hom.hom.left := hq.2.1
    have : LocallyOfFinitePresentation q.hom.hom.left := hq.2.2.1
    have hk : GroupScheme.IsSimplyConnected (GroupScheme.kernel q) := GroupScheme.IsSimplyConnected.of_iso
      (hq.kernelIso (hd.isRepresentedBy.baseChange b)).symm
      (isSimplyConnectedFieldExtension F K D hsc)
    apply local_trivial_of_quotient q hk (ξ.baseChangePullback b) (completionCoverPoint F K)
    obtain ⟨f, hf⟩ := hc (.inr v)
    refine ⟨f, fun a l => ?_⟩
    specialize hf a l
    rw [Cocycle.baseChange_map_toFun] at hf
    exact hf

/-- To realize the full order of the dual Hasse kernel it suffices to lift
each cocenter class with trivial localization at the real places. -/
theorem shaOrder_iff_real_cocenter_lift (hG : IsConnectedReductive G)
    (c : Cocenter F G) (h : HasSimplyConnectedDerivedGroup G) :
    HasShaOrder hG ↔ ∀ ξ : Cocycle c.torus.toGrp U, ξ.LocallyTrivial →
      ∃ δ : Cocycle G U, δ.RealLocallyTrivial ∧ ξ.Cohomologous (δ.map c.quotient) := by
  rw [shaOrder_iff_surjective_cocenter hG c h]
  constructor
  · intro hs ξ hξ
    obtain ⟨x, hx⟩ := hs (NumberFieldHasseKernel.mk ξ hξ)
    obtain ⟨⟨δ, hδ⟩, rfl⟩ := Quotient.exists_rep x
    exact ⟨δ, fun w _ => hδ (.inl w), Quotient.exact hx.symm⟩
  · intro hl x
    obtain ⟨⟨ξ, hξ⟩, rfl⟩ := Quotient.exists_rep x
    obtain ⟨δ, hr, he⟩ := hl ξ hξ
    have hδ := locallyTrivial_of_real_cocenter c h δ hr
      (Cocycle.LocallyTrivial.of_cohomologous he hξ)
    exact ⟨NumberFieldHasseKernel.mk δ hδ, Quotient.sound he.symm⟩

end Global

end Langlands.Stabilization.TwistedElliptic

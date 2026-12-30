import Langlands.Stabilization.TwistedElliptic.TransportNormEdge
import Langlands.Stabilization.TwistedElliptic.RationalTransport
import Langlands.Stabilization.TwistedElliptic.EndoscopicCharacterTopology

/-! # Simultaneous norms in the last tori of two resolutions -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped NumberField NumberField.AdeleRing CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Adelic GaloisH1

universe u

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

variable {F : Type u} [Field F] [NumberField F]

private theorem edge_cycle (D : ThreeTori F) (x : Points D.C 𝔸[F]) :
    ∃ p : D.classes.cycles, D.classes.classOf p = D.classEdge x ∧
      p.val = (1, 1, proj D.C (extend D.C.toGrp x)) := by
  let a : D.adelic.cycles := ⟨(1, 1, extend D.C.toGrp x), by
    refine ⟨IsLocallyConstant.one, IsLocallyConstant.one, ?_, ?_, ?_⟩
    · simp
    · simp
    · intro σ
      simp only [Pi.one_apply, map_one, one_mul]
      exact action_extend D.C.toGrp σ x⟩
  refine ⟨D.projection.cycles a, rfl, ?_⟩
  refine Prod.ext ?_ (Prod.ext ?_ rfl)
  · funext a
    exact map_one (proj D.A)
  · funext a
    exact map_one (proj D.B)

namespace TorusResolution.Alignment

variable {G H I J : GroupScheme (Spec (CommRingCat.of F))}
    [Smooth I.X.hom] [IsAffineHom I.X.hom] [Smooth J.X.hom] [IsAffineHom J.X.hom]
    {i : I ⟶ G} {j : J ⟶ H} {R : TorusResolution i} {S : TorusResolution j}
    {e : Geom G → Geom H} {A : R.Alignment S e} {B : A.Correction}
    {φ : R.tori.classes.Transport S.tori.classes}

/-- Simultaneous norm formulas on two adelic points. The permutations
absorb left multiplication on the evaluated point and on the geometric
correction morphisms. -/
def Correction.NormPair (B : A.Correction) (x : Points R.V 𝔸[F])
    (y : Points S.V 𝔸[F]) : Prop :=
  ∃ (K : Type u) (_ : Fintype K) (s : K → Gal F) (z : WidePoints R.V.toGrp),
    extend R.V.toGrp x = (∏ k, action R.V.toGrp (s k) z) ∧
    extend S.V.toGrp y = (∏ k, action S.V.toGrp (s k) (atWide A.c.hom z)) ∧
    ∀ σ, ∃ d : K ≃ K, ∀ k,
      action R.V.toGrp (σ * s k) z = action R.V.toGrp (s (d k)) z ∧
      B.V (σ * s k) = B.V (s (d k)) ∧
      ∀ τ, B.W τ (σ * s k) = B.W τ (s (d k))

theorem Induces.normEdge (hφ : A.Induces B φ) {x : Points R.V 𝔸[F]}
    {y : Points S.V 𝔸[F]} (h : B.NormPair x y) :
    φ.NormEdge (R.tori.classEdge x) (S.tori.classEdge y) := by
  obtain ⟨K, inst, s, z, hx, hy, hd⟩ := h
  obtain ⟨p, hp, hpx⟩ := edge_cycle R.tori x
  obtain ⟨q, hq, hqy⟩ := edge_cycle S.tori y
  refine ⟨K, inst, s, proj R.V z, p, q, hp, hq, ?_, ?_, ?_⟩
  · change p.val = (1, 1, proj R.V (extend R.V.toGrp x)) at hpx
    rw [hx, map_prod] at hpx
    exact hpx
  · change q.val = (1, 1, proj S.V (extend S.V.toGrp y)) at hqy
    rw [hy, map_prod] at hqy
    rw [hφ.2.2.1]
    exact hqy
  · intro σ
    obtain ⟨d, he⟩ := hd σ
    refine ⟨d, fun k => ?_⟩
    obtain ⟨hz, hv, hw⟩ := he k
    constructor
    · rw [hφ.2.2.2.2.1, hφ.2.2.2.2.1, hv, hz]
    · intro τ
      have hτ := congrArg (action R.V.toGrp τ) hz
      have htz : action R.V.toGrp (τ * (σ * s k)) z =
          action R.V.toGrp (τ * s (d k)) z := by
        rw [map_mul (action R.V.toGrp) τ, map_mul (action R.V.toGrp) τ]
        exact hτ
      rw [hφ.2.2.2.2.2, hφ.2.2.2.2.2, hw, htz]

/-- Test both topological properties on any continuous open family of
norm pairs through the identities of the two adelic tori. -/
theorem Induces.continuous_open_of_normPair (hφ : A.Induces B φ)
    {P : Type*} [TopologicalSpace P] (p : P) (f : P → Points R.V 𝔸[F])
    (g : P → Points S.V 𝔸[F]) (hf : f p = 1) (hg : g p = 1)
    (cf : Continuous f) (of' : IsOpenMap f) (cg : Continuous g) (og : IsOpenMap g)
    (h : ∀ t, B.NormPair (f t) (g t)) :
    Continuous (φ.onH0 : R.ClassH0 → S.ClassH0) ∧ IsOpenMap (φ.onH0 : R.ClassH0 → S.ClassH0) :=
  φ.continuous_open_of_normEdge p (R.tori.classEdge ∘ f) (S.tori.classEdge ∘ g)
    (by rw [Function.comp_apply, hf, map_one]) (by rw [Function.comp_apply, hg, map_one])
    (R.tori.continuous_classEdge.comp cf) (R.tori.isOpenMap_classEdge.comp of')
    (S.tori.continuous_classEdge.comp cg) (S.tori.isOpenMap_classEdge.comp og)
    (fun t => hφ.normEdge (h t))

end TorusResolution.Alignment
end Langlands.Stabilization.TwistedElliptic

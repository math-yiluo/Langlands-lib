import Langlands.Stabilization.TwistedElliptic.EndoscopicChange
import Langlands.Stabilization.TwistedElliptic.EndoscopicRestrictionReduction

/-! # Boundary comparison for the ambient edge -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Adelic EndoscopicTorus TorusResolution

universe u

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace CoeffComplex.Transport

variable {Γ : Type u} [Group Γ] [TopologicalSpace Γ] {D E : CoeffComplex Γ}

/-- A comparison of representatives by a total boundary gives equality on `H0`. -/
theorem classOf_eq_of_boundary (φ : D.Transport E) (a : D.cycles) (b : E.cycles)
    (d : LocallyConstant Γ E.A × E.B) (h : E.boundary d * φ.triples a.val = b.val) :
    φ.onH0 (D.classOf a) = E.classOf b := by
  rw [onH0_classOf, eq_comm]
  apply QuotientGroup.eq_iff_div_mem.mpr
  change ∃ v, E.boundary v = b.val / φ.triples a.val
  refine ⟨d, ?_⟩
  rw [← h, mul_div_cancel_right]

end CoeffComplex.Transport

namespace PreIndex

variable {F : Type u} [Field F] [NumberField F] {L : QuasiSplitChart F}
  (A B : PreIndex L)

/-- Project an ambient class into the pre-endoscopic complex. -/
def edge (z : A.T.R.AmbientH0) : A.Space :=
  toPre A.P (A.T.R.ambientToClasses z)

/-- The edge of a two-term ambient cocycle is obtained by projection of both coefficients,
with `v` applied to the last coefficient. -/
def edgeCycle (z : A.T.R.ambient.cycles) : (preClasses A.P).cycles :=
  (A.T.R.tori.classes.inclusion (classMap (A.P.i ≫ A.T.j))
    (classMap_action (A.P.i ≫ A.T.j)) (pre_zero A.P)
    A.T.trivial_classes).cycles
    (A.T.R.tori.projection.cycles (A.T.R.fromAmbient.cycles z))

@[simp] theorem edge_classOf (z : A.T.R.ambient.cycles) :
    A.edge (A.T.R.ambient.classOf z) = (preClasses A.P).classOf (A.edgeCycle z) := rfl

theorem edgeCycle_val (z : A.T.R.ambient.cycles) :
    (A.edgeCycle z).val = (1, fun σ => proj A.T.R.Tsc (z.val.2.1 σ),
      proj A.T.R.V (wideMap A.T.R.v z.val.2.2)) := by
  refine Prod.ext (funext fun _ => rfl) (Prod.ext (funext fun _ => rfl) rfl)

local notation "R₁" => A.T.R
local notation "R₂" => B.T.R
local notation "P₂" => B.P

set_option maxHeartbeats 720000 in
/-- Project the three comparison identities on representatives to the total boundary relation in
adelic classes. The first component is the Galois coboundary of the pre-endoscopic correction. -/
theorem edge_transport_of_cochains {w : A.TorusMap B} {l : A.Lift B w}
    (q : l.Correction) (φ : (preClasses A.P).Transport (preClasses P₂))
    (hφ : l.Induces q φ) (a : (R₁).ambient.cycles) (b : (R₂).ambient.cycles)
    (u : LocallyConstant (Gal F) (WidePoints (P₂).A.toGrp))
    (hc : atWide l.c.hom (wideMap (R₁).v a.val.2.2) = wideMap (R₂).v b.val.2.2)
    (hb : ∀ σ, wideMap ((P₂).i ≫ B.T.j) (u σ) *
        (show WidePoints (R₂).Tsc.toGrp from atWide l.b.hom (a.val.2.1 σ) *
          atWide (q.V σ) (action (R₁).V.toGrp σ (wideMap (R₁).v a.val.2.2))) = b.val.2.1 σ)
    (ha : ∀ σ τ, action (P₂).A.toGrp σ (u τ) * u σ / u (σ * τ) *
        (show WidePoints (P₂).A.toGrp from
          atWide (q.Z σ) (wideMap (R₁).r (action (R₁).Tsc.toGrp σ (a.val.2.1 τ))) *
          atWide (q.W σ τ) (action (R₁).V.toGrp (σ * τ) (wideMap (R₁).v a.val.2.2))) = 1) :
    φ.onH0 (A.edge ((R₁).ambient.classOf a)) = B.edge ((R₂).ambient.classOf b) := by
  rw [edge_classOf, edge_classOf]
  apply φ.classOf_eq_of_boundary _ _ (u.map (proj (P₂).A), 1)
  rw [edgeCycle_val, edgeCycle_val]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · funext p
    rcases p with ⟨σ, τ⟩
    change (proj (P₂).A (action (P₂).A.toGrp σ (u τ)) * proj (P₂).A (u σ) /
      proj (P₂).A (u (σ * τ))) *
        (show Adelic.Classes (P₂).A from φ.a 1 * φ.U σ (proj (R₁).Tsc (a.val.2.1 τ)) *
          φ.W σ τ (proj (R₁).V (wideMap (R₁).v a.val.2.2))) = 1
    have hu : φ.U σ (proj (R₁).Tsc (a.val.2.1 τ)) = proj (P₂).A
        (atWide (q.Z σ) (wideMap (R₁).r (action (R₁).Tsc.toGrp σ (a.val.2.1 τ)))) :=
      hφ.2.2.2.1 σ _
    have hw : φ.W σ τ (proj (R₁).V (wideMap (R₁).v a.val.2.2)) = proj (P₂).A
        (atWide (q.W σ τ) (action (R₁).V.toGrp (σ * τ) (wideMap (R₁).v a.val.2.2))) :=
      hφ.2.2.2.2.2 σ τ _
    rw [map_one, one_mul, hu, hw]
    simpa only [map_one, map_mul, map_div] using congrArg (proj (P₂).A) (ha σ τ)
  · funext σ
    change (preClasses P₂).f (proj (P₂).A (u σ)) *
        (preClasses P₂).β σ 1 / 1 *
      (φ.b (proj (R₁).Tsc (a.val.2.1 σ)) * φ.V σ (proj (R₁).V (wideMap (R₁).v a.val.2.2))) = _
    have h₁ : φ.b (proj (R₁).Tsc (a.val.2.1 σ)) = proj (R₂).Tsc (atWide l.b.hom (a.val.2.1 σ)) :=
      hφ.2.1 _
    have h₂ : φ.V σ (proj (R₁).V (wideMap (R₁).v a.val.2.2)) = proj (R₂).Tsc
        (atWide (q.V σ) (action (R₁).V.toGrp σ (wideMap (R₁).v a.val.2.2))) := hφ.2.2.2.2.1 σ _
    rw [map_one, mul_one, div_one, h₁, h₂]
    change proj (R₂).Tsc (wideMap ((P₂).i ≫ B.T.j) (u σ)) * _ = _
    simpa only [map_mul] using congrArg (proj (R₂).Tsc) (hb σ)
  · change ((preClasses P₂).g 1) * φ.c (proj (R₁).V (wideMap (R₁).v a.val.2.2)) = _
    have h₃ : φ.c (proj (R₁).V (wideMap (R₁).v a.val.2.2)) = proj (R₂).V
        (atWide l.c.hom (wideMap (R₁).v a.val.2.2)) := hφ.2.2.1 _
    exact (congrArg (fun z : (preClasses P₂).C => z * φ.c (proj (R₁).V (wideMap (R₁).v a.val.2.2)))
      (map_one (preClasses P₂).g)).trans ((one_mul _).trans (h₃.trans (congrArg (proj (R₂).V) hc)))

end PreIndex
end Langlands.Stabilization.TwistedElliptic

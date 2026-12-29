import Langlands.Stabilization.TwistedElliptic.AdmissibleTripleInputs
import Langlands.Stabilization.TwistedElliptic.StableGroupGalois

/-! # The marked torus in the comparison of admissible triples -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme GaloisH1

universe u

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

/-- The stable centralizer in the endoscopic group centralizes the given geometric point. -/
theorem EllipticEndoscopy.commute_of_mem_stableGroup {F : Type u} [Field F] [NumberField F]
    {L : QuasiSplitChart F} (A : EllipticEndoscopy L) {p h : Geom A.M.group}
    (hh : h ∈ A.stableGroup p) : Commute h p := by
  let e := (geomEquiv A.M.group).symm
  have hc := (stableCentralizer A.geomReductive (Iso.refl _) (e p)).2.2.2.2.2.2.1
    ((A.mem_stableGroup_iff h p).mp hh)
  change (e h)⁻¹ * e p * rationalPoints.mapEquiv (Iso.refl (overClosure A.M.group)) (e h) =
    e p at hc
  rw [rationalPoints.mapEquiv_apply, rationalPoints.map_apply, Iso.refl_hom, Grp.id_hom_hom,
    Category.comp_id, mul_assoc, inv_mul_eq_iff_eq_mul] at hc
  change h * p = p * h
  apply e.injective
  rw [map_mul, map_mul]
  exact hc.symm

/-- The marked-torus and stable-centralizer facts used in the comparison of admissible triples. -/
theorem AdmissibleTriple.markedTorus : AdmissibleTriple.MarkedTorusStatement.{u} := by
  intro F _ _ L A
  refine ⟨fun n hn => A.exists_incl_of_acts_one (m := n) hn, fun c a => A.incl_mem_stableGroup a c,
    fun _ _ hh => (A.commute_of_mem_stableGroup hh).eq,
    fun σ _ _ hh => A.smul_mem_stableGroup hh σ,
    fun _ p hz => A.stableGroup_central_mul hz p, ?_⟩
  intro c a m hm
  obtain ⟨h, hh, _, r, hr⟩ := A.torus_normalize hm
  exact ⟨h, hh, r, hr⟩

end Langlands.Stabilization.TwistedElliptic

import Langlands.Stabilization.TwistedElliptic.TransporterInputs
import Langlands.Stabilization.TwistedElliptic.AdelicEnlargementReductionProof
import Langlands.Stabilization.TwistedElliptic.AdelicFactors
import Langlands.Stabilization.TwistedElliptic.AdelicPairTori
import Langlands.Stabilization.TwistedElliptic.WideCentralProductCoverTorusProof

/-! # Adelic factorization in a connected enlargement -/

noncomputable section

open AlgebraicGeometry CategoryTheory
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Endoscopy.SimultaneousTransfer

universe u

variable {F : Type u} [Field F] [NumberField F] {L : QuasiSplitChart F}
  {q : Geom L.group} {M : StableModel L q} {R : TorusResolution M.i}

/-- The centre of the original group meets a stable model in the twisted centre. -/
theorem StableModel.center_inf_range (M : StableModel L q) :
    center L.group ⊓ SubgroupFunctor.range M.i = twistedCenter L.twist := by
  refine le_antisymm ?_ (fun U _ hx => ⟨hx.1, M.twistedCenter_le U hx⟩)
  obtain ⟨ZL, zl, _, _, hzl, hr, _, _⟩ :=
    exists_twistedCenter_torus L.quasiSplit.isConnectedReductive L.twist
  have : Mono zl.hom.hom := hzl.mono_overHom
  obtain ⟨hsurj, hflat, hqc⟩ := fieldExtension_fpqc (k := F) (K := AlgebraicClosure F)
  rw [← hr]
  apply SubgroupFunctor.le_range_of_baseChange_le (toAlgebraicClosure F) zl
  rw [hr, SubgroupFunctor.inf_baseChange, ← center_baseChange, SubgroupFunctor.range_baseChange,
    M.geometric, ← twistedCenter_twistClosure]
  exact (Centralizer.center_inf_stable L.reductiveClosure L.twistClosure
    ((geomEquiv L.group).symm q)).le

/-- Forgetting the twist leaves a connected pair with the same covers and tori. -/
def Enlargement.toAdelicPair (P : Enlargement M R) : AdelicPair R where
  H := P.H
  reductive := P.reductive
  Z := P.Z
  torus := P.torus
  j := P.j
  z := P.z
  closedJ := P.closedJ
  closedZ := P.closedZ
  central := P.central
  overlap := P.overlap.trans M.center_inf_range.symm
  flat := P.flat
  surjective := P.surjective
  presentation := P.presentation
  A := P.I
  connected := P.connected
  a := P.i
  closedA := P.closedI
  contains := P.contains
  restrict := P.restrict
  T := P.T
  t := P.t
  maxT := P.maxT
  incl := P.incl
  incl_spec := P.incl_spec
  restrictT := P.restrictT
  S := P.S
  s := P.s
  torusS := P.torusS
  closedS := P.closedS
  intersection := P.intersection
  v := P.v
  quotient := P.quotient
  v_spec := P.v_spec

/-- Specialize the central product decomposition to the two groups of the enlargement. -/
theorem enlargementAdelicFactorization_of_centralProduct
    (hd : WideCentralProductCoverTorusStatement.{u}) :
    EnlargementAdelicFactorizationStatement.{u} := by
  intro F _ _ L q M R P
  refine ⟨P.toAdelicPair.ambient_decomposition hd, fun c => ?_⟩
  exact P.toAdelicPair.stable_decomposition hd P.toAdelicPair.stable_torus_maximal
    (wideMap P.i c) ⟨c, rfl⟩

/-- Both decompositions for a connected enlargement over the geometric adeles. -/
theorem enlargementAdelicFactorization : EnlargementAdelicFactorizationStatement.{u} :=
  enlargementAdelicFactorization_of_centralProduct wideCentralProductCoverTorus

end Langlands.Stabilization.TwistedElliptic

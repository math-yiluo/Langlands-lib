import Langlands.Stabilization.TwistedElliptic.FactorsCycle
import Langlands.Stabilization.TwistedElliptic.RationalFactorTransfer

/-! # The two toral equations of an adelic factorization -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Adelic Global

universe u

variable {F : Type u} [Field F] [NumberField F]

namespace AdelicPair

variable {I G : GroupScheme (Spec (CommRingCat.of F))} [Smooth I.X.hom] [IsAffineHom I.X.hom]
  {i : I ⟶ G} {T : TorusResolution i} (Q : AdelicPair T)

variable {Q} {x : WidePoints Q.H} {C : Q.Factors x}
    {d : Gal F × Gal F → WidePoints T.Ssc.toGrp} {b : Gal F → WidePoints T.Tsc.toGrp}

theorem Factors.Defects.toral (h : C.Defects d b) (σ : Gal F) :
    wideMap Q.s (C.s σ) * action Q.T.toGrp σ C.t = wideMap (T.r ≫ Q.incl) (b σ) * C.t := by
  let : Mono Q.t.hom.hom := Q.maxT.2.1.mono_overHom
  have ht := LiftedCocycle.toral_action (T' := Points Q.T (GeomAdeles F))
    (T := Points T.Tsc (GeomAdeles F)) (tor := C.toral) (w := b)
    (stor := fun σ => wideMap Q.s (C.s σ)) Q.ambient_project Q.map_lift Q.map_tsc
    (wideMap_action Q.ambientCover) (wideMap_action Q.t) (InnerAbCore.wideMap_injective Q.t)
    C.point_eq C.discrepancy_eq C.toral_eq h.2 σ
  rw [ht, mul_assoc, mul_inv_cancel_left]

/-- The coboundary of the stable toral parts in the enlarged ambient torus. -/
theorem Factors.Defects.toral_mul (h : C.Defects d b) (σ τ : Gal F) :
    wideMap Q.s (C.s σ) * action Q.T.toGrp σ (wideMap Q.s (C.s τ)) =
      wideMap (T.r ≫ Q.incl) (wideMap T.f (d (σ, τ))) * wideMap Q.s (C.s (σ * τ)) := by
  let : Mono Q.t.hom.hom := Q.maxT.2.1.mono_overHom
  have ht := LiftedCocycle.toral_mul (S := Points T.Ssc (GeomAdeles F))
    (tor := C.toral) (d := d) Q.stable_project (wideMap_action Q.stableCover)
    C.discrepancy_eq C.toral_mem_range h.1 σ τ
  apply InnerAbCore.wideMap_injective Q.t
  rw [map_mul, map_mul, wideMap_action, ← Q.map_tsc, ← map_s, Q.map_lift,
    ← C.toral_eq, ← C.toral_eq, ← C.toral_eq]
  exact ht

variable {θ : G ≅ G} {L : QuasiSplitChart F} {D : TwistedInnerForm θ L}
    {q : Geom L.group} {M : StableModel L q} {R : TorusResolution M.i} {P : Enlargement M R}
    {φ : T.tori.classes.Transport R.tori.classes} {y : WidePoints P.H}
    {C' : P.Factorization D y} {d' : Gal F × Gal F → WidePoints R.Ssc.toGrp}
    {b' : Gal F → WidePoints R.Tsc.toGrp}

set_option maxHeartbeats 600000 in
/-- It suffices to compare the stable and ambient defects and the quotient
coordinates. The remaining torus equation follows from the source factors. -/
theorem Factors.Transfers.of_defects (h : C.Defects d b)
    (K : φ.ToralExtension (classAction Q.T) (classMap (T.r ≫ Q.incl)) (classMap Q.v))
    (hd : ∀ σ τ, proj R.Ssc (d' (σ, τ)) = φ.a (proj T.Ssc (d (σ, τ))) *
      K.Z σ (proj Q.T (wideMap Q.s (C.s τ))))
    (hb : ∀ σ, proj R.Tsc (b' σ) = φ.b (proj T.Tsc (b σ)) *
      R.tori.classes.f (K.Z σ (proj Q.T C.t)) * φ.V σ (proj T.V (wideMap Q.v C.t)))
    (hv : proj R.V (wideMap P.v C'.t) = φ.c (proj T.V (wideMap Q.v C.t))) :
    C.Transfers d b φ C' d' b' := by
  refine ⟨K, rfl, ?_, hd, hb, hv⟩
  intro σ
  have he := congrArg (proj Q.T) (h.toral σ)
  rw [map_mul, map_mul] at he
  exact he

end AdelicPair

end Langlands.Stabilization.TwistedElliptic

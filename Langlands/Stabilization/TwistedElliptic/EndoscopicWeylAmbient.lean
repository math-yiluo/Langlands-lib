import Langlands.Stabilization.TwistedElliptic.EndoscopicWeylRealization
import Langlands.GroupScheme.Torus.WeylImageFinite

/-! # The ambient Weyl group of the quotient torus -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme GaloisH1 GeometricRoot TorusResolution

universe u

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {F : Type u} [Field F] {L : QuasiSplitChart F}

namespace EndoscopicTorus

variable (T : EndoscopicTorus L)

/-- The maximal torus of the ambient group, base changed to the algebraic closure. -/
abbrev geomT : (geometric T.R.T).toGrp ⟶ overClosure L.group :=
  (GroupScheme.baseChange (toAlgebraicClosure F)).map T.R.t

theorem isTorus : IsTorus T.R.T.toGrp :=
  T.admissible.1.1

theorem isSplitTorus : IsSplitTorus (geometric T.R.T).toGrp :=
  Elliptic.DualRealization.isSplitTorus_algebraicClosure _ T.isTorus

theorem isClosedSubgroup : IsClosedSubgroup T.R.t :=
  T.admissible.1.2.1

variable {T} {x : Geom L.group} {w : T.Target ≃* T.Target}

/-- A point carrying the torus to itself normalizes its geometric points. -/
theorem Carries.normalizes (h : T.Carries T x w) (z : Geom L.group) :
    z ∈ T.incl.range ↔ x * z * x⁻¹ ∈ T.incl.range := by
  constructor
  · rintro ⟨a, rfl⟩
    obtain ⟨b, hb, -⟩ := h.1 a
    exact ⟨b, hb.symm⟩
  · rintro ⟨b, hb⟩
    obtain ⟨c, hc, -⟩ := h.2 b
    refine ⟨c, ?_⟩
    rw [← hc, hb]
    group

theorem Carries.mem_normalizerPoints (h : T.Carries T x w) :
    (geomEquiv L.group).symm x ∈ normalizerPoints T.geomT :=
  WeylPoints.mem_normalizerPoints_of_normalizes T.isSplitTorus T.R.t T.isClosedSubgroup
    h.normalizes

/-- The automorphism of the quotient torus carried by a normalizing point is induced by the
automorphism of the torus through which the point normalizes. -/
theorem Carries.apply_conorm (hT : T.Geometric) (h : T.Carries T x w)
    {σ : geometric T.R.T ≅ geometric T.R.T}
    (hσ : IsNormalizingPoint T.geomT ((geomEquiv L.group).symm x) σ) (a : T.Points) :
    w (T.conorm a) = T.conorm (WeylPoints.torusMulAut σ a) := by
  obtain ⟨b, hb, -, hw⟩ := h.1 a
  have hc := WeylPoints.conj_onPoints_of_isNormalizingPoint T.R.t _ σ hσ a
  rw [MulEquiv.apply_symm_apply] at hc
  have hba : b = WeylPoints.torusMulAut σ a := hT.1 (hb.symm.trans hc)
  rw [hw, hba]

variable (T)

/-- The ambient Weyl group of the quotient torus is finite. -/
theorem weyl_finite (hT : T.Geometric) : Finite T.weyl := by
  have hGb := L.quasiSplit.isConnectedReductive.baseChange_toAlgebraicClosure
  have := hGb.isAffineHom
  have := hGb.smooth
  have hi := T.isClosedSubgroup.baseChange (toAlgebraicClosure F)
  have : IsClosedImmersion T.geomT.hom.hom.left := hi
  have : Finite (weylImage T.geomT) :=
    splitTorusWeylImageFinite _ _ _ T.isSplitTorus _ hi
  let pt : T.weyl → normalizerPoints T.geomT := fun v =>
    ⟨_, (Classical.choose_spec v.2).mem_normalizerPoints⟩
  let f : T.weyl → weylImage T.geomT := fun v => ⟨weylAction T.geomT (pt v), ⟨_, rfl⟩⟩
  refine Finite.of_injective f fun v v' hvv' => ?_
  have h1 : normalizingAut T.geomT (pt v) = normalizingAut T.geomT (pt v') :=
    WeylPoints.characterAut_injective T.isSplitTorus (congrArg Subtype.val hvv')
  apply Subtype.ext
  refine MulEquiv.ext fun c => ?_
  obtain ⟨a, rfl⟩ := hT.2.2.2.2.1 c
  rw [(Classical.choose_spec v.2).apply_conorm hT (isNormalizingPoint_normalizingAut _ (pt v)),
    (Classical.choose_spec v'.2).apply_conorm hT (isNormalizingPoint_normalizingAut _ (pt v')),
    h1]

end EndoscopicTorus

end Langlands.Stabilization.TwistedElliptic

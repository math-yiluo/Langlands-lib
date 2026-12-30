import Langlands.Stabilization.TwistedElliptic.GeometricTorusTransfer
import Langlands.Stabilization.TwistedElliptic.QuasiSplitTorusTransferProof

/-! # Rationalizing the embedding by a strongly regular power -/

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open CategoryTheory.CartesianMonoidalCategory CategoryTheory.MonoidalCategory
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Endoscopy TorusResolution TorusTransfer Langlands.AlgebraicGeometry.PointTopology

universe u

set_option backward.isDefEq.respectTransparency false

namespace TorusTransfer

variable {F : Type u} [Field F] [CharZero F] {H : GroupScheme (Spec (CommRingCat.of F))}
  {T : CommGroupScheme (Spec (CommRingCat.of F))}

local notation "Fbar" => AlgebraicClosure F
local notation "b" => toAlgebraicClosure F

theorem regular_power_of_embedding (hH : IsConnectedReductive H) (hT : IsTorus T.toGrp)
    (j : overClosure T.toGrp ⟶ overClosure H)
    (hj : IsMaximalTorus (T := (CommGroupScheme.baseChange b).obj T) j)
    (m : ℕ) (hm : 0 < m) :
    ∃ s : Geom T.toGrp, (∀ σ : Gal F, σ • s = s) ∧
      ∀ {Z : Over (Spec (CommRingCat.of Fbar))} (c : Z ⟶ (overClosure H).X),
        c * (toUnit Z ≫ (geomEquiv H).symm (atGeom j s ^ m)) =
          (toUnit Z ≫ (geomEquiv H).symm (atGeom j s ^ m)) * c →
        ∃ t : Z ⟶ (overClosure T.toGrp).X, t ≫ j.hom.hom = c := by
  let S := (CommGroupScheme.baseChange b).obj T
  obtain ⟨U, hU, hne, hreg⟩ :=
    algClosedStronglyRegularTorusPoint Fbar _ hH.baseChange_toAlgebraicClosure S j hj
  let f := multiplication S.toGrp (m : ℤ)
  let W := f.hom.hom.left ⁻¹' U
  have hW : IsOpen W := hU.preimage f.hom.hom.left.continuous
  have hWne : W.Nonempty := by
    obtain ⟨u, hu⟩ := hne
    obtain ⟨v, hv⟩ := surjective_multiplication T hT m hm u
    exact ⟨v, show f.hom.hom.left v ∈ U from hv.symm ▸ hu⟩
  have hdense : HasDenseRationalPoints F T.X :=
    IsTorus.hasDenseRationalPoints_of_finiteGaloisSplitting torusFiniteGaloisSplitting hT
  obtain ⟨y, hy, hy'⟩ :=
    (dense_geometricRationalPointHom (K := Fbar) T.toGrp hdense).inter_open_nonempty W hW hWne
  simp only [Set.mem_iUnion, Set.mem_range] at hy'
  obtain ⟨p, a, rfl⟩ := hy'
  let v : rationalPoints S.toGrp := baseChangeSectionHom b T.toGrp p
  have hv : Set.range (v ≫ f.hom.hom).left ⊆ U := by
    have : Subsingleton (Spec (CommRingCat.of Fbar)) :=
      inferInstanceAs (Subsingleton (PrimeSpectrum Fbar))
    rintro _ ⟨a', rfl⟩
    rw [Subsingleton.elim (α := Spec (CommRingCat.of Fbar)) a' a]
    exact hy
  refine ⟨geomEquiv T.toGrp v, fixed_section p, ?_⟩
  intro Z c hc
  apply hreg (v ≫ f.hom.hom) hv c
  have he : (v ≫ f.hom.hom) ≫ j.hom.hom =
      (geomEquiv H).symm (atGeom j (geomEquiv T.toGrp v) ^ m) := by
    simp only [atGeom, map_pow, MulEquiv.symm_apply_apply]
    have hv' : v ≫ f.hom.hom = v ^ m := by
      unfold f
      rw [points_multiplication, zpow_natCast]
    rw [hv']
    exact map_pow (rationalPoints.map j) v m
  rw [he]
  exact hc

end TorusTransfer

theorem geometricTorusTransfer : GeometricTorusTransferStatement.{u} := by
  intro F _ _ H T hH hT j hj u hu
  obtain ⟨N, hN, hrat⟩ := exists_fixed_power hH
  obtain ⟨s, hs, hcent⟩ := regular_power_of_embedding hH.isConnectedReductive hT j hj N hN
  let w := atGeom j s
  have hw (σ : Gal F) : w = u σ * (σ • w) * (u σ)⁻¹ :=
    (congrArg (atGeom j) (hs σ).symm).trans (hu σ s)
  have hstable (σ : Gal F) : ∃ g : Geom H, σ • w = g * w * g⁻¹ := by
    refine ⟨(u σ)⁻¹, ?_⟩
    calc
      _ = (u σ)⁻¹ * (u σ * (σ • w) * (u σ)⁻¹) * ((u σ)⁻¹)⁻¹ := by group
      _ = _ := by rw [← hw σ]
  obtain ⟨x, hx⟩ := hrat w hstable ((CommGroupScheme.baseChange (toAlgebraicClosure F)).obj T)
    j hj (fun c hc => hcent c hc)
  refine ⟨x, ?_⟩
  intro σ
  let c := u σ * (σ • x)⁻¹ * x
  have hwN : w ^ N = u σ * (σ • (w ^ N)) * (u σ)⁻¹ := by
    have he := congrArg (· ^ N) (hw σ)
    rw [conj_pow] at he
    have he' : σ • (w ^ N) = (σ • w) ^ N :=
      map_pow (MulDistribMulAction.toMonoidHom (Geom H) σ) w N
    rwa [he']
  have hc : Commute c (w ^ N) := commute_discrepancy (w ^ N) (u σ) x σ hwN (hx σ)
  obtain ⟨t, ht⟩ := hcent (Z := 𝟙_ (Over (Spec (CommRingCat.of (AlgebraicClosure F)))))
    ((geomEquiv H).symm c) (by
      rw [toUnit_unit, Category.id_comp]
      exact (hc.map (geomEquiv H).symm.toMonoidHom).eq)
  refine ⟨geomEquiv T.toGrp t, ?_⟩
  rw [atGeom, MulEquiv.symm_apply_apply, rationalPoints.map_apply, ht,
    MulEquiv.apply_symm_apply]

end Langlands.Stabilization.TwistedElliptic

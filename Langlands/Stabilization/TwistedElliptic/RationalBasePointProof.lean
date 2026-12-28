import Langlands.Stabilization.TwistedElliptic.RationalGeometricFactors
import Langlands.Stabilization.TwistedElliptic.TransporterClassProof
import Langlands.Stabilization.TwistedElliptic.SpecialSpaceInputs

/-! # The trivial obstruction at a rational prenorm -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj NumberField NumberField.AdeleRing

namespace Langlands.Stabilization.TwistedElliptic
open GroupScheme Adelic
universe u
namespace RationalGeometric

set_option backward.isDefEq.respectTransparency false
variable {F : Type u} [Field F] [NumberField F]
  {G H : GroupScheme (Spec (CommRingCat.of F))} {θ : G ≅ G} {L : QuasiSplitChart F}
  {q : Geom L.group} {M : StableModel L q} {R : TorusResolution M.i}

private theorem map_geom (f : G ⟶ H) {x : WidePoints G} (hx : x ∈ (diagonal G).range) :
    wideMap f x ∈ (diagonal H).range := by
  obtain ⟨r, rfl⟩ := hx
  rw [wideMap_diagonal]
  exact ⟨_, rfl⟩

private theorem act_geom (σ : Gal F) {x : WidePoints G} (hx : x ∈ (diagonal G).range) :
    action G σ x ∈ (diagonal G).range := by
  obtain ⟨r, rfl⟩ := hx
  rw [action_diagonal_smul]
  exact ⟨_, rfl⟩

private theorem conj_geom {π : G ⟶ H} {Z : SubgroupFunctor H}
    (hZ : TransporterConcrete.KernelCentral π Z) {x : Geom H} {a b : WidePoints G}
    (hx : ∃ k : Geom G, x * (k ≫ π.hom.hom)⁻¹ ∈ Z.carrier _)
    (ha : a ∈ (diagonal G).range) (hb : LiftedConjugation π Z (diagonal H x) a b) :
    b ∈ (diagonal G).range := by
  obtain ⟨k, hk⟩ := hx
  have h : diagonal H x * (wideMap π (diagonal G k))⁻¹ ∈ Z.carrier _ := by
    rw [wideMap_diagonal, ← map_inv, ← map_mul]
    exact Z.comp_mem _ hk
  have he := TransporterConcrete.lifted_neutral π Z h
    (TransporterConcrete.lifted_inner π Z (diagonal G k) a)
  rw [inv_mul_cancel_right] at he
  rw [TransporterConcrete.lifted_unique π Z hZ hb he]
  exact mul_mem (mul_mem ⟨k, rfl⟩ ha) (inv_mem ⟨k, rfl⟩)

variable {P : Enlargement M R} {D : TwistedInnerForm θ L} {x : WidePoints P.H}

private theorem ambient_conj_geom {h : WidePoints P.H} {a b : WidePoints R.CG}
    (hh : h ∈ (diagonal P.H).range) (ha : a ∈ (diagonal R.CG).range)
    (hb : LiftedConjugation P.ambientCover (center P.H) h a b) : b ∈ (diagonal R.CG).range := by
  obtain ⟨g, rfl⟩ := hh
  exact conj_geom (fun W => (enlargementCoverKernel P W).2.1)
    (geometric_lift (P.local_ambient_lift g)) ha hb

private theorem stable_defect (A : P.Factorization D x)
    (hk : ∀ σ, A.k σ ∈ (diagonal R.CI).range) (hs : ∀ σ, A.s σ ∈ (diagonal P.S.toGrp).range)
    {d : Gal F × Gal F → WidePoints R.Ssc.toGrp} (hd : A.StableEquation d)
    (στ : Gal F × Gal F) : d στ ∈ (diagonal R.Ssc.toGrp).range := by
  obtain ⟨σ, τ⟩ := στ
  obtain ⟨y, hy, he⟩ := hd σ τ
  have hy' : y ∈ (diagonal R.CI).range := by
    obtain ⟨s, h⟩ := hs σ
    rw [← h, wideMap_diagonal] at hy
    exact conj_geom (fun W => (enlargementCoverKernel P W).1)
      (geometric_lift (P.local_stable_lift (TransporterConcrete.stableTorus_mem P s)))
      (act_geom σ (hk τ)) hy
  apply diagonal_of_map (f := R.s) R.maxSsc.2.1
  exact (mul_mem_cancel_left (mul_mem (hk σ) hy')).mp (he.symm ▸ hk (σ * τ))

private theorem ambient_defect (A : P.Factorization D x)
    (hX : A.X ∈ (diagonal R.CG).range) (ht : A.t ∈ (diagonal P.T.toGrp).range)
    (hk : ∀ σ, A.k σ ∈ (diagonal R.CI).range) (hs : ∀ σ, A.s σ ∈ (diagonal P.S.toGrp).range)
    {w : Gal F → WidePoints R.Tsc.toGrp} (hw : A.AmbientEquation w)
    (σ : Gal F) : w σ ∈ (diagonal R.Tsc.toGrp).range := by
  obtain ⟨y, v, hy, hv, he⟩ := hw σ
  have hd (a : Geom L.group) : P.constantPoint a ∈ (diagonal P.H).range :=
    map_geom P.j ⟨a, rfl⟩
  have hr : A.residual σ ∈ (diagonal P.H).range :=
    mul_mem (mul_mem (hd _) (map_geom P.stableTorus (hs σ))) (inv_mem (hd _))
  have hy' := ambient_conj_geom (P := P) (map_geom P.t ht) ⟨_, rfl⟩ hy
  have hv' := ambient_conj_geom (P := P) hr (act_geom σ hX) hv
  apply diagonal_of_map (f := R.tsc) R.maxTsc.2.1
  apply (mul_mem_cancel_left (mul_mem (map_geom R.lift (hk σ)) hv')).mp
  rw [← he]
  exact mul_mem hX hy'

/-- On geometric factors both defect equations reduce to the identity
in the corresponding adelic class groups. -/
private theorem trivial (A : P.Factorization D x) (hq : D.IsSpecialPoint q)
    {δ : Lie.AffinePoints G 𝔸[F]} (hx : P.IsTransporter D δ x)
    (hX : A.X ∈ (diagonal R.CG).range) (ht : A.t ∈ (diagonal P.T.toGrp).range)
    (hk : ∀ σ, A.k σ ∈ (diagonal R.CI).range) (hs : ∀ σ, A.s σ ∈ (diagonal P.S.toGrp).range) :
    A.Represents 1 := by
  obtain ⟨_, c, hc⟩ := transporterClassStatement D P δ x hq hx
  obtain ⟨d, w, hd, hw, hds, hwa, hcy, -⟩ := ((hc A).1 c).mpr rfl
  refine ⟨d, w, hd, hw, hds, hwa, hcy, ?_⟩
  have hone : (⟨A.triple d w, hcy⟩ : R.tori.classes.cycles) = 1 := by
    apply Subtype.ext
    refine Prod.ext (funext fun p => ?_) (Prod.ext (funext fun σ => ?_) ?_)
    · exact TransporterConcrete.proj_diagonal R.Ssc _ (stable_defect A hk hs hds p)
    · exact TransporterConcrete.proj_diagonal R.Tsc _ (ambient_defect A hX ht hk hs hwa σ)
    · exact TransporterConcrete.proj_diagonal_C R _ (map_geom P.v ht)
  rw [hone, map_one]

variable (P D)

theorem discrepancy (w : Geom L.group) (σ : Gal F) :
    P.discrepancy D (P.constantPoint w) σ = P.constantPoint (D.translatedCochain w σ) := by
  simp only [Enlargement.discrepancy, Enlargement.constantPoint, MonoidHom.comp_apply,
    TwistedInnerForm.translatedCochain, action_wideMap, action_diagonal_smul, map_mul, map_inv]

theorem transporter {p : rationalPoints G} {w : Geom L.group}
    (hw : D.translate w (geometricPoint p) = q)
    {b c : Gal F → Geom L.group} (hb : IsLocallyConstant b) (hc : IsLocallyConstant c)
    (hbJ : ∀ σ, b σ ∈ L.centerJ q) (hcI : ∀ σ, c σ ∈ L.I q)
    (hbc : ∀ σ, D.translatedCochain w σ = b σ * c σ) :
    P.IsTransporter D (adelicPoint p) (P.constantPoint w) := by
  classical
  constructor
  · have he : q = w * D.phi (geometricPoint p) * (L.group.affinePointsTarget L.twist.hom _ w)⁻¹ := by
      rw [← hw]
      change w⁻¹⁻¹ * D.phi _ * geomAut L.twist w⁻¹ = _
      rw [inv_inv, map_inv, InnerFormTransport.geomAut_apply]
    change wideMap P.j (diagonal _ w) * _ *
      (wideMap P.twist.hom (wideMap P.j (diagonal _ w)))⁻¹ = _
    rw [P.wideMap_twist_j, D.phiAdelic_adelicPoint, congrArg (diagonal L.group) he]
    simp only [wideMap_diagonal, map_mul, map_inv]
  · have key : ∀ g : Geom L.group, ∃ y : WidePoints P.I, g ∈ L.I q → wideMap P.i y = P.constantPoint g := by
      intro g
      by_cases hg : g ∈ L.I q
      · obtain ⟨y, hy⟩ := P.exists_widePoint_of_mem_I hg
        exact ⟨y, fun _ => hy⟩
      · exact ⟨1, fun h => absurd h hg⟩
    choose y hy using key
    refine ⟨b, fun σ => y (c σ), hb, hc.comp y, hbJ, fun σ => ?_⟩
    rw [discrepancy, hbc, map_mul, hy _ (hcI σ)]
    rfl

end RationalGeometric

open RationalGeometric

/-- A rational prenorm gives a diagonal transporter of trivial class. -/
theorem rationalBasePoint : RationalBasePointStatement.{u} := by
  classical
  intro F _ _ G θ L D q M R P hq p w _ hw hA
  obtain ⟨A, rfl, hsp, ha⟩ := hA
  obtain ⟨b, c, hb, hc, hbJ, hcI, hbc⟩ := A.exists_centre_factor hsp
    (L.stable_le_J_of_pair _ A.quasiSemisimple) (L.centerJ_of_commute_I _ A.quasiSemisimple)
  have hbc' : ∀ σ, D.translatedCochain w σ = b σ * c σ := fun σ => (congrFun ha σ).trans (hbc σ)
  have hx := transporter P D hw hb hc hbJ hcI hbc'
  refine ⟨hx, ?_⟩
  choose U z hz hU using geometricCoverFactorization R
  obtain ⟨X, t, hX⟩ := ambient_factor P w
  have key : ∀ g : Geom L.group, ∃ (k : Geom R.CI) (s : Geom P.S.toGrp), g ∈ L.I A.point →
      P.constantPoint g = wideMap P.stableCover (diagonal R.CI k) *
        wideMap P.stableTorus (diagonal P.S.toGrp s) := by
    intro g
    by_cases hg : g ∈ L.I A.point
    · obtain ⟨k, s, e⟩ := stable_factor P hg
      exact ⟨k, s, fun _ => e⟩
    · exact ⟨1, 1, fun h => absurd h hg⟩
  choose k s hks using key
  let B : P.Factorization D (P.constantPoint w) := {
    U := fun σ => U (D.u σ)
    z := fun σ => z (D.u σ)
    U_cont := D.u_cont.comp U
    z_cont := D.u_cont.comp z
    central := fun σ => hz (D.u σ)
    twist_eq := fun σ => hU (D.u σ)
    X := diagonal R.CG X
    t := diagonal P.T.toGrp t
    point_eq := hX
    b := b
    k := fun σ => diagonal R.CI (k (c σ))
    s := fun σ => diagonal P.S.toGrp (s (c σ))
    b_cont := hb
    k_cont := hc.comp (fun g => diagonal R.CI (k g))
    s_cont := hc.comp (fun g => diagonal P.S.toGrp (s g))
    centerJ := hbJ
    discrepancy_eq := fun σ => by
      rw [discrepancy, hbc', map_mul, hks _ (hcI σ), ← mul_assoc] }
  exact ⟨B, RationalGeometric.trivial B hq hx ⟨X, rfl⟩ ⟨t, rfl⟩
    (fun σ => ⟨k (c σ), rfl⟩) (fun σ => ⟨s (c σ), rfl⟩)⟩

end Langlands.Stabilization.TwistedElliptic

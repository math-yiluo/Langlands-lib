import Langlands.Stabilization.TwistedElliptic.EndoscopicWeylInclusion
import Langlands.GroupScheme.Absolute.WeylBorelSimplyTransitiveProof
import Langlands.GroupScheme.Absolute.RegularCocharacterBorelProof
import Langlands.GroupScheme.Absolute.WeylRegularCentralizer
import Langlands.GroupScheme.Absolute.BorelDynamicConjugacy
import Langlands.GroupScheme.SchemeActionRationalPoints
import Langlands.GroupScheme.RepresentedSubgroup
import Langlands.GroupScheme.Torus.SplitReductiveProof
import Langlands.GroupScheme.Torus.MaximalBaseChangeProof

/-! # Faithfulness of the twist-fixed Weyl action on the quotient torus -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme GaloisH1 GeometricRoot TorusResolution

universe u

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace WeylFolding

variable {k : Type u} [Field k] {T : CommGroupScheme (Spec (CommRingCat.of k))}

/-- Composing the cocharacter with an automorphism moves the automorphism to the character. -/
theorem latticePairing_comp (τ : T ≅ T) (χ : characterLattice T) (ν : cocharacterLattice T) :
    latticePairing T χ (ν ≫ τ.hom) = latticePairing T (τ.hom ≫ χ) ν := by
  rw [latticePairing_apply, latticePairing_apply, Category.assoc]

/-- An automorphism commuting with `Θ` commutes with the iterates of `Θ` on characters. -/
theorem comp_iterate_comm (Θ τ : T ≅ T) (h : τ.hom ≫ Θ.hom = Θ.hom ≫ τ.hom) (n : ℕ)
    (χ : characterLattice T) :
    τ.hom ≫ (fun x : characterLattice T => Θ.inv ≫ x)^[n] χ =
      (fun x : characterLattice T => Θ.inv ≫ x)^[n] (τ.hom ≫ χ) := by
  have h' : τ.hom ≫ Θ.inv = Θ.inv ≫ τ.hom := by
    rw [Iso.eq_inv_comp, ← Category.assoc, ← h, Category.assoc, Iso.hom_inv_id,
      Category.comp_id]
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [Function.iterate_succ_apply']
    rw [← ih, ← Category.assoc, h', Category.assoc]

/-- If `Θ` preserves a set of characters and the positivity of their pairings with `ν`, so do
its iterates. -/
theorem iterate_mem_and_pos_iff (R : Set (characterLattice T)) (Θ : T ≅ T)
    (ν : cocharacterLattice T) (hR : ∀ β ∈ R, Θ.inv ≫ β ∈ R)
    (hθ : ∀ β ∈ R, (0 < latticePairing T (Θ.inv ≫ β) ν ↔ 0 < latticePairing T β ν))
    {β : characterLattice T} (hβ : β ∈ R) (n : ℕ) :
    (fun x : characterLattice T => Θ.inv ≫ x)^[n] β ∈ R ∧
      (0 < latticePairing T ((fun x : characterLattice T => Θ.inv ≫ x)^[n] β) ν ↔
        0 < latticePairing T β ν) := by
  induction n with
  | zero => exact ⟨hβ, Iff.rfl⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact ⟨hR _ ih.1, (hθ _ ih.1).trans ih.2⟩

/-- Let `Θ` preserve a set `R` of characters and the positivity of their pairings with `ν`. An
automorphism `τ` commuting with `Θ`, preserving `R` and fixing a `Θ`-orbit sum of a character
`α ∈ R` with `⟨α, ν⟩ > 0` keeps `α` positive: otherwise every summand of the transported orbit
sum would pair nonpositively with `ν`. -/
theorem pos_of_comp_orbitSum (R : Set (characterLattice T)) (Θ τ : T ≅ T)
    (ν : cocharacterLattice T) (hR : ∀ β ∈ R, Θ.inv ≫ β ∈ R)
    (hθ : ∀ β ∈ R, (0 < latticePairing T (Θ.inv ≫ β) ν ↔ 0 < latticePairing T β ν))
    (hτθ : τ.hom ≫ Θ.hom = Θ.hom ≫ τ.hom) {α : characterLattice T} (hα : α ∈ R)
    (hτα : τ.hom ≫ α ∈ R) {p : ℕ} (hp : 0 < p)
    (hsum : τ.hom ≫ ∑ i ∈ Finset.range p, (fun x : characterLattice T => Θ.inv ≫ x)^[i] α =
      ∑ i ∈ Finset.range p, (fun x : characterLattice T => Θ.inv ≫ x)^[i] α)
    (hpos : 0 < latticePairing T α ν) : 0 < latticePairing T (τ.hom ≫ α) ν := by
  by_contra hneg
  have h1 : 0 < latticePairing T
      (∑ i ∈ Finset.range p, (fun x : characterLattice T => Θ.inv ≫ x)^[i] α) ν := by
    rw [map_sum, LinearMap.sum_apply]
    exact Finset.sum_pos (fun i _ => (iterate_mem_and_pos_iff R Θ ν hR hθ hα i).2.mpr hpos)
      ⟨0, Finset.mem_range.mpr hp⟩
  have h2 : latticePairing T
      (∑ i ∈ Finset.range p, (fun x : characterLattice T => Θ.inv ≫ x)^[i] α) ν ≤ 0 := by
    rw [← hsum, Preadditive.comp_sum, map_sum, LinearMap.sum_apply]
    refine Finset.sum_nonpos fun i _ => ?_
    rw [comp_iterate_comm Θ τ hτθ]
    exact not_lt.mp fun h => hneg ((iterate_mem_and_pos_iff R Θ ν hR hθ hτα i).2.mp h)
  exact absurd h1 (not_lt.mpr h2)

end WeylFolding

namespace WeylPoints

variable {F : Type u} [Field F]

/-- Homomorphisms between base-changed split tori are determined by their values on geometric
points. -/
theorem hom_ext_atGeom {S U : CommGroupScheme (Spec (CommRingCat.of F))}
    (hS : IsSplitTorus (geometric S).toGrp) (hU : IsSplitTorus (geometric U).toGrp)
    {f g : geometric S ⟶ geometric U}
    (h : ∀ a : Geom S.toGrp,
      atGeom (CommGroupScheme.groupHom f) a = atGeom (CommGroupScheme.groupHom g) a) :
    f = g := by
  have : Smooth (geometric S).toGrp.X.hom := hS.smooth
  have : IsReduced (geometric S).toGrp.X.left :=
    AlgebraicGeometry.SmoothReducedProof.isReduced_of_smooth_over_field (AlgebraicClosure F) _
      (geometric S).toGrp.X.hom
  have : IsAffineHom (geometric U).toGrp.X.hom := hU.isAffineHom
  have hfg : (CommGroupScheme.groupHom f).hom.hom = (CommGroupScheme.groupHom g).hom.hom := by
    apply hom_ext_rationalPoints
    intro z
    have hz := h (geomEquiv S.toGrp z)
    unfold atGeom at hz
    rw [MulEquiv.symm_apply_apply] at hz
    have hz' := (geomEquiv U.toGrp).injective hz
    rwa [rationalPoints.map_apply, rationalPoints.map_apply] at hz'
  exact CommGroupScheme.hom_ext_points fun _ x => by rw [hfg]

end WeylPoints

variable {F : Type u} [Field F] {L : QuasiSplitChart F}

namespace EndoscopicTorus

variable {T : EndoscopicTorus L} {x : Geom L.group}

theorem isSplitTorus_coinv : IsSplitTorus (geometric T.coinv).toGrp :=
  Elliptic.DualRealization.isSplitTorus_algebraicClosure _ T.torusCoinv

theorem isMaximalTorus_geomT : IsMaximalTorus T.geomT := by
  have hG := L.quasiSplit.isConnectedReductive
  have := hG.isAffineHom
  have := hG.smooth
  exact (maximalTorusBaseChange F (AlgebraicClosure F) L.group T.R.T T.R.t T.admissible.1.1
    T.admissible.1.2.1).mp T.admissible.1

/-- The automorphism of the torus through which a point carrying the torus to itself with
trivial action normalizes it commutes with the twist. -/
theorem Carries.comm_twist (hT : T.Geometric) (h : T.Carries T x (.refl _))
    {σ : geometric T.R.T ≅ geometric T.R.T}
    (hσ : IsNormalizingPoint T.geomT ((geomEquiv L.group).symm x) σ) :
    σ.hom ≫ T.geomTwist.hom = T.geomTwist.hom ≫ σ.hom := by
  apply WeylPoints.hom_ext_atGeom T.isSplitTorus T.isSplitTorus
  intro a
  obtain ⟨b, hb, hb', -⟩ := h.1 a
  have hc := WeylPoints.conj_onPoints_of_isNormalizingPoint T.R.t _ σ hσ a
  have hc' := WeylPoints.conj_onPoints_of_isNormalizingPoint T.R.t _ σ hσ (T.twist a)
  rw [MulEquiv.apply_symm_apply] at hc hc'
  have e1 : b = WeylPoints.torusMulAut σ a := hT.1 (hb.symm.trans hc)
  have e2 : T.twist b = WeylPoints.torusMulAut σ (T.twist a) := hT.1 (hb'.symm.trans hc')
  rw [e1] at e2
  rw [GeometricRoot.atGeom_comp, GeometricRoot.atGeom_comp]
  exact e2

/-- The same automorphism is compatible with the norm to the quotient torus. -/
theorem Carries.comp_norm (hT : T.Geometric) (h : T.Carries T x (.refl _))
    {σ : geometric T.R.T ≅ geometric T.R.T}
    (hσ : IsNormalizingPoint T.geomT ((geomEquiv L.group).symm x) σ) :
    σ.hom ≫ geomTorusMap T.norm = geomTorusMap T.norm := by
  apply WeylPoints.hom_ext_atGeom T.isSplitTorus isSplitTorus_coinv
  intro a
  have e : onPoints T.norm a = onPoints T.norm (atGeom (CommGroupScheme.groupHom σ.hom) a) :=
    h.apply_conorm hT hσ a
  rw [WeylPoints.onPoints_eq_atGeom, WeylPoints.onPoints_eq_atGeom] at e
  change atGeom (CommGroupScheme.groupHom σ.hom ≫ CommGroupScheme.groupHom
    (geomTorusMap T.norm)) a = _
  rw [WeylPoints.atGeom_comp']
  exact e.symm

section Roots

variable [IsAffineHom (overClosure L.group).X.hom]

theorem twist_mem_roots {β : Ch T.R.T} (hβ : β ∈ roots T.geomT) :
    T.geomTwist.inv ≫ β ∈ roots T.geomT :=
  (roots_mem_of_transport_iff T.geomTwist L.twistClosure T.geomT_comp_geomTwist β).mpr hβ

theorem twist_hom_mem_roots {β : Ch T.R.T} (hβ : β ∈ roots T.geomT) :
    T.geomTwist.hom ≫ β ∈ roots T.geomT :=
  (roots_mem_of_transport_iff T.geomTwist L.twistClosure T.geomT_comp_geomTwist _).mp
    (by rw [characterLattice.congr_apply, Iso.inv_hom_id_assoc]; exact hβ)

/-- Every root of the geometric torus is the root of some `Root`. -/
theorem exists_root_of_mem_roots (hO : T.OrbitProperties) {α : Ch T.R.T}
    (hα : α ∈ roots T.geomT) : ∃ a : T.Root, a.α = α := by
  have hGb := L.quasiSplit.isConnectedReductive.baseChange_toAlgebraicClosure
  obtain ⟨J, hJ, P, hP, -⟩ := rootDatumExistence (AlgebraicClosure F) _ hGb (geometric T.R.T)
    T.isSplitTorus T.geomT isMaximalTorus_geomT
  obtain ⟨c, rfl⟩ := (Set.ext_iff.mp hP.2.1 α).mpr hα
  obtain ⟨a, ha, -⟩ := hO.1 (P.root c, P.coroot c) ⟨J, hJ, P, hP, c, rfl⟩
  exact ⟨a, congrArg Prod.fst ha⟩

omit [IsAffineHom (overClosure L.group).X.hom] in
/-- An automorphism of the torus compatible with the norm fixes every orbit sum of roots. -/
theorem Root.comp_rootSum (hO : T.OrbitProperties) (a : T.Root)
    {τ : geometric T.R.T ≅ geometric T.R.T}
    (hτ : τ.hom ≫ geomTorusMap T.norm = geomTorusMap T.norm) :
    τ.hom ≫ a.rootSum = a.rootSum := by
  obtain ⟨p, hp, -⟩ := (hO.2.1 a).2.2
  rw [← hp.1, ← Category.assoc, hτ]

/-- If the twist preserves the positivity of roots on `ν`, an automorphism of the torus
commuting with the twist, compatible with the norm and preserving the roots keeps positive
roots positive. -/
theorem pos_comp_of_pos (hO : T.OrbitProperties) {ν : cocharacterLattice (geometric T.R.T)}
    (hθ : ∀ β ∈ roots T.geomT,
      (0 < latticePairing (geometric T.R.T) (T.geomTwist.inv ≫ β) ν ↔
        0 < latticePairing (geometric T.R.T) β ν))
    {τ : geometric T.R.T ≅ geometric T.R.T}
    (hτθ : τ.hom ≫ T.geomTwist.hom = T.geomTwist.hom ≫ τ.hom)
    (hτN : τ.hom ≫ geomTorusMap T.norm = geomTorusMap T.norm)
    (hτR : ∀ β ∈ roots T.geomT, τ.hom ≫ β ∈ roots T.geomT)
    {α : Ch T.R.T} (hα : α ∈ roots T.geomT)
    (hpos : 0 < latticePairing (geometric T.R.T) α ν) :
    0 < latticePairing (geometric T.R.T) (τ.hom ≫ α) ν := by
  obtain ⟨a, rfl⟩ := exists_root_of_mem_roots hO hα
  exact WeylFolding.pos_of_comp_orbitSum (roots T.geomT) T.geomTwist τ ν
    (fun β hβ => twist_mem_roots hβ) hθ hτθ hα (hτR _ hα) (hO.2.1 a).1
    (Root.comp_rootSum hO a hτN) hpos

variable (T) in
/-- The Borel subgroup of the geometric pair preserved by the twist, described by a regular
cocharacter on whose positive roots the twist acts. -/
theorem exists_borel :
    ∃ (B : GroupScheme (Spec (CommRingCat.of (AlgebraicClosure F))))
      (b : B ⟶ overClosure L.group) (ν : cocharacterLattice (geometric T.R.T)),
      IsBorelSubgroup b ∧ SubgroupFunctor.range T.geomT ≤ SubgroupFunctor.range b ∧
      IsRegularCocharacter T.geomT ν ∧ Mono b.hom.hom ∧
      SubgroupFunctor.range b = Dynamic.parabolic (CommGroupScheme.groupHom ν ≫ T.geomT) ∧
      ∀ β ∈ roots T.geomT,
        (0 < latticePairing (geometric T.R.T) (T.geomTwist.inv ≫ β) ν ↔
          0 < latticePairing (geometric T.R.T) β ν) := by
  have hGb := L.quasiSplit.isConnectedReductive.baseChange_toAlgebraicClosure
  have hi := T.isClosedSubgroup.baseChange (toAlgebraicClosure F)
  obtain ⟨P', hP'⟩ := T.admissible.2
  obtain ⟨hB, htmax, f, hf⟩ := P'.pair
  have hr : (SubgroupFunctor.range T.geomT).IsRepresentedBy T.geomT := ⟨hi.mono_overHom, rfl⟩
  have hr₂ : (SubgroupFunctor.range T.geomT).IsRepresentedBy P'.t :=
    ⟨htmax.2.1.mono_overHom, hP'.symm⟩
  have hf0 : ((hr.isoOfIsRepresentedBy hr₂).hom ≫ f) ≫ P'.b = T.geomT := by
    rw [Category.assoc, hf, SubgroupFunctor.IsRepresentedBy.isoOfIsRepresentedBy_hom_comp]
  obtain ⟨ν, hν, hrep⟩ := (regularCocharacterBorel _ _ hGb _ T.geomT T.isSplitTorus
    isMaximalTorus_geomT).2.2 _ P'.b _ hB hf0
  have hle : SubgroupFunctor.range T.geomT ≤ SubgroupFunctor.range P'.b := by
    rw [← hf0]
    intro X z hz
    obtain ⟨p, rfl⟩ := SubgroupFunctor.mem_range.mp hz
    exact SubgroupFunctor.mem_range.mpr ⟨p ≫ ((hr.isoOfIsRepresentedBy hr₂).hom ≫ f).hom.hom,
      by simp only [Grp.comp_hom_hom, Category.assoc]⟩
  have hact : (L.actionAt 1).hom = L.twistClosure.hom := by
    rw [QuasiSplitChart.actionAt, Endoscopy.SimultaneousTransfer.adjointAt, map_one,
      Iso.trans_hom, innerIso_one_hom, Category.comp_id]
  have := hrep.1
  have hpar : Dynamic.parabolic (CommGroupScheme.groupHom (ν ≫ T.geomTwist.hom) ≫ T.geomT) =
      Dynamic.parabolic (CommGroupScheme.groupHom ν ≫ T.geomT) := by
    have h1 := range_comp_iso_eq_parabolic hrep.2 L.twistClosure
    rw [Category.assoc, T.geomT_comp_geomTwist, ← hact, P'.preservesBorel, hrep.2] at h1
    have e : CommGroupScheme.groupHom (ν ≫ T.geomTwist.hom) ≫ T.geomT =
        CommGroupScheme.groupHom ν ≫ CommGroupScheme.groupHom T.geomTwist.hom ≫ T.geomT := by
      rw [← Category.assoc]
      rfl
    rw [e]
    exact h1.symm
  have hreg : IsRegularCocharacter T.geomT (ν ≫ T.geomTwist.hom) := fun α hα => by
    rw [WeylFolding.latticePairing_comp]
    exact hν _ (twist_hom_mem_roots hα)
  have hsign := ((regularCocharacterBorel _ _ hGb _ T.geomT T.isSplitTorus
    isMaximalTorus_geomT).2.1 _ _ hreg hν).mp hpar
  refine ⟨P'.borel, P'.b, ν, hB, hle, hν, hrep.1, hrep.2, fun β hβ => ?_⟩
  have h := hsign _ (twist_mem_roots hβ)
  rw [WeylFolding.latticePairing_comp, Iso.hom_inv_id_assoc] at h
  exact h.symm

/-- Conjugation by a point carrying the torus to itself with trivial action on the quotient
torus fixes the twist-stable Borel subgroup. -/
theorem Carries.innerIso_range_eq (hT : T.Geometric) (hO : T.OrbitProperties)
    (h : T.Carries T x (.refl _)) {B : GroupScheme (Spec (CommRingCat.of (AlgebraicClosure F)))}
    {b : B ⟶ overClosure L.group} {ν : cocharacterLattice (geometric T.R.T)}
    (hν : IsRegularCocharacter T.geomT ν) (hmono : Mono b.hom.hom)
    (hrep : SubgroupFunctor.range b = Dynamic.parabolic (CommGroupScheme.groupHom ν ≫ T.geomT))
    (hθ : ∀ β ∈ roots T.geomT,
      (0 < latticePairing (geometric T.R.T) (T.geomTwist.inv ≫ β) ν ↔
        0 < latticePairing (geometric T.R.T) β ν))
    {σ : geometric T.R.T ≅ geometric T.R.T}
    (hσ : IsNormalizingPoint T.geomT ((geomEquiv L.group).symm x) σ)
    (hR : ∀ β, σ.inv ≫ β ∈ roots T.geomT ↔ β ∈ roots T.geomT) :
    SubgroupFunctor.range
        (b ≫ ((overClosure L.group).innerIso ((geomEquiv L.group).symm x)).hom) =
      SubgroupFunctor.range b := by
  have hGb := L.quasiSplit.isConnectedReductive.baseChange_toAlgebraicClosure
  have hθ1 := h.comm_twist hT hσ
  have hN1 := h.comp_norm hT hσ
  have hθ2 : σ.symm.hom ≫ T.geomTwist.hom = T.geomTwist.hom ≫ σ.symm.hom := by
    rw [Iso.symm_hom, Iso.inv_comp_eq, ← Category.assoc, hθ1, Category.assoc, Iso.hom_inv_id,
      Category.comp_id]
  have hN2 : σ.symm.hom ≫ geomTorusMap T.norm = geomTorusMap T.norm := by
    rw [Iso.symm_hom, Iso.inv_comp_eq, hN1]
  have hR1 : ∀ β ∈ roots T.geomT, σ.hom ≫ β ∈ roots T.geomT := fun β hβ =>
    (hR _).mp (by rw [Iso.inv_hom_id_assoc]; exact hβ)
  have hR2 : ∀ β ∈ roots T.geomT, σ.symm.hom ≫ β ∈ roots T.geomT := fun β hβ => (hR β).mpr hβ
  have hreg : IsRegularCocharacter T.geomT (ν ≫ σ.hom) := fun α hα => by
    rw [WeylFolding.latticePairing_comp]
    exact hν _ (hR1 _ hα)
  have := hmono
  rw [range_comp_iso_eq_parabolic hrep, hrep, Category.assoc, hσ, ← Category.assoc]
  change Dynamic.parabolic (CommGroupScheme.groupHom (ν ≫ σ.hom) ≫ T.geomT) = _
  refine ((regularCocharacterBorel _ _ hGb _ T.geomT T.isSplitTorus
    isMaximalTorus_geomT).2.1 _ _ hreg hν).mpr fun α hα => ?_
  rw [WeylFolding.latticePairing_comp]
  refine ⟨fun hp => ?_, pos_comp_of_pos hO hθ hθ1 hN1 hR1 hα⟩
  have h2 := pos_comp_of_pos hO hθ hθ2 hN2 hR2 (hR1 _ hα) hp
  rwa [Iso.symm_hom, Iso.inv_hom_id_assoc] at h2

theorem inv_comp_mem_roots_iff [Mono T.geomT.hom.hom.left] {n : rationalPoints (overClosure L.group)}
    (hn : n ∈ normalizerPoints T.geomT) {σ : geometric T.R.T ≅ geometric T.R.T}
    (hσ : IsNormalizingPoint T.geomT n σ) (β : Ch T.R.T) :
    σ.inv ≫ β ∈ roots T.geomT ↔ β ∈ roots T.geomT := by
  have e : weylAction T.geomT ⟨n, hn⟩ β = σ.inv ≫ β :=
    weylAction_eq T.geomT (n := ⟨n, hn⟩) hσ β
  rw [← e]
  exact weylAction_mem_roots_iff _ β

end Roots

/-- A point carrying the torus to itself with trivial action on the quotient torus centralizes
the geometric torus. -/
theorem Carries.mem_centralizerPoints (hT : T.Geometric) (hO : T.OrbitProperties)
    (h : T.Carries T x (.refl _)) :
    (geomEquiv L.group).symm x ∈ centralizerPoints T.geomT := by
  have hGb := L.quasiSplit.isConnectedReductive.baseChange_toAlgebraicClosure
  let := hGb.isAffineHom
  let := hGb.smooth
  let := hGb.connectedSpace
  have hi := T.isClosedSubgroup.baseChange (toAlgebraicClosure F)
  have : IsClosedImmersion T.geomT.hom.hom.left := hi
  have : IsPreimmersion T.geomT.hom.hom.left := inferInstance
  have : Mono T.geomT.hom.hom.left := inferInstance
  obtain ⟨B, b, ν, hB, hle, hν, hmono, hrep, hθ⟩ := exists_borel T
  have hn := h.mem_normalizerPoints
  have hex : ∃ σ, IsNormalizingPoint T.geomT ((geomEquiv L.group).symm x) σ := hn
  obtain ⟨σ, hσ⟩ := hex
  have hW := weylBorelSimplyTransitive (AlgebraicClosure F) (overClosure L.group)
    (geometric T.R.T) T.geomT isMaximalTorus_geomT B b hB hle
  exact hW.2.2 _ hn (h.innerIso_range_eq hT hO hν hmono hrep hθ hσ
    (inv_comp_mem_roots_iff hn hσ))

/-- Every point of the torus carries the torus to itself with trivial action. -/
theorem carries_refl_of_mem_range {y : Geom L.group} (hy : y ∈ T.incl.range) :
    T.Carries T y (.refl _) := by
  have hc : ∀ z ∈ T.incl.range, ∀ b : T.Points, z * T.incl b * z⁻¹ = T.incl b := by
    rintro _ ⟨a, rfl⟩ b
    rw [((Commute.all a b).map T.incl).eq, mul_inv_cancel_right]
  constructor <;> intro b <;> refine ⟨b, ?_, ?_, rfl⟩
  · exact hc y hy b
  · exact hc y hy _
  · exact hc _ (inv_mem hy) b
  · exact hc _ (inv_mem hy) _

/-- The twist-fixed normalizer acts faithfully on the quotient torus modulo the torus. -/
theorem carries_refl_iff (hT : T.Geometric) (hO : T.OrbitProperties) (x : Geom L.group) :
    T.Carries T x (.refl _) ↔ x ∈ T.incl.range := by
  refine ⟨fun h => ?_, carries_refl_of_mem_range⟩
  have hGb := L.quasiSplit.isConnectedReductive.baseChange_toAlgebraicClosure
  obtain ⟨t, ht⟩ := WeylRegularCentralizer.mem_range_of_isNormalizingPoint_refl hGb T.geomT
    isMaximalTorus_geomT (h.mem_centralizerPoints hT hO)
  have hx := (WeylPoints.mem_range_carrier_iff T.R.t ((geomEquiv L.group).symm x)).mp
    (SubgroupFunctor.mem_range.mpr ⟨t, (rationalPoints.map_apply T.geomT t).symm.trans ht⟩)
  rwa [MulEquiv.apply_symm_apply] at hx

end EndoscopicTorus

end Langlands.Stabilization.TwistedElliptic

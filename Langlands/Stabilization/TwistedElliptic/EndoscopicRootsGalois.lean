import Langlands.Stabilization.TwistedElliptic.EndoscopicRootsSystems
import Langlands.GroupScheme.Reductive.RootDatumGaloisCoroots
import Langlands.GroupScheme.Torus.WeylImageFinite
import Langlands.GroupScheme.Torus.WeilRestrictionNormOneCharacters
import Langlands.GroupScheme.Torus.WeilRestrictionNormOneCocharacters

/-! # Galois stability of the endoscopic and pre-endoscopic pairs -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic.EndoscopicTorus

open GroupScheme GeometricRoot

universe u

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {F : Type u} [Field F] {L : QuasiSplitChart F} {T : EndoscopicTorus L}

/-- The Galois action on the characters of a torus. -/
abbrev galCh (S : CommGroupScheme (Spec (CommRingCat.of F))) (σ : Gal F) : Ch S →ₗ[ℤ] Ch S :=
  characterLattice.galoisRepresentation F (AlgebraicClosure F) S σ

theorem galCh_comp {S U : CommGroupScheme (Spec (CommRingCat.of F))} (f : S.toGrp ⟶ U.toGrp)
    (σ : Gal F) (χ : Ch U) : galCh S σ (geomTorusMap f ≫ χ) = geomTorusMap f ≫ galCh U σ χ :=
  characterLattice.galoisRepresentation_precompose F (AlgebraicClosure F) (Additive.ofMul f) σ χ

theorem latticeAction_comp {S U : CommGroupScheme (Spec (CommRingCat.of F))}
    (f : S.toGrp ⟶ U.toGrp) (σ : Gal F) (y : Adelic.X S) :
    Adelic.latticeAction U σ (y ≫ geomTorusMap f) = Adelic.latticeAction S σ y ≫ geomTorusMap f :=
  cocharacterLattice.galoisRepresentation_postcompose F (AlgebraicClosure F) (Additive.ofMul f) σ y

theorem galCh_inv_self (S : CommGroupScheme (Spec (CommRingCat.of F))) (σ : Gal F) (χ : Ch S) :
    galCh S σ⁻¹ (galCh S σ χ) = χ := by
  exact (characterLattice.galoisRepresentation F (AlgebraicClosure F) S).inv_self_apply σ χ

set_option maxHeartbeats 1000000 in
/-- The pairs of an admissible torus are stable under the Galois group. -/
theorem Geom.pairs_galois (g : T.Geom) (σ : Gal F) {p : Ch T.R.T × Adelic.X T.R.T}
    (hp : p ∈ pairs L.quasiSplit.isConnectedReductive T.R.t) :
    (galCh T.R.T σ p.1, Adelic.latticeAction T.R.T σ p.2) ∈
      pairs L.quasiSplit.isConnectedReductive T.R.t := by
  let := isAffineHom_group (L := L)
  let := isAffineHom_overClosure (L := L)
  let := lft_overClosure (L := L)
  rw [g.pairs_eq] at hp ⊢
  obtain ⟨j, rfl⟩ := hp
  have hc : IsClosedSubgroup ((GroupScheme.baseChange (toAlgebraicClosure F)).map T.R.t) :=
    T.R.maxT.2.1.baseChange _
  have : IsClosedImmersion ((GroupScheme.baseChange (toAlgebraicClosure F)).map T.R.t).hom.hom.left :=
    hc
  have : Finite (weylImage (T := geometric T.R.T)
      ((GroupScheme.baseChange (toAlgebraicClosure F)).map T.R.t)) :=
    splitTorusWeylImageFinite (AlgebraicClosure F) _ (geometric T.R.T) T.geom_split _ hc
  refine ⟨IsRootDatumOf.galoisRootIndexEquiv F (AlgebraicClosure F) T.R.t g.isRootDatum σ j, ?_⟩
  change (g.P.root _, g.P.coroot _) = _
  rw [IsRootDatumOf.galoisRootIndexEquiv_root, IsRootDatumOf.galoisRootIndexEquiv_coroot]

theorem galCh_injective (S : CommGroupScheme (Spec (CommRingCat.of F))) (σ : Gal F) :
    Function.Injective (galCh S σ) := fun χ ψ h => by
  rw [← galCh_inv_self S σ χ, h, galCh_inv_self]

theorem latticeAction_inv_self (S : CommGroupScheme (Spec (CommRingCat.of F))) (σ : Gal F)
    (y : Adelic.X S) : Adelic.latticeAction S σ⁻¹ (Adelic.latticeAction S σ y) = y :=
  (Adelic.latticeAction S).inv_self_apply σ y

theorem latticeAction_injective (S : CommGroupScheme (Spec (CommRingCat.of F))) (σ : Gal F) :
    Function.Injective (Adelic.latticeAction S σ) := fun χ ψ h => by
  rw [← latticeAction_inv_self S σ χ, h, latticeAction_inv_self]

variable (g : T.Geom)

include g in
set_option maxHeartbeats 1000000 in
theorem Geom.actual_galois (σ : Gal F) (a : T.Root) :
    (galCh T.R.T σ a.α, Adelic.latticeAction T.R.Tsc σ a.dual ≫ geomTorusMap T.R.r) ∈
      pairs L.quasiSplit.isConnectedReductive T.R.t := by
  have h := g.pairs_galois σ a.actual
  have e : (galCh T.R.T σ a.α, Adelic.latticeAction T.R.T σ (a.dual ≫ geomTorusMap T.R.r)) =
      (galCh T.R.T σ a.α, Adelic.latticeAction T.R.Tsc σ a.dual ≫ geomTorusMap T.R.r) := by
    rw [latticeAction_comp]
  exact e ▸ h

/-- The Galois conjugate of a root. -/
def Geom.galRoot (σ : Gal F) (a : T.Root) : T.Root :=
  ⟨galCh T.R.T σ a.α, Adelic.latticeAction T.R.Tsc σ a.dual, g.actual_galois σ a⟩

theorem Geom.restricted_galRoot (σ : Gal F) (a : T.Root) :
    (g.galRoot σ a).restricted = galCh T.Usc σ a.restricted := by
  unfold Root.restricted
  rw [galCh_comp, galCh_comp]
  rfl

theorem Root.short_of_restricted {a b : T.Root} (h : a.restricted = b.restricted) :
    a.Short → b.Short := by
  rintro ⟨c, hc⟩
  exact ⟨c, by rw [← h]; exact hc⟩

theorem Root.long_of_restricted {a b : T.Root} (h : a.restricted = b.restricted) :
    a.Long → b.Long := by
  rintro ⟨c, hc⟩
  exact ⟨c, by rw [← h]; exact hc⟩

theorem Geom.short_galRoot_of (σ : Gal F) (a : T.Root) (h : a.Short) : (g.galRoot σ a).Short := by
  obtain ⟨b, hb⟩ := h
  exact ⟨g.galRoot σ b, by rw [g.restricted_galRoot, g.restricted_galRoot, ← map_add, hb]⟩

theorem Geom.long_galRoot_of (σ : Gal F) (a : T.Root) (h : a.Long) : (g.galRoot σ a).Long := by
  obtain ⟨b, hb⟩ := h
  exact ⟨g.galRoot σ b, by rw [g.restricted_galRoot, g.restricted_galRoot, ← map_add, hb]⟩

theorem Geom.restricted_galRoot_inv (σ : Gal F) (a : T.Root) :
    (g.galRoot σ⁻¹ (g.galRoot σ a)).restricted = a.restricted := by
  rw [g.restricted_galRoot, g.restricted_galRoot, galCh_inv_self]

theorem Geom.short_galRoot (σ : Gal F) (a : T.Root) : (g.galRoot σ a).Short ↔ a.Short :=
  ⟨fun h => Root.short_of_restricted (g.restricted_galRoot_inv σ a) (g.short_galRoot_of σ⁻¹ _ h),
    g.short_galRoot_of σ a⟩

theorem Geom.long_galRoot (σ : Gal F) (a : T.Root) : (g.galRoot σ a).Long ↔ a.Long :=
  ⟨fun h => Root.long_of_restricted (g.restricted_galRoot_inv σ a) (g.long_galRoot_of σ⁻¹ _ h),
    g.long_galRoot_of σ a⟩

theorem Geom.period_galRoot (σ : Gal F) (a : T.Root) : (g.galRoot σ a).period = a.period := by
  unfold Root.period
  exact minimalPeriod_of_semiconj (galCh_injective T.R.T σ) (fun x => galCh_comp T.twistT.inv σ x) a.α

theorem Geom.rootSum_galRoot (σ : Gal F) (a : T.Root) :
    (g.galRoot σ a).rootSum = galCh T.R.T σ a.rootSum := by
  have hit : ∀ (n : ℕ) (χ : Ch T.R.T),
      (fun x : Ch T.R.T => geomTorusMap T.twistT.inv ≫ x)^[n] (galCh T.R.T σ χ) =
        galCh T.R.T σ ((fun x : Ch T.R.T => geomTorusMap T.twistT.inv ≫ x)^[n] χ) := by
    intro n
    induction n with
    | zero => intro χ; rfl
    | succ n ih =>
      intro χ
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, galCh_comp]
  unfold Root.rootSum
  rw [g.period_galRoot, map_sum]
  exact Finset.sum_congr rfl fun i _ => hit i a.α

theorem Geom.corootSum_galRoot (σ : Gal F) (a : T.Root) :
    (g.galRoot σ a).corootSum = Adelic.latticeAction T.R.Tsc σ a.corootSum := by
  have hit : ∀ (n : ℕ) (y : Adelic.X T.R.Tsc),
      (fun x : Adelic.X T.R.Tsc => x ≫ geomTorusMap T.twistSc.hom)^[n]
          (Adelic.latticeAction T.R.Tsc σ y) =
        Adelic.latticeAction T.R.Tsc σ
          ((fun x : Adelic.X T.R.Tsc => x ≫ geomTorusMap T.twistSc.hom)^[n] y) := by
    intro n
    induction n with
    | zero => intro y; rfl
    | succ n ih =>
      intro y
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, latticeAction_comp]
  unfold Root.corootSum
  rw [g.period_galRoot, map_sum]
  exact Finset.sum_congr rfl fun i _ => hit i a.dual

/-- The Galois conjugate of an orbit root. -/
def Geom.galOrbit (σ : Gal F) (o : T.OrbitRoot) : T.OrbitRoot where
  toRoot := g.galRoot σ o.toRoot
  normRoot := galCh T.coinv σ o.normRoot
  normCoroot := Adelic.latticeAction T.Usc σ o.normCoroot
  norms := by
    refine ⟨?_, ?_⟩
    · change geomTorusMap T.norm ≫ galCh T.coinv σ o.normRoot = _
      rw [← galCh_comp, o.norms.1, g.rootSum_galRoot]
    · change Adelic.latticeAction T.Usc σ o.normCoroot ≫ geomTorusMap T.j = _
      rw [← latticeAction_comp, o.norms.2, g.corootSum_galRoot]

theorem Geom.value_galOrbit (σ : Gal F) (o : T.OrbitRoot) (κ : T.DualPoint) :
    (g.galOrbit σ o).value κ = o.value κ :=
  κ.property σ o.normCoroot

theorem Geom.sign_galOrbit (σ : Gal F) (o : T.OrbitRoot) :
    (g.galOrbit σ o).toRoot.sign = o.toRoot.sign := by
  classical
  unfold Root.sign
  change (if (g.galRoot σ o.toRoot).Long then _ else _) = _
  simp only [g.long_galRoot]

theorem Geom.scale_galOrbit (σ : Gal F) (o : T.OrbitRoot) :
    (g.galOrbit σ o).toRoot.scale = o.toRoot.scale := by
  classical
  unfold Root.scale
  change (if (g.galRoot σ o.toRoot).Short then _ else _) = _
  simp only [g.short_galRoot]

theorem Geom.endoPair_galOrbit (σ : Gal F) (o : T.OrbitRoot) :
    (g.galOrbit σ o).endoPair =
      (galCh T.coinv σ o.endoPair.1, Adelic.latticeAction T.coinv σ o.endoPair.2) := by
  unfold OrbitRoot.endoPair Root.projected
  rw [g.scale_galOrbit, map_nsmul]
  congr 1
  change Adelic.latticeAction T.R.Tsc σ o.dual ≫ geomTorusMap T.R.r ≫ geomTorusMap T.norm = _
  rw [← geomTorusMap_comp, ← latticeAction_comp, geomTorusMap_comp]

theorem Geom.prePair_galOrbit (σ : Gal F) (o : T.OrbitRoot) :
    (g.galOrbit σ o).prePair =
      (galCh T.Usc σ o.prePair.1, Adelic.latticeAction T.Usc σ o.prePair.2) := by
  unfold OrbitRoot.prePair
  rw [g.scale_galOrbit, map_nsmul]
  congr 1
  exact g.restricted_galRoot σ o.toRoot

theorem Geom.preSelects_galOrbit (σ : Gal F) (o : T.OrbitRoot) (κ : T.DualPoint) :
    (g.galOrbit σ o).preSelects κ ↔ o.preSelects κ := by
  unfold OrbitRoot.preSelects
  rw [g.value_galOrbit]
  change (¬(g.galRoot σ o.toRoot).Short ∧ _) ∨ ((g.galRoot σ o.toRoot).Short ∧ _) ↔ _
  rw [g.short_galRoot]

include g in
theorem Geom.endo_stable (κ : T.DualPoint) : Stable (T.endoPairs κ) := by
  rintro σ _ ⟨o, ho, rfl⟩
  exact ⟨g.galOrbit σ o, by rw [g.value_galOrbit, g.sign_galOrbit]; exact ho,
    g.endoPair_galOrbit σ o⟩

include g in
theorem Geom.pre_stable (κ : T.DualPoint) : Stable (T.prePairs κ) := by
  rintro σ _ ⟨o, ho, rfl⟩
  exact ⟨g.galOrbit σ o, (g.preSelects_galOrbit σ o κ).mpr ho, g.prePair_galOrbit σ o⟩

end Langlands.Stabilization.TwistedElliptic.EndoscopicTorus

import Langlands.Stabilization.TwistedElliptic.CriterionNormalization
import Langlands.GroupScheme.Torus.TorsionDetermination.FieldPointLift
import Langlands.Stabilization.TwistedElliptic.StableGroupTransport
import Langlands.GroupScheme.Absolute.MaximalTorusCentralizerProof

/-! # Geometric discrepancy of a product transporter -/

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj NumberField NumberField.AdeleRing

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Global Adelic

universe u

/-- The neutral part of the stable centralizer belongs to `J` by
definition, and its central part lies in every preserved maximal torus. -/
theorem QuasiSplitChart.stable_le_J_of_pair {F : Type u} [Field F] [CharZero F]
    (L : QuasiSplitChart F) (q : Geom L.group) (h : Nonempty (L.PreservedPair q)) :
    L.I q ≤ L.J q := by
  obtain ⟨P⟩ := h
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨z, hz, d, hd, rfl⟩ := (StableGroupTransport.stable_points_product
    L.reductiveClosure L.twistClosure ((geomEquiv L.group).symm q) x).mp hx
  have ht := (center_le_torusCentralizer P.t) _ hz.1
  rw [maximalTorusCentralizer _ _ L.reductiveClosure _ _ P.pair.2.1] at ht
  change geomEquiv L.group (z * d) ∈ L.J q
  rw [map_mul]
  apply (L.J q).mul_mem
  · apply (show L.pairTorus q P ≤ L.J q from
      le_trans (le_iSup (L.pairTorus q) P) le_sup_right)
    exact ⟨z, ht, rfl⟩
  · exact (show L.connectedPoints q ≤ L.J q from le_sup_left) ⟨d, hd, rfl⟩

variable {F : Type u} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} {θ : G ≅ G} {L : QuasiSplitChart F}
  {q : Geom L.group} {M : StableModel L q} {R : TorusResolution M.i}

namespace Enlargement

variable (P : Enlargement M R) (D : TwistedInnerForm θ L)

/-- A geometric point mapping into the enlarged stable group over the
geometric adeles already belongs to the geometric stable centralizer. -/
theorem mem_I_of_widePoint {c : Geom L.group} {y : WidePoints P.I}
    (hy : wideMap P.i y = P.constantPoint c) : c ∈ L.I q := by
  have h : diagonal L.group c ∈
      ((SubgroupFunctor.range P.i).comap P.j).carrier _ := ⟨y, hy⟩
  rw [P.restrict] at h
  obtain ⟨d, hd⟩ := SubgroupFunctor.mem_range.mp h
  let K := AlgebraicClosure F
  let inc : K →ₐ[F] GeomAdeles F := Algebra.TensorProduct.includeLeft
  let u := (algSpec (CommRingCat.of F)).map (CommAlgCat.ofHom inc).op
  have hinj : Function.Injective inc := Algebra.TensorProduct.includeLeft_injective
    (NumberField.AdeleRing.algebraMap_injective (NumberField.RingOfIntegers F) F)
  have : Nontrivial (GeomAdeles F) := hinj.nontrivial
  obtain ⟨a⟩ := (inferInstance : Nonempty (PrimeSpectrum (GeomAdeles F)))
  have hu : u.left a = IsLocalRing.closedPoint K :=
    Subsingleton.elim (α := PrimeSpectrum K) _ _
  change d ≫ M.i.hom.hom = u ≫ c at hd
  have ha : M.i.hom.hom.left (d.left a) = c.left (IsLocalRing.closedPoint K) := by
    rw [← hu]
    exact congrArg (fun f => f.left a) hd
  have : IsClosedImmersion M.i.hom.hom.left := M.closed
  obtain ⟨t, ht⟩ := TorsionDetermination.exists_lift_of_mem_range M.i.hom.hom.left c.left ha
  have hgeom : ∃ r : Geom M.I, M.I.affinePointsTarget M.i _ r = c := by
    refine ⟨Over.homMk t ?_, ?_⟩
    · rw [← Over.w M.i.hom.hom]
      exact (Category.assoc t M.i.hom.hom.left L.group.X.hom).symm.trans
        ((congrArg (· ≫ L.group.X.hom) ht).trans (Over.w c))
    · ext1
      exact ht
  obtain ⟨r, rfl⟩ := hgeom
  let r' := (geomEquiv M.I).symm r
  have hmem : rationalPoints.map ((GroupScheme.baseChange (toAlgebraicClosure F)).map M.i) r' ∈
      (SubgroupFunctor.range (L.stableInclusion q)).carrier (Over.mk (𝟙 _)) := by
    rw [← M.geometric]
    exact ⟨r', rfl⟩
  refine ⟨_, hmem, ?_⟩
  have hr := GaloisPointComparison.baseChangeCoeffEquiv_map F (AlgebraicClosure F) M.i r'
  change _ = M.I.affinePointsTarget M.i _ (geomEquiv M.I r') at hr
  rw [show geomEquiv M.I r' = r from MulEquiv.apply_symm_apply _ _] at hr
  exact hr

/-- The discrepancy of a product transporter is the diagonal
of the translated geometric cochain. -/
theorem discrepancy_prenormTransporter (hG : IsConnectedReductive G)
    (x₀ : Geom L.group) (y : Lie.AffinePoints G 𝔸[F]) (σ : Gal F) :
    P.discrepancy D (P.prenormTransporter D x₀ y) σ =
      P.constantPoint (D.translatedCochain x₀ σ) := by
  simp only [prenormTransporter, discrepancy, constantPoint, MonoidHom.comp_apply,
    TwistedInnerForm.translatedCochain, action_wideMap, map_mul, map_inv,
    action_diagonal_smul, D.psiAdelic_action_extend hG]
  group

/-- Both discrepancy factors can be taken geometric and locally constant.
The first one is the original central factor of the transporter. -/
theorem geometric_discrepancy_of_product (hG : IsConnectedReductive G)
    {δ y : Lie.AffinePoints G 𝔸[F]} {x₀ : Geom L.group}
    (ht : P.IsTransporter D δ (P.prenormTransporter D x₀ y)) :
    ∃ b c : Gal F → Geom L.group, IsLocallyConstant b ∧ IsLocallyConstant c ∧
      (∀ σ, b σ ∈ L.centerJ q) ∧ (∀ σ, c σ ∈ L.I q) ∧
      ∀ σ, D.translatedCochain x₀ σ = b σ * c σ := by
  obtain ⟨b, d, hb, -, hbJ, hd⟩ := ht.2
  refine ⟨b, fun σ => (b σ)⁻¹ * D.translatedCochain x₀ σ, hb,
    hb.inv.mul (D.translatedCochain_isLocallyConstant x₀), hbJ, fun σ => ?_, fun σ => ?_⟩
  · apply P.mem_I_of_widePoint (y := d σ)
    rw [map_mul, map_inv, ← P.discrepancy_prenormTransporter D hG x₀ y σ, hd σ]
    exact (inv_mul_cancel_left _ _).symm
  · exact (mul_inv_cancel_left _ _).symm

/-- Existence of a transporter factoring as a geometric point followed
by the inverse of an adelic point of the inner form. -/
def HasProductTransporter (δ : Lie.AffinePoints G 𝔸[F]) : Prop :=
  ∃ (x₀ : Geom L.group) (y : Lie.AffinePoints G 𝔸[F]),
    P.IsTransporter D δ (P.prenormTransporter D x₀ y)

theorem hasProductTransporter_iff (hG : IsConnectedReductive G)
    (δ : Lie.AffinePoints G 𝔸[F]) :
    P.HasProductTransporter D δ ↔
      ∃ (x₀ : Geom L.group) (y : Lie.AffinePoints G 𝔸[F]),
        P.IsTransporter D δ (P.prenormTransporter D x₀ y) ∧
        ∀ σ, ∃ b ∈ L.centerJ q, ∃ c ∈ L.I q, D.translatedCochain x₀ σ = b * c := by
  constructor
  · rintro ⟨x₀, y, ht⟩
    obtain ⟨b, c, -, -, hb, hc, hbc⟩ := P.geometric_discrepancy_of_product D hG ht
    exact ⟨x₀, y, ht, fun σ => ⟨b σ, hb σ, c σ, hc σ, hbc σ⟩⟩
  · rintro ⟨x₀, y, ht, -⟩
    exact ⟨x₀, y, ht⟩

/-- The geometric factors obtained from the transporter itself suffice
for the construction of the rational prenorm. -/
theorem hasGlobalPrenorm_of_product (hG : IsConnectedReductive G)
    {δ : Lie.AffinePoints G 𝔸[F]} (hq : D.IsSpecialPoint q)
    (h : P.HasProductTransporter D δ) : D.HasGlobalPrenorm δ q := by
  obtain ⟨x₀, y, ht, hc⟩ := (P.hasProductTransporter_iff D hG δ).mp h
  have hp : Nonempty (L.PreservedPair q) := by
    obtain ⟨A, rfl, -⟩ := hq
    exact A.quasiSemisimple
  exact D.hasGlobalPrenorm_of_geometric hG hq (L.stable_le_J_of_pair q hp)
    (P.diagonal_of_prenormTransporter D ht) hc

end Enlargement

/-- The arithmetic assertion can be formulated with a normalized
factorization at the input and only the product form at the output. -/
theorem trivialObstructionTransporter_iff_product :
    TrivialObstructionTransporterStatement.{u} ↔
      ∀ {F : Type u} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))},
        IsConnectedReductive G →
        ∀ {θ : G ≅ G} {L : QuasiSplitChart F} (D : TwistedInnerForm θ L)
          {q : Geom L.group} {M : StableModel L q} {R : TorusResolution M.i}
          (P : Enlargement M R) (δ : Lie.AffinePoints G 𝔸[F]),
          D.IsSpecialPoint q → ∀ x : WidePoints P.H, P.IsTransporter D δ x →
          ∀ (A : P.Factorization D x) (z : R.AmbientH0), A.HasDiagonalDefects z →
            P.HasProductTransporter D δ := by
  constructor
  · intro Fwd F _ _ G hG θ L D q M R P δ hq x hx A z hA
    exact (P.hasProductTransporter_iff D hG δ).mpr
      (Fwd hG D P δ hq x hx A z (A.represents_of_hasDiagonalDefects hA))
  · intro H F _ _ G hG θ L D q M R P δ hq x hx A z hA
    obtain ⟨B, hB, -⟩ := A.exists_hasDiagonalDefects hA
    exact (P.hasProductTransporter_iff D hG δ).mp (H hG D P δ hq x hx B z hB)

end Langlands.Stabilization.TwistedElliptic

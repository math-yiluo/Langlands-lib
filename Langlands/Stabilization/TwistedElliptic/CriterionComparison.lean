import Langlands.Stabilization.TwistedElliptic.CriterionProduct
import Langlands.Stabilization.TwistedElliptic.RationalQuasiSemisimple
import Langlands.Stabilization.TwistedElliptic.RationalBasePointProof
import Langlands.Stabilization.TwistedElliptic.SpecialBracketReductionProof
import Langlands.Stabilization.TwistedElliptic.InnerLawsProof
import Langlands.Stabilization.TwistedElliptic.TranslateLawsProof

/-! # The class of a transporter obtained from a global prenorm -/

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj NumberField NumberField.AdeleRing

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Global Adelic

universe u

variable {F : Type u} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} {θ : G ≅ G} {L : QuasiSplitChart F}
  {q : Geom L.group} {M : StableModel L q} {R : TorusResolution M.i}

namespace Enlargement

variable (P : Enlargement M R) (D : TwistedInnerForm θ L)

/-- Retain the prescribed geometric factor in the rationality argument,
so that it may be used as the base point for the class comparison. -/
theorem rational_of_prenormTransporter (hG : IsConnectedReductive G)
    (hq : D.IsSpecialPoint q) (hIJ : L.I q ≤ L.J q)
    {δ y : Lie.AffinePoints G 𝔸[F]} {x₀ : Geom L.group}
    (ht : P.IsTransporter D δ (P.prenormTransporter D x₀ y))
    (hc : ∀ σ, ∃ b ∈ L.centerJ q, ∃ c ∈ L.I q, D.translatedCochain x₀ σ = b * c) :
    ∃ p : rationalPoints G, D.translate x₀ (geometricPoint p) = q ∧
      ∃ A : LPair D, A.point = q ∧ A.Special ∧ D.translatedCochain x₀ = A.a := by
  have hx := P.diagonal_of_prenormTransporter D ht
  rw [wideMap_diagonal] at hx
  have hφ : D.phiAdelic (y⁻¹ * δ * G.affinePointsTarget θ.hom (CommAlgCat.of F 𝔸[F]) y) =
      diagonal L.group (x₀⁻¹ * q * L.group.affinePointsTarget L.twist.hom _ x₀) := by
    rw [map_mul, map_mul, map_inv, ← hx]
    group
  obtain ⟨p, _, hp⟩ := D.exists_rational_of_phiAdelic_eq_diagonal hG hφ
  have htr : D.translate x₀ (geometricPoint p) = q := by
    change x₀⁻¹⁻¹ * D.phi _ * geomAut L.twist x₀⁻¹ = _
    rw [hp, inv_inv, map_inv, InnerFormTransport.geomAut_apply]
    group
  have hd := ((twistedInnerForm_forall hG θ L D).2.2.2 (geometricPoint p) x₀).1 ⟨p, rfl⟩
  rw [htr] at hd
  obtain ⟨A₀, rfl, hA₀⟩ := hq
  refine ⟨p, htr, {
    point := A₀.point
    quasiSemisimple := A₀.quasiSemisimple
    a := D.translatedCochain x₀
    continuous := D.translatedCochain_isLocallyConstant x₀
    mem := fun σ => ?_
    defect_eq := D.defect_translatedCochain x₀
    descent := hd }, rfl, ⟨hA₀.1, fun σ => ?_⟩, rfl⟩
  · obtain ⟨b, hb, c, hc', hbc⟩ := hc σ
    rw [hbc]
    exact (L.J A₀.point).mul_mem (Subgroup.mem_inf.1 hb).1 (hIJ hc')
  · obtain ⟨b, hb, c, hc', hbc⟩ := hc σ
    refine ⟨c, hc', fun t ht' => ?_⟩
    have hj := hIJ ((L.I A₀.point).mul_mem ((L.I A₀.point).mul_mem hc' ht')
      ((L.I A₀.point).inv_mem hc'))
    have he := Subgroup.mem_centralizer_iff.1 (Subgroup.mem_inf.1 hb).2 _ hj
    change D.translatedCochain x₀ σ * t * (D.translatedCochain x₀ σ)⁻¹ = _
    rw [hbc]
    calc b * c * t * (b * c)⁻¹ = b * (c * t * c⁻¹) * b⁻¹ := by group
      _ = (c * t * c⁻¹) * b * b⁻¹ := by rw [he]
      _ = c * t * c⁻¹ := by group

/-- Right multiplication by the linear part of the inverse adelic
conjugator gives the chosen product representative. -/
theorem prenormTransporter_eq (x₀ : Geom L.group) (y : AdelicGroupPoints F G) :
    P.prenormTransporter D x₀ y =
      P.constantPoint x₀ * wideMap P.j (D.linearPart y⁻¹) := by
  rw [prenormTransporter, map_mul, TwistedInnerForm.linearPart, D.phiAdelic_eq,
    mul_inv_cancel_right, map_inv (extend G), map_inv D.psiAdelic]
  rfl

/-- A factorization representing the trivial class at the rational base point
translates to a factorization representing an ambient image. -/
theorem represents_ambient_of_base (hi : R.InnerLaws D) (he : P.TranslateLaws)
    {x₀ : Geom L.group} (y : AdelicGroupPoints F G)
    {A : P.Factorization D (P.constantPoint x₀)} (ha : A.Represents 1) :
    ∃ (B : P.Factorization D (P.prenormTransporter D x₀ y)) (z : R.AmbientH0),
      B.Represents (R.ambientToClasses z) := by
  obtain ⟨z, hz⟩ := TorusResolution.exists_hasInnerAb hi y⁻¹
  obtain ⟨B, hB⟩ := represents_translate hi he ha hz
  rw [one_mul] at hB
  rw [P.prenormTransporter_eq D x₀ y]
  exact ⟨B, z, hB⟩

/-- Changing the adelic conjugator in a rational base point carries along
its locally constant discrepancy witnesses. -/
theorem isTransporter_of_base (hG : IsConnectedReductive G)
    {p : rationalPoints G} {δ y : AdelicGroupPoints F G} {x₀ : Geom L.group}
    (hy : y⁻¹ * δ * G.affinePointsTarget θ.hom (CommAlgCat.of F 𝔸[F]) y = adelicPoint p)
    (ht : P.IsTransporter D (adelicPoint p) (P.constantPoint x₀)) :
    P.IsTransporter D δ (P.prenormTransporter D x₀ y) := by
  obtain ⟨hpt, b, c, hb, hc, hbJ, hbc⟩ := ht
  refine ⟨?_, b, c, hb, hc, hbJ, fun σ => ?_⟩
  · rw [← hy, D.phiAdelic_conj] at hpt
    rw [prenormTransporter, P.wideMap_twist_j]
    simp only [constantPoint, MonoidHom.comp_apply, P.wideMap_twist_j] at hpt
    simp only [map_mul, map_inv] at hpt ⊢
    rw [← hpt]
    group
  · have hone : P.prenormTransporter D x₀ 1 = P.constantPoint x₀ := by
      simp only [prenormTransporter, map_one, inv_one, mul_one]
      rfl
    rw [P.discrepancy_prenormTransporter D hG, ← P.discrepancy_prenormTransporter D hG x₀ 1,
      hone, hbc]

/-- At a special point the product condition is equivalent to
existence of a global prenorm. -/
theorem hasProductTransporter_iff_hasGlobalPrenorm (hG : IsConnectedReductive G)
    (hq : D.IsSpecialPoint q) (δ : Lie.AffinePoints G 𝔸[F]) :
    P.HasProductTransporter D δ ↔ D.HasGlobalPrenorm δ q := by
  refine ⟨P.hasGlobalPrenorm_of_product D hG hq, ?_⟩
  rintro ⟨p, y, hy, A, hAq, hA, x₀, htr, hc⟩
  have hss := RationalQuasiSemisimple.rationalQuasiSemisimple D p x₀ A htr
  have ht := (rationalBasePoint D P hq p x₀ hss (htr.trans hAq) ⟨A, hAq, hA, hc⟩).1
  exact ⟨x₀, y, P.isTransporter_of_base D hG hy ht⟩

end Enlargement

/-- Apply right translation to a trivial factorization at the rational
base point, retaining the specified transporter throughout. -/
theorem globalPrenormObstruction : GlobalPrenormObstructionStatement.{u} := by
  intro F _ _ G hG θ L D q M R P δ hq x₀ y ht hc
  have hpair : Nonempty (L.PreservedPair q) := by
    obtain ⟨A, rfl, _⟩ := hq
    exact A.quasiSemisimple
  obtain ⟨p, htr, hA⟩ := P.rational_of_prenormTransporter D hG hq
    (L.stable_le_J_of_pair q hpair) ht hc
  have hss : IsQuasiSemisimple θ p := by
    obtain ⟨A, hAq, _⟩ := hA
    exact RationalQuasiSemisimple.rationalQuasiSemisimple D p x₀ A (htr.trans hAq.symm)
  obtain ⟨B, hB⟩ := (rationalBasePoint D P hq p x₀ hss htr hA).2
  exact P.represents_ambient_of_base D (innerLaws hG D R hq) (translateLaws hG D P hq) y hB

/-- A global prenorm at a special point gives the trivial obstruction. -/
theorem Enlargement.one_mem_obs_of_hasGlobalPrenorm (P : Enlargement M R)
    (D : TwistedInnerForm θ L) (hG : IsConnectedReductive G) (hq : D.IsSpecialPoint q)
    {δ : Lie.AffinePoints G 𝔸[F]} (hp : D.HasGlobalPrenorm δ q) : 1 ∈ P.obs D δ := by
  rw [← P.hasProductTransporter_iff_hasGlobalPrenorm D hG hq δ,
    P.hasProductTransporter_iff D hG δ] at hp
  obtain ⟨x₀, y, ht, hc⟩ := hp
  exact (P.one_mem_obs_iff D δ).2
    ⟨_, ht, globalPrenormObstruction hG D P δ hq x₀ y ht hc⟩

/-- Using the transporter as well as the class supplied at the rational
base point avoids a separate identification of the centralizer of `I`
in `J` in this deduction of the criterion. -/
theorem langlandsCriterion_of_comparison
    (hforward : TrivialObstructionTransporterStatement.{u}) :
    LanglandsCriterionStatement.{u} := by
  intro F _ _ G hG θ L D q M R P δ hloc
  refine ⟨?_, P.one_mem_obs_of_hasGlobalPrenorm D hG hloc.1⟩
  rw [P.one_mem_obs_iff D δ, ← P.hasProductTransporter_iff_hasGlobalPrenorm D hG hloc.1 δ,
    P.hasProductTransporter_iff D hG δ]
  rintro ⟨x, hx, A, z, hA⟩
  exact hforward hG D P δ hloc.1 x hx A z hA

end Langlands.Stabilization.TwistedElliptic

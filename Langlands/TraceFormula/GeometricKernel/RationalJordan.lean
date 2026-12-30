import Langlands.TraceFormula.GeometricKernel.PointJordan
import Langlands.GroupScheme.Rational.RealCompactMatrixPoints
import Langlands.GroupScheme.Rational.MaximalTorusTransporterDescentProof
import Langlands.GroupScheme.SubgroupBaseChange
import Langlands.GroupScheme.Rational.SplitRankTransport

/-! # Jordan decomposition of rational points over a field of characteristic zero -/

noncomputable section

universe w

open CategoryTheory AlgebraicGeometry Polynomial
open scoped CategoryTheory.MonObj

set_option backward.isDefEq.respectTransparency false

namespace Langlands.TraceFormula.GeometricKernel

open GroupScheme GroupScheme.GaloisPointComparison

section Matrix

variable {F : Type w} [Field F] {κ : Type} [Fintype κ] [DecidableEq κ]

/-- Over a perfect field, semisimplicity of a matrix survives every ring homomorphism to a
field: the minimal polynomial is separable. -/
theorem isSemisimple_toLin'_map [PerfectField F] {L : Type w} [Field L] (f : F →+* L)
    {M : Matrix κ κ F} (hM : Module.End.IsSemisimple (Matrix.toLin' M)) :
    Module.End.IsSemisimple (Matrix.toLin' (M.map f)) := by
  have hsq : Squarefree (minpoly F M) := by
    rw [← Matrix.minpoly_toLin']
    exact hM.minpoly_squarefree
  have hsep : ((minpoly F M).map f).Separable :=
    (PerfectField.separable_iff_squarefree.mpr hsq).map
  refine Module.End.isSemisimple_of_squarefree_aeval_eq_zero hsep.squarefree ?_
  have h0 : aeval (M.map f) ((minpoly F M).map f) = 0 := by
    have h1 : f.mapMatrix (aeval M (minpoly F M)) = aeval (M.map f) ((minpoly F M).map f) := by
      rw [aeval_def, aeval_def, eval₂_map, Polynomial.hom_eval₂]
      congr 1
      ext a i j
      simp [Matrix.algebraMap_matrix_apply, Matrix.map_apply]
      split_ifs <;> simp
    rw [← h1, minpoly.aeval, map_zero]
  rw [show Matrix.toLin' (M.map f) = Matrix.toLinAlgEquiv' (M.map f) from rfl,
    Polynomial.aeval_algEquiv, AlgHom.comp_apply, h0, map_zero]

end Matrix

variable {F : Type w} [Field F] [CharZero F] {G : GroupScheme (Spec (CommRingCat.of F))}

omit [CharZero F] in
/-- Scalar extension of a closed embedding is a closed embedding. -/
theorem isClosedSubgroup_baseChange_rep (L : Type w) [Field L] [Algebra F L] {n : ℕ}
    (ρ : MatrixRepresentation G (Fin n)) (hρ : IsClosedSubgroup ρ) :
    IsClosedSubgroup (ρ.baseChange (baseMap F L)) :=
  (hρ.baseChange (baseMap F L)).comp_iso (GeneralLinear.baseChangeIso (Fin n) (baseMap F L))

omit [CharZero F] in
/-- Extended rational points are fixed by coefficient conjugation. -/
theorem rationalConjugate_rationalExtend' (L : Type w) [Field L] [Algebra F L]
    (σ : L ≃ₐ[F] L) (g : rationalPoints G) :
    rationalConjugate F L G σ (rationalExtend F L G g) = rationalExtend F L G g := by
  apply (baseChangeCoeffEquiv F L G).injective
  rw [baseChangeCoeffEquiv_rationalConjugate, baseChangeCoeffEquiv_rationalExtend,
    GaloisPoint.conjugate_extend]

/-- **Rational Jordan decomposition.** A rational point of a connected reductive group over a
field of characteristic zero is the product of commuting rational points, one geometrically
semisimple and one unipotent. -/
theorem exists_rational_jordan (hG : IsConnectedReductive G) (g : rationalPoints G) :
    ∃ s u : rationalPoints G, s * u = g ∧ s * u = u * s ∧
      IsSemisimpleSection (rationalExtend F (AlgebraicClosure F) G s) ∧
        IsUnipotentSection u := by
  let K := AlgebraicClosure F
  have hGK := connectedReductiveFieldExtensionStatement F K G hG
  have : IsAffineHom G.X.hom := hG.isAffineHom
  have : Smooth G.X.hom := hG.smooth
  have : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  have : IsAffineHom (baseChanged F K G).X.hom := hGK.isAffineHom
  have : Smooth (baseChanged F K G).X.hom := hGK.smooth
  obtain ⟨n, ρ, hρ⟩ := affineLinearEmbeddingStatement.{w} F G inferInstance inferInstance
  have : Mono ρ.hom.hom := hρ.mono_overHom
  let ρK := ρ.baseChange (baseMap F K)
  have hρK : IsClosedSubgroup ρK := isClosedSubgroup_baseChange_rep K ρ hρ
  have : Mono ρK.hom.hom := hρK.mono_overHom
  have hinjK := ρK.rationalMatrix_injective
  obtain ⟨s', u', hsu', hc', hs', hu'⟩ :=
    exists_semisimple_mul_unipotent_point (rationalExtend F K G g)
  -- Galois invariance of the two parts.
  have hfix : ∀ σ : K ≃ₐ[F] K,
      rationalConjugate F K G σ s' = s' ∧ rationalConjugate F K G σ u' = u' := by
    intro σ
    have hmat : ∀ x, (ρK.rationalMatrix (rationalConjugate F K G σ x) : Matrix (Fin n) (Fin n) K) =
        (ρK.rationalMatrix x : Matrix (Fin n) (Fin n) K).map σ.toRingHom := by
      intro x
      rw [RealCompactForm.rationalMatrix_baseChange_conjugate ρ σ x]
      rfl
    refine (semisimple_unipotent_unique_of_injective ρK hinjK ?_ ?_ ?_ (hs' n ρK) (hu' n ρK)
      hc' ?_).imp id id
    · rw [hmat]
      exact isSemisimple_toLin'_map σ.toRingHom (hs' n ρK)
    · rw [hmat, ← Matrix.map_one σ.toRingHom (map_zero _) (map_one _), ← Matrix.map_sub _ (map_sub σ.toRingHom)]
      exact (hu' n ρK).map σ.toRingHom.mapMatrix
    · rw [← map_mul, ← map_mul, hc']
    · rw [← map_mul, hsu', rationalConjugate_rationalExtend']
  obtain ⟨s, hs⟩ := TorusTransporter.exists_rationalExtend_of_fixed F K s' fun σ => (hfix σ).1
  obtain ⟨u, hu⟩ := TorusTransporter.exists_rationalExtend_of_fixed F K u' fun σ => (hfix σ).2
  have hext : Function.Injective (rationalExtend F K G) := by
    intro x y h
    apply (rationalCoeffEquiv F G).injective
    apply GaloisPoint.extend_injective F K G
    simpa only [baseChangeCoeffEquiv_rationalExtend] using
      congrArg (baseChangeCoeffEquiv F K G) h
  refine ⟨s, u, hext ?_, hext ?_, hs ▸ hs', ?_⟩
  · rw [map_mul, hs, hu, hsu']
  · rw [map_mul, map_mul, hs, hu, hc']
  · refine isUnipotentSection_of_isClosedSubgroup ρ hρ ?_
    have h := hu' n ρK
    rw [← hu, RealCompactForm.rationalMatrix_baseChange_extend] at h
    obtain ⟨k, hk⟩ := h
    refine ⟨k, ?_⟩
    apply Matrix.map_injective (algebraMap F K).injective
    beta_reduce
    rw [Matrix.map_zero _ (map_zero _), ← hk]
    change (algebraMap F K).mapMatrix _ = _
    rw [map_pow, map_sub, map_one]
    rfl

end Langlands.TraceFormula.GeometricKernel

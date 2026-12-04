import Langlands.Topology.SemialgebraicTriangulation.CylindricalAdjacency
import Langlands.Topology.SemialgebraicTriangulation.Cylindrical.Closure

/-! # Proof of the cylindrical decomposition with continuous extension of its sections

The family `P'` consists of the certificates `cert F s`, `s ≤ deg F`, for the number of distinct
complex roots of the specializations of the product `F` of the members of `Q`. -/

noncomputable section

set_option autoImplicit false

open Filter Topology

namespace Langlands.Topology.SemialgebraicTriangulation

open Cylindrical

/-- Cylindrical decomposition over sign-invariant preconnected sets, with continuous extension
of the root sections to the closure. -/
theorem cylindricalAdjacency : CylindricalAdjacencyStatement := by
  intro n Q hQ hQd
  have hQ' : ∀ q ∈ Q, LcConst (MvPolynomial.finSuccEquiv ℝ n q) := hQ
  have hF : LcConst (prodFib Q) := lcConst_prod _ _ hQ'
  refine ⟨(Finset.range ((prodFib Q).natDegree + 1)).image (cert (prodFib Q)), ?_⟩
  intro Z hZ hP
  have hN : ∀ x ∈ Z, ∀ y ∈ Z, nroots x (prodFib Q) = nroots y (prodFib Q) := by
    intro x hx y hy
    refine nroots_eq_of_cert hF fun s hs => ?_
    have h := hP _ (Finset.mem_image_of_mem _ (Finset.mem_range.2 (Nat.lt_succ_of_le hs)))
      x hx y hy
    rw [← sign_eq_zero_iff, h, sign_eq_zero_iff]
  obtain ⟨l, ξ, hcont, hmono, hroots, hzero⟩ := exists_sections hF hZ hN
  have hzeroQ : ∀ q ∈ Q, ∀ j, ∀ x0 ∈ Z, (fib x0 q).eval (ξ j x0) = 0 →
      ∀ᶠ x in 𝓝[Z] x0, (fib x q).eval (ξ j x) = 0 := fun q hq =>
    hzero _ (hQ' q hq) (dvd_prodFib hq)
  have hsign : ∀ q ∈ Q, ∀ j, ∀ x ∈ Z, ∀ y ∈ Z,
      SignType.sign ((fib x q).eval (ξ j x)) = SignType.sign ((fib y q).eval (ξ j y)) :=
    fun q hq j x hx y hy => sign_graph_eq hZ hcont (hzeroQ q hq) j hx hy
  have hext : ∀ j, ∀ x ∈ Z, extendFrom Z (ξ j) x = ξ j x := fun j =>
    extendFrom_extends (hcont j)
  refine ⟨l, fun j => extendFrom Z (ξ j), fun j => ?_, fun x hx => ?_, fun x hx t => ?_,
    fun q hq x hx y hy s t hst => ?_⟩
  · exact continuousOn_extendFrom subset_rfl fun x0 hx0 =>
      exists_tendsto hQ' hQd hroots hsign j hx0
  · simp only [hext _ x hx]
    exact hmono x hx
  · simp only [eval_cons_eq_eval_fib]
    exact roots_closure hQ' hQd hroots hsign hx t
  · simp only [hext _ x hx, hext _ y hy] at hst
    simp only [eval_cons_eq_eval_fib]
    exact sign_eq_of_sign_sub_eq hZ hcont hmono hroots (dvd_prodFib hq) (hzeroQ q hq) hx hy hst

end Langlands.Topology.SemialgebraicTriangulation

import Langlands.Stabilization.StandardModel.NormalizerEnumeration
import Langlands.Stabilization.StandardModel.TorusRange
import Langlands.Stabilization.StandardModel.WeylQuotient

/-! # Maximal torus images in eligible central quotients -/

noncomputable section
open scoped Classical
namespace Langlands.Stabilization.StandardModel.TorusImageProof

open Endoscopy.Parameter Coefficient SigmaRecursion SigmaReductions
  QuotientRoots NormalizerEnumeration WeylQuotient

variable {n m : ℕ} {A : Subgroup (ComplexGL n)} {B : Subgroup (ComplexGL m)}
  {q : A →* B}

def torusMap (q : A →* B) (P : BasedTorus A) := B.subtype.comp (q.comp (point P))

theorem laurent (hq : CentralQuotient q) (P : BasedTorus A) :
    LaurentImage.Laurent (torusMap q P) := by
  intro i j
  obtain ⟨p,hp⟩ := hq.2.2 i j
  have he (z) : MvPolynomial.eval (matrixCoords (P.chart.coord z).val) p =
      (torusMap q P z).val i j := hp (point P z)
  rw [← funext he]
  exact WeylCoordinates.eval_mem p _ (WeylCoordinates.entries P.chart)

theorem range_eq (q : A →* B) (P : BasedTorus A) :
    (P.T.subgroupOf A).map q = (torusMap q P).range.subgroupOf B := by
  ext y
  constructor
  · rintro ⟨x,hx,rfl⟩
    obtain ⟨z,rfl⟩ := (mem_iff P x).mp hx
    exact ⟨z,rfl⟩
  · rintro ⟨z,hz⟩
    exact ⟨point P z,(P.chart.coord z).property,Subtype.ext hz⟩

theorem finite_image [Finite q.ker] (hq : CentralQuotient q) (D : WeylFibre A A) :
    Finite (classes B (torusMap q D.base).range) := by
  let _ := D.finite
  let T := (torusMap q D.base).range
  let f (w : D.W) := coset T (q (representative D w)).val
  have hm (x : A) (hx : x.val ∈ D.base.T) : (q x).val ∈ T := by
    change q x ∈ T.subgroupOf B
    unfold T
    rw [← range_eq]
    exact ⟨x,hx,rfl⟩
  have ho (y : B) (hy : y.val ∈ T) : ∃ x : A, x.val ∈ D.base.T ∧ q x = y := by
    change y ∈ T.subgroupOf B at hy
    unfold T at hy
    rw [← range_eq] at hy
    exact hy
  apply Set.finite_coe_iff.mpr
  refine (Set.finite_range f).subset ?_
  rintro _ ⟨y,hy,hn,rfl⟩
  obtain ⟨x,hx⟩ := hq.1 (⟨y,hy⟩ : B)
  have hx' := lift_normalizer (P := D.base) hq hm ho x (by rw [hx]; exact hn)
  obtain ⟨w,hw,_⟩ := D.complete _ x.property hx'
  have h := hm ((representative D w)⁻¹ * x) hw
  rw [map_mul,map_inv,hx] at h
  exact ⟨w,NormalizerEnumeration.same.mpr h⟩

theorem image (ha : Eligible A) (hb : Eligible B) (hq : CentralQuotient q)
    (D : WeylFibre A A) : ∃ E : WeylFibre B B, Aligned q D.base E.base := by
  let _ := CentralClassWeights.ker_finite ha hq
  let _ := finite_image hq D
  obtain ⟨c⟩ := LaurentImage.torus_range (laurent hq D.base)
  have ht : (torusMap q D.base).range ≤ neutral B := by
    rw [hb.2.1]
    rintro _ ⟨z,rfl⟩
    exact (q (point D.base z)).property
  obtain ⟨E,he⟩ := exists_fibre c ht
  exact ⟨E,by rw [Aligned,he,range_eq]⟩

theorem torus_image (he : EnumerationInput) : TorusImage := by
  intro k l U V hu hv q hq
  obtain ⟨D⟩ := (he U hu.1).1
  exact ⟨D,image hu hv hq D⟩

theorem reduce (ht : SigmaUnionReduction.TorusConjugacy) (he : EnumerationInput)
    (t : TorusComparisonStatement) (r : CentralQuotientRealizations)
    (hr : CentralizerReductivity) (C : Choices)
    (hd : SigmaConnected.Disconnected (value C)) : SigmaStatement :=
  WeylQuotient.reduce ht he t r (torus_image he) hr C hd

end Langlands.Stabilization.StandardModel.TorusImageProof

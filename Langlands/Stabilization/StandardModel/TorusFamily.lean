import Langlands.Stabilization.StandardModel.DenseFamily
import Langlands.Stabilization.StandardModel.ConjugateDensity

/-! A dominant family with a regular torus point at every specialization. -/
noncomputable section
open scoped Classical
namespace Langlands.Stabilization.StandardModel.TorusFamily

open Endoscopy.Parameter Coefficient TangentExp MatrixSpecialization LaurentImage MvPolynomial
  ConjugateDensity CentralQuotientReduction

variable {n d : ℕ} {G T : Subgroup (ComplexGL n)} {I : Type}
  {A : Subalgebra ℂ (I → ℂ)}

def Separates (s : Finset (Lattice d)) (z : Points d) : Prop :=
  Set.InjOn (fun a => torusCharacter a z) s

theorem coordinates (φ : A →ₐ[ℂ] ℂ) (z : I → Points d)
    (h : ∀ u, (fun x => coords (z x) u) ∈ A) :
    ∃ w : Points d, ∀ u, Takes φ (fun x => coords (z x) u) (coords w u) := by
  let a (u) : A := ⟨_,h u⟩
  have ht (u) : Takes φ (fun x => coords (z x) u) (φ (a u)) := ⟨a u,rfl,rfl⟩
  have e (i) : φ (a (true,i)) * φ (a (false,i)) = 1 :=
    ((ht (true,i)).mul (ht (false,i))).eq (fun x => by simp [coords])
  let w (i) : ℂˣ := ⟨_,_,e i,by rw [mul_comm,e]⟩
  refine ⟨w,?_⟩
  rintro ⟨_|_,i⟩
  · exact ht (false,i)
  · exact ht (true,i)

def difference (u : Lattice d × Lattice d) (z : Points d) :=
  torusCharacter u.1 z - torusCharacter u.2 z

theorem specialize (φ : A →ₐ[ℂ] ℂ) (c : TorusChart T) (s : Finset (Lattice c.rank))
    (z : I → Points c.rank) (hs : ∀ x, Separates s (z x))
    (h : ∀ u, (fun x => coords (z x) u) ∈ A)
    (hi : ∀ u : s.offDiag, (fun x => (difference u.val (z x))⁻¹) ∈ A) :
    ∃ w, Separates s w ∧ MatrixValue φ (fun x => (c.coord (z x)).val.val) (c.coord w).val.val := by
  obtain ⟨w,hw⟩ := coordinates φ z h
  have ht (a : Lattice c.rank) :
      Takes φ (fun x => torusCharacter a (z x)) (torusCharacter a w) := by
    obtain ⟨p,hp⟩ := poly a
    simp_rw [← hp]
    exact Takes.polynomial (f := fun x => coords (z x)) hw p
  refine ⟨w,?_,?_⟩
  · intro a ha b hb he
    by_contra hn
    have hne := (ht a).sub (ht b)
    apply hne.nonzero (hi ⟨(a,b),Finset.mem_offDiag.mpr ⟨ha,hb,hn⟩⟩) _ (sub_eq_zero.mpr he)
    exact fun x h => hn (hs x ha hb (sub_eq_zero.mp h))
  · intro i j
    obtain ⟨p,hp⟩ := c.regular i j
    simp_rw [← hp]
    exact Takes.polynomial (f := fun x => coords (z x)) hw p

theorem central (hr : Reductive G) (P : BasedTorus G) :
    neutral (neutral G ⊓ Subgroup.centralizer (P.T : Set _)) ≤ P.T :=
  (InfiniteCenter.neutral_mono (inf_le_inf_right _ (SigmaRecursion.neutral_le_self G))).trans
    (MaximalTorus.centralizer hr P.chart P.le P.maximal)

theorem conjugate (g x : ComplexGL n) (p : Pol n) :
    eval (vec x.val) (bind₁ (Tangent.conjugate g) p) = eval (vec (g*x*g⁻¹).val) p := by
  change aeval (vec x.val) _ = aeval _ _
  rw [aeval_bind₁]
  have e : (fun i => aeval (vec x.val) (Tangent.conjugate g i)) = vec (g*x*g⁻¹).val :=
    funext (Tangent.conjugate_eval g x)
  rw [e]

theorem dominant (hr : Reductive G) (P : BasedTorus G) {g} (hg : g ∈ G)
    (s : Finset (Lattice P.chart.rank)) (p : Pol n)
    (hp : ∀ a ∈ neutral G, ∀ z, Separates s z →
      eval (vec (g * (a * (P.chart.coord z).val * a⁻¹) * g⁻¹).val) p = 0) :
    ∀ x ∈ neutral G, eval (vec x.val) p = 0 := by
  have h : ∀ x ∈ saturation (neutral G) P.T,
      eval (vec x.val) (bind₁ (Tangent.conjugate g) p) = 0 := by
    rintro _ ⟨a,ha,t,ht,rfl⟩
    obtain ⟨z,hz⟩ := P.chart.coord.surjective ⟨t,ht⟩
    have he := RegularTorsion.avoiding s.offDiag (fun _ hu => (Finset.mem_offDiag.mp hu).2.2)
      (laurent P.chart a (bind₁ (Tangent.conjugate g) p)) (by
        intro w _ hw
        rw [conjugate]
        apply hp a ha
        intro i hi j hj hij
        exact by_contra fun hn => hw (i,j) (Finset.mem_offDiag.mpr ⟨hi,hj,hn⟩) hij) z
    rwa [hz] at he
  intro x hx
  have e := ConjugateDensity.dense hr.1.neutral (neutral_idem _) P.chart P.le (central hr P)
    h _ (WeylIndependence.conj_mem (G.inv_mem hg) hx)
  rw [conjugate] at e
  simpa [mul_assoc] using e

theorem family (hr : Reductive G) (P : BasedTorus G) {g} (hg : g ∈ G) :
    ∃ (I : Type) (F : Family (neutral G) I), ∀ φ : F.ring →ₐ[ℂ] ℂ,
      ∃ a ∈ neutral G, ∃ t ∈ P.T, Subgroup.centralizer {t} = Subgroup.centralizer (P.T : Set _) ∧
        ∀ i, φ (F.coord i) = vec (g * (a * t * a⁻¹) * g⁻¹).val i := by
  obtain ⟨s,hs⟩ := TorusCentralizer.regular_weights P.chart
  let K := neutral G
  let I := K × {z // Separates s z}
  let a (x : I) := x.1.val
  let z (x : I) := x.2.val
  let f (x : I) := g * (a x * (P.chart.coord (z x)).val * (a x)⁻¹) * g⁻¹
  let U := Set.range (fun u x => matrixCoords (a x) u) ∪
    Set.range (fun u x => coords (z x) u) ∪
    Set.range (fun u : s.offDiag => fun x => (difference u.val (z x))⁻¹) ∪
    Set.range (fun i x => vec (f x).val i)
  let A := Algebra.adjoin ℂ U
  have hU : U.Finite := (((Set.finite_range _).union (Set.finite_range _)).union
    (Set.finite_range _)).union (Set.finite_range _)
  have hm (x : I) : f x ∈ K := by
    have h : a x ∈ K := x.1.property
    exact WeylIndependence.conj_mem hg (K.mul_mem (K.mul_mem h (P.le (P.chart.coord
      (z x)).property)) (K.inv_mem h))
  have hentry (i j) : (fun x => (f x).val i j) ∈ A :=
    Algebra.subset_adjoin (Or.inr ⟨(i,j),rfl⟩ : _ ∈ U)
  let F : Family K I :=
    ⟨A,Algebra.FiniteType.adjoin_of_finite hU,f,hm,hentry,
      fun p hp => dominant hr P hg s p fun b hb w hw => hp (⟨b,hb⟩,⟨w,hw⟩)⟩
  refine ⟨I,F,?_⟩
  intro φ
  have ha (u) : (fun x => matrixCoords (a x) u) ∈ A :=
    Algebra.subset_adjoin (Or.inl (Or.inl (Or.inl ⟨u,rfl⟩)) : _ ∈ U)
  have hz (u) : (fun x => coords (z x) u) ∈ A :=
    Algebra.subset_adjoin (Or.inl (Or.inl (Or.inr ⟨u,rfl⟩)) : _ ∈ U)
  have hi (u : s.offDiag) : (fun x => (difference u.val (z x))⁻¹) ∈ A :=
    Algebra.subset_adjoin (Or.inl (Or.inr ⟨u,rfl⟩) : _ ∈ U)
  obtain ⟨b,hb,hb',hb''⟩ := MatrixSpecialization.group (A := A) φ hr.1.neutral a
    (fun x => x.1.property) ha
  obtain ⟨w,hw,hw'⟩ := specialize (A := A) φ P.chart s z (fun x => x.2.property) hz hi
  refine ⟨b,hb,_,(P.chart.coord w).property,hs w hw,fun i => ?_⟩
  have hv := ((MatrixValue.constant φ g.val).mul ((hb'.mul hw').mul hb'')).mul
    (MatrixValue.constant φ g⁻¹.val)
  exact (hv i.1 i.2).value (hentry i.1 i.2)

end Langlands.Stabilization.StandardModel.TorusFamily

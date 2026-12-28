import Langlands.Stabilization.StandardModel.FixedCenter

/-! Dominant torus translates in a given component. -/
noncomputable section
open scoped Classical
namespace Langlands.Stabilization.StandardModel.ComponentFamily

open Endoscopy.Parameter Coefficient TangentExp MvPolynomial MatrixSpecialization LaurentImage
  ConjugateDensity CentralQuotientReduction TorusFamily SigmaRecursion TorsionCoset

variable {n k : ℕ} {G T : Subgroup (ComplexGL n)} {r s : ComplexGL n}

theorem left (hr : r ∈ G) (hs : s ∈ Component G r) : r⁻¹*s ∈ neutral G := by
  simpa [mul_assoc] using WeylIndependence.conj_mem (G.inv_mem hr)
    (show s*r⁻¹ ∈ neutral G from hs)

theorem norm (hs : s ∈ G) : s ∈ Subgroup.normalizer (neutral G : Set _) := by
  apply Subgroup.mem_normalizer_iff.mpr
  intro x
  refine ⟨fun h => WeylIndependence.conj_mem hs h, fun h => ?_⟩
  simpa [mul_assoc] using WeylIndependence.conj_mem (G.inv_mem hs) h

theorem dominant (ha : Algebraic G) (hr : r ∈ G) (hs : s ∈ G) (he : s ∈ Component G r)
    (hk : 0 < k) (hp : s^k = 1) (c : TorusChart T) (hl : T ≤ neutral (cent G s))
    (hm : neutral (neutral (cent G s) ⊓ Subgroup.centralizer (T : Set _)) ≤ T)
    (S : Finset (Lattice c.rank)) (p : Pol n)
    (h : ∀ a ∈ neutral G, ∀ z, Separates S z →
      eval (vec (r⁻¹*(a*(s*(c.coord z).val)*a⁻¹)).val) p = 0) :
    ∀ x ∈ neutral G, eval (vec x.val) p = 0 := by
  obtain ⟨q,hq⟩ := TangentExp.translate r⁻¹.val p
  have e (x : ComplexGL n) : eval (vec x.val) q = eval (vec (r⁻¹*x).val) p := hq _
  have hd : ∀ x ∈ saturation (neutral G) (coset s T), eval (vec x.val) q = 0 := by
    rintro _ ⟨a,ha',_,⟨t,ht,rfl⟩,rfl⟩
    obtain ⟨z,hz⟩ := c.coord.surjective ⟨t,ht⟩
    have hv : (fun w => eval (vec (a*(s*(c.coord w).val)*a⁻¹).val) q) ∈
        WeylCoordinates.functions c.rank := by
      obtain ⟨u,hu⟩ := matrixCoords_translate (a*s) a⁻¹ (rename (Prod.mk true) q)
      have hh (w) : eval (matrixCoords (c.coord w).val) u =
          eval (vec (a*(s*(c.coord w).val)*a⁻¹).val) q := by
        rw [hu,eval_rename,mul_assoc a s]
        rfl
      rw [← funext hh]
      exact WeylCoordinates.eval_mem u _ (WeylCoordinates.entries c)
    have hv' := RegularTorsion.avoiding S.offDiag (fun _ hu => (Finset.mem_offDiag.mp hu).2.2)
      hv (by
        intro w _ hw
        rw [e]
        apply h a ha'
        intro i hi j hj hij
        exact by_contra fun hn => hw (i,j) (Finset.mem_offDiag.mpr ⟨hi,hj,hn⟩) hij) z
    rwa [hz] at hv'
  intro x hx
  rw [← ComponentCentralizer.cent_neutral] at hl hm
  have hx' := (neutral G).mul_mem ((neutral G).inv_mem (left hr he)) hx
  have eq := dense_translate ha.neutral (neutral_idem G) (norm hs) hk hp c hl hm hd _ hx'
  rw [e] at eq
  simpa [mul_assoc] using eq

theorem family (ha : Algebraic G) (hr : r ∈ G) (hs : s ∈ G) (he : s ∈ Component G r)
    (hk : 0 < k) (hp : s^k = 1) (c : TorusChart T) (hl : T ≤ neutral (cent G s))
    (hm : neutral (neutral (cent G s) ⊓ Subgroup.centralizer (T : Set _)) ≤ T) :
    ∃ (I : Type) (F : Family (neutral G) I), ∀ φ : F.ring →ₐ[ℂ] ℂ,
      ∃ a ∈ neutral G, ∃ t ∈ T, neutral (cent G (s*t)) ≤ T ∧
        ∀ i, φ (F.coord i) = vec (r⁻¹*(a*(s*t)*a⁻¹)).val i := by
  obtain ⟨S,hS⟩ := power_weights c hk
  let K := neutral G
  let I := K × {z // Separates S z}
  let a (x : I) := x.1.val
  let z (x : I) := x.2.val
  let f (x : I) := r⁻¹*(a x*(s*(c.coord (z x)).val)*(a x)⁻¹)
  let U := Set.range (fun u x => matrixCoords (a x) u) ∪
    Set.range (fun u x => coords (z x) u) ∪
    Set.range (fun u : S.offDiag => fun x => (difference u.val (z x))⁻¹) ∪
    Set.range (fun i x => vec (f x).val i)
  let A := Algebra.adjoin ℂ U
  have hU : U.Finite := (((Set.finite_range _).union (Set.finite_range _)).union
    (Set.finite_range _)).union (Set.finite_range _)
  have hf (x : I) : f x ∈ K := by
    have h : a x ∈ K := x.1.property
    have ht : (c.coord (z x)).val ∈ K := (neutral_le_self _ (hl (c.coord (z x)).property)).1
    simpa [f,mul_assoc] using K.mul_mem (WeylIndependence.conj_mem (G.inv_mem hr) h)
      (K.mul_mem (left hr he) (K.mul_mem ht (K.inv_mem h)))
  have hentry (i j) : (fun x => (f x).val i j) ∈ A :=
    Algebra.subset_adjoin (Or.inr ⟨(i,j),rfl⟩ : _ ∈ U)
  let F : Family K I :=
    ⟨A,Algebra.FiniteType.adjoin_of_finite hU,f,hf,hentry,
      fun p h => dominant ha hr hs he hk hp c hl hm S p fun b hb w hw => h (⟨b,hb⟩,⟨w,hw⟩)⟩
  refine ⟨I,F,?_⟩
  intro φ
  have hu (u) : (fun x => matrixCoords (a x) u) ∈ A :=
    Algebra.subset_adjoin (Or.inl (Or.inl (Or.inl ⟨u,rfl⟩)) : _ ∈ U)
  have hz (u) : (fun x => coords (z x) u) ∈ A :=
    Algebra.subset_adjoin (Or.inl (Or.inl (Or.inr ⟨u,rfl⟩)) : _ ∈ U)
  have hi (u : S.offDiag) : (fun x => (difference u.val (z x))⁻¹) ∈ A :=
    Algebra.subset_adjoin (Or.inl (Or.inr ⟨u,rfl⟩) : _ ∈ U)
  obtain ⟨b,hb,hb',hb''⟩ := MatrixSpecialization.group (A := A) φ ha.neutral a
    (fun x => x.1.property) hu
  obtain ⟨w,hw,hw'⟩ := specialize (A := A) φ c S z (fun x => x.2.property) hz hi
  refine ⟨b,hb,_,(c.coord w).property,TorsionCoset.central hp (c.coord w).property hl hm
    (hS w hw),fun i => ?_⟩
  have hv := (MatrixValue.constant φ r⁻¹.val).mul
    ((hb'.mul ((MatrixValue.constant φ s.val).mul hw')).mul hb'')
  exact (hv i.1 i.2).value (hentry i.1 i.2)

end Langlands.Stabilization.StandardModel.ComponentFamily

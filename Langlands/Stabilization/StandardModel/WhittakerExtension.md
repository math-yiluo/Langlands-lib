# The automorphic twist on a restricted tensor product of Langlands quotients

Arthur, *The Endoscopic Classification of Representations* (2013), §4.2, pp. 177–179, Lemma 4.2.3 identifies the extension (4.2.8) for a simple parameter $\mu\boxtimes\nu_n$ of degree $N=mn$ with the product of local extensions. Mok, *Endoscopic Classification of Representations of Quasi-Split Unitary Groups*, arXiv:1206.0882v5, §5.4, p. 116, uses the analogous identification for (5.4.7). `WhittakerExtensionStatement` gives the conditional comparison on the algebraic restricted tensor product of the spaces of finite vectors. It takes `WhittakerTwistStatement`, `WhittakerEisensteinStatement` and `WhittakerResidueStatement` as premises.

Write $F$ for the field over which the general linear group is evaluated, so in the quadratic case it is the extension field. Let $N=r+1$ and let $\psi$ be an adelic additive character trivial on $F$. Put $\tau=\sigma\circ\theta$, where $\theta$ is `WhittakerTwist.theta` and `Compatible` means that pullback by $\sigma$ preserves left rational invariance and the Whittaker coefficient at $1$ of every left rationally invariant function. The identity meets this condition in Arthur's case. The use with Mok requires this property for the field automorphism and the chosen character.

## Inputs

* In `Factors` the index set $J$ represents places, grouping the two factors at a split place together in the quadratic case. The local classification input is a family of surjections $q_i:V_i\to W_i$ and invertible operators $T_i,A_i$ satisfying $A_iq_i=q_iT_i$. In the application $T_i$ is the Whittaker-normalized operator on the standard module and $A_i$ its descent as in Arthur §2.1 or Mok §3.2. The local descent equation is the part used here, as in the conclusion of `Langlands.Endoscopy.ArthurQuotientStatement` for a normalized local twist. No genericity of $W_i$ is required. The $T_i$ fix reference vectors $e_i$ at all but finitely many places.
* Write $Q=\bigotimes'_i q_i$ for `projection`, $T=\bigotimes'_i T_i$ for `induced` and $A=\bigotimes'_i A_i$ for `product`. These maps use `RestrictedTensor.Space` with the given finite exceptional set and reference vectors $e_i$ and $q_i e_i$. The standard modules give the common compact picture of induction. For the family $I_z$ of inducing isomorphisms the normalization input at the segment exponent is $I_\rho=T$, before passage to the quotient.
* The remaining Eisenstein inputs come from global automorphic theory. Along each approach of the scheme, eventually `Regular` holds for $E_z,E_{z^\vee},I_z$ and the twist $\tau$. This includes the constant term comparison, irreducibility, equivariance, unfolding and normalization in the proof of (4.2.9). The moving sections satisfy `FiniteVariation`. The discrete realization $B$ embeds the quotient into functions on $\mathrm{GL}_N(\mathbb A_F)$. The paired residue hypothesis of p. 179 is `Paired` for $E$ and $BQ$, on fixed sections for both schemes.

## Conclusion

For every linear automorphism $C$ of the restricted tensor product of the $W_i$,
$$
  \bigl(\forall y,\ B(Cy)=B(y)\circ\tau\bigr)\quad\Longleftrightarrow\quad C=A.
$$
Thus the action on finite vectors at the twisting element is determined, including its scalar. The statement uses only the displayed properties of the models. It does not construct the automorphic representation, prove the analytic inputs or extend the equality by continuity to Hilbert completions. The proof requires no multiplicity formula or endoscopic character identity for the parameter in question.

# Comparing corrected alignments on geometric points

`TorusResolution.Alignment.ToralShift` records a lift of the difference between two alignments. This module derives the homotopy identities from that lift and the identities in `RationalTransport`, `CorrectionPoints` and `CorrectionSecond`.

Write the torus laws additively. Denote the maps of the source resolution by $f,r,v$ and those of the target by $f',r',v'$. The two alignments have maps $(a,b,t,c)$ and $(a',b',t',c')$. A shift consists of $Z,K$ with

$$t'-t=r'(f'Z+Kv),$$

where $Z$ vanishes on the points of $\ker v$ central in the ambient group. Put $H=Zr$. The equations `changeB`, `changeA` and `changeC` are

$$b'-b=f'H+Kvr,\qquad a'-a=Hf,\qquad c'-c=v'r'K.$$

For the first, compose with $r'$ and use the two cover squares. A difference with values in the kernel of $r'$ vanishes since that kernel has bounded exponent and the source torus has divisible geometric points. The second follows by the same argument for $r'f'$, using the stable squares and $vrf=0$. For the third, lift the argument through $v$ and use the quotient squares and $v'r'f'=0$.

Write $Z_\sigma,V_\sigma,W_{\sigma,\tau}$ for the first correction, and use primes for the second. Superscript $\sigma$ on the left denotes conjugation of a morphism. The residual difference is

$$D_\sigma=Z'_\sigma-Z_\sigma+Z-{}^\sigma Z.$$

It varies locally constantly by `GeometricEvaluation.lc_conjugate`. The two normalizations and Galois invariance of centrality show that it vanishes on the central part of $\ker v$. Subtracting the two equations for the Galois discrepancy of $t$ gives `residualRelation`,

$$r'\big(f'D_\sigma+(V'_\sigma-V_\sigma+K-{}^\sigma K)v\big)=0.$$

Thus $r'f'D_\sigma$ kills $\ker v$. The lemma `Alignment.factor_difference` gives $L_\sigma v=D_\sigma$. The factor is unique since $v$ is an fppf quotient, so its local constancy follows from that of $D_\sigma$.

Evaluating this factorization on $r$ at a Galois translate gives `changeU`. For `changeV`, substitute the factorization into `residualRelation`, lift points through $v$ and again cancel $r'$ by divisibility. In terms of the linear parts these identities are

$$Z'_\sigma r-Z_\sigma r={}^\sigma H-H+L_\sigma vr,\qquad V'_\sigma-V_\sigma={}^\sigma K-K-f'L_\sigma.$$

Finally `changeW` expands all three occurrences of $L$ on a lift through $v$. The two `Correction.secondZ` identities eliminate the translates of the two corrections. The terms coming from $Z-{}^\sigma Z$ cancel by the action law, leaving

$$W'_{\sigma,\tau}-W_{\sigma,\tau}=L_{\sigma\tau}-{}^\sigma L_\tau-L_\sigma.$$

The Lean equations apply these linear parts to the translated input, as required by the semilinear transport convention.

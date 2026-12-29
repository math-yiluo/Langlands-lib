# Simple tensors in the fixed adjoint space

Arthur, *The endoscopic classification of representations* (2013), §4.6, p. 226, restricts the adjoint action to the part fixed by a semisimple representative $s$. For a decomposition with factors $\lambda_k,\mu_k,\nu_k$ the restricted multiplicity space is the $+1$ eigenspace of $\lambda_k(s)$. Mok, *Endoscopic classification of representations of quasi-split unitary groups*, arXiv v5, §5.8, pp. 148–149, uses this argument in the endoscopic sign lemma.

`EigenCopiesStatement` takes an adjoint basis `A`. Write its coordinates as $(k,i,j,b)$, where $i$ runs over a basis of the multiplicity space and $(j,b)$ runs over the two parameter factors. `Copies A` counts $(k,i)$ separately. The label of each copy consists of $\mu_k$ and $\nu_k$. The original vectors `plain` are independent and the parameter acts by the corresponding tensor matrices (`Formula`).

Given eigenvector matrices $U_k$ of all $\lambda_k(s)$ with eigenvalue lists $d_k$, the changed vectors are

$$
w_{k,i,j,b}=\sum_a (U_k)_{ai}v_{k,a,j,b}.
$$

These are independent and conjugation by $s$ acts on each by $d_k(i)$. Restricting to the copies with $d_k(i)=1$ gives independent vectors spanning `fixedSpace A s`, the intersection of the original tangent span with the kernel of $\operatorname{Ad}(s)-1$. The parameter acts on these vectors by the same tensor matrices. This identifies the entire fixed representation before any root-number selection. It assumes the spectra and makes no identification with another group's Lie algebra.

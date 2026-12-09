# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Hiai–Ruskai’s center optimality question for all monotone metrics on non-unital CQ qubit channels

## Original statement

    Let $I$ be the $2\times2$ identity and $\sigma_1,\sigma_2,\sigma_3$ the Pauli matrices. For real $\alpha\ge 0$ and $\tau\ne 0$ with $\alpha^2+\tau^2\le 1$, consider the classical–quantum (CQ) qubit channel
    
    $$
    \Phi_{\alpha,\tau}(w_0 I+w_1\sigma_1+w_2\sigma_2+w_3\sigma_3)
    =w_0 I+\alpha w_1\sigma_1+\tau w_0\sigma_3 .
    $$
    
    For $\kappa\in\mathcal K$, write the Riemannian contraction coefficient in (19) as the supremum of
    
    $$
    R_\kappa(\rho,A)=
    \frac{\langle\Phi_{\alpha,\tau}(A),\Omega_{\Phi_{\alpha,\tau}(\rho)}^\kappa(\Phi_{\alpha,\tau}(A))\rangle}
         {\langle A,\Omega_\rho^\kappa(A)\rangle}.
    $$
    
    Does the pair $\rho=I/2$ and $A=t\sigma_1$ attain the supremum for every admissible $(\alpha,\tau)$, every $\kappa\in\mathcal K$, and every real $t\ne0$? In other words, does the following equality hold?
    
    $$
    \eta_\kappa^{\mathrm{Riem}}(\Phi_{\alpha,\tau})=
    R_\kappa(I/2,t\sigma_1).
    $$

## Source or original work

    Fumio Hiai and Mary Beth Ruskai, Contraction coefficients for noisy quantum channels, arXiv:1508.03551v1 (posted 14 August 2015). §6, pp. 19–20, the paragraph immediately following Conjecture 6.3.

## Definitions and assumptions

    The supremum ranges over positive definite trace-one input matrices $\rho\in M_2(\mathbb C)$ and nonzero traceless Hermitian matrices $A\in M_2(\mathbb C)$. Use $\langle X,Y\rangle=\operatorname{Tr}(X^*Y)$. In an orthonormal eigenbasis of a positive definite $\rho$ with eigenvalues $\lambda_i$, the metric operator is
    
    $$
    (\Omega_\rho^\kappa(X))_{ij}
    =\frac{\kappa(\lambda_i/\lambda_j)}{\lambda_j}X_{ij}.
    $$
    
    The class $\mathcal K$ consists of positive operator-convex functions on $(0,\infty)$ with $\kappa(1)=1$ and $x\kappa(x)=\kappa(x^{-1})$ for $x>0$. Equations (8) and (10) represent these kernels by the Borel probability measures $m$ on $[0,1]$.
    
    $$
    \kappa(x)=\int_{[0,1]}\kappa_s(x)\,dm(s),\qquad
    \kappa_s(x)=\frac{1+s}{2}\left(\frac{1}{x+s}+\frac{1}{1+sx}\right).
    $$
    
    For $0<|\tau|<1$ the output states are positive definite on the entire qubit space. At $|\tau|=1$ the parameter condition forces $\alpha=0$. The channel is constant on density matrices, and the output metric is taken on its support as in §2.4, so every ratio is zero.
    
    The Lean target uses $\rho=(I+w\cdot\sigma)/2$ with $\lVert w\rVert^2<1$ and $A=y\cdot\sigma$ with $y\ne0$. It integrates the extreme-kernel quadratic form of Appendix B.2.7, scaled by the same factor at the input and output. It states that every admissible quotient is at most the quotient at $w=0$ and $y=(t,0,0)$, which is itself an admissible pair.

# Proof that E < 443

This proof was found by an AI (see the [README](README.md)) and has not been reviewed by a human mathematician. The steps from Section 3 on are also formalised in Lean, see the [README](README.md#lean-formalisation).

## 1. Setting

Let $B=\mathbb R\mathbf 1\oplus V$ be the real Griess algebra, where $V$ is the irreducible representation of the Monster $M$ of dimension $n=196883$. We scale the product and the form so that every 2A axis $a$ satisfies

```math
a\cdot a=a,\qquad (a,a)=1,\qquad (\mathbf 1,\mathbf 1)=48,\qquad (a,\mathbf 1)=1 .
```

The unit vector in $V$ belonging to $a$ is $w_a=\sqrt{48/47} (a-\mathbf 1/48)$. Let $W$ be the set of all $w_a$, and

```math
r=\min_{|u|=1}\ \max_{w\in W}\ \langle u,w\rangle ,\qquad E=\frac1r .
```

**Theorem.** For every unit vector $u\in V$ there is $w\in W$ with $\langle u,w\rangle>1/443$. Hence $E<443<\sqrt{196883}$.

Multiplication by $a$ has eigenvalues $1,\tfrac14,\tfrac1{32},0$ on $B$ with multiplicities $1, 4371, 96256, 96256$. It does not preserve $V$, but $V$ is the orthogonal sum of $\mathbb R w_a$, the $\tfrac14$-space, the $\tfrac1{32}$-space and the part of the $0$-space orthogonal to $\mathbf 1$, of dimensions $1+4371+96256+96255=n$.

For $u\in V$ and an axis $a$ define

- $X=\langle u,w_a\rangle$,
- $N$ = the squared length of the projection of $u$ to the $\tfrac1{32}$-space of $a$,
- $Q$ = the squared length of the projection of $u$ to the $\tfrac14$-space of $a$.

$X$ has degree 1 in $u$, and $N$ and $Q$ have degree 2. We write $\mathbb E$ for the average over all axes, with $u$ fixed.

## 2. Facts used

1. **Invariants.** The spaces of $M$-invariant homogeneous polynomials on $V$ in degrees $1,2,3,4,5$ have dimensions $0,1,1,2,2$. See Höhn and Seysen [HS], Theorem 2.1. The same numbers follow from the character table of the Monster.
2. **Eigenvalues.** The eigenvalues and multiplicities above: [HS], Proposition 3.2. That paper uses $e=2a$, so there the eigenvalues are $2,\tfrac12,\tfrac1{16},0$.
3. **Pairs of axes.** The nine Norton–Sakuma types, their inner products $p=(a,b)$, and the type of the pair $b,\tau_a b$, where $\tau_a$ is the involution of $a$: [HS], table (18).
4. **Counts.** The number of axes $b$ of each type for a fixed $a$, listed in Dalla Volta, Mastrogiacomo and Spiga [DMS], Section 5, and the transitivity of $M$ on axes.

## 3. The average of any monomial of degree at most five

Put $M_j=\mathbb E[X^j]$ and $R=|u|^2$. For $i+2j+2k=d$ the average $\mathbb E[X^iN^jQ^k]$ is an $M$-invariant polynomial in $u$ of degree $d$. By fact 1 it is

- $0$ if $d=1$, and a multiple of $R$ if $d=2$,
- a multiple of $M_3$ if $d=3$,
- $\alpha R^2+\beta M_4$ if $d=4$,
- $\alpha RM_3+\beta M_5$ if $d=5$.

The coefficients come from two exact calculations.

**(a) The value at an axis.** Take $u=w_b$. Let $p=(a,b)$ and $p'=(b,\tau_a b)$. Then

```math
X=\frac{48p-1}{47},\qquad N=\frac{48}{47}\cdot\frac{1-p'}2,\qquad p=p^2+\frac{47}{48}\Bigl(\frac Q4+\frac N{32}\Bigr).
```

The second formula holds because $\tau_a$ is $-1$ on the $\tfrac1{32}$-space and $+1$ on the others. The third follows from $(a\cdot b,b)=(a,b)$. This gives:

| type | number | $p$ | type of $b,\tau_a b$ | $X$ | $N$ | $Q$ |
|---|---|---|---|---|---|---|
| 1A | 1 | 1 | 1A | 1 | 0 | 0 |
| 2A | 27143910000 | 1/8 | 1A | 5/47 | 0 | 21/47 |
| 2B | 11707448673375 | 0 | 1A | -1/47 | 0 | 0 |
| 3A | 2031941058560000 | 13/256 | 3A | 23/752 | 729/1504 | 6561/48128 |
| 3C | 91569524834304000 | 1/64 | 3C | -1/188 | 189/376 | 0 |
| 4A | 1102935324621312000 | 1/32 | 2B | 1/94 | 24/47 | 45/752 |
| 4B | 1254793905192960000 | 1/64 | 2A | -1/188 | 21/47 | 21/3008 |
| 5A | 30434513446055706624 | 3/128 | 5A | 1/376 | 375/752 | 375/12032 |
| 6A | 64353605265653760000 | 5/256 | 3A | -1/752 | 729/1504 | 849/48128 |

Since $M$ is transitive on axes, averaging over $a$ with $b$ fixed is the same as averaging over $b$ with $a$ fixed. So the value at an axis is a weighted sum over the nine rows.

**(b) The Laplacian in $u$.** The gradients of $X,N,Q$ are pairwise orthogonal, $|\nabla X|^2=1$, $|\nabla N|^2=4N$, $|\nabla Q|^2=4Q$, $\Delta N=2\cdot96256$ and $\Delta Q=2\cdot4371$. Hence

```math
\begin{aligned}\Delta(X^iN^jQ^k)={}&i(i-1)X^{i-2}N^jQ^k\\&+\bigl(2\cdot 96256\,j+4j(j-1)\bigr)X^iN^{j-1}Q^k\\&+\bigl(2\cdot 4371\,k+4k(k-1)\bigr)X^iN^jQ^{k-1}.\end{aligned}
```

Also $\Delta R^2=4(n+2)R$, $\Delta M_4=12R/n$, $\Delta(RM_3)=2(n+6)M_3$ and $\Delta M_5=20M_3$. Here $\Delta M_3=0$, because there is no invariant of degree 1.

Comparing the values and the Laplacians at an axis gives two linear equations for $\alpha,\beta$. With $m_j$ the value of $M_j$ at an axis,

```math
m_3=\frac{1058}{64117508429},\qquad m_4-\frac{3}{n(n+2)}=\frac{901877544}{7839514070608755535},\qquad 20m_3-(2n+12)m_5=-\frac{99058561632}{201264153666038281}.
```

None of these is zero. So $M_3\ne0$, the polynomials in each degree are independent, and the equations have a unique solution.

## 4. The certificate

Let

```math
g=\Bigl(1,\ 444X,\ 444^2X^2,\ 250\bigl(N-\tfrac{96256}n\bigr),\ 300\bigl(Q-\tfrac{4371}n\bigr)\Bigr)^T,
```

```math
L=\begin{pmatrix}10000&8019&2226&-9405&3628\\
8019&x&1829&-7389&3414\\
2226&1829&y&z&827\\
-9405&-7389&z&8869&-3344\\
3628&3414&827&-3344&1542\end{pmatrix},
```

```math
x=\tfrac{17683160421619216153272821}{2336359724146532876022},\qquad y=\tfrac{2980301735560312675}{5963553793866816},\qquad z=-\tfrac{15843590546193528031}{7582907997504000}.
```

The leading principal minors of $L$, rounded down, are $10000$, $11382444$, $28984764$, $54652899$, $105095735$. They are positive, so $L$ is positive definite.

Suppose that some unit vector $u$ satisfies $X\le 1/443$ for every axis. Then

```math
P=\Bigl(\frac1{443}-X\Bigr)\,g^TLg\ \ge\ 0
```

for every axis, so $\mathbb E[P]\ge0$. But $P$ has degree at most five in $u$. By Section 3, for $|u|=1$,

```math
\mathbb E[P]=c_0+c_1M_3+c_2M_4+c_3M_5
```

with explicit rational numbers $c_i$. The entries $x,y,z$ were chosen so that $c_1=c_2=c_3=0$ exactly, and then

```math
\mathbb E[P]=c_0=-\frac{132927907280816716220888524}{29734767627875381033895933}\approx-4.47045<0 .
```

This is a contradiction. So for every unit $u$ we have $\max_w\langle u,w\rangle>1/443$. This maximum is a continuous function of $u$ and the unit sphere is compact, so its minimum $r$ is attained and $r>1/443$. $\qquad\blacksquare$

## 5. Better constants

The same argument with other matrices $L$ gives $E<419$ and $E<418.27$. These matrices are in [`verify.py`](verify.py). By a numerical estimate, this family of certificates stops at about $418.2691$.

## 6. Consistency checks

`verify.py` also checks some identities that the proof does not use. The averages of $X$, $X^2$, $N$, $Q$ at an axis are $0$, $1/n$, $96256/n$, $4371/n$. If $Z=\tfrac{47}{48}X^2+\tfrac Q4+\tfrac N{32}-\tfrac1{48}$, which for unit $u$ is $(u\cdot u,a)-\tfrac1{48}$, then the averages of $Z$, $Z^2$, $XZ$, $X^2Z$, $XZ^2$ and $X^3Z$ satisfy the relations forced by the Griess product. All of them hold exactly.

## References

- [HS] G. Höhn and M. Seysen, *The Monster by Moments: Orders and simplicity from the Griess algebra*, preprint, 19 December 2026, <https://hexagonmath.org/abs/2612.04198>.
- [DMS] F. Dalla Volta, F. Mastrogiacomo and P. Spiga, *On the strong connectivity of the 2-Engel graphs of almost simple groups*, 2023, <https://arxiv.org/abs/2304.09610>.
- J. Eadon, *The Eadon Conjecture*, <https://eadon.com/jim-eadon-conjecture/>.

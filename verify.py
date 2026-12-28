"""Exact check of the certificates in proof.md: E < 443, E < 419 and E < 418.27.

Pure Python, rational arithmetic only. Do not run with -O: the checks are assertions.
Input: the facts about the Monster listed in Section 2 of proof.md. In degree 4 the
moments are computed from sphere averages instead of the Laplacian (equivalent)."""
from fractions import Fraction as F
from itertools import product
n, tN, tQ = 196883, 96256, 4371
# class: (number of axes, (a,b), class of the square of tau_a tau_b)
C = {'1A':(1,F(1),'1A'), '2A':(27143910000,F(1,8),'1A'), '2B':(11707448673375,F(0),'1A'),
 '3A':(2031941058560000,F(13,256),'3A'), '3C':(91569524834304000,F(1,64),'3C'),
 '4A':(1102935324621312000,F(1,32),'2B'), '4B':(1254793905192960000,F(1,64),'2A'),
 '5A':(30434513446055706624,F(3,128),'5A'), '6A':(64353605265653760000,F(5,256),'3A')}
W = sum(c[0] for c in C.values()); assert W == 97239461142009186000
rows = []
for c, ip, s in C.values():
    X = (48*ip-1)/47; b32 = (1-C[s][1])/2; b4 = 4*(ip-ip**2-b32/32)
    rows.append((F(c, W), X, F(48,47)*b32, F(48,47)*b4))
ax = lambda i,j,k: sum(p*X**i*N**j*Q**k for p,X,N,Q in rows)      # value of the moment at an axis
assert (ax(1,0,0), ax(2,0,0), ax(0,1,0), ax(0,0,1)) == (0, F(1,n), F(tN,n), F(tQ,n))
assert ax(3,0,0) != 0
def sph(i,j,k):                                                   # average over the unit sphere
    def rise(d,r):                                                # E of (chi^2_d)^r
        v = 1
        for t in range(r): v *= d+2*t
        return v
    if i % 2: return F(0)
    return F(rise(1,i//2)*rise(tN,j)*rise(tQ,k), rise(n,i//2+j+k))
def lap(i,j,k):                                                   # Laplacian of X^i N^j Q^k, evaluated at an axis
    r = F(0)
    if i > 1: r += i*(i-1)*ax(i-2,j,k)
    if j: r += (2*tN*j+4*j*(j-1))*ax(i,j-1,k)
    if k: r += (2*tQ*k+4*k*(k-1))*ax(i,j,k-1)
    return r
def mom(i,j,k):
    """coordinates w.r.t. (1, T, M4, M5): T = mean X^3 / (its value at an axis), M4 = mean X^4, M5 = mean X^5"""
    d = i+2*j+2*k
    if d == 0: return (F(1),0,0,0)
    if d == 1: return (F(0),0,0,0)
    if d == 2: assert sph(i,j,k) == ax(i,j,k); return (ax(i,j,k),0,0,0)
    if d == 3: return (F(0),ax(i,j,k),0,0)
    if d == 4:
        b = (ax(i,j,k)-sph(i,j,k))/(ax(4,0,0)-sph(4,0,0)); return (sph(i,j,k)-b*sph(4,0,0),0,b,0)
    if d == 5:   # F = a|u|^2 T + b M5 ; Laplacian: (2n+12)a + 20 m3 b
        m3, m5 = ax(3,0,0), ax(5,0,0)
        b = (lap(i,j,k)-(2*n+12)*ax(i,j,k))/(20*m3-(2*n+12)*m5); return (0,ax(i,j,k)-b*m5,0,b)
def mul(p,q):
    r = {}
    for (a,c),(b,d) in product(p.items(), q.items()):
        t = tuple(x+y for x,y in zip(a,b)); r[t] = r.get(t,0)+c*d
    return r
def E(p):
    v = [F(0)]*4
    for t,c in p.items(): v = [x+c*y for x,y in zip(v, mom(*t))]
    return v
# consistency with the Griess product: Z = <u*u, w>
X1 = {(1,0,0):F(1)}; X3 = {(3,0,0):F(1)}
Z = {(2,0,0):F(47,48),(0,0,1):F(1,4),(0,1,0):F(1,32),(0,0,0):F(-1,48)}
T = [n*x for x in E(mul(X1,Z))]; q = [n*x for x in E(mul(Z,Z))]; c = mom(3,0,0)[1]/T[1]
assert E(Z) == [0]*4 and E(mul(mul(X1,X1),Z)) == [c*x for x in q]                    # mean X^2 Z = c q (u*u rescaled by sqrt(47/48))
B = 1/q[2]; A = -q[0]*B; p = [x/c for x in E(mul(X1,mul(Z,Z)))]                       # M4 = A + B q
assert E(mul(X3,Z)) == [A*x+B*y for x,y in zip(T,p)]                                  # mean X^3 Z = A T + B p
print('moment identities hold exactly')
one = {(0,0,0):F(1)}
g = [one, {(1,0,0):F(444)}, {(2,0,0):F(444**2)},
     {(0,1,0):F(250),(0,0,0):F(-250*tN,n)}, {(0,0,1):F(300),(0,0,0):F(-300*tQ,n)}]
def check(inv, L, free):
    """max X <= 1/inv for some u would give  sum L_ij mean((1/inv-X) g_i g_j) >= 0 ; show it is a negative constant"""
    L = [[F(x) for x in r] for r in L]
    assert all(L[i][j] == L[j][i] for i in range(5) for j in range(5))
    M = [[E(mul({(0,0,0):F(1,inv),(1,0,0):F(-1)}, mul(a,b))) for b in g] for a in g]
    S = lambda a: sum(L[i][j]*M[i][j][a] for i in range(5) for j in range(5))
    G = [[M[i][j][a]*(1 if i==j else 2) for i,j in free]+[-S(a)] for a in (1,2,3)]
    for i in range(3):
        k = next(r for r in range(i,3) if G[r][i]); G[i],G[k] = G[k],G[i]
        G[i] = [x/G[i][i] for x in G[i]]
        for r in range(3):
            if r != i: G[r] = [x-G[r][i]*y for x,y in zip(G[r],G[i])]
    for (i,j),r in zip(free,G):
        L[i][j] += r[3]
        if i != j: L[j][i] += r[3]
    assert [S(1),S(2),S(3)] == [0,0,0] and S(0) < 0
    R = [r[:] for r in L]; piv = []
    for i in range(5):
        assert R[i][i] > 0; piv.append(R[i][i])
        for r in range(i+1,5):
            f = R[r][i]/R[i][i]; R[r] = [x-f*y for x,y in zip(R[r],R[i])]
    print(f'E < {float(inv):g}: OK. constant = {float(S(0)):.6g}, pivots', [f'{float(x):.6g}' for x in piv], 'solved', [f'{float(L[i][j]):.14g}' for i,j in free])
assert 443**2 < n
check(443, [[10000,8019,2226,-9405,3628],[8019,7569,1829,-7389,3414],[2226,1829,500,-2089,827],[-9405,-7389,-2089,8869,-3344],[3628,3414,827,-3344,1542]], [(1,1),(2,2),(2,3)])
check(419, [[73056597,63310459,17201691,-85416126,38221386],[63310459,67723569,14970195,-72884153,40822868],[17201691,14970195,4068331,-20118360,9038322],[-85416126,-72884153,-20118360,100000000,-44007030],[38221386,40822868,9038322,-44007030,24643314]], [(1,1),(2,3),(4,4)])
check(F(41827,100), [[71847702640,62457902316,17007477076,-84722665273,38095475609],[62457902316,66853232133,14841148703,-72557939754,40780242653],[17007477076,14841148703,4026203425,-20050265173,9052168927],[-84722665273,-72557939754,-20050265173,100000000219,-44255687806],[38095475609,40780242653,9052168927,-44255687806,24875982043]], [(0,2),(1,3),(3,3)])

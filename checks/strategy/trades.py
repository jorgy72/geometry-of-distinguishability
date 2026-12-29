"""Build and verify the paired binary experiments. Pure Python 3.11+.

Sets are bit masks. Signed supports >0 use the even class in E, <0 the odd.
Columns are always named by their position in the same list in both tables.
No external data, search server, or LP solver.
"""
from __future__ import annotations
from math import comb, prod, ceil, log2
from fractions import Fraction as F
from collections import Counter
from itertools import combinations, chain
from dataclasses import dataclass
import sys

def allbits(n): return (1<<n)-1
def bits(k):
    while k:
        a=k&-k
        yield a.bit_length()-1
        k-=a

def sub(S,j): return (sum(1<<i for i in a) for a in combinations(bits(S),j))
def pop(S): return S.bit_count()
def parity(S): return pop(S)%2
def ceil_log(n): return (n-1).bit_length()


def add_trade(mu,S,t):
    """Unit mass at S, canceled on all intersections of size ≤t, even empty."""
    n=pop(S)
    assert n>t
    mu[S]+=1
    for j in range(t+1):
        u=(-1)**(t-j+1)*comb(n-j-1,t-j)
        for a in sub(S,j):mu[a]+=u


def symmetrize(mu,n):
    z=allbits(n)
    out=Counter(mu)
    for k,v in mu.items():out[k^z]+=v
    return out


def signed_check(mu,n,r,max_terms=60_000_000):
    """Fast check using only nonzero terms. Accepts a missing empty support."""
    mu={k:v for k,v in mu.items() if v}
    assert max(mu)<=allbits(n)
    count=0
    for j in range(1,min(n,r)+1):
        if sum(comb(pop(a),j) for a in mu)>max_terms:break
        coeff=Counter()
        for a,w in mu.items():
            for i in sub(a,j):coeff[i]+=w
        assert not any(coeff.values()),(j,[(i,x) for i,x in coeff.items() if x][:3])
        count+=comb(n,j)
    return count


def mobius(n,r):
    assert n>r>=2
    mu=Counter()
    add_trade(mu,allbits(n),r)
    mu.pop(0)
    return mu


def labels(n,mm=None):
    if mm is None:mm=ceil_log(n)
    return [sum(((i>>b)&1)<<i for i in range(n)) for b in range(mm)]


def normalized_id(n,r):
    mu=Counter()
    order=labels(n)
    assert n>=r+2 and min(map(pop,order))>r
    for a in [*order,allbits(n)]:add_trade(mu,a,r)
    mu.pop(0,None)
    return mu,order


def ordered_buckets(n,r,L):
    """Membership tests followed by balanced search within each bucket.
    Asks all except the last bucket. The second output is a search recipe.
    """
    t=2*(r//2)
    assert r>=2 and 1<=L<=n and n//L>t
    mu=Counter()
    small=set()
    def place(a):
        if pop(a)>t:add_trade(mu,a,t)
        else:small.add(a)
    def half(a):
        if pop(a)==1:return next(bits(a))
        b=sum(1<<i for i in list(bits(a))[:pop(a)//2])
        place(b)
        return (b,half(b),half(a^b))
    def span(j):return allbits((j+1)*n//L)^allbits(j*n//L)
    groups=[span(j) for j in range(L)]
    for S in groups[:-1]:place(S)
    split=[half(a) for a in groups]
    if r%2:mu=symmetrize(mu,n)
    mu.pop(0,None)
    return mu,(groups,split,small)


# Elementary construction of a binary orthogonal array. Only used at small m.
# An irreducible polynomial is found by trial division in F2[X].
def rem(a,b):
    while a.bit_length()>=b.bit_length():
        a^=b<<(a.bit_length()-b.bit_length())
    return a


def binary_field_polynomial(m):
    assert m>=1
    for u in range((1<<m)|1,1<<(m+1),2):
        if all(rem(u,b)!=0 for b in range(2,1<<(m//2+1))):return u
    raise AssertionError(m)


def orthogonal(n,q):
    m=ceil_log(n)
    f=binary_field_polynomial(m)
    def times(a,b):return rem(sumxor(a<<i for i in bits(b)),f)
    def key(i):
        k=1
        x=i
        for l in range(q):
            k|=x<<(1+m*l)
            x=times(times(x,i),i)
        return k
    columns=[key(i) for i in range(n)]
    vectors={0}
    for bit in range(1+m*q):
        word=sum(((v>>bit)&1)<<i for i,v in enumerate(columns))
        if word not in vectors:vectors.update([a^word for a in vectors])
    assert len(vectors)<=2*(1<<m)**q and set(labels(n))<=vectors
    return vectors


def sumxor(it):
    x=0
    for u in it:x^=u
    return x


def K(n,d,k):
    return sum((-1)**j*comb(k,j)*comb(n-k,d-j) for j in range(d+1))


def coefficients(n,q,R):
    """Sum a[d] K_d(k) equals R/2 times the polynomial with roots 2,4,...,2q."""
    assert n>=2*q
    rows=[[F(K(n,d,k)) for d in range(q+1)]+[F(R,2)*prod(F(2*i-k,2*i) for i in range(1,q+1))]
          for k in range(q+1)]
    for i in range(q+1):
        j=next(j for j in range(i,q+1) if rows[j][i])
        rows[i],rows[j]=rows[j],rows[i]
        rows[i]=[v/rows[i][i] for v in rows[i]]
        for j in range(q+1):
            if j!=i:
                rows[j]=[x-rows[j][i]*y for x,y in zip(rows[j],rows[i])]
    a=[row[-1] for row in rows]
    for k in range(2*q+1):
        assert sum(a[d]*K(n,d,k) for d in range(q+1))==F(R,2)*prod(F(2*i-k,2*i) for i in range(1,q+1))
    assert a[-1]==F(R,2*4**q)
    return a


def sparse_dense(n,r):
    q=r//2
    assert n>2*q and min(min(pop(x),n-pop(x)) for x in labels(n))>q
    dense=orthogonal(n,q)
    R=len(dense)
    a=coefficients(n,q,R)
    from math import lcm
    c=lcm(*(x.denominator for x in a))
    if c>1:
        # Disjoint translates, when the base array is too small to clear denominators.
        base=dense.copy()
        for y in range(1,1<<n):
            if y in dense:continue
            dense.update({v^y for v in base})
            if len(dense)==c*R:break
        assert len(dense)==c*R
        a=coefficients(n,q,len(dense))
    assert all(x.denominator==1 for x in a)
    mu=Counter(dense)
    for j,w in enumerate(a):
        for B in sub(allbits(n),j):
            mu[B]-=int(w)
            mu[allbits(n)^B]-=int(w)
    mu.pop(0,None)
    assert all(val==1 for S,val in mu.items() if min(pop(S),n-pop(S))>q)
    aa=labels(n)
    assert all(mu[k]==1 for k in aa)
    return mu,(aa,len(dense),list(map(int,a)))


@dataclass(frozen=True)
class Gate:
    S:int
    sign:int
    marker:int


def codewords(size,h):
    """Distinct markers, unit words first so a small list can expose all bits."""
    if size==0:return
    yield 0
    made=1
    for i in range(h):
        if made==size:return
        yield 1<<i
        made+=1
    for i in range(1,1<<h):
        if made==size:return
        if pop(i)>1:
            yield i
            made+=1
    assert made==size


def marked(mu,r,extra=True,required=()):
    """Turn a signed multiset into distinct probes. Optional plus-minus pairs
    supply wanted small positive gates without changing the signed moments.
    """
    h=ceil_log(max(1,max(map(abs,mu.values()))))
    count=r*h+int(extra)
    full=allbits(count)
    def generate():
        for S in sorted(mu.keys()|set(required)):
            val=mu.get(S,0)
            for w in codewords(abs(val),h):
                sign=1 if val>0 else -1
                if w==0:
                    yield Gate(S,sign,full)
                else:
                    for U in range(1,1<<r):
                        word=sum(w<<(h*j) for j in bits(U))
                        yield Gate(S,sign*(1 if parity(U) else -1),full^word)
            if S in required and val<=0:
                # Need a positive probe. If the negative probe with the same
                # marker pattern is present, the bank gadget may already give one.
                if val==0:
                    yield Gate(S,1,full)
                    yield Gate(S,-1,full)
                elif val==-1:
                    # Handled before calling this generator, by splitting that
                    # one negative occurrence as well. See make_id.
                    raise ValueError('a reserved sign is needed')
    return h,count,generate()


def required_adjust(mu,r,required):
    """Small negative supports of weight -1 need both signs for the search.
    Replace occurrence index 0 by index 1, expanding a full marker gadget.
    """
    h=ceil_log(max(2,max(map(abs,mu.values()))))
    count=r*h+1;full=allbits(count)
    def stream():
        for S in sorted(mu.keys()|set(required)):
            val=mu.get(S,0)
            if not val and S in required:
                yield Gate(S,1,full)
                yield Gate(S,-1,full)
            for w in codewords(abs(val),h):
                if val==-1 and S in required:w=1
                sign=1 if val>0 else -1
                if w==0:yield Gate(S,sign,full)
                else:
                    for U in range(1,1<<r):
                        word=sum(w<<(h*j) for j in bits(U))
                        yield Gate(S,sign*(1 if parity(U) else -1),full^word)
    return h,count,stream()


@dataclass
class Pair:
    n:int
    r:int
    s:int
    A:list[int]
    B:list[int]
    heads:list[Gate]
    extra:int
    full:bool
    address:int
    pad:bool=False

    @property
    def N(self):return (self.n*(1<<self.s)+self.extra+int(not self.full))<<(int(self.pad))
    @property
    def P(self):return len(self.A)
    @property
    def width(self):return ceil_log(self.n)
    @property
    def start(self):
        return self.s+((self.s-1)*self.width+self.address if self.full else 0)+int(self.pad)


def shift(S,n):return S<<n


def lifts(n,r,s,mu,full,required=(),pad=False,cap=500_000):
    assert n>1 and r>=2 and s>=2
    if required:
        h,m,elements=required_adjust(mu,r,required)
    else:
        h,m,elements=marked(mu,r,full)
    estimated=sum(1+(abs(v)-1)*allbits(r) for v in mu.values() if v)
    if estimated>cap:raise ValueError(f'{estimated} gates beyond cap')
    gates=list(elements)
    assert len(gates)==len(set(gates))
    k=1<<s
    marker=lambda a:shift(a,n*k)
    # order all x=0, then all x=1 in binary, etc., then markers (& null for cover)
    up=lambda S:sum(S<<(n*x) for x in range(k) if not parity(x))
    down=lambda S:sum(S<<(n*x) for x in range(k) if parity(x))
    Q=[sum(allbits(n)<<(x*n) for x in range(k) if x>>j&1)|marker(allbits(m)) for j in range(s)]
    common=Q.copy()
    length=ceil_log(n+m)
    if full:
        for col in Q:
            for mask in labels(n+m,ceil_log(n)):
                low=mask&allbits(n)
                common.append(col&(up(low)|down(low)|marker(mask>>n)))
        # For tiny examples markers may overflow the principal address width.
        # Those high bits are common to every group. Include each only once.
        common.extend(marker(mask>>n) for mask in labels(n+m,length)[ceil_log(n):])
    A=common.copy();B=common.copy()
    for g in gates:
        a=up(g.S)|marker(g.marker)
        b=down(g.S)|marker(g.marker)
        A.append(a if g.sign>0 else b)
        B.append(a if g.sign<0 else b)
    ans=Pair(n,r,s,A,B,gates,m,full,length)
    if pad:
        assert full
        N=ans.N
        def expand(M):return [allbits(N)<<N]+[c|((allbits(N)^c)<<N) for c in M]
        ans.A=expand(ans.A);ans.B=expand(ans.B);ans.pad=True
    return ans


def transpose(cols,count):
    # Byte arrays avoid repeated huge shifts when the catalogue is wide.
    out=[bytearray((len(cols)+7)//8) for i in range(count)]
    for j,c in enumerate(cols):
        p,t=divmod(j,8)
        for i in bits(c):
            out[i][p] |= 1<<t
    return [int.from_bytes(x,'little') for x in out]


def validity(T):
    for cols in (T.A,T.B):
        assert len(cols)==len(set(cols))==T.P and all(cols)
        if T.full:
            z=set(cols)
            assert all((allbits(T.N)^a) not in z for a in cols)
        if T.pad:assert all(pop(c)*2==T.N for c in cols)
        states=transpose(cols,T.N)
        assert len(set(states))==T.N
        if not T.full:
            assert states[-1]==0
            assert all(states[:-1])


def united(cols):
    hit=0
    for c in cols:hit|=c
    return hit


def signed_members(T):
    return {(g.S,g.sign):j for j,g in reversed(list(enumerate(T.heads,T.start)))}


def cover_witnesses(T):
    assert not T.full and not T.pad
    n,r,s=T.n,T.r,T.s
    nblocks=(n+r-1)//r
    named=signed_members(T)
    big=named[(allbits(n),1)]
    small=[named[(sum(1<<((k+j)%n) for j in range(r)),-1)]
           for k in range(0,n,r)]
    optE=[big,*list(range(s))] if s<nblocks else [big,*small]
    optH=[big,*small]
    for M,panel in [(T.A,optE),(T.B,optH)]:
        assert united(M[j] for j in panel)==allbits(T.N-1)
    assert [len(optE),len(optH)]==[1+min(nblocks,s),1+nblocks]
    for j in range(T.s,T.P):
        assert pop(T.B[j]&allbits(n))<=r
        assert not ((T.B[j]&allbits(n)) and ((T.B[j]>>n)&allbits(n)))
    return optE,optH


def id_witness(T,recipe,bucket=False):
    assert T.full
    n=T.n
    available=signed_members(T)
    common=list(range(T.start))
    if bucket:
        groups,split,small=recipe
        chosen=list(groups[:-1])
        def walk(plan):
            if type(plan)==int:return
            chosen.append(plan[0]);walk(plan[1]);walk(plan[2])
        for node in split:walk(node)
    else:chosen=recipe
    selected=common+[available[(a,1)] for a in chosen]
    assert len(set(transpose([T.A[j] for j in selected],T.N)))==T.N
    maxdepth=0
    for i in range(T.N):
        y=0
        use=int(T.pad)
        def ask(j):
            nonlocal use
            use+=1
            return ((T.A[j]>>i)&1)^y
        if T.pad:y=T.A[0]>>i&1
        x=sum(ask(int(T.pad)+j)<<j for j in range(T.s))
        if x:
            j=next(bits(x))
            pos=int(T.pad)+T.s+j*T.width
            high=int(T.pad)+T.s+T.s*T.width
            label=sum(ask(pos+b)<<b for b in range(T.width))
            label+=sum(ask(high+b-T.width)<<b for b in range(T.width,T.address))
        elif bucket:
            for b,a in enumerate(groups):
                if b==len(groups)-1 or ask(available[(a,1)]):break
            entry=split[b]
            while type(entry)!=int:
                a,left,right=entry
                entry=left if ask(available[(a,1)]) else right
            label=entry
        else:label=sum(ask(available[(a,1)])<<b for b,a in enumerate(recipe))
        j=x*n+label if label<n else n*(1<<T.s)+label-n
        assert i==j+(T.N//2)*y
        maxdepth=max(maxdepth,use)
    b=max(min(pop(v&allbits(n)),n-pop(v&allbits(n))) for v in T.B)
    assert b>0
    return len(selected),maxdepth,b,(n-1+b-1)//b

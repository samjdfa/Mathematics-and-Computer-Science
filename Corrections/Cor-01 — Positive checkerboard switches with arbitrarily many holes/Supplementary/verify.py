"""Elementary checks for the two-page version. Python 3.10+."""
from itertools import permutations, product, combinations
from math import comb

if not __debug__:
    raise RuntimeError("Enable assertions.")

def pattern(q):
    n=2*q+2
    ops=[(0,1,0,n-1),(2,3,0,n-1)]+[(0,3,2*h-1,2*h) for h in range(1,q+1)]
    D=[[0]*n for _ in range(4)]
    for i,k,a,b in ops:
        for x,y,delta in ((i,a,1),(i,b,-1),(k,a,-1),(k,b,1)):
            assert D[x][y]==0
            D[x][y]=delta
    assert sum(x!=0 for row in D for x in row)==4*(q+2)
    assert not any(map(sum,D)) and not any(map(sum,zip(*D)))
    gaps=[[sum(sum(row[:j]) for row in D[:i]) for j in range(1,n)] for i in range(1,4)]
    assert gaps==[[int(i!=1)+j%2 for j in range(n-1)] for i in range(3)]
    assert sum(x==0 for x in gaps[1][1:-1])==q-1
    return n,ops,D

def apply(A,ops,D):
    S=[row[:] for row in A]
    for i,k,a,b in ops:
        assert (S[i][a],S[i][b],S[k][a],S[k][b])==(0,1,1,0)
        S[i][a],S[i][b],S[k][a],S[k][b]=1,0,0,1
    assert S==[[x+d for x,d in zip(r,s)] for r,s in zip(A,D)]

for q in range(2,25):
    n,ops,D=pattern(q)
    if q==2:
        free=[(i,j) for i in range(4) for j in range(n) if D[i][j]==0]
        assert len(free)==8
        tests=0
        for bits in product(range(2),repeat=8):
            A=[[int(x<0) for x in row] for row in D]
            for (i,j),bit in zip(free,bits):
                A[i][j]=bit
            for order in permutations(ops):
                apply(A,order,D)
                tests+=1
        assert tests==6144
        print("All 256 fillings in all 24 orders passed.")
        printed=[list(map(int,t)) for t in ("001011","111000","000111","110100")]
        target=[list(map(int,t)) for t in ("110100","011001","100110","001011")]
        assert [[x+d for x,d in zip(r,s)] for r,s in zip(printed,D)]==target
        print("The displayed matrices give the specified difference.")
    if q<=7:
        regular=0
        for second in combinations(range(1,n-1),q):
            A=[[int(x<0) for x in row] for row in D]
            for j in range(1,n-1):
                A[1][j]=int(j in second)
                A[2][j]=1-A[1][j]
            assert all(sum(r)==q+1 for r in A) and all(sum(c)==2 for c in zip(*A))
            apply(A,ops,D)
            regular+=1
        assert regular==comb(2*q,q)
        print(f"q={q} regular pairs constructed: {regular}")
print("Disjoint supports and grid formulas passed through q=24.")

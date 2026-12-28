"""Independent finite replay of the quotient in fixed tape coordinates."""
from math import isqrt
A = """
1LM 0RK
0LF 1RG
0LL 1LC
0LA 0RM
1LB 0LJ
1RL 1LA
0RK 1RH
0RK 1RI
0LC 1RH
1LL 1LJ
0RD 1RN
0RK 1LC
1LE 1RM
--- 1RB
""".split()

def run(s, t, n):
    h = 0
    for _ in range(n):
        w,d,s = A[2*(ord(s)-65)+(h in t)]
        assert w != "-"
        (t.add if w=="1" else t.discard)(h)
        h += 1 if d=="R" else -1
    return s,{v-h for v in t}

def pair(p,q):
    return "K",set(range(p+q+3))-{p+1}

def prime(n):
    return n>=2 and all(n%i for i in range(2,isqrt(n)+1))

def passes(n):
    return n==2 or n%2==1

def main():
    assert run("A",set(),32)==pair(2,2)
    for q in range(100):
        assert run(*pair(1,q),6)==("N",{-1}|set(range(1,q+2)))
    wrong = []
    for p in range(2,65):
        for q in range(2,65):
            go = passes(p) and passes(q)
            if go:
                assert run(*pair(p,q),4*(p+q)+20)==pair(p+q,2)
            else:
                n = 4*p+10 if not passes(p) else 4*p+2*q+14
                assert run(*pair(p,q),n)==pair(p-1,q+1),(p,q,n)
            if go!=(prime(p) and prime(q)):
                wrong.append((p,q))
    print("32 boot; 100 unit inputs; 3969 pairs")
    print("first disagreements", sorted(wrong,key=max)[:6],"total",len(wrong))
    for i in range(12):
        n=72*i*i+354*i+376
        assert run("A",set(),n)==pair(9+6*i,3)
        print("blank",n,(9+6*i,3))

if __name__=="__main__":
    if not __debug__: raise RuntimeError("Enable assertions")
    main()

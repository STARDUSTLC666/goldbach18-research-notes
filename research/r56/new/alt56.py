"""Direct simulation of the finite-prime machine from a completely blank tape."""
table="1RP 1LF 0LA 1RG 0LP 1LC 0LF 0RQ 1LB 0LJ 1LQ 0RO 0RO 1RH 0RO 1RI 0LC 1RK 1LP 1LJ 0RO 1RL 0LC 1RM 0RO 1RN 0LC 1RI 0RD 1RR 0RO 1LC 1LE 1RQ --- 1RB".split()
x=0
s='F'
a=set()
visits=[]
for i in range(5000):
    ink={j-x for j in a}
    if s=='O' and 0 in ink:
        p=0
        while p+1 in ink:p+=1
        q=len(ink)-p-2
        if p>=1 and q>=2 and set(range(p+q+3))-{p+1}==ink:
            visits.append((i,p,q))
    z=table[2*(ord(s)-65)+int(x in a)]
    if z=='---':break
    (a.add if z[0]=='1' else a.discard)(x)
    x+=1 if z[1]=='R' else -1
    s=z[2]
assert s=='R' and ink=={-1}|set(range(1,17))
assert visits[0]==(32,2,2)
print('step p q')
for row in visits:print(*row)
print('halt',i,'H(16)')

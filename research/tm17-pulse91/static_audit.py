"""Independent bounded audit of P visits. See SparkStatic.lean for all times."""
import itertools

base = '1RA1RK_0LM0RB_0RE1RC_0RQ1RC_0LE1LP_0RF1LM_0LG1LH_0LH0LI_0RA1RL_0RD0RO_1RN1RD_0RL1RF_1LG1RB_0RN0RB_1LO0LP_0LJ1LP_1LO1RL'
m = {chr(65+j)+str(b):s[3*b:3*b+3] for j,s in enumerate(base.split('_')) for b in (0,1)}

def run(table,T):
    q,h,w='A',0,set()
    for i in range(T+1):
        tag = q+str(int(h in w))
        yield i,tag,tuple(sorted(j-h for j in w))
        step = table[tag]
        if step=='---':break
        (w.add if step[0]=='1' else w.discard)(h)
        h += 1 if step[1]=='R' else -1
        q = step[2]

seen = 0
for a in ['---']+[''.join(k) for k in itertools.product('01','LR','ABCDEFGHIJKLMNOPQ')]:
    for t,tag,bits in run(dict(m,A0=a),100):
        if tag[0]=='P':
            seen+=1
            assert t in (1,3,5,7) and tag=='P0'
            assert 1 not in bits or (2 not in bits and 3 not in bits)
            print('A0',a,'step',t,tag,'ones',bits)
print('A0 replacements checked (including the original and no action): 69. P visits through step 100:',seen)
k=0
moment=78
for t,tag,bits in run(dict(m,A0='1RO',D0='1RA'),1000):
    if t in (37,53):
        p,q=(2,2) if t==37 else (1,4)
        assert tag=='P1' and bits==tuple(range(-p,1))+tuple(range(2,q+3))
        print('Two edits: step',t,'pair',p,q,'ones',bits)
    if t==moment:
        assert tag=='P0' and bits==tuple(range(1,k+10))
        if k<5:print('Two edits: step',t,'solid block length',k+9)
        moment+=25+2*k
        k+=1
print('Solid blocks checked through step 1000:',k)

"""Independent two-stack simulation, counting transitions by run length."""
from pathlib import Path
from hashlib import sha256
import re

# Same 36 actions as New18.action in R18/machine/Base.lean
source = """1RA 1RK 0RB 1LM 1LP 1RC 0RO 1LQ 0RJ 1LE 0LM 0RF 0LG 1LH 0LH 0LI 0RA 1RL 1RM 0RO 1RN 1RD 0RL 1RB 1LG 1RF 0RN 0RF 0RC 1RM 1LP 0LR 0LD 1LQ 1RE 1LR"""
codes=source.split()
assert len(codes)==36
for base in [Path(__file__).resolve().parents[1]]:
    candidates=list(base.glob('R58/**/machine/Base.lean'))
    if candidates:
        assert len(candidates)==1
        src=candidates[0].read_text()
        actions=re.findall(r'\| \.([A-R]), (true|false) => \((true|false),(true|false),\.([A-R])\)',src)
        assert [(p,b) for p,b,*_ in actions]==[(chr(65+i),b) for i in range(18) for b in ('false','true')]
        assert codes==[str(int(w=="true"))+"LR"[d=="true"]+q for p,b,w,d,q in actions]

def end(x):
    return 5*(2*x+15)**5//432

R=L=pos=0
s='R'
records=[bytearray(end(x)+7) for x in range(17)]
for i in range(1,end(16)+7):
    w,d,s=codes[2*(ord(s)-65)+(R&1)]
    if 0<=pos<=16 and i<len(records[pos]):
        records[pos][i]=1+int(w)
    if d=='R':
        L,R=2*L+int(w),R>>1
        pos+=1
    else:
        L,R=L>>1,2*((R & ~1)|int(w))+(L&1)
        pos-=1

# Zero means no write. One and two encode writes of zero and one.
print(source)
for x,records_x in enumerate(records):
    bit=counter=reset=changes=last_on=0
    for i,write in enumerate(records_x):
        if write and write-1!=bit:
            bit=write-1
            if i<=end(x):
                if bit:
                    last_on=i
                    changes+=1
                    counter=min(x+2,counter+1)
                elif i-last_on>=5:
                    changes+=1
                    reset=i
                    counter=0
        records_x[i]=bit
    print(x,end(x),reset,counter,changes,sha256(records_x).hexdigest())

tab='1LF1LG_0RK1RB_0LA1RC_0RC1LO_0LJ0RO_1RF1LM_0LH0LG_1LI1LH_0RB0RL_0RJ0RO_0RN0RD_0RF1RL_0RC1LG_1RN1RC_1LP1RO_0LE0LM'.split('_')
def move(q,b):
 w,d,s=tab[q][3*b:3*b+3]
 return int(w),int(d=='R'),ord(s)-65
def sim(n):
 q=h=0;a=set()
 for t in range(n):
  b=int(h in a);w,d,s=move(q,b)
  yield t,q,b,w,d,s,h
  (a.add if w else a.discard)(h)
  q=s;h+=2*d-1
def pr(q):return chr(q+65)

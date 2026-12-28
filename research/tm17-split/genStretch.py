from AuditSplit import *
ops='1LA 0RB 0RC 1LD 0LE 1RE 0LF 1LF 1RF 0LG 0LH 1LH 0RH 0LL 0RL 0LM 1RM 0LN 1LN 1RN 0LO 1LO'.split()
def hole(o):
    w,d,s=o
    return f'(some ({str(w=="1").lower()},{str(d=="R").lower()},{ord(s)-65}))'
print("""import Band17
/-! Generated short entry paths. The return on a block of arbitrary
length follows from the induction lemmas of Band17. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace TM17.Split.Orbit
""")
for e in ops:
    m=rows(RAW);m['O',False]=e
    for n,h,s,t in run(m,'O',pp(7,5),500):
        if s=='I':
            z=h+8
            k=next(j for j in range(1,10)if h+j not in t)-1
            even=h+k+2 in t
            break
    added=z+k+2-6+int(even) if e!='0RC' else 4
    print(f'theorem safe{e} : Safe {hole(e)} (signal 7 5) := by')
    print('  apply repeatBand (fun u => u%2=0) (by decide)' if even else '  apply repeatBand (fun _ => True) trivial')
    print('  intro u '+('ev' if even else '_'))
    print(f'  refine ⟨{added},{16-added},?_,by '+('omega' if even else 'trivial')+'⟩')
    path='extraBand u' if e=='0RC' else f'oddBand (u+{z}) (by omega) (zero 15 [])' if even else f'endBand {k} (u+{z}) (zero {17-added} [])'
    print(f'  refine extend ?_ ({path})')
    if e[-1]=='O':
        print(f'  exact bandTwo (x := leave {hole(e)} (band (u+6) (zero 17 []))) u {n-2} rfl rfl rfl rfl')
    else:
        print(f'  exact bandHop u {n-1} rfl rfl')
print("""
end TM17.Split.Orbit
#print axioms TM17.Split.Orbit.safe0RC
#print axioms TM17.Split.Orbit.safe0LO
#print axioms TM17.Split.Orbit.safe1LF
""")

"""Generate the finite transcript of the 17-state table, in little-endian order."""
from cliques import visits
from pathlib import Path
N=1541
V=list(visits(N+1))
if __name__=='__main__':
 l=r=0
 mask=[0]*6
 for i,(s,b,d) in enumerate(V):
  assert r%2==b and l<2**14 and r<2**17
  for j,(u,v) in enumerate([(1,b),(1,int(d[0])),(1,int(d[1]=='R')),(5,s),(14,l),(17,r)]):
   mask[j]+=v<<(u*i)
  if d[1]=='R':l,r=2*l+int(d[0]),r>>1
  else:l,r=l>>1,4*(r>>1)+int(d[0])*2+l%2
 print('''import Fold17
/-! Finite observations. Bit i records the action at time i.
The packed states and tapes certify that the recorded reads are possible. -/
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 30000
namespace TM17.Fold.Data
''')
 for k,a in zip(['read','write','dir','state','left','right'],mask):
  print(f'def {k}Bits : ℕ := 0x{a:x}')
 print('''
def rd (i : ℕ) := readBits.testBit i
def wr (i : ℕ) := writeBits.testBit i
def rt (i : ℕ) := dirBits.testBit i
def L (i : ℕ) := (leftBits >>> (14*i))%16384
def R (i : ℕ) := (rightBits >>> (17*i))%131072
def q (i : ℕ) : Fin 17 := ⟨((stateBits >>> (5*i))%32)%17, Nat.mod_lt _ (by decide)⟩

def machineCheck (i : ℕ) : Bool :=
  decide (act program (q i) (rd i)=some (wr i,rt i,q (i+1)))

def cellsCheck (i : ℕ) : Bool :=
  decide ((R i).testBit 0=rd i) &&
  (if rt i then
    decide (L (i+1)=Nat.bit (wr i) (L i) ∧ R (i+1)=R i/2)
  else
    decide (L (i+1)=L i/2 ∧ R (i+1)=Nat.bit ((L i).testBit 0) (Nat.bit (wr i) (R i/2))))

theorem verified : ∀ i : Fin 1541, (machineCheck i.val && cellsCheck i.val)=true := by
  decide +kernel

end TM17.Fold.Data
#print axioms TM17.Fold.Data.verified''')


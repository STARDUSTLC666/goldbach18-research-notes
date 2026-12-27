import Batch00
import Batch01
import Batch02
import Batch03
import Batch04
import Batch05
import Batch06
import Batch07
import Batch08
import Batch09
import Batch10
import Batch11
import Batch12
import Batch13
import Batch14
import Batch15
import Batch16
import Batch17
import Batch18
import Batch19
import Batch20
import Batch21
import Batch22
import Batch23
import Lists

set_option autoImplicit false
set_option maxRecDepth 56000
set_option maxHeartbeats 15000000

namespace OddCert
def Strong (n : ℕ) : Prop := ∃ p q : ℕ, p.Prime ∧ p ≤ 1163 ∧ q.Prime ∧ n=p+q

private theorem strong {d n : ℕ} (h : Pair d n) (ub : n < (d+1)^2) : Strong n := by
  obtain ⟨p,q,a,b,c,rfl⟩ := h
  exact ⟨p,q,a,b,prime_of_rough c (by omega),rfl⟩

theorem range0 (k : ℕ) (l : 3 ≤ k) (h : k < 5000003) : Strong (2*k) := by
  by_cases c0 : k < 1000003
  · exact strong (sound all5000 small OddCert.c0 (by omega) (by omega)) (by omega)
  by_cases c1 : k < 2000003
  · exact strong (sound all5000 small OddCert.c999421 (by omega) (by omega)) (by omega)
  by_cases c2 : k < 3000003
  · exact strong (sound all5000 small OddCert.c1999421 (by omega) (by omega)) (by omega)
  by_cases c3 : k < 4000003
  · exact strong (sound all5000 small OddCert.c2999421 (by omega) (by omega)) (by omega)
  exact strong (sound all5000 small OddCert.c3999421 (by omega) (by omega)) (by omega)

theorem range1 (k : ℕ) (l : 5000003 ≤ k) (h : k < 10000003) : Strong (2*k) := by
  by_cases c0 : k < 6000003
  · exact strong (sound all5000 small OddCert.c4999421 (by omega) (by omega)) (by omega)
  by_cases c1 : k < 7000003
  · exact strong (sound all5000 small OddCert.c5999421 (by omega) (by omega)) (by omega)
  by_cases c2 : k < 8000003
  · exact strong (sound all5000 small OddCert.c6999421 (by omega) (by omega)) (by omega)
  by_cases c3 : k < 9000003
  · exact strong (sound all5000 small OddCert.c7999421 (by omega) (by omega)) (by omega)
  exact strong (sound all5000 small OddCert.c8999421 (by omega) (by omega)) (by omega)

theorem range2 (k : ℕ) (l : 10000003 ≤ k) (h : k < 15000000) : Strong (2*k) := by
  by_cases c0 : k < 11000003
  · exact strong (sound all5000 small OddCert.c9999421 (by omega) (by omega)) (by omega)
  by_cases c1 : k < 12000000
  · exact strong (sound all5000 small OddCert.c10999421 (by omega) (by omega)) (by omega)
  by_cases c2 : k < 13000000
  · exact strong (sound all10000 small OddCert.c11999418 (by omega) (by omega)) (by omega)
  by_cases c3 : k < 14000000
  · exact strong (sound all10000 small OddCert.c12999418 (by omega) (by omega)) (by omega)
  exact strong (sound all10000 small OddCert.c13999418 (by omega) (by omega)) (by omega)

theorem range3 (k : ℕ) (l : 15000000 ≤ k) (h : k < 20000000) : Strong (2*k) := by
  by_cases c0 : k < 16000000
  · exact strong (sound all10000 small OddCert.c14999418 (by omega) (by omega)) (by omega)
  by_cases c1 : k < 17000000
  · exact strong (sound all10000 small OddCert.c15999418 (by omega) (by omega)) (by omega)
  by_cases c2 : k < 18000000
  · exact strong (sound all10000 small OddCert.c16999418 (by omega) (by omega)) (by omega)
  by_cases c3 : k < 19000000
  · exact strong (sound all10000 small OddCert.c17999418 (by omega) (by omega)) (by omega)
  exact strong (sound all10000 small OddCert.c18999418 (by omega) (by omega)) (by omega)

theorem range4 (k : ℕ) (l : 20000000 ≤ k) (h : k < 25000000) : Strong (2*k) := by
  by_cases c0 : k < 21000000
  · exact strong (sound all10000 small OddCert.c19999418 (by omega) (by omega)) (by omega)
  by_cases c1 : k < 22000000
  · exact strong (sound all10000 small OddCert.c20999418 (by omega) (by omega)) (by omega)
  by_cases c2 : k < 23000000
  · exact strong (sound all10000 small OddCert.c21999418 (by omega) (by omega)) (by omega)
  by_cases c3 : k < 24000000
  · exact strong (sound all10000 small OddCert.c22999418 (by omega) (by omega)) (by omega)
  exact strong (sound all10000 small OddCert.c23999418 (by omega) (by omega)) (by omega)

theorem range5 (k : ℕ) (l : 25000000 ≤ k) (h : k < 30000000) : Strong (2*k) := by
  by_cases c0 : k < 26000000
  · exact strong (sound all10000 small OddCert.c24999418 (by omega) (by omega)) (by omega)
  by_cases c1 : k < 27000000
  · exact strong (sound all10000 small OddCert.c25999418 (by omega) (by omega)) (by omega)
  by_cases c2 : k < 28000000
  · exact strong (sound all10000 small OddCert.c26999418 (by omega) (by omega)) (by omega)
  by_cases c3 : k < 29000000
  · exact strong (sound all10000 small OddCert.c27999418 (by omega) (by omega)) (by omega)
  exact strong (sound all10000 small OddCert.c28999418 (by omega) (by omega)) (by omega)

theorem range6 (k : ℕ) (l : 30000000 ≤ k) (h : k < 35000000) : Strong (2*k) := by
  by_cases c0 : k < 31000000
  · exact strong (sound all10000 small OddCert.c29999418 (by omega) (by omega)) (by omega)
  by_cases c1 : k < 32000000
  · exact strong (sound all10000 small OddCert.c30999418 (by omega) (by omega)) (by omega)
  by_cases c2 : k < 33000000
  · exact strong (sound all10000 small OddCert.c31999418 (by omega) (by omega)) (by omega)
  by_cases c3 : k < 34000000
  · exact strong (sound all10000 small OddCert.c32999418 (by omega) (by omega)) (by omega)
  exact strong (sound all10000 small OddCert.c33999418 (by omega) (by omega)) (by omega)

theorem range7 (k : ℕ) (l : 35000000 ≤ k) (h : k < 40000000) : Strong (2*k) := by
  by_cases c0 : k < 36000000
  · exact strong (sound all10000 small OddCert.c34999418 (by omega) (by omega)) (by omega)
  by_cases c1 : k < 37000000
  · exact strong (sound all10000 small OddCert.c35999418 (by omega) (by omega)) (by omega)
  by_cases c2 : k < 38000000
  · exact strong (sound all10000 small OddCert.c36999418 (by omega) (by omega)) (by omega)
  by_cases c3 : k < 39000000
  · exact strong (sound all10000 small OddCert.c37999418 (by omega) (by omega)) (by omega)
  exact strong (sound all10000 small OddCert.c38999418 (by omega) (by omega)) (by omega)

theorem range8 (k : ℕ) (l : 40000000 ≤ k) (h : k < 45000000) : Strong (2*k) := by
  by_cases c0 : k < 41000000
  · exact strong (sound all10000 small OddCert.c39999418 (by omega) (by omega)) (by omega)
  by_cases c1 : k < 42000000
  · exact strong (sound all10000 small OddCert.c40999418 (by omega) (by omega)) (by omega)
  by_cases c2 : k < 43000000
  · exact strong (sound all10000 small OddCert.c41999418 (by omega) (by omega)) (by omega)
  by_cases c3 : k < 44000000
  · exact strong (sound all10000 small OddCert.c42999418 (by omega) (by omega)) (by omega)
  exact strong (sound all10000 small OddCert.c43999418 (by omega) (by omega)) (by omega)

theorem range9 (k : ℕ) (l : 45000000 ≤ k) (h : k < 50000000) : Strong (2*k) := by
  by_cases c0 : k < 46000000
  · exact strong (sound all10000 small OddCert.c44999418 (by omega) (by omega)) (by omega)
  by_cases c1 : k < 47000000
  · exact strong (sound all10000 small OddCert.c45999418 (by omega) (by omega)) (by omega)
  by_cases c2 : k < 48000000
  · exact strong (sound all10000 small OddCert.c46999418 (by omega) (by omega)) (by omega)
  by_cases c3 : k < 49000000
  · exact strong (sound all13500 small OddCert.c47999418 (by omega) (by omega)) (by omega)
  exact strong (sound all13500 small OddCert.c48999418 (by omega) (by omega)) (by omega)

theorem range10 (k : ℕ) (l : 50000000 ≤ k) (h : k < 55000000) : Strong (2*k) := by
  by_cases c0 : k < 51000000
  · exact strong (sound all13500 small OddCert.c49999418 (by omega) (by omega)) (by omega)
  by_cases c1 : k < 52000000
  · exact strong (sound all13500 small OddCert.c50999418 (by omega) (by omega)) (by omega)
  by_cases c2 : k < 53000000
  · exact strong (sound all13500 small OddCert.c51999418 (by omega) (by omega)) (by omega)
  by_cases c3 : k < 54000000
  · exact strong (sound all13500 small OddCert.c52999418 (by omega) (by omega)) (by omega)
  exact strong (sound all13500 small OddCert.c53999418 (by omega) (by omega)) (by omega)

theorem range11 (k : ℕ) (l : 55000000 ≤ k) (h : k < 60000000) : Strong (2*k) := by
  by_cases c0 : k < 56000000
  · exact strong (sound all13500 small OddCert.c54999418 (by omega) (by omega)) (by omega)
  by_cases c1 : k < 57000000
  · exact strong (sound all13500 small OddCert.c55999418 (by omega) (by omega)) (by omega)
  by_cases c2 : k < 58000000
  · exact strong (sound all13500 small OddCert.c56999418 (by omega) (by omega)) (by omega)
  by_cases c3 : k < 59000000
  · exact strong (sound all13500 small OddCert.c57999418 (by omega) (by omega)) (by omega)
  exact strong (sound all13500 small OddCert.c58999418 (by omega) (by omega)) (by omega)

theorem range12 (k : ℕ) (l : 60000000 ≤ k) (h : k < 65000000) : Strong (2*k) := by
  by_cases c0 : k < 61000000
  · exact strong (sound all13500 small OddCert.c59999418 (by omega) (by omega)) (by omega)
  by_cases c1 : k < 62000000
  · exact strong (sound all13500 small OddCert.c60999418 (by omega) (by omega)) (by omega)
  by_cases c2 : k < 63000000
  · exact strong (sound all13500 small OddCert.c61999418 (by omega) (by omega)) (by omega)
  by_cases c3 : k < 64000000
  · exact strong (sound all13500 small OddCert.c62999418 (by omega) (by omega)) (by omega)
  exact strong (sound all13500 small OddCert.c63999418 (by omega) (by omega)) (by omega)

theorem range13 (k : ℕ) (l : 65000000 ≤ k) (h : k < 70000000) : Strong (2*k) := by
  by_cases c0 : k < 66000000
  · exact strong (sound all13500 small OddCert.c64999418 (by omega) (by omega)) (by omega)
  by_cases c1 : k < 67000000
  · exact strong (sound all13500 small OddCert.c65999418 (by omega) (by omega)) (by omega)
  by_cases c2 : k < 68000000
  · exact strong (sound all13500 small OddCert.c66999418 (by omega) (by omega)) (by omega)
  by_cases c3 : k < 69000000
  · exact strong (sound all13500 small OddCert.c67999418 (by omega) (by omega)) (by omega)
  exact strong (sound all13500 small OddCert.c68999418 (by omega) (by omega)) (by omega)

theorem range14 (k : ℕ) (l : 70000000 ≤ k) (h : k < 75000000) : Strong (2*k) := by
  by_cases c0 : k < 71000000
  · exact strong (sound all13500 small OddCert.c69999418 (by omega) (by omega)) (by omega)
  by_cases c1 : k < 72000000
  · exact strong (sound all13500 small OddCert.c70999418 (by omega) (by omega)) (by omega)
  by_cases c2 : k < 73000000
  · exact strong (sound all13500 small OddCert.c71999418 (by omega) (by omega)) (by omega)
  by_cases c3 : k < 74000000
  · exact strong (sound all13500 small OddCert.c72999418 (by omega) (by omega)) (by omega)
  exact strong (sound all13500 small OddCert.c73999418 (by omega) (by omega)) (by omega)

theorem range15 (k : ℕ) (l : 75000000 ≤ k) (h : k < 80000000) : Strong (2*k) := by
  by_cases c0 : k < 76000000
  · exact strong (sound all13500 small OddCert.c74999418 (by omega) (by omega)) (by omega)
  by_cases c1 : k < 77000000
  · exact strong (sound all13500 small OddCert.c75999418 (by omega) (by omega)) (by omega)
  by_cases c2 : k < 78000000
  · exact strong (sound all13500 small OddCert.c76999418 (by omega) (by omega)) (by omega)
  by_cases c3 : k < 79000000
  · exact strong (sound all13500 small OddCert.c77999418 (by omega) (by omega)) (by omega)
  exact strong (sound all13500 small OddCert.c78999418 (by omega) (by omega)) (by omega)

theorem range16 (k : ℕ) (l : 80000000 ≤ k) (h : k < 85000000) : Strong (2*k) := by
  by_cases c0 : k < 81000000
  · exact strong (sound all13500 small OddCert.c79999418 (by omega) (by omega)) (by omega)
  by_cases c1 : k < 82000000
  · exact strong (sound all13500 small OddCert.c80999418 (by omega) (by omega)) (by omega)
  by_cases c2 : k < 83000000
  · exact strong (sound all13500 small OddCert.c81999418 (by omega) (by omega)) (by omega)
  by_cases c3 : k < 84000000
  · exact strong (sound all13500 small OddCert.c82999418 (by omega) (by omega)) (by omega)
  exact strong (sound all13500 small OddCert.c83999418 (by omega) (by omega)) (by omega)

theorem range17 (k : ℕ) (l : 85000000 ≤ k) (h : k < 90000002) : Strong (2*k) := by
  by_cases c0 : k < 86000000
  · exact strong (sound all13500 small OddCert.c84999418 (by omega) (by omega)) (by omega)
  by_cases c1 : k < 87000000
  · exact strong (sound all13500 small OddCert.c85999418 (by omega) (by omega)) (by omega)
  by_cases c2 : k < 88000000
  · exact strong (sound all13500 small OddCert.c86999418 (by omega) (by omega)) (by omega)
  by_cases c3 : k < 89000000
  · exact strong (sound all13500 small OddCert.c87999418 (by omega) (by omega)) (by omega)
  exact strong (sound all13500 small OddCert.c88999418 (by omega) (by omega)) (by omega)

theorem range18 (k : ℕ) (l : 90000002 ≤ k) (h : k < 105000002) : Pair 569 (2*k) := by
  by_cases c0 : k < 93000002
  · exact sound all569 small OddCert.c89999420 (by omega) (by omega)
  by_cases c1 : k < 96000002
  · exact sound all569 small OddCert.c92999420 (by omega) (by omega)
  by_cases c2 : k < 99000002
  · exact sound all569 small OddCert.c95999420 (by omega) (by omega)
  by_cases c3 : k < 102000002
  · exact sound all569 small OddCert.c98999420 (by omega) (by omega)
  exact sound all569 small OddCert.c101999420 (by omega) (by omega)

theorem range19 (k : ℕ) (l : 105000002 ≤ k) (h : k < 120000002) : Pair 569 (2*k) := by
  by_cases c0 : k < 108000002
  · exact sound all569 small OddCert.c104999420 (by omega) (by omega)
  by_cases c1 : k < 111000002
  · exact sound all569 small OddCert.c107999420 (by omega) (by omega)
  by_cases c2 : k < 114000002
  · exact sound all569 small OddCert.c110999420 (by omega) (by omega)
  by_cases c3 : k < 117000002
  · exact sound all569 small OddCert.c113999420 (by omega) (by omega)
  exact sound all569 small OddCert.c116999420 (by omega) (by omega)

theorem range20 (k : ℕ) (l : 120000002 ≤ k) (h : k < 135000002) : Pair 569 (2*k) := by
  by_cases c0 : k < 123000002
  · exact sound all569 small OddCert.c119999420 (by omega) (by omega)
  by_cases c1 : k < 126000002
  · exact sound all569 small OddCert.c122999420 (by omega) (by omega)
  by_cases c2 : k < 129000002
  · exact sound all569 small OddCert.c125999420 (by omega) (by omega)
  by_cases c3 : k < 132000002
  · exact sound all569 small OddCert.c128999420 (by omega) (by omega)
  exact sound all569 small OddCert.c131999420 (by omega) (by omega)

theorem range21 (k : ℕ) (l : 135000002 ≤ k) (h : k < 150000002) : Pair 569 (2*k) := by
  by_cases c0 : k < 138000002
  · exact sound all569 small OddCert.c134999420 (by omega) (by omega)
  by_cases c1 : k < 141000002
  · exact sound all569 small OddCert.c137999420 (by omega) (by omega)
  by_cases c2 : k < 144000002
  · exact sound all569 small OddCert.c140999420 (by omega) (by omega)
  by_cases c3 : k < 147000002
  · exact sound all569 small OddCert.c143999420 (by omega) (by omega)
  exact sound all569 small OddCert.c146999420 (by omega) (by omega)

theorem range22 (k : ℕ) (l : 150000002 ≤ k) (h : k < 165000002) : Pair 569 (2*k) := by
  by_cases c0 : k < 153000002
  · exact sound all569 small OddCert.c149999420 (by omega) (by omega)
  by_cases c1 : k < 156000002
  · exact sound all569 small OddCert.c152999420 (by omega) (by omega)
  by_cases c2 : k < 159000002
  · exact sound all569 small OddCert.c155999420 (by omega) (by omega)
  by_cases c3 : k < 162000002
  · exact sound all569 small OddCert.c158999420 (by omega) (by omega)
  exact sound all569 small OddCert.c161999420 (by omega) (by omega)

theorem range23 (k : ℕ) (l : 165000002 ≤ k) (h : k < 180000002) : Pair 569 (2*k) := by
  by_cases c0 : k < 168000002
  · exact sound all569 small OddCert.c164999420 (by omega) (by omega)
  by_cases c1 : k < 171000002
  · exact sound all569 small OddCert.c167999420 (by omega) (by omega)
  by_cases c2 : k < 174000002
  · exact sound all569 small OddCert.c170999420 (by omega) (by omega)
  by_cases c3 : k < 177000002
  · exact sound all569 small OddCert.c173999420 (by omega) (by omega)
  exact sound all569 small OddCert.c176999420 (by omega) (by omega)


theorem finite (k : ℕ) (lo : 2 ≤ k) (hi : k ≤ 90000001) : Strong (2*k) := by
  by_cases h : k = 2
  · subst k; exact ⟨2,2,Nat.prime_two,by decide,Nat.prime_two,rfl⟩
  by_cases b0 : k < 5000003
  · exact range0 k (by omega) b0
  by_cases b1 : k < 10000003
  · exact range1 k (by omega) b1
  by_cases b2 : k < 15000000
  · exact range2 k (by omega) b2
  by_cases b3 : k < 20000000
  · exact range3 k (by omega) b3
  by_cases b4 : k < 25000000
  · exact range4 k (by omega) b4
  by_cases b5 : k < 30000000
  · exact range5 k (by omega) b5
  by_cases b6 : k < 35000000
  · exact range6 k (by omega) b6
  by_cases b7 : k < 40000000
  · exact range7 k (by omega) b7
  by_cases b8 : k < 45000000
  · exact range8 k (by omega) b8
  by_cases b9 : k < 50000000
  · exact range9 k (by omega) b9
  by_cases b10 : k < 55000000
  · exact range10 k (by omega) b10
  by_cases b11 : k < 60000000
  · exact range11 k (by omega) b11
  by_cases b12 : k < 65000000
  · exact range12 k (by omega) b12
  by_cases b13 : k < 70000000
  · exact range13 k (by omega) b13
  by_cases b14 : k < 75000000
  · exact range14 k (by omega) b14
  by_cases b15 : k < 80000000
  · exact range15 k (by omega) b15
  by_cases b16 : k < 85000000
  · exact range16 k (by omega) b16
  by_cases b17 : k < 90000002
  · exact range17 k (by omega) b17
  omega

theorem next (k : ℕ) (lo : 90000002 ≤ k) (hi : k ≤ 180000001) : Pair 569 (2*k) := by
  by_cases b18 : k < 105000002
  · exact range18 k (by omega) b18
  by_cases b19 : k < 120000002
  · exact range19 k (by omega) b19
  by_cases b20 : k < 135000002
  · exact range20 k (by omega) b20
  by_cases b21 : k < 150000002
  · exact range21 k (by omega) b21
  by_cases b22 : k < 165000002
  · exact range22 k (by omega) b22
  by_cases b23 : k < 180000002
  · exact range23 k (by omega) b23
  omega

theorem range_even {n : ℕ} (ev : n%2=0) (lo : 4 ≤ n) (hi : n ≤ 180000002) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p ≤ 1163 ∧ n = p+q := by
  obtain ⟨p,q,pp,b,pq,e⟩ := finite (n/2) (by omega) (by omega)
  by_cases h : p ≤ q
  · exact ⟨p,q,pp,pq,h,b,by omega⟩
  exact ⟨q,p,pq,pp,by omega,by omega,by omega⟩

end OddCert
#print axioms OddCert.finite
#print axioms OddCert.next
#print axioms OddCert.range_even

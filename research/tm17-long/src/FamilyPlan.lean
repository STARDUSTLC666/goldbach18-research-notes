import FamilyTrace
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 45000
namespace TM17.Long.Family
open Checked
def n2 : Clock := ⟨2,8,0,by decide,t2,z2⟩
def n3 : Clock := ⟨3,30,0,by decide,t3,z3⟩
def n4 : Clock := ⟨4,31,1,by decide,t4,z4⟩
def n5 : Clock := ⟨5,124,0,by decide,t5,z5⟩
def n6 : Clock := ⟨6,78,2,by decide,t6,z6⟩
def n7 : Clock := ⟨7,306,0,by decide,t7,z7⟩
def n8 : Clock := ⟨8,157,3,by decide,t8,z8⟩
def n9 : Clock := ⟨9,350,2,by decide,t9,z9⟩
def n10 : Clock := ⟨10,276,4,by decide,t10,z10⟩
def n11 : Clock := ⟨11,1034,0,by decide,t11,z11⟩
def n12 : Clock := ⟨12,443,5,by decide,t12,z12⟩
def n13 : Clock := ⟨13,1636,0,by decide,t13,z13⟩
def n14 : Clock := ⟨14,666,6,by decide,t14,z14⟩
def n15 : Clock := ⟨15,1312,4,by decide,t15,z15⟩
def n16 : Clock := ⟨16,953,7,by decide,t16,z16⟩
def n17 : Clock := ⟨17,3436,0,by decide,t17,z17⟩
def n18 : Clock := ⟨18,1312,8,by decide,t18,z18⟩
def n19 : Clock := ⟨19,4688,0,by decide,t19,z19⟩
def n20 : Clock := ⟨20,1751,9,by decide,t20,z20⟩
def n21 : Clock := ⟨21,3264,6,by decide,t21,z21⟩
def n22 : Clock := ⟨22,2278,10,by decide,t22,z22⟩
def n23 : Clock := ⟨23,8032,0,by decide,t23,z23⟩
def n24 : Clock := ⟨24,2901,11,by decide,t24,z24⟩
def n25 : Clock := ⟨25,7282,4,by decide,t25,z25⟩
def n26 : Clock := ⟨26,3628,12,by decide,t26,z26⟩
def n27 : Clock := ⟨27,6554,8,by decide,t27,z27⟩
def n28 : Clock := ⟨28,4467,13,by decide,t28,z28⟩
def n29 : Clock := ⟨29,15536,0,by decide,t29,z29⟩
def n30 : Clock := ⟨30,5426,14,by decide,t30,z30⟩
def n31 : Clock := ⟨31,18810,0,by decide,t31,z31⟩
def n32 : Clock := ⟨32,6513,15,by decide,t32,z32⟩
def n33 : Clock := ⟨33,11530,10,by decide,t33,z33⟩
def n34 : Clock := ⟨34,7736,16,by decide,t34,z34⟩
def n35 : Clock := ⟨35,18728,6,by decide,t35,z35⟩
def n36 : Clock := ⟨36,9103,17,by decide,t36,z36⟩
def n37 : Clock := ⟨37,31302,0,by decide,t37,z37⟩
def n38 : Clock := ⟨38,10622,18,by decide,t38,z38⟩
def n39 : Clock := ⟨39,18540,12,by decide,t39,z39⟩
def n40 : Clock := ⟨40,12301,19,by decide,t40,z40⟩
def n41 : Clock := ⟨41,42106,0,by decide,t41,z41⟩
def n42 : Clock := ⟨42,14148,20,by decide,t42,z42⟩
def n43 : Clock := ⟨43,48348,0,by decide,t43,z43⟩
def n44 : Clock := ⟨44,16171,21,by decide,t44,z44⟩
def n45 : Clock := ⟨45,27932,14,by decide,t45,z45⟩
def n46 : Clock := ⟨46,18378,22,by decide,t46,z46⟩
def n47 : Clock := ⟨47,62596,0,by decide,t47,z47⟩
def n48 : Clock := ⟨48,20777,23,by decide,t48,z48⟩
def n49 : Clock := ⟨49,55400,6,by decide,t49,z49⟩
def n50 : Clock := ⟨50,23376,24,by decide,t50,z50⟩
def n51 : Clock := ⟨51,40054,16,by decide,t51,z51⟩
def n52 : Clock := ⟨52,26183,25,by decide,t52,z52⟩
def n53 : Clock := ⟨53,88838,0,by decide,t53,z53⟩
def n54 : Clock := ⟨54,29206,26,by decide,t54,z54⟩
def n55 : Clock := ⟨55,68400,10,by decide,t55,z55⟩
def n56 : Clock := ⟨56,32453,27,by decide,t56,z56⟩
def n57 : Clock := ⟨57,55254,18,by decide,t57,z57⟩
def n58 : Clock := ⟨58,35932,28,by decide,t58,z58⟩
def n59 : Clock := ⟨59,121528,0,by decide,t59,z59⟩
def n60 : Clock := ⟨60,39651,29,by decide,t60,z60⟩
def n61 : Clock := ⟨61,133986,0,by decide,t61,z61⟩
def n62 : Clock := ⟨62,43618,30,by decide,t62,z62⟩
def n63 : Clock := ⟨63,73880,20,by decide,t63,z63⟩
def n64 : Clock := ⟨64,47841,31,by decide,t64,z64⟩
def n65 : Clock := ⟨65,111038,12,by decide,t65,z65⟩
def n66 : Clock := ⟨66,52328,32,by decide,t66,z66⟩
def n67 : Clock := ⟨67,176412,0,by decide,t67,z67⟩
def n68 : Clock := ⟨68,57087,33,by decide,t68,z68⟩
def n69 : Clock := ⟨69,96280,22,by decide,t69,z69⟩
def n70 : Clock := ⟨70,62126,34,by decide,t70,z70⟩
def n71 : Clock := ⟨71,209108,0,by decide,t71,z71⟩
def n72 : Clock := ⟨72,67453,35,by decide,t72,z72⟩
def n73 : Clock := ⟨73,226928,0,by decide,t73,z73⟩
def n74 : Clock := ⟨74,73076,36,by decide,t74,z74⟩
def n75 : Clock := ⟨75,122802,24,by decide,t75,z75⟩
def n76 : Clock := ⟨76,79003,37,by decide,t76,z76⟩
def n77 : Clock := ⟨77,205606,10,by decide,t77,z77⟩
def n78 : Clock := ⟨78,85242,38,by decide,t78,z78⟩
def n79 : Clock := ⟨79,286258,0,by decide,t79,z79⟩
def n80 : Clock := ⟨80,91801,39,by decide,t80,z80⟩
def n81 : Clock := ⟨81,153794,26,by decide,t81,z81⟩
def n82 : Clock := ⟨82,98688,40,by decide,t82,z82⟩
def n83 : Clock := ⟨83,331100,0,by decide,t83,z83⟩
def n84 : Clock := ⟨84,105911,41,by decide,t84,z84⟩
def n85 : Clock := ⟨85,242954,16,by decide,t85,z85⟩
def n86 : Clock := ⟨86,113478,42,by decide,t86,z86⟩
def n87 : Clock := ⟨87,189604,28,by decide,t87,z87⟩
def n88 : Clock := ⟨88,121397,43,by decide,t88,z88⟩
def n89 : Clock := ⟨89,406710,0,by decide,t89,z89⟩
def n90 : Clock := ⟨90,129676,44,by decide,t90,z90⟩
def n91 : Clock := ⟨91,335266,12,by decide,t91,z91⟩
def n92 : Clock := ⟨92,138323,45,by decide,t92,z92⟩
def n93 : Clock := ⟨93,230580,30,by decide,t93,z93⟩
def n94 : Clock := ⟨94,147346,46,by decide,t94,z94⟩
def n95 : Clock := ⟨95,336644,18,by decide,t95,z95⟩
def n96 : Clock := ⟨96,156753,47,by decide,t96,z96⟩
def machine0 : Controller :=
  ⟨(some (false,false,9),some (true,false,2)),
    (some (true,false,16),some (true,true,3)),
    (some (false,true,9),some (true,true,14)),
    (some (true,false,15),some (true,true,1)),
    (some (false,false,2),some (true,false,15)),
    (some (false,true,9),some (false,false,2))⟩
def machine1 : Controller :=
  ⟨(some (false,false,9),some (true,false,2)),
    (some (true,false,16),some (true,true,3)),
    (some (false,true,9),some (true,true,14)),
    (some (true,false,15),some (true,true,1)),
    (some (false,false,2),some (true,false,15)),
    (some (false,true,9),some (false,true,15))⟩
def machine2 : Controller :=
  ⟨(some (false,false,9),some (true,false,2)),
    (some (true,true,14),some (false,true,14)),
    (some (false,true,9),some (true,true,14)),
    (some (true,false,15),some (true,false,16)),
    (some (false,false,2),some (true,false,15)),
    (some (true,true,3),some (true,true,12))⟩
def machine3 : Controller :=
  ⟨(some (false,false,9),some (true,false,2)),
    (some (true,false,9),some (false,true,14)),
    (some (false,true,9),some (true,true,14)),
    (some (true,false,15),some (true,false,16)),
    (some (false,false,2),some (true,false,15)),
    (some (true,true,3),some (true,true,12))⟩
def machine4 : Controller :=
  ⟨(some (false,false,9),some (true,false,2)),
    (some (true,true,14),some (false,true,14)),
    (some (false,true,9),some (true,true,14)),
    (some (true,false,15),some (true,false,16)),
    (some (false,false,2),some (true,false,15)),
    (some (false,false,0),some (true,true,12))⟩
def machine5 : Controller :=
  ⟨(some (false,false,9),some (true,false,2)),
    (some (true,false,9),some (false,true,14)),
    (some (false,true,9),some (true,true,14)),
    (some (true,false,15),some (true,false,16)),
    (some (false,false,2),some (true,false,15)),
    (some (false,false,0),some (true,true,12))⟩
def waits (idx a b c d e f : ℕ) : ℕ := match idx with
  | 0 => a | 1 => b | 2 => c | 3 => d | 4 => e | _ => f
def itinerary (i : ℕ) : List Call := [
  ⟨waits i 69 69 69 73 69 73,n2,[false,false],(one 2 (false::one 0 (zero 108 [])))⟩,
  ⟨waits i 5 5 5 7 5 7,n2,(firstWord 2 []),(one 0 (zero 108 []))⟩,
  ⟨waits i 23 23 23 25 23 25,n4,[false,false],(one 2 (false::one 0 (zero 106 [])))⟩,
  ⟨waits i 18 20 20 20 20 20,n3,[false,false],(one 3 (false::one 0 (zero 106 [])))⟩,
  ⟨waits i 6 6 6 8 6 8,n3,(firstWord 3 []),(one 0 (zero 106 []))⟩,
  ⟨waits i 27 27 27 29 27 29,n6,[false,false],(one 2 (false::one 0 (zero 104 [])))⟩,
  ⟨waits i 23 25 27 27 29 29,n5,[false,false],(one 3 (false::one 0 (zero 104 [])))⟩,
  ⟨waits i 6 6 6 8 6 8,n3,(firstWord 5 []),(one 0 (zero 104 []))⟩,
  ⟨waits i 31 31 31 33 31 33,n8,[false,false],(one 2 (false::one 0 (zero 102 [])))⟩,
  ⟨waits i 28 30 34 34 38 38,n7,[false,false],(one 3 (false::one 0 (zero 102 [])))⟩,
  ⟨waits i 6 6 6 8 6 8,n3,(firstWord 7 []),(one 0 (zero 102 []))⟩,
  ⟨waits i 35 35 35 37 35 37,n10,[false,false],(one 2 (false::one 0 (zero 100 [])))⟩,
  ⟨waits i 33 35 41 41 47 47,n9,[false,false],(one 3 (false::one 0 (zero 100 [])))⟩,
  ⟨waits i 29 31 33 33 35 35,n8,[false,false],(one 4 (false::one 0 (zero 100 [])))⟩,
  ⟨waits i 28 30 34 34 38 38,n7,[false,false],(one 5 (false::one 0 (zero 100 [])))⟩,
  ⟨waits i 8 8 8 10 8 10,n5,(firstWord 7 []),(one 0 (zero 100 []))⟩,
  ⟨waits i 39 39 39 41 39 41,n12,[false,false],(one 2 (false::one 0 (zero 98 [])))⟩,
  ⟨waits i 38 40 48 48 56 56,n11,[false,false],(one 3 (false::one 0 (zero 98 [])))⟩,
  ⟨waits i 6 6 6 8 6 8,n3,(firstWord 11 []),(one 0 (zero 98 []))⟩,
  ⟨waits i 43 43 43 45 43 45,n14,[false,false],(one 2 (false::one 0 (zero 96 [])))⟩,
  ⟨waits i 43 45 55 55 65 65,n13,[false,false],(one 3 (false::one 0 (zero 96 [])))⟩,
  ⟨waits i 6 6 6 8 6 8,n3,(firstWord 13 []),(one 0 (zero 96 []))⟩,
  ⟨waits i 47 47 47 49 47 49,n16,[false,false],(one 2 (false::one 0 (zero 94 [])))⟩,
  ⟨waits i 48 50 62 62 74 74,n15,[false,false],(one 3 (false::one 0 (zero 94 [])))⟩,
  ⟨waits i 43 45 51 51 57 57,n14,[false,false],(one 4 (false::one 0 (zero 94 [])))⟩,
  ⟨waits i 43 45 55 55 65 65,n13,[false,false],(one 5 (false::one 0 (zero 94 [])))⟩,
  ⟨waits i 8 8 8 10 8 10,n5,(firstWord 13 []),(one 0 (zero 94 []))⟩,
  ⟨waits i 51 51 51 53 51 53,n18,[false,false],(one 2 (false::one 0 (zero 92 [])))⟩,
  ⟨waits i 53 55 69 69 83 83,n17,[false,false],(one 3 (false::one 0 (zero 92 [])))⟩,
  ⟨waits i 6 6 6 8 6 8,n3,(firstWord 17 []),(one 0 (zero 92 []))⟩,
  ⟨waits i 55 55 55 57 55 57,n20,[false,false],(one 2 (false::one 0 (zero 90 [])))⟩,
  ⟨waits i 58 60 76 76 92 92,n19,[false,false],(one 3 (false::one 0 (zero 90 [])))⟩,
  ⟨waits i 6 6 6 8 6 8,n3,(firstWord 19 []),(one 0 (zero 90 []))⟩,
  ⟨waits i 59 59 59 61 59 61,n22,[false,false],(one 2 (false::one 0 (zero 88 [])))⟩,
  ⟨waits i 63 65 83 83 101 101,n21,[false,false],(one 3 (false::one 0 (zero 88 [])))⟩,
  ⟨waits i 57 59 69 69 79 79,n20,[false,false],(one 4 (false::one 0 (zero 88 [])))⟩,
  ⟨waits i 58 60 76 76 92 92,n19,[false,false],(one 5 (false::one 0 (zero 88 [])))⟩,
  ⟨waits i 8 8 8 10 8 10,n5,(firstWord 19 []),(one 0 (zero 88 []))⟩,
  ⟨waits i 63 63 63 65 63 65,n24,[false,false],(one 2 (false::one 0 (zero 86 [])))⟩,
  ⟨waits i 68 70 90 90 110 110,n23,[false,false],(one 3 (false::one 0 (zero 86 [])))⟩,
  ⟨waits i 6 6 6 8 6 8,n3,(firstWord 23 []),(one 0 (zero 86 []))⟩,
  ⟨waits i 67 67 67 69 67 69,n26,[false,false],(one 2 (false::one 0 (zero 84 [])))⟩,
  ⟨waits i 73 75 97 97 119 119,n25,[false,false],(one 3 (false::one 0 (zero 84 [])))⟩,
  ⟨waits i 63 65 71 71 77 77,n24,[false,false],(one 4 (false::one 0 (zero 84 [])))⟩,
  ⟨waits i 68 70 90 90 110 110,n23,[false,false],(one 5 (false::one 0 (zero 84 [])))⟩,
  ⟨waits i 8 8 8 10 8 10,n5,(firstWord 23 []),(one 0 (zero 84 []))⟩,
  ⟨waits i 71 71 71 73 71 73,n28,[false,false],(one 2 (false::one 0 (zero 82 [])))⟩,
  ⟨waits i 78 80 104 104 128 128,n27,[false,false],(one 3 (false::one 0 (zero 82 [])))⟩,
  ⟨waits i 71 73 87 87 101 101,n26,[false,false],(one 4 (false::one 0 (zero 82 [])))⟩,
  ⟨waits i 73 75 97 97 119 119,n25,[false,false],(one 5 (false::one 0 (zero 82 [])))⟩,
  ⟨waits i 63 65 71 71 77 77,n24,[false,false],(one 6 (false::one 0 (zero 82 [])))⟩,
  ⟨waits i 68 70 90 90 110 110,n23,[false,false],(one 7 (false::one 0 (zero 82 [])))⟩,
  ⟨waits i 10 10 10 12 10 12,n7,(firstWord 23 []),(one 0 (zero 82 []))⟩,
  ⟨waits i 75 75 75 77 75 77,n30,[false,false],(one 2 (false::one 0 (zero 80 [])))⟩,
  ⟨waits i 83 85 111 111 137 137,n29,[false,false],(one 3 (false::one 0 (zero 80 [])))⟩,
  ⟨waits i 6 6 6 8 6 8,n3,(firstWord 29 []),(one 0 (zero 80 []))⟩,
  ⟨waits i 79 79 79 81 79 81,n32,[false,false],(one 2 (false::one 0 (zero 78 [])))⟩,
  ⟨waits i 88 90 118 118 146 146,n31,[false,false],(one 3 (false::one 0 (zero 78 [])))⟩,
  ⟨waits i 6 6 6 8 6 8,n3,(firstWord 31 []),(one 0 (zero 78 []))⟩,
  ⟨waits i 83 83 83 85 83 85,n34,[false,false],(one 2 (false::one 0 (zero 76 [])))⟩,
  ⟨waits i 93 95 125 125 155 155,n33,[false,false],(one 3 (false::one 0 (zero 76 [])))⟩,
  ⟨waits i 85 87 105 105 123 123,n32,[false,false],(one 4 (false::one 0 (zero 76 [])))⟩,
  ⟨waits i 88 90 118 118 146 146,n31,[false,false],(one 5 (false::one 0 (zero 76 [])))⟩,
  ⟨waits i 8 8 8 10 8 10,n5,(firstWord 31 []),(one 0 (zero 76 []))⟩,
  ⟨waits i 87 87 87 89 87 89,n36,[false,false],(one 2 (false::one 0 (zero 74 [])))⟩,
  ⟨waits i 98 100 132 132 164 164,n35,[false,false],(one 3 (false::one 0 (zero 74 [])))⟩,
  ⟨waits i 85 87 97 97 107 107,n34,[false,false],(one 4 (false::one 0 (zero 74 [])))⟩,
  ⟨waits i 93 95 125 125 155 155,n33,[false,false],(one 5 (false::one 0 (zero 74 [])))⟩,
  ⟨waits i 85 87 105 105 123 123,n32,[false,false],(one 6 (false::one 0 (zero 74 [])))⟩,
  ⟨waits i 88 90 118 118 146 146,n31,[false,false],(one 7 (false::one 0 (zero 74 [])))⟩,
  ⟨waits i 10 10 10 12 10 12,n7,(firstWord 31 []),(one 0 (zero 74 []))⟩,
  ⟨waits i 91 91 91 93 91 93,n38,[false,false],(one 2 (false::one 0 (zero 72 [])))⟩,
  ⟨waits i 103 105 139 139 173 173,n37,[false,false],(one 3 (false::one 0 (zero 72 [])))⟩,
  ⟨waits i 6 6 6 8 6 8,n3,(firstWord 37 []),(one 0 (zero 72 []))⟩,
  ⟨waits i 95 95 95 97 95 97,n40,[false,false],(one 2 (false::one 0 (zero 70 [])))⟩,
  ⟨waits i 108 110 146 146 182 182,n39,[false,false],(one 3 (false::one 0 (zero 70 [])))⟩,
  ⟨waits i 99 101 123 123 145 145,n38,[false,false],(one 4 (false::one 0 (zero 70 [])))⟩,
  ⟨waits i 103 105 139 139 173 173,n37,[false,false],(one 5 (false::one 0 (zero 70 [])))⟩,
  ⟨waits i 8 8 8 10 8 10,n5,(firstWord 37 []),(one 0 (zero 70 []))⟩,
  ⟨waits i 99 99 99 101 99 101,n42,[false,false],(one 2 (false::one 0 (zero 68 [])))⟩,
  ⟨waits i 113 115 153 153 191 191,n41,[false,false],(one 3 (false::one 0 (zero 68 [])))⟩,
  ⟨waits i 6 6 6 8 6 8,n3,(firstWord 41 []),(one 0 (zero 68 []))⟩,
  ⟨waits i 103 103 103 105 103 105,n44,[false,false],(one 2 (false::one 0 (zero 66 [])))⟩,
  ⟨waits i 118 120 160 160 200 200,n43,[false,false],(one 3 (false::one 0 (zero 66 [])))⟩,
  ⟨waits i 6 6 6 8 6 8,n3,(firstWord 43 []),(one 0 (zero 66 []))⟩,
  ⟨waits i 107 107 107 109 107 109,n46,[false,false],(one 2 (false::one 0 (zero 64 [])))⟩,
  ⟨waits i 123 125 167 167 209 209,n45,[false,false],(one 3 (false::one 0 (zero 64 [])))⟩,
  ⟨waits i 113 115 141 141 167 167,n44,[false,false],(one 4 (false::one 0 (zero 64 [])))⟩,
  ⟨waits i 118 120 160 160 200 200,n43,[false,false],(one 5 (false::one 0 (zero 64 [])))⟩,
  ⟨waits i 8 8 8 10 8 10,n5,(firstWord 43 []),(one 0 (zero 64 []))⟩,
  ⟨waits i 111 111 111 113 111 113,n48,[false,false],(one 2 (false::one 0 (zero 62 [])))⟩,
  ⟨waits i 128 130 174 174 218 218,n47,[false,false],(one 3 (false::one 0 (zero 62 [])))⟩,
  ⟨waits i 6 6 6 8 6 8,n3,(firstWord 47 []),(one 0 (zero 62 []))⟩,
  ⟨waits i 115 115 115 117 115 117,n50,[false,false],(one 2 (false::one 0 (zero 60 [])))⟩,
  ⟨waits i 133 135 181 181 227 227,n49,[false,false],(one 3 (false::one 0 (zero 60 [])))⟩,
  ⟨waits i 113 115 125 125 135 135,n48,[false,false],(one 4 (false::one 0 (zero 60 [])))⟩,
  ⟨waits i 128 130 174 174 218 218,n47,[false,false],(one 5 (false::one 0 (zero 60 [])))⟩,
  ⟨waits i 8 8 8 10 8 10,n5,(firstWord 47 []),(one 0 (zero 60 []))⟩,
  ⟨waits i 119 119 119 121 119 121,n52,[false,false],(one 2 (false::one 0 (zero 58 [])))⟩,
  ⟨waits i 138 140 188 188 236 236,n51,[false,false],(one 3 (false::one 0 (zero 58 [])))⟩,
  ⟨waits i 127 129 159 159 189 189,n50,[false,false],(one 4 (false::one 0 (zero 58 [])))⟩,
  ⟨waits i 133 135 181 181 227 227,n49,[false,false],(one 5 (false::one 0 (zero 58 [])))⟩,
  ⟨waits i 113 115 125 125 135 135,n48,[false,false],(one 6 (false::one 0 (zero 58 [])))⟩,
  ⟨waits i 128 130 174 174 218 218,n47,[false,false],(one 7 (false::one 0 (zero 58 [])))⟩,
  ⟨waits i 10 10 10 12 10 12,n7,(firstWord 47 []),(one 0 (zero 58 []))⟩,
  ⟨waits i 123 123 123 125 123 125,n54,[false,false],(one 2 (false::one 0 (zero 56 [])))⟩,
  ⟨waits i 143 145 195 195 245 245,n53,[false,false],(one 3 (false::one 0 (zero 56 [])))⟩,
  ⟨waits i 6 6 6 8 6 8,n3,(firstWord 53 []),(one 0 (zero 56 []))⟩,
  ⟨waits i 127 127 127 129 127 129,n56,[false,false],(one 2 (false::one 0 (zero 54 [])))⟩,
  ⟨waits i 148 150 202 202 254 254,n55,[false,false],(one 3 (false::one 0 (zero 54 [])))⟩,
  ⟨waits i 129 131 149 149 167 167,n54,[false,false],(one 4 (false::one 0 (zero 54 [])))⟩,
  ⟨waits i 143 145 195 195 245 245,n53,[false,false],(one 5 (false::one 0 (zero 54 [])))⟩,
  ⟨waits i 8 8 8 10 8 10,n5,(firstWord 53 []),(one 0 (zero 54 []))⟩,
  ⟨waits i 131 131 131 133 131 133,n58,[false,false],(one 2 (false::one 0 (zero 52 [])))⟩,
  ⟨waits i 153 155 209 209 263 263,n57,[false,false],(one 3 (false::one 0 (zero 52 [])))⟩,
  ⟨waits i 141 143 177 177 211 211,n56,[false,false],(one 4 (false::one 0 (zero 52 [])))⟩,
  ⟨waits i 148 150 202 202 254 254,n55,[false,false],(one 5 (false::one 0 (zero 52 [])))⟩,
  ⟨waits i 129 131 149 149 167 167,n54,[false,false],(one 6 (false::one 0 (zero 52 [])))⟩,
  ⟨waits i 143 145 195 195 245 245,n53,[false,false],(one 7 (false::one 0 (zero 52 [])))⟩,
  ⟨waits i 10 10 10 12 10 12,n7,(firstWord 53 []),(one 0 (zero 52 []))⟩,
  ⟨waits i 135 135 135 137 135 137,n60,[false,false],(one 2 (false::one 0 (zero 50 [])))⟩,
  ⟨waits i 158 160 216 216 272 272,n59,[false,false],(one 3 (false::one 0 (zero 50 [])))⟩,
  ⟨waits i 6 6 6 8 6 8,n3,(firstWord 59 []),(one 0 (zero 50 []))⟩,
  ⟨waits i 139 139 139 141 139 141,n62,[false,false],(one 2 (false::one 0 (zero 48 [])))⟩,
  ⟨waits i 163 165 223 223 281 281,n61,[false,false],(one 3 (false::one 0 (zero 48 [])))⟩,
  ⟨waits i 6 6 6 8 6 8,n3,(firstWord 61 []),(one 0 (zero 48 []))⟩,
  ⟨waits i 143 143 143 145 143 145,n64,[false,false],(one 2 (false::one 0 (zero 46 [])))⟩,
  ⟨waits i 168 170 230 230 290 290,n63,[false,false],(one 3 (false::one 0 (zero 46 [])))⟩,
  ⟨waits i 155 157 195 195 233 233,n62,[false,false],(one 4 (false::one 0 (zero 46 [])))⟩,
  ⟨waits i 163 165 223 223 281 281,n61,[false,false],(one 5 (false::one 0 (zero 46 [])))⟩,
  ⟨waits i 8 8 8 10 8 10,n5,(firstWord 61 []),(one 0 (zero 46 []))⟩,
  ⟨waits i 147 147 147 149 147 149,n66,[false,false],(one 2 (false::one 0 (zero 44 [])))⟩,
  ⟨waits i 173 175 237 237 299 299,n65,[false,false],(one 3 (false::one 0 (zero 44 [])))⟩,
  ⟨waits i 151 153 175 175 197 197,n64,[false,false],(one 4 (false::one 0 (zero 44 [])))⟩,
  ⟨waits i 168 170 230 230 290 290,n63,[false,false],(one 5 (false::one 0 (zero 44 [])))⟩,
  ⟨waits i 155 157 195 195 233 233,n62,[false,false],(one 6 (false::one 0 (zero 44 [])))⟩,
  ⟨waits i 163 165 223 223 281 281,n61,[false,false],(one 7 (false::one 0 (zero 44 [])))⟩,
  ⟨waits i 10 10 10 12 10 12,n7,(firstWord 61 []),(one 0 (zero 44 []))⟩,
  ⟨waits i 151 151 151 153 151 153,n68,[false,false],(one 2 (false::one 0 (zero 42 [])))⟩,
  ⟨waits i 178 180 244 244 308 308,n67,[false,false],(one 3 (false::one 0 (zero 42 [])))⟩,
  ⟨waits i 6 6 6 8 6 8,n3,(firstWord 67 []),(one 0 (zero 42 []))⟩,
  ⟨waits i 155 155 155 157 155 157,n70,[false,false],(one 2 (false::one 0 (zero 40 [])))⟩,
  ⟨waits i 183 185 251 251 317 317,n69,[false,false],(one 3 (false::one 0 (zero 40 [])))⟩,
  ⟨waits i 169 171 213 213 255 255,n68,[false,false],(one 4 (false::one 0 (zero 40 [])))⟩,
  ⟨waits i 178 180 244 244 308 308,n67,[false,false],(one 5 (false::one 0 (zero 40 [])))⟩,
  ⟨waits i 8 8 8 10 8 10,n5,(firstWord 67 []),(one 0 (zero 40 []))⟩,
  ⟨waits i 159 159 159 161 159 161,n72,[false,false],(one 2 (false::one 0 (zero 38 [])))⟩,
  ⟨waits i 188 190 258 258 326 326,n71,[false,false],(one 3 (false::one 0 (zero 38 [])))⟩,
  ⟨waits i 6 6 6 8 6 8,n3,(firstWord 71 []),(one 0 (zero 38 []))⟩,
  ⟨waits i 163 163 163 165 163 165,n74,[false,false],(one 2 (false::one 0 (zero 36 [])))⟩,
  ⟨waits i 193 195 265 265 335 335,n73,[false,false],(one 3 (false::one 0 (zero 36 [])))⟩,
  ⟨waits i 6 6 6 8 6 8,n3,(firstWord 73 []),(one 0 (zero 36 []))⟩,
  ⟨waits i 167 167 167 169 167 169,n76,[false,false],(one 2 (false::one 0 (zero 34 [])))⟩,
  ⟨waits i 198 200 272 272 344 344,n75,[false,false],(one 3 (false::one 0 (zero 34 [])))⟩,
  ⟨waits i 183 185 231 231 277 277,n74,[false,false],(one 4 (false::one 0 (zero 34 [])))⟩,
  ⟨waits i 193 195 265 265 335 335,n73,[false,false],(one 5 (false::one 0 (zero 34 [])))⟩,
  ⟨waits i 8 8 8 10 8 10,n5,(firstWord 73 []),(one 0 (zero 34 []))⟩,
  ⟨waits i 171 171 171 173 171 173,n78,[false,false],(one 2 (false::one 0 (zero 32 [])))⟩,
  ⟨waits i 203 205 279 279 353 353,n77,[false,false],(one 3 (false::one 0 (zero 32 [])))⟩,
  ⟨waits i 173 175 193 193 211 211,n76,[false,false],(one 4 (false::one 0 (zero 32 [])))⟩,
  ⟨waits i 198 200 272 272 344 344,n75,[false,false],(one 5 (false::one 0 (zero 32 [])))⟩,
  ⟨waits i 183 185 231 231 277 277,n74,[false,false],(one 6 (false::one 0 (zero 32 [])))⟩,
  ⟨waits i 193 195 265 265 335 335,n73,[false,false],(one 7 (false::one 0 (zero 32 [])))⟩,
  ⟨waits i 10 10 10 12 10 12,n7,(firstWord 73 []),(one 0 (zero 32 []))⟩,
  ⟨waits i 175 175 175 177 175 177,n80,[false,false],(one 2 (false::one 0 (zero 30 [])))⟩,
  ⟨waits i 208 210 286 286 362 362,n79,[false,false],(one 3 (false::one 0 (zero 30 [])))⟩,
  ⟨waits i 6 6 6 8 6 8,n3,(firstWord 79 []),(one 0 (zero 30 []))⟩,
  ⟨waits i 179 179 179 181 179 181,n82,[false,false],(one 2 (false::one 0 (zero 28 [])))⟩,
  ⟨waits i 213 215 293 293 371 371,n81,[false,false],(one 3 (false::one 0 (zero 28 [])))⟩,
  ⟨waits i 197 199 249 249 299 299,n80,[false,false],(one 4 (false::one 0 (zero 28 [])))⟩,
  ⟨waits i 208 210 286 286 362 362,n79,[false,false],(one 5 (false::one 0 (zero 28 [])))⟩,
  ⟨waits i 8 8 8 10 8 10,n5,(firstWord 79 []),(one 0 (zero 28 []))⟩,
  ⟨waits i 183 183 183 185 183 185,n84,[false,false],(one 2 (false::one 0 (zero 26 [])))⟩,
  ⟨waits i 218 220 300 300 380 380,n83,[false,false],(one 3 (false::one 0 (zero 26 [])))⟩,
  ⟨waits i 6 6 6 8 6 8,n3,(firstWord 83 []),(one 0 (zero 26 []))⟩,
  ⟨waits i 187 187 187 189 187 189,n86,[false,false],(one 2 (false::one 0 (zero 24 [])))⟩,
  ⟨waits i 223 225 307 307 389 389,n85,[false,false],(one 3 (false::one 0 (zero 24 [])))⟩,
  ⟨waits i 195 197 227 227 257 257,n84,[false,false],(one 4 (false::one 0 (zero 24 [])))⟩,
  ⟨waits i 218 220 300 300 380 380,n83,[false,false],(one 5 (false::one 0 (zero 24 [])))⟩,
  ⟨waits i 8 8 8 10 8 10,n5,(firstWord 83 []),(one 0 (zero 24 []))⟩,
  ⟨waits i 191 191 191 193 191 193,n88,[false,false],(one 2 (false::one 0 (zero 22 [])))⟩,
  ⟨waits i 228 230 314 314 398 398,n87,[false,false],(one 3 (false::one 0 (zero 22 [])))⟩,
  ⟨waits i 211 213 267 267 321 321,n86,[false,false],(one 4 (false::one 0 (zero 22 [])))⟩,
  ⟨waits i 223 225 307 307 389 389,n85,[false,false],(one 5 (false::one 0 (zero 22 [])))⟩,
  ⟨waits i 195 197 227 227 257 257,n84,[false,false],(one 6 (false::one 0 (zero 22 [])))⟩,
  ⟨waits i 218 220 300 300 380 380,n83,[false,false],(one 7 (false::one 0 (zero 22 [])))⟩,
  ⟨waits i 10 10 10 12 10 12,n7,(firstWord 83 []),(one 0 (zero 22 []))⟩,
  ⟨waits i 195 195 195 197 195 197,n90,[false,false],(one 2 (false::one 0 (zero 20 [])))⟩,
  ⟨waits i 233 235 321 321 407 407,n89,[false,false],(one 3 (false::one 0 (zero 20 [])))⟩,
  ⟨waits i 6 6 6 8 6 8,n3,(firstWord 89 []),(one 0 (zero 20 []))⟩,
  ⟨waits i 199 199 199 201 199 201,n92,[false,false],(one 2 (false::one 0 (zero 18 [])))⟩,
  ⟨waits i 238 240 328 328 416 416,n91,[false,false],(one 3 (false::one 0 (zero 18 [])))⟩,
  ⟨waits i 203 205 227 227 249 249,n90,[false,false],(one 4 (false::one 0 (zero 18 [])))⟩,
  ⟨waits i 233 235 321 321 407 407,n89,[false,false],(one 5 (false::one 0 (zero 18 [])))⟩,
  ⟨waits i 8 8 8 10 8 10,n5,(firstWord 89 []),(one 0 (zero 18 []))⟩,
  ⟨waits i 203 203 203 205 203 205,n94,[false,false],(one 2 (false::one 0 (zero 16 [])))⟩,
  ⟨waits i 243 245 335 335 425 425,n93,[false,false],(one 3 (false::one 0 (zero 16 [])))⟩,
  ⟨waits i 225 227 285 285 343 343,n92,[false,false],(one 4 (false::one 0 (zero 16 [])))⟩,
  ⟨waits i 238 240 328 328 416 416,n91,[false,false],(one 5 (false::one 0 (zero 16 [])))⟩,
  ⟨waits i 203 205 227 227 249 249,n90,[false,false],(one 6 (false::one 0 (zero 16 [])))⟩,
  ⟨waits i 233 235 321 321 407 407,n89,[false,false],(one 7 (false::one 0 (zero 16 [])))⟩,
  ⟨waits i 10 10 10 12 10 12,n7,(firstWord 89 []),(one 0 (zero 16 []))⟩,
  ⟨waits i 207 207 207 209 207 209,n96,[false,false],(one 2 (false::one 0 (zero 14 [])))⟩,
  ⟨waits i 248 250 342 342 434 434,n95,[false,false],(one 3 (false::one 0 (zero 14 [])))⟩,
  ⟨waits i 217 219 253 253 287 287,n94,[false,false],(one 4 (false::one 0 (zero 14 [])))⟩,
  ⟨waits i 243 245 335 335 425 425,n93,[false,false],(one 5 (false::one 0 (zero 14 [])))⟩,
  ⟨waits i 225 227 285 285 343 343,n92,[false,false],(one 6 (false::one 0 (zero 14 [])))⟩,
  ⟨waits i 238 240 328 328 416 416,n91,[false,false],(one 7 (false::one 0 (zero 14 [])))⟩,
  ⟨waits i 203 205 227 227 249 249,n90,[false,false],(one 8 (false::one 0 (zero 14 [])))⟩,
  ⟨waits i 233 235 321 321 407 407,n89,[false,false],(one 9 (false::one 0 (zero 14 [])))⟩,
  ⟨waits i 12 12 12 14 12 14,n9,(firstWord 89 []),(one 0 (zero 14 []))⟩,
  ⟨waits i 197 199 201 201 203 203,n88,[false,false],(one 9 (false::one 1 (zero 14 [])))⟩,
  ⟨waits i 228 230 314 314 398 398,n87,[false,false],(one 10 (false::one 1 (zero 14 [])))⟩,
  ⟨waits i 211 213 267 267 321 321,n86,[false,false],(one 11 (false::one 1 (zero 14 [])))⟩,
  ⟨waits i 223 225 307 307 389 389,n85,[false,false],(one 12 (false::one 1 (zero 14 [])))⟩,
  ⟨waits i 195 197 227 227 257 257,n84,[false,false],(one 13 (false::one 1 (zero 14 [])))⟩,
  ⟨waits i 218 220 300 300 380 380,n83,[false,false],(one 14 (false::one 1 (zero 14 [])))⟩,
  ⟨waits i 17 17 17 19 17 19,n14,(firstWord 83 []),(one 1 (zero 14 []))⟩,
  ⟨waits i 194 196 206 206 216 216,n82,[false,false],(one 14 (false::one 2 (zero 14 [])))⟩,
  ⟨waits i 213 215 293 293 371 371,n81,[false,false],(one 15 (false::one 2 (zero 14 [])))⟩,
  ⟨waits i 197 199 249 249 299 299,n80,[false,false],(one 16 (false::one 2 (zero 14 [])))⟩,
  ⟨waits i 208 210 286 286 362 362,n79,[false,false],(one 17 (false::one 2 (zero 14 [])))⟩,
  ⟨waits i 20 20 20 22 20 22,n17,(firstWord 79 []),(one 2 (zero 14 []))⟩,
  ⟨waits i 203 203 203 207 203 207,n78,[false,false],(one 20 (false::one 2 (zero 12 [])))⟩,
  ⟨waits i 203 205 279 279 353 353,n77,[false,false],(one 21 (false::one 2 (zero 12 [])))⟩,
  ⟨waits i 173 175 193 193 211 211,n76,[false,false],(one 22 (false::one 2 (zero 12 [])))⟩,
  ⟨waits i 198 200 272 272 344 344,n75,[false,false],(one 23 (false::one 2 (zero 12 [])))⟩,
  ⟨waits i 183 185 231 231 277 277,n74,[false,false],(one 24 (false::one 2 (zero 12 [])))⟩,
  ⟨waits i 193 195 265 265 335 335,n73,[false,false],(one 25 (false::one 2 (zero 12 [])))⟩,
  ⟨waits i 28 28 28 30 28 30,n25,(firstWord 73 []),(one 2 (zero 12 []))⟩,
  ⟨waits i 183 185 191 191 197 197,n72,[false,false],(one 25 (false::one 3 (zero 12 [])))⟩,
  ⟨waits i 188 190 258 258 326 326,n71,[false,false],(one 26 (false::one 3 (zero 12 [])))⟩,
  ⟨waits i 29 29 29 31 29 31,n26,(firstWord 71 []),(one 3 (zero 12 []))⟩,
  ⟨waits i 188 190 212 212 234 234,n70,[false,false],(one 26 (false::one 4 (zero 12 [])))⟩,
  ⟨waits i 183 185 251 251 317 317,n69,[false,false],(one 27 (false::one 4 (zero 12 [])))⟩,
  ⟨waits i 169 171 213 213 255 255,n68,[false,false],(one 28 (false::one 4 (zero 12 [])))⟩,
  ⟨waits i 178 180 244 244 308 308,n67,[false,false],(one 29 (false::one 4 (zero 12 [])))⟩,
  ⟨waits i 32 32 32 34 32 34,n29,(firstWord 67 []),(one 4 (zero 12 []))⟩,
  ⟨waits i 249 251 251 253 251 253,n96,[false,false],(one 4 (false::one 1 (zero 11 [])))⟩,
  ⟨waits i 248 250 342 342 434 434,n95,[false,false],(one 5 (false::one 1 (zero 11 [])))⟩,
  ⟨waits i 217 219 253 253 287 287,n94,[false,false],(one 6 (false::one 1 (zero 11 [])))⟩,
  ⟨waits i 243 245 335 335 425 425,n93,[false,false],(one 7 (false::one 1 (zero 11 [])))⟩,
  ⟨waits i 225 227 285 285 343 343,n92,[false,false],(one 8 (false::one 1 (zero 11 [])))⟩,
  ⟨waits i 238 240 328 328 416 416,n91,[false,false],(one 9 (false::one 1 (zero 11 [])))⟩,
  ⟨waits i 203 205 227 227 249 249,n90,[false,false],(one 10 (false::one 1 (zero 11 [])))⟩,
  ⟨waits i 233 235 321 321 407 407,n89,[false,false],(one 11 (false::one 1 (zero 11 [])))⟩,
  ⟨waits i 14 14 14 16 14 16,n11,(firstWord 89 []),(one 1 (zero 11 []))⟩]
end TM17.Long.Family

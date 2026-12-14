import OMAStatements.S_arxiv_1806_09209
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.Order.Group.End
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fin.Rev
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Combinatorics.Digraph.Basic
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Finset.Sort
import Mathlib.Order.RelClasses
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Logic.Function.Iterate
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.Fintype.Option
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel
import Mathlib.Tactic.ByContra
import Mathlib.Combinatorics.SimpleGraph.Copy
import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Quot
import Mathlib.Data.List.Permutation
import Mathlib.Data.List.FinRange
import Mathlib.Algebra.BigOperators.Fin
namespace z0c

def bit (m k:ℕ):ℕ:=m / 2^k % 2
def reindex (m n:ℕ) (p:List ℕ):ℕ:=
  ((List.range n).flatMap (fun i=>(List.range n).map (fun j=>
    bit m (i*n+j) * 2^(p[i]!*n+p[j]!)))).sum
def perms2:List (List ℕ):=[[0,1],[1,0]]
def perms3:List (List ℕ):=[[0,1,2],[0,2,1],[1,0,2],[1,2,0],[2,0,1],[2,1,0]]
def perms4:List (List ℕ):=[[0,1,2,3],[0,1,3,2],[0,2,1,3],[0,2,3,1],[0,3,1,2],[0,3,2,1],[1,0,2,3],[1,0,3,2],[1,2,0,3],[1,2,3,0],[1,3,0,2],[1,3,2,0],[2,0,1,3],[2,0,3,1],[2,1,0,3],[2,1,3,0],[2,3,0,1],[2,3,1,0],[3,0,1,2],[3,0,2,1],[3,1,0,2],[3,1,2,0],[3,2,0,1],[3,2,1,0]]
def zh5 (m:ℕ):ℕ:=(perms2.map (reindex m 2)).foldl min m
def z0m (m:ℕ):ℕ:=(perms3.map (reindex m 3)).foldl min m
def zcS (m:ℕ):ℕ:=(perms4.map (reindex m 4)).foldl min m
def erase (m n v:ℕ):ℕ:=
  ((List.range (n-1)).flatMap (fun i=>(List.range (n-1)).map (fun j=>
    bit m ((if i < v then i else i+1)*n+(if j < v then j else j+1)) * 2^(i*(n-1)+j)))).sum
def extend (m n b:ℕ):ℕ:=
  ((List.range n).flatMap (fun i=>(List.range n).map (fun j=>
    bit m (i*n+j)*2^(i*(n+1)+j)))).sum +
  ((List.range n).map (fun i=>bit b i*2^(i*(n+1)+n))).sum +
  ((List.range n).map (fun i=>bit b (n+i)*2^(n*(n+1)+i))).sum +
  bit b (2*n)*2^((n+1)^2-1)
def zau (m:ℕ):ℕ:=
  (((List.range 3).map (fun v=>zh5 (erase m 3 v))).eraseDups.map (fun c=>2^c)).sum +
    (if z0m m = 6 then 65536 else 0) + (if z0m m = 279 then 131072 else 0)
def z80 (m:ℕ):ℕ:=
  match m/16 with
  | 0=>(#[1,3,5,11,5,11,65541,9,5,35,65,131,5,41,69,137]:Array ℕ)[m%16]?.getD 0
  | 1=>(#[3,514,35,2050,6,522,38,2058,11,2050,131,32770,14,2058,134,32778]:Array ℕ)[m%16]?.getD 0
  | 2=>(#[5,6,5,14,5,14,4,12,65541,38,69,134,4,44,68,140]:Array ℕ)[m%16]?.getD 0
  | 3=>(#[11,522,41,2058,14,520,44,2056,9,2058,137,32778,12,2056,140,32776]:Array ℕ)[m%16]?.getD 0
  | 4=>(#[5,35,5,41,65,131,69,137,5,33,69,161,69,161,65,129]:Array ℕ)[m%16]?.getD 0
  | 5=>(#[6,546,38,2082,66,642,98,2178,14,2082,134,32802,74,2178,194,32898]:Array ℕ)[m%16]?.getD 0
  | 6=>(#[5,38,4,44,69,134,68,140,4,36,68,164,68,164,68,132]:Array ℕ)[m%16]?.getD 0
  | 7=>(#[14,552,44,2088,74,648,104,2184,12,2088,140,32808,72,2184,200,32904]:Array ℕ)[m%16]?.getD 0
  | 8=>(#[5,6,5,14,5,14,4,12,5,38,69,134,4,44,68,140]:Array ℕ)[m%16]?.getD 0
  | 9=>(#[35,546,33,2082,38,552,36,2088,41,2082,161,32802,44,2088,164,32808]:Array ℕ)[m%16]?.getD 0
  | 10=>(#[65,66,69,74,69,74,68,72,69,98,65,194,68,104,68,200]:Array ℕ)[m%16]?.getD 0
  | 11=>(#[131,642,161,2178,134,648,164,2184,137,2178,129,32898,140,2184,132,32904]:Array ℕ)[m%16]?.getD 0
  | 12=>(#[65541,38,4,44,69,134,68,140,4,36,68,164,68,164,68,132]:Array ℕ)[m%16]?.getD 0
  | 13=>(#[38,544,36,2080,98,672,96,2208,44,2080,164,32800,104,2208,224,32928]:Array ℕ)[m%16]?.getD 0
  | 14=>(#[69,98,68,104,65,194,68,200,68,96,68,224,68,224,64,192]:Array ℕ)[m%16]?.getD 0
  | 15=>(#[134,672,164,2208,194,640,224,2176,140,2208,132,32928,200,2176,192,32896]:Array ℕ)[m%16]?.getD 0
  | 16=>(#[3,514,6,522,35,2050,38,2058,6,546,66,642,38,2082,98,2178]:Array ℕ)[m%16]?.getD 0
  | 17=>(#[514,512,546,2560,546,2560,544,133632,522,2560,642,33280,552,2560,672,35328]:Array ℕ)[m%16]?.getD 0
  | 18=>(#[35,546,38,552,33,2082,36,2088,38,544,98,672,36,2080,96,2208]:Array ℕ)[m%16]?.getD 0
  | 19=>(#[2050,2560,2082,2560,2082,2560,2080,2048,2058,133632,2178,35328,2088,2048,2208,34816]:Array ℕ)[m%16]?.getD 0
  | 20=>(#[11,2050,14,2058,131,32770,134,32778,14,2082,74,2178,134,32802,194,32898]:Array ℕ)[m%16]?.getD 0
  | 21=>(#[522,2560,552,2560,642,33280,672,35328,520,2560,648,35328,648,35328,640,33280]:Array ℕ)[m%16]?.getD 0
  | 22=>(#[41,2082,44,2088,161,32802,164,32808,44,2080,104,2208,164,32800,224,32928]:Array ℕ)[m%16]?.getD 0
  | 23=>(#[2058,2560,2088,2048,2178,35328,2208,34816,2056,2048,2184,34816,2184,34816,2176,34816]:Array ℕ)[m%16]?.getD 0
  | 24=>(#[11,522,14,520,41,2058,44,2056,14,552,74,648,44,2088,104,2184]:Array ℕ)[m%16]?.getD 0
  | 25=>(#[2050,2560,2082,2560,2082,2560,2080,2048,2058,2560,2178,35328,2088,2048,2208,34816]:Array ℕ)[m%16]?.getD 0
  | 26=>(#[131,642,134,648,161,2178,164,2184,134,672,194,640,164,2208,224,2176]:Array ℕ)[m%16]?.getD 0
  | 27=>(#[32770,33280,32802,35328,32802,35328,32800,34816,32778,35328,32898,33280,32808,34816,32928,34816]:Array ℕ)[m%16]?.getD 0
  | 28=>(#[9,2058,12,2056,137,32778,140,32776,12,2088,72,2184,140,32808,200,32904]:Array ℕ)[m%16]?.getD 0
  | 29=>(#[2058,133632,2088,2048,2178,35328,2208,34816,2056,2048,2184,34816,2184,34816,2176,34816]:Array ℕ)[m%16]?.getD 0
  | 30=>(#[137,2178,140,2184,129,32898,132,32904,140,2208,200,2176,132,32928,192,32896]:Array ℕ)[m%16]?.getD 0
  | 31=>(#[32778,35328,32808,34816,32898,33280,32928,34816,32776,34816,32904,34816,32904,34816,32896,32768]:Array ℕ)[m%16]?.getD 0
  | _=>0
def parentBase (m:ℕ):List ℕ:=(List.range 4).map (fun v=>z80 (erase m 4 v))
def sameSet (xs ys:List ℕ):Bool:=
  xs.all (fun x=>ys.contains x) && ys.all (fun y=>xs.contains y)
def zcR (m:ℕ) (f:List ℕ):Bool:=
  (List.range 128).any (fun b=>sameSet (parentBase (extend m 3 b)) f)
def z60 (base:ℕ) (has:List ℕ → Bool):ℕ:=
  match base with
  | 1=>0
  | 3=>1
  | 4=>(if has [4,65541] then 38 else 98)
  | 5=>(if has [1,5,65,69] then 2 else (if has [1,5,65541] then 12 else 36))
  | 6=>20
  | 9=>7
  | 11=>3
  | 12=>39
  | 14=>(if has [3,14,65541] then 28 else 37)
  | 33=>73
  | 35=>9
  | 36=>105
  | 38=>(if has [3,38,65541] then 22 else 82)
  | 41=>13
  | 44=>(if has [9,44,65541] then 45 else 99)
  | 64=>238
  | 65=>(if has [1,5,65,69] then 10 else 78)
  | 66=>84
  | 68=>(if has [4,68,69,65541] then (if has [5,65,68,65541] then 102 else 108) else (if has [4,5,68,69] then 46 else 110))
  | 69=>(if has [1,69,65541] then 14 else 74)
  | 72=>124
  | 74=>92
  | 96=>214
  | 98=>86
  | 104=>118
  | 129=>79
  | 131=>11
  | 132=>111
  | 134=>(if has [3,134,65541] then 30 else 90)
  | 137=>15
  | 140=>(if has [9,140,65541] then 47 else 103)
  | 161=>75
  | 164=>(if has [33,164,65541] then 107 else 109)
  | 192=>239
  | 194=>94
  | 200=>126
  | 224=>222
  | 512=>273
  | 514=>17
  | 520=>53
  | 522=>21
  | 544=>209
  | 546=>81
  | 552=>113
  | 640=>245
  | 642=>85
  | 648=>117
  | 672=>213
  | 2048=>(if has [2048,133632] then 311 else 371)
  | 2050=>19
  | 2056=>55
  | 2058=>(if has [514,2058,133632] then 23 else 29)
  | 2080=>211
  | 2082=>(if has [514,2082,133632] then 83 else 89)
  | 2088=>(if has [520,2088,133632] then 115 else 121)
  | 2176=>247
  | 2178=>(if has [514,2178,133632] then 87 else 93)
  | 2184=>(if has [520,2184,133632] then 119 else 125)
  | 2208=>(if has [544,2208,133632] then 215 else 221)
  | 2560=>(if has [512,2560,33280,35328] then 275 else (if has [512,2560,133632] then 285 else 309))
  | 32768=>511
  | 32770=>27
  | 32776=>63
  | 32778=>31
  | 32800=>219
  | 32802=>91
  | 32808=>123
  | 32896=>255
  | 32898=>95
  | 32904=>127
  | 32928=>223
  | 33280=>(if has [512,2560,33280,35328] then 283 else 351)
  | 34816=>(if has [2048,34816,35328,133632] then (if has [2560,33280,34816,133632] then 375 else 381) else (if has [2048,2560,34816,35328] then 319 else 383))
  | 35328=>(if has [512,35328,133632] then 287 else 347)
  | 65541=>6
  | 133632=>279
  | _=>0
def z35 (m:ℕ):ℕ:=z60 (z80 m) (zcR m)
def decoded3 (m:ℕ):ℕ:=z35 (z0m m)
def reps3:Array ℕ:=#[0,1,2,3,6,7,9,10,11,12,13,14,15,17,19,20,21,22,23,27,28,29,30,31,36,37,38,39,45,46,47,53,55,63,73,74,75,78,79,81,82,83,84,85,86,87,89,90,91,92,93,94,95,98,99,102,103,105,107,108,109,110,111,113,115,117,118,119,121,123,124,125,126,127,209,211,213,214,215,219,221,222,223,238,239,245,247,255,273,275,279,283,285,287,309,311,319,347,351,371,375,381,383,511]
def z5c (p:ℕ):Bool:=
  (List.range 64).all (fun q=>decide (z80 (64*p+q) = zau (64*p+q)))
def z07 (p:ℕ):Bool:=
  (List.range 1).all (fun q=>decide (z35 (reps3[p+q]?.getD 0) = reps3[p+q]?.getD 0))
def z1o (p:ℕ):Bool:=
  (List.range 64).all (fun q=>reps3.toList.contains (z0m (64*p+q)))
def z1x (m:ℕ):ℕ:=
  (((List.range 128).map (fun b=>zcS (extend m 3 b))).eraseDups).length
def z05 (m:ℕ) (tab:List ℕ) (p:ℕ):Bool:=
  (List.range 16).all (fun q=>decide (zcS (extend m 3 (16*p+q)) = tab[16*p+q]?.getD 0))
def z34:List ℕ:=[2,6,20,70,72,76,392,2186,20,22,322,326,328,332,4418,4434,68,70,274,340,392,408,4420,4436,70,86,326,342,394,410,4422,4438,72,74,328,344,388,404,4424,4440,74,90,330,346,390,406,4426,4442,76,92,332,348,396,412,4428,4444,78,94,334,350,398,414,4430,4446,36,38,290,337,385,401,4417,4433,52,54,323,339,387,403,4419,4435,69,85,306,341,393,409,4421,4437,71,87,327,343,395,411,4423,4439,73,89,329,345,389,405,4425,4441,75,91,331,347,391,407,4427,4443,77,93,333,349,397,413,4429,4445,79,95,335,351,399,415,4431,4447]
def z33:List ℕ:=[6,14,74,78,74,78,904,2190,28,30,330,334,330,334,4546,4562,76,78,404,468,456,472,4548,4564,92,94,454,470,458,474,4550,4566,76,78,456,472,404,468,4548,4564,92,94,458,474,454,470,4550,4566,204,206,460,476,460,476,4556,4572,206,222,462,478,462,478,4558,4574,44,46,449,465,449,465,4545,4561,60,62,451,467,451,467,4547,4563,108,110,453,469,457,473,4549,4565,124,126,455,471,459,475,4551,4567,108,110,457,473,453,469,4549,4565,124,126,459,475,455,471,4551,4567,205,221,461,477,461,477,4557,4573,207,223,463,479,463,479,4559,4575]
def z2c:List ℕ:=[20,28,74,92,328,394,456,2204,280,282,344,348,4418,4422,4994,5010,328,330,390,454,4740,4742,4748,5012,344,346,856,858,4742,4758,4998,5014,392,394,904,906,4424,4678,4548,5016,408,410,906,922,4692,4694,5002,5018,456,458,908,924,4748,4764,5004,5020,472,474,910,926,4750,4766,5006,5022,296,298,808,810,4644,4646,4993,5009,312,314,824,826,4660,4662,4995,5011,360,362,872,874,4741,4757,4997,5013,376,378,888,890,4743,4759,4999,5015,424,426,905,921,4708,4710,5001,5017,440,442,907,923,4724,4726,5003,5019,488,490,909,925,4749,4765,5005,5021,504,506,911,927,4751,4767,5007,5023]
def z1Q:List ℕ:=[1059,1067,1081,1195,1129,1197,1449,3243,5155,5163,5283,5291,5285,5293,7331,7339,5169,5297,5177,5305,5537,7345,5545,7353,13347,13355,13369,13483,15395,15403,15417,15531,5217,5345,5793,7393,5225,5353,5801,7401,13349,13357,15397,15405,13417,13485,15465,15533,13601,15649,13609,15657,13729,15777,13737,15785,29731,29739,29753,29867,29801,29869,30121,31915,33827,33831,33845,33895,33897,33901,34217,36011,33845,33847,34147,34151,34153,34157,38243,38259,33893,33895,34099,34165,34217,34233,38245,38261,33895,33911,34151,34167,34219,34235,38247,38263,33897,33899,34153,34169,34213,34229,38249,38265,33899,33915,34155,34171,34215,34231,38251,38267,33901,33917,34157,34173,34221,34237,38253,38269,33903,33919,34159,34175,34223,34239,38255,38271]
def z1P:List ℕ:=[1063,1071,1145,1199,1145,1199,1961,3247,5159,5167,5287,5295,5287,5295,7335,7343,5233,5361,5241,5369,6049,7409,6057,7417,13351,13359,13433,13487,15399,15407,15481,15535,5233,5361,6049,7409,5241,5369,6057,7417,13351,13359,15399,15407,13433,13487,15481,15535,14113,16161,14121,16169,14121,16169,14249,16297,29735,29743,29817,29871,29817,29871,30633,31919,33831,33839,33899,33903,33899,33903,34729,36015,33853,33855,34155,34159,34155,34159,38371,38387,33901,33903,34229,34293,34281,34297,38373,38389,33917,33919,34279,34295,34283,34299,38375,38391,33901,33903,34281,34297,34229,34293,38373,38389,33917,33919,34283,34299,34279,34295,38375,38391,34029,34031,34285,34301,34285,34301,38381,38397,34031,34047,34287,34303,34287,34303,38383,38399]
def z1O:List ℕ:=[1077,1085,1131,1213,1385,1451,1513,3261,5173,5181,5301,5309,5539,5547,7349,7357,5219,5347,5227,5355,5797,7395,5805,7403,13365,13373,13419,13501,15413,15421,15467,15549,5473,5809,5601,7649,5481,5817,5609,7657,13603,13611,15651,15659,13731,13739,15779,15787,13665,15713,13793,15841,13673,15721,13801,15849,29749,29757,29803,29885,30057,30123,30185,31933,33845,33853,33899,33917,34153,34219,34281,36029,34105,34107,34169,34173,38243,38247,38819,38835,34153,34155,34215,34279,38565,38567,38573,38837,34169,34171,34681,34683,38567,38583,38823,38839,34217,34219,34729,34731,38249,38503,38373,38841,34233,34235,34731,34747,38517,38519,38827,38843,34281,34283,34733,34749,38573,38589,38829,38845,34297,34299,34735,34751,38575,38591,38831,38847]
end z0c


namespace z0c

def z2W (m:ℕ):ℕ:=
  (((List.range 3).map (fun v=>zh5 (erase m 3 v))).eraseDups.map (fun c=>2^c)).sum
def forkDeckTest (m:ℕ):Bool:=
  decide ((z2W m = 5 → z0m m = 2 ∨ z0m m = 6 ∨ z0m m = 12 ∨ z0m m = 36) ∧ 
    (z2W m = 2560 → z0m m = 275 ∨ z0m m = 279 ∨ z0m m = 285 ∨ z0m m = 309))

end z0c


namespace z0c

def zcX (m:ℕ):ℕ:=
  (((List.range 32).map (fun b=>z0m (extend m 2 b))).eraseDups).length

end z0c


namespace OMA.S_arxiv_1806_09209.z1a
open z0c

def zdk (a b:Bool) (t:Fin 4):ℕ:=
  (if a then 1 else 0)+(if b then 8 else 0)+(if t = 1 ∨ t = 3 then 2 else 0)+(if t = 2 ∨ t = 3 then 4 else 0)

end OMA.S_arxiv_1806_09209.z1a


namespace z0c

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def zkk:{w : Bool // (z5c 0 = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def zkj:{w : Bool // (z5c 1 = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def zki:{w : Bool // (z5c 2 = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def zkh:{w : Bool // (z5c 3 = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def zkg:{w : Bool // (z5c 4 = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def zkf:{w : Bool // (z5c 5 = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def zke:{w : Bool // (z5c 6 = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def zkd:{w : Bool // (z5c 7 = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def zat:{w : Bool // (z1o 0 = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def zas:{w : Bool // (z1o 1 = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def zar:{w : Bool // (z1o 2 = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def zaq:{w : Bool // (z1o 3 = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def zap:{w : Bool // (z1o 4 = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def zao:{w : Bool // (z1o 5 = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def zan:{w : Bool // (z1o 6 = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def zam:{w : Bool // (z1o 7 = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def zgd:{w : Bool // (z07 0 = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def zgc:{w : Bool // (z07 1 = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def zgb:{w : Bool // (z07 2 = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def zga:{w : Bool // (z07 3 = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def zg9:{w : Bool // (z07 4 = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def zg8:{w : Bool // (z07 5 = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def zg7:{w : Bool // (z07 6 = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def zg6:{w : Bool // (z07 7 = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def zg5:{w : Bool // (z07 8 = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def zg4:{w : Bool // (z07 9 = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def zf4:{w : Bool // (z07 10 = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def zf3:{w : Bool // (z07 11 = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def zf2:{w : Bool // (z07 12 = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def zf1:{w : Bool // (z07 13 = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def zf0:{w : Bool // (z07 14 = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def zeZ:{w : Bool // (z07 15 = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def zeY:{w : Bool // (z07 16 = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def zeX:{w : Bool // (z07 17 = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def zeW:{w : Bool // (z07 18 = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def zeV:{w : Bool // (z07 19 = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def zeU:{w : Bool // (z07 20 = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def zeT:{w : Bool // (z07 21 = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def zeS:{w : Bool // (z07 22 = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def zeR:{w : Bool // (z07 23 = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def zeQ:{w : Bool // (z07 24 = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def zeP:{w : Bool // (z07 25 = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def zeO:{w : Bool // (z07 26 = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def zeN:{w : Bool // (z07 27 = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def zeM:{w : Bool // (z07 28 = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def zeL:{w : Bool // (z07 29 = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def zeK:{w : Bool // (z07 30 = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def zeJ:{w : Bool // (z07 31 = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def zeI:{w : Bool // (z07 32 = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def zeH:{w : Bool // (z07 33 = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def zeG:{w : Bool // (z07 34 = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def zeF:{w : Bool // (z07 35 = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def zeE:{w : Bool // (z07 36 = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def zeD:{w : Bool // (z07 37 = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def zeC:{w : Bool // (z07 38 = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def zeB:{w : Bool // (z07 39 = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def zeA:{w : Bool // (z07 40 = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def zez:{w : Bool // (z07 41 = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def zey:{w : Bool // (z07 42 = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def zex:{w : Bool // (z07 43 = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def zew:{w : Bool // (z07 44 = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def zev:{w : Bool // (z07 45 = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def zeu:{w : Bool // (z07 46 = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def zet:{w : Bool // (z07 47 = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def zes:{w : Bool // (z07 48 = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def zer:{w : Bool // (z07 49 = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def zeq:{w : Bool // (z07 50 = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def zep:{w : Bool // (z07 51 = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def zeo:{w : Bool // (z07 52 = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def zen:{w : Bool // (z07 53 = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def zem:{w : Bool // (z07 54 = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def zel:{w : Bool // (z07 55 = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def zek:{w : Bool // (z07 56 = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def zej:{w : Bool // (z07 57 = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def zei:{w : Bool // (z07 58 = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def zeh:{w : Bool // (z07 59 = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def zeg:{w : Bool // (z07 60 = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def zef:{w : Bool // (z07 61 = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def zee:{w : Bool // (z07 62 = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def zed:{w : Bool // (z07 63 = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def zec:{w : Bool // (z07 64 = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def zeb:{w : Bool // (z07 65 = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def zea:{w : Bool // (z07 66 = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def ze9:{w : Bool // (z07 67 = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def ze8:{w : Bool // (z07 68 = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def ze7:{w : Bool // (z07 69 = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def ze6:{w : Bool // (z07 70 = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def ze5:{w : Bool // (z07 71 = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def ze4:{w : Bool // (z07 72 = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def ze3:{w : Bool // (z07 73 = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def ze2:{w : Bool // (z07 74 = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def ze1:{w : Bool // (z07 75 = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def ze0:{w : Bool // (z07 76 = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def zdZ:{w : Bool // (z07 77 = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def zdY:{w : Bool // (z07 78 = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def zdX:{w : Bool // (z07 79 = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def zdW:{w : Bool // (z07 80 = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def zdV:{w : Bool // (z07 81 = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def zdU:{w : Bool // (z07 82 = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def zdT:{w : Bool // (z07 83 = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def zdS:{w : Bool // (z07 84 = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def zdR:{w : Bool // (z07 85 = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def zdQ:{w : Bool // (z07 86 = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def zdP:{w : Bool // (z07 87 = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def zdO:{w : Bool // (z07 88 = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def zdN:{w : Bool // (z07 89 = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def zdM:{w : Bool // (z07 90 = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def zdL:{w : Bool // (z07 91 = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def zdK:{w : Bool // (z07 92 = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def zdJ:{w : Bool // (z07 93 = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def zdI:{w : Bool // (z07 94 = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def zdH:{w : Bool // (z07 95 = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def zdG:{w : Bool // (z07 96 = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def zdF:{w : Bool // (z07 97 = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def zdE:{w : Bool // (z07 98 = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def zdD:{w : Bool // (z07 99 = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def zcI:{w : Bool // (z07 100 = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def zcH:{w : Bool // (z07 101 = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def zcG:{w : Bool // (z07 102 = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def zcF:{w : Bool // (z07 103 = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def zix:{w : Bool // (z05 2 z34 0 = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def ziw:{w : Bool // (z05 2 z34 1 = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def ziv:{w : Bool // (z05 2 z34 2 = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def ziu:{w : Bool // (z05 2 z34 3 = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def zit:{w : Bool // (z05 2 z34 4 = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def zis:{w : Bool // (z05 2 z34 5 = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def zir:{w : Bool // (z05 2 z34 6 = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def ziq:{w : Bool // (z05 2 z34 7 = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def zip:{w : Bool // (z05 6 z33 0 = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def zio:{w : Bool // (z05 6 z33 1 = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def zin:{w : Bool // (z05 6 z33 2 = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def zim:{w : Bool // (z05 6 z33 3 = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def zil:{w : Bool // (z05 6 z33 4 = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def zik:{w : Bool // (z05 6 z33 5 = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def zij:{w : Bool // (z05 6 z33 6 = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def zii:{w : Bool // (z05 6 z33 7 = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def zh2:{w : Bool // (z05 12 z2c 0 = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def zh1:{w : Bool // (z05 12 z2c 1 = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def zh0:{w : Bool // (z05 12 z2c 2 = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def zgZ:{w : Bool // (z05 12 z2c 3 = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def zgY:{w : Bool // (z05 12 z2c 4 = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def zgX:{w : Bool // (z05 12 z2c 5 = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def zgW:{w : Bool // (z05 12 z2c 6 = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def zgV:{w : Bool // (z05 12 z2c 7 = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def zg2:{w : Bool // (z05 275 z1Q 0 = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def zg1:{w : Bool // (z05 275 z1Q 1 = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def zg0:{w : Bool // (z05 275 z1Q 2 = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def zfZ:{w : Bool // (z05 275 z1Q 3 = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def zfY:{w : Bool // (z05 275 z1Q 4 = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def zfX:{w : Bool // (z05 275 z1Q 5 = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def zfW:{w : Bool // (z05 275 z1Q 6 = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def zfV:{w : Bool // (z05 275 z1Q 7 = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def zfU:{w : Bool // (z05 279 z1P 0 = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def zfT:{w : Bool // (z05 279 z1P 1 = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def zfS:{w : Bool // (z05 279 z1P 2 = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def zfR:{w : Bool // (z05 279 z1P 3 = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def zfQ:{w : Bool // (z05 279 z1P 4 = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def zfP:{w : Bool // (z05 279 z1P 5 = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def zfO:{w : Bool // (z05 279 z1P 6 = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def zfN:{w : Bool // (z05 279 z1P 7 = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def zfM:{w : Bool // (z05 285 z1O 0 = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def zfL:{w : Bool // (z05 285 z1O 1 = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def zfK:{w : Bool // (z05 285 z1O 2 = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def zfJ:{w : Bool // (z05 285 z1O 3 = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def zfI:{w : Bool // (z05 285 z1O 4 = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def zfH:{w : Bool // (z05 285 z1O 5 = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def zfG:{w : Bool // (z05 285 z1O 6 = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def zfF:{w : Bool // (z05 285 z1O 7 = true)}:=⟨true,by decide +kernel⟩
end z0c


namespace z0c

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def zfD:{w : Bool // ((List.range 512).all forkDeckTest = true)}:=⟨true,by decide +kernel⟩
def z7Q:{w : Bool // (z2W 6 = 5 ∧ z2W 279 = 2560)}:=⟨true,by decide +kernel⟩
end z0c


namespace z0c

end z0c


namespace z0b
open scoped BigOperators

abbrev PairIx (n:ℕ):={p:Fin n × Fin n // p.1 < p.2}
def weight {n k:ℕ} (f:PairIx n → Fin k) (u v:Fin n):ℕ:=
  if h:u < v then (f ⟨(u,v),h⟩).val
  else if h:v < u then (f ⟨(v,u),h⟩).val else 0
def z4R {n k:ℕ} (f:PairIx n → Fin k) (s:Finset (Fin n)) (u:Fin n):ℕ:=
  ∑ v ∈ s,weight f u v
def edgeOn {n k:ℕ} (f:PairIx n → Fin k) (s:Finset (Fin n)):ℕ:=
  ∑ u ∈ s,∑ v ∈ s,if u < v then weight f u v else 0
def z2V {n:ℕ} (f:PairIx n → Fin 2) (s:Finset (Fin n)):ℕ:=
  ∑ v ∈ (s.powersetCard 3).image (fun t=>edgeOn f t),2 ^ v
def z2f (f:PairIx 5 → Fin 2):ℕ:=
  ∑ v ∈ ((Finset.univ:Finset (Fin 5)).powersetCard 4).image (z2V f),2 ^ v
def zdC {n k:ℕ} (f:PairIx n → Fin k):ℕ:=
  (Finset.univ:Finset (Fin n)).sup (z4R f Finset.univ)
def z6L (key:ℕ):ℕ:=
  match key with
  | 1=>0
  | 2=>1
  | 3=>1
  | 4=>2
  | 5=>3
  | 6=>2
  | 7=>2
  | 8=>3
  | 10=>2
  | 12=>3
  | 14=>3
  | _=>0
def z2x:List ℕ:=[34,256,4112,4128,4352,16388,16424,17664,20544,20640,20736]
end z0b


namespace z0b
open scoped BigOperators

def z01 (k:ℕ):(m:ℕ) → ((Fin m → Fin k) → Bool) → Bool
  | 0,f=>f (fun i=>Fin.elim0 i)
  | m + 1,f=>(List.finRange k).all (fun a=>z01 k m (fun v=>f (Fin.cons a v)))
def pairs4:Fin 6 → PairIx 4:=
  ![⟨(0,1),by decide⟩,⟨(0,2),by decide⟩,⟨(1,2),by decide⟩,⟨(0,3),by decide⟩,⟨(1,3),by decide⟩,⟨(2,3),by decide⟩]
def pairIndex4 (p:PairIx 4):Fin 6:=
  ⟨p.val.1.val + p.val.2.val * (p.val.2.val - 1) / 2,by
    have h:∀ p:PairIx 4,p.val.1.val + p.val.2.val * (p.val.2.val - 1) / 2 < 6:=by decide
    exact h p⟩
def zcQ:PairIx 4 ≃ Fin 6 where
  toFun:=pairIndex4
  invFun:=pairs4
  left_inv:=by decide +kernel
  right_inv:=by decide +kernel
def pairs5:Fin 10 → PairIx 5:=
  ![⟨(0,1),by decide⟩,⟨(0,2),by decide⟩,⟨(1,2),by decide⟩,⟨(0,3),by decide⟩,⟨(1,3),by decide⟩,⟨(2,3),by decide⟩,⟨(0,4),by decide⟩,⟨(1,4),by decide⟩,⟨(2,4),by decide⟩,⟨(3,4),by decide⟩]
def pairIndex5 (p:PairIx 5):Fin 10:=
  ⟨p.val.1.val + p.val.2.val * (p.val.2.val - 1) / 2,by
    have h:∀ p:PairIx 5,p.val.1.val + p.val.2.val * (p.val.2.val - 1) / 2 < 10:=by decide
    exact h p⟩
def z3C:PairIx 5 ≃ Fin 10 where
  toFun:=pairIndex5
  invFun:=pairs5
  left_inv:=by decide +kernel
  right_inv:=by decide +kernel
def z02 (v:Fin 10 → Fin 2):Bool:=
  decide ((4 ≤ zdC (v ∘ z3C)) ↔ 
    z2f (v ∘ z3C) ∈ z2x)
def z00 (p:ℕ) (v:Fin 3 → Fin 2) (i:Fin 10):Fin 2:=
  if h:i.val < 7 then ⟨p / 2 ^ i.val % 2,Nat.mod_lt _ (by decide)⟩
  else v ⟨i.val - 7,by omega⟩
def z0B (b:ℕ):(m:ℕ) → (Fin m → Fin b) → ℕ
  | 0,_=>0
  | m + 1,v=>(v 0).val + b * z0B b m (Fin.tail v)
end z0b


namespace z0b
open scoped BigOperators

def mask4 (m:ℕ):PairIx 4 → Fin 2:=
  fun p=>⟨m / 2^(zcQ p).val % 2,Nat.mod_lt _ (by decide)⟩
def mask5 (m:ℕ):PairIx 5 → Fin 2:=
  fun p=>⟨m / 2^(z3C p).val % 2,Nat.mod_lt _ (by decide)⟩
def z0K {n:ℕ} (f:PairIx n → Fin 2):ℕ:=
  ∑ u:Fin n,8^(z4R f Finset.univ u)
def z68 {n:ℕ} (f g:PairIx n → Fin 2):Prop:=
  ∃ e:Equiv.Perm (Fin n),∀ u v,weight f u v = weight g (e u) (e v)
def zcT {n:ℕ} (f g:PairIx n → Fin 2):Bool:=
  (permsOfList (List.finRange n)).any (fun e=>(List.finRange n).all (fun u=>
    (List.finRange n).all (fun v=>decide (weight f u v = weight g (e u) (e v)))))
def z2P {n:ℕ} (f g:PairIx n → Fin 2) (c:ℕ):Bool:=
  if z0K f = c then zcT f g else true
def zkp (v:Fin 6 → Fin 2):Bool:=
  let f:=v ∘ zcQ
  z2P f (mask4 11) 536 && (z2P f (mask4 31) 1152 &&
    (z2P f (mask4 45) 256 && z2P f (mask4 37) 144))
def z0a (v:Fin 10 → Fin 2):Bool:=
  let f:=v ∘ z3C
  z2P f (mask5 143) 1104 && z2P f (mask5 591) 4352

end z0b


namespace z0b
open scoped BigOperators

def z04 (v:Fin 10 → Fin 2):Bool:=
  let f:=v ∘ z3C
  decide (z2f f = 16388 ↔ 
    ∃ c:Fin 5,z4R f Finset.univ c = 4 ∧ ∀ u,u ≠ c → z4R f Finset.univ u = 2)

end z0b


namespace z0b
open scoped BigOperators

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def zb0:{w : Bool // (z01 2 3 (fun v=>z02 (z00 0 v)) = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def zaZ:{w : Bool // (z01 2 3 (fun v=>z02 (z00 1 v)) = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def zaY:{w : Bool // (z01 2 3 (fun v=>z02 (z00 2 v)) = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def zaX:{w : Bool // (z01 2 3 (fun v=>z02 (z00 3 v)) = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def zaW:{w : Bool // (z01 2 3 (fun v=>z02 (z00 4 v)) = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def zaV:{w : Bool // (z01 2 3 (fun v=>z02 (z00 5 v)) = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def zaU:{w : Bool // (z01 2 3 (fun v=>z02 (z00 6 v)) = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def zaT:{w : Bool // (z01 2 3 (fun v=>z02 (z00 7 v)) = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def zaS:{w : Bool // (z01 2 3 (fun v=>z02 (z00 8 v)) = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def zaR:{w : Bool // (z01 2 3 (fun v=>z02 (z00 9 v)) = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def z9z:{w : Bool // (z01 2 3 (fun v=>z02 (z00 10 v)) = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def z9y:{w : Bool // (z01 2 3 (fun v=>z02 (z00 11 v)) = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def z9x:{w : Bool // (z01 2 3 (fun v=>z02 (z00 12 v)) = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def z9w:{w : Bool // (z01 2 3 (fun v=>z02 (z00 13 v)) = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def z9v:{w : Bool // (z01 2 3 (fun v=>z02 (z00 14 v)) = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def z9u:{w : Bool // (z01 2 3 (fun v=>z02 (z00 15 v)) = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def z9t:{w : Bool // (z01 2 3 (fun v=>z02 (z00 16 v)) = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def z9s:{w : Bool // (z01 2 3 (fun v=>z02 (z00 17 v)) = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def z9r:{w : Bool // (z01 2 3 (fun v=>z02 (z00 18 v)) = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def z9q:{w : Bool // (z01 2 3 (fun v=>z02 (z00 19 v)) = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def z9p:{w : Bool // (z01 2 3 (fun v=>z02 (z00 20 v)) = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def z9o:{w : Bool // (z01 2 3 (fun v=>z02 (z00 21 v)) = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def z9n:{w : Bool // (z01 2 3 (fun v=>z02 (z00 22 v)) = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def z9m:{w : Bool // (z01 2 3 (fun v=>z02 (z00 23 v)) = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def z9l:{w : Bool // (z01 2 3 (fun v=>z02 (z00 24 v)) = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def z9k:{w : Bool // (z01 2 3 (fun v=>z02 (z00 25 v)) = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def z9j:{w : Bool // (z01 2 3 (fun v=>z02 (z00 26 v)) = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def z9i:{w : Bool // (z01 2 3 (fun v=>z02 (z00 27 v)) = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def z9h:{w : Bool // (z01 2 3 (fun v=>z02 (z00 28 v)) = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def z9g:{w : Bool // (z01 2 3 (fun v=>z02 (z00 29 v)) = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def z9f:{w : Bool // (z01 2 3 (fun v=>z02 (z00 30 v)) = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def z9e:{w : Bool // (z01 2 3 (fun v=>z02 (z00 31 v)) = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def z9d:{w : Bool // (z01 2 3 (fun v=>z02 (z00 32 v)) = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def z9c:{w : Bool // (z01 2 3 (fun v=>z02 (z00 33 v)) = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def z9b:{w : Bool // (z01 2 3 (fun v=>z02 (z00 34 v)) = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def z9a:{w : Bool // (z01 2 3 (fun v=>z02 (z00 35 v)) = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def z99:{w : Bool // (z01 2 3 (fun v=>z02 (z00 36 v)) = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def z98:{w : Bool // (z01 2 3 (fun v=>z02 (z00 37 v)) = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def z97:{w : Bool // (z01 2 3 (fun v=>z02 (z00 38 v)) = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def z96:{w : Bool // (z01 2 3 (fun v=>z02 (z00 39 v)) = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def z95:{w : Bool // (z01 2 3 (fun v=>z02 (z00 40 v)) = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def z94:{w : Bool // (z01 2 3 (fun v=>z02 (z00 41 v)) = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def z93:{w : Bool // (z01 2 3 (fun v=>z02 (z00 42 v)) = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def z92:{w : Bool // (z01 2 3 (fun v=>z02 (z00 43 v)) = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def z91:{w : Bool // (z01 2 3 (fun v=>z02 (z00 44 v)) = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def z90:{w : Bool // (z01 2 3 (fun v=>z02 (z00 45 v)) = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def z8Z:{w : Bool // (z01 2 3 (fun v=>z02 (z00 46 v)) = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def z8Y:{w : Bool // (z01 2 3 (fun v=>z02 (z00 47 v)) = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def z8X:{w : Bool // (z01 2 3 (fun v=>z02 (z00 48 v)) = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def z8W:{w : Bool // (z01 2 3 (fun v=>z02 (z00 49 v)) = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def z8V:{w : Bool // (z01 2 3 (fun v=>z02 (z00 50 v)) = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def z8U:{w : Bool // (z01 2 3 (fun v=>z02 (z00 51 v)) = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def z8T:{w : Bool // (z01 2 3 (fun v=>z02 (z00 52 v)) = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def z8S:{w : Bool // (z01 2 3 (fun v=>z02 (z00 53 v)) = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def z8R:{w : Bool // (z01 2 3 (fun v=>z02 (z00 54 v)) = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def z8Q:{w : Bool // (z01 2 3 (fun v=>z02 (z00 55 v)) = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def z8P:{w : Bool // (z01 2 3 (fun v=>z02 (z00 56 v)) = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def z8O:{w : Bool // (z01 2 3 (fun v=>z02 (z00 57 v)) = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def z8N:{w : Bool // (z01 2 3 (fun v=>z02 (z00 58 v)) = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def z8M:{w : Bool // (z01 2 3 (fun v=>z02 (z00 59 v)) = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def z8L:{w : Bool // (z01 2 3 (fun v=>z02 (z00 60 v)) = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def z8K:{w : Bool // (z01 2 3 (fun v=>z02 (z00 61 v)) = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def z8J:{w : Bool // (z01 2 3 (fun v=>z02 (z00 62 v)) = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def z8I:{w : Bool // (z01 2 3 (fun v=>z02 (z00 63 v)) = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def z8H:{w : Bool // (z01 2 3 (fun v=>z02 (z00 64 v)) = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def z8G:{w : Bool // (z01 2 3 (fun v=>z02 (z00 65 v)) = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def z8F:{w : Bool // (z01 2 3 (fun v=>z02 (z00 66 v)) = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def z8E:{w : Bool // (z01 2 3 (fun v=>z02 (z00 67 v)) = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def z8D:{w : Bool // (z01 2 3 (fun v=>z02 (z00 68 v)) = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def z8C:{w : Bool // (z01 2 3 (fun v=>z02 (z00 69 v)) = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def z8B:{w : Bool // (z01 2 3 (fun v=>z02 (z00 70 v)) = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def z8A:{w : Bool // (z01 2 3 (fun v=>z02 (z00 71 v)) = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def z8z:{w : Bool // (z01 2 3 (fun v=>z02 (z00 72 v)) = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def z8y:{w : Bool // (z01 2 3 (fun v=>z02 (z00 73 v)) = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def z8x:{w : Bool // (z01 2 3 (fun v=>z02 (z00 74 v)) = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def z8w:{w : Bool // (z01 2 3 (fun v=>z02 (z00 75 v)) = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def z8v:{w : Bool // (z01 2 3 (fun v=>z02 (z00 76 v)) = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def z8u:{w : Bool // (z01 2 3 (fun v=>z02 (z00 77 v)) = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def z8t:{w : Bool // (z01 2 3 (fun v=>z02 (z00 78 v)) = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def z8s:{w : Bool // (z01 2 3 (fun v=>z02 (z00 79 v)) = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def z8r:{w : Bool // (z01 2 3 (fun v=>z02 (z00 80 v)) = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def z8q:{w : Bool // (z01 2 3 (fun v=>z02 (z00 81 v)) = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def z8p:{w : Bool // (z01 2 3 (fun v=>z02 (z00 82 v)) = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def z8o:{w : Bool // (z01 2 3 (fun v=>z02 (z00 83 v)) = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def z8n:{w : Bool // (z01 2 3 (fun v=>z02 (z00 84 v)) = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def z8m:{w : Bool // (z01 2 3 (fun v=>z02 (z00 85 v)) = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def z8l:{w : Bool // (z01 2 3 (fun v=>z02 (z00 86 v)) = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def z8k:{w : Bool // (z01 2 3 (fun v=>z02 (z00 87 v)) = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def z8j:{w : Bool // (z01 2 3 (fun v=>z02 (z00 88 v)) = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def z8i:{w : Bool // (z01 2 3 (fun v=>z02 (z00 89 v)) = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def z8h:{w : Bool // (z01 2 3 (fun v=>z02 (z00 90 v)) = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def z8g:{w : Bool // (z01 2 3 (fun v=>z02 (z00 91 v)) = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def z8f:{w : Bool // (z01 2 3 (fun v=>z02 (z00 92 v)) = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def z8e:{w : Bool // (z01 2 3 (fun v=>z02 (z00 93 v)) = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def z8d:{w : Bool // (z01 2 3 (fun v=>z02 (z00 94 v)) = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def z8c:{w : Bool // (z01 2 3 (fun v=>z02 (z00 95 v)) = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def z8b:{w : Bool // (z01 2 3 (fun v=>z02 (z00 96 v)) = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def z8a:{w : Bool // (z01 2 3 (fun v=>z02 (z00 97 v)) = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def z89:{w : Bool // (z01 2 3 (fun v=>z02 (z00 98 v)) = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def z88:{w : Bool // (z01 2 3 (fun v=>z02 (z00 99 v)) = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def z7A:{w : Bool // (z01 2 3 (fun v=>z02 (z00 100 v)) = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def z7z:{w : Bool // (z01 2 3 (fun v=>z02 (z00 101 v)) = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def z7y:{w : Bool // (z01 2 3 (fun v=>z02 (z00 102 v)) = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def z7x:{w : Bool // (z01 2 3 (fun v=>z02 (z00 103 v)) = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def z7w:{w : Bool // (z01 2 3 (fun v=>z02 (z00 104 v)) = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def z7v:{w : Bool // (z01 2 3 (fun v=>z02 (z00 105 v)) = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def z7u:{w : Bool // (z01 2 3 (fun v=>z02 (z00 106 v)) = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def z7t:{w : Bool // (z01 2 3 (fun v=>z02 (z00 107 v)) = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def z7s:{w : Bool // (z01 2 3 (fun v=>z02 (z00 108 v)) = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def z7r:{w : Bool // (z01 2 3 (fun v=>z02 (z00 109 v)) = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def z7q:{w : Bool // (z01 2 3 (fun v=>z02 (z00 110 v)) = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def z7p:{w : Bool // (z01 2 3 (fun v=>z02 (z00 111 v)) = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def z7o:{w : Bool // (z01 2 3 (fun v=>z02 (z00 112 v)) = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def z7n:{w : Bool // (z01 2 3 (fun v=>z02 (z00 113 v)) = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def z7m:{w : Bool // (z01 2 3 (fun v=>z02 (z00 114 v)) = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def z7l:{w : Bool // (z01 2 3 (fun v=>z02 (z00 115 v)) = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def z7k:{w : Bool // (z01 2 3 (fun v=>z02 (z00 116 v)) = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def z7j:{w : Bool // (z01 2 3 (fun v=>z02 (z00 117 v)) = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def z7i:{w : Bool // (z01 2 3 (fun v=>z02 (z00 118 v)) = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def z7h:{w : Bool // (z01 2 3 (fun v=>z02 (z00 119 v)) = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def z7g:{w : Bool // (z01 2 3 (fun v=>z02 (z00 120 v)) = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def z7f:{w : Bool // (z01 2 3 (fun v=>z02 (z00 121 v)) = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def z7e:{w : Bool // (z01 2 3 (fun v=>z02 (z00 122 v)) = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def z7d:{w : Bool // (z01 2 3 (fun v=>z02 (z00 123 v)) = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def z7c:{w : Bool // (z01 2 3 (fun v=>z02 (z00 124 v)) = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def z7b:{w : Bool // (z01 2 3 (fun v=>z02 (z00 125 v)) = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def z7a:{w : Bool // (z01 2 3 (fun v=>z02 (z00 126 v)) = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def z79:{w : Bool // (z01 2 3 (fun v=>z02 (z00 127 v)) = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 800000 in
def simple_four:{w : Bool // (∀ f:PairIx 4 → Fin 2,
    zdC f = z6L (z2V f Finset.univ))}:=⟨true,by decide +kernel⟩
end z0b


namespace z0b
open scoped BigOperators

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def zb1:{w : Bool // (z01 2 6 zkp = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def zdf:{w : Bool // (z01 2 3 (fun v=>z0a (z00 0 v)) = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def zde:{w : Bool // (z01 2 3 (fun v=>z0a (z00 1 v)) = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def zdd:{w : Bool // (z01 2 3 (fun v=>z0a (z00 2 v)) = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def zdc:{w : Bool // (z01 2 3 (fun v=>z0a (z00 3 v)) = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def zdb:{w : Bool // (z01 2 3 (fun v=>z0a (z00 4 v)) = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def zda:{w : Bool // (z01 2 3 (fun v=>z0a (z00 5 v)) = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def zd9:{w : Bool // (z01 2 3 (fun v=>z0a (z00 6 v)) = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def zd8:{w : Bool // (z01 2 3 (fun v=>z0a (z00 7 v)) = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def zd7:{w : Bool // (z01 2 3 (fun v=>z0a (z00 8 v)) = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def zd6:{w : Bool // (z01 2 3 (fun v=>z0a (z00 9 v)) = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def zct:{w : Bool // (z01 2 3 (fun v=>z0a (z00 10 v)) = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def zcs:{w : Bool // (z01 2 3 (fun v=>z0a (z00 11 v)) = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def zcr:{w : Bool // (z01 2 3 (fun v=>z0a (z00 12 v)) = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def zcq:{w : Bool // (z01 2 3 (fun v=>z0a (z00 13 v)) = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def zcp:{w : Bool // (z01 2 3 (fun v=>z0a (z00 14 v)) = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def zco:{w : Bool // (z01 2 3 (fun v=>z0a (z00 15 v)) = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def zcn:{w : Bool // (z01 2 3 (fun v=>z0a (z00 16 v)) = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def zcm:{w : Bool // (z01 2 3 (fun v=>z0a (z00 17 v)) = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def zcl:{w : Bool // (z01 2 3 (fun v=>z0a (z00 18 v)) = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def zck:{w : Bool // (z01 2 3 (fun v=>z0a (z00 19 v)) = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def zcj:{w : Bool // (z01 2 3 (fun v=>z0a (z00 20 v)) = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def zci:{w : Bool // (z01 2 3 (fun v=>z0a (z00 21 v)) = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def zch:{w : Bool // (z01 2 3 (fun v=>z0a (z00 22 v)) = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def zcg:{w : Bool // (z01 2 3 (fun v=>z0a (z00 23 v)) = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def zcf:{w : Bool // (z01 2 3 (fun v=>z0a (z00 24 v)) = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def zce:{w : Bool // (z01 2 3 (fun v=>z0a (z00 25 v)) = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def zcd:{w : Bool // (z01 2 3 (fun v=>z0a (z00 26 v)) = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def zcc:{w : Bool // (z01 2 3 (fun v=>z0a (z00 27 v)) = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def zcb:{w : Bool // (z01 2 3 (fun v=>z0a (z00 28 v)) = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def zca:{w : Bool // (z01 2 3 (fun v=>z0a (z00 29 v)) = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def zc9:{w : Bool // (z01 2 3 (fun v=>z0a (z00 30 v)) = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def zc8:{w : Bool // (z01 2 3 (fun v=>z0a (z00 31 v)) = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def zc7:{w : Bool // (z01 2 3 (fun v=>z0a (z00 32 v)) = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def zc6:{w : Bool // (z01 2 3 (fun v=>z0a (z00 33 v)) = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def zc5:{w : Bool // (z01 2 3 (fun v=>z0a (z00 34 v)) = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def zc4:{w : Bool // (z01 2 3 (fun v=>z0a (z00 35 v)) = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def zc3:{w : Bool // (z01 2 3 (fun v=>z0a (z00 36 v)) = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def zc2:{w : Bool // (z01 2 3 (fun v=>z0a (z00 37 v)) = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def zc1:{w : Bool // (z01 2 3 (fun v=>z0a (z00 38 v)) = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def zc0:{w : Bool // (z01 2 3 (fun v=>z0a (z00 39 v)) = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def zbZ:{w : Bool // (z01 2 3 (fun v=>z0a (z00 40 v)) = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def zbY:{w : Bool // (z01 2 3 (fun v=>z0a (z00 41 v)) = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def zbX:{w : Bool // (z01 2 3 (fun v=>z0a (z00 42 v)) = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def zbW:{w : Bool // (z01 2 3 (fun v=>z0a (z00 43 v)) = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def zbV:{w : Bool // (z01 2 3 (fun v=>z0a (z00 44 v)) = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def zbU:{w : Bool // (z01 2 3 (fun v=>z0a (z00 45 v)) = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def zbT:{w : Bool // (z01 2 3 (fun v=>z0a (z00 46 v)) = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def zbS:{w : Bool // (z01 2 3 (fun v=>z0a (z00 47 v)) = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def zbR:{w : Bool // (z01 2 3 (fun v=>z0a (z00 48 v)) = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def zbQ:{w : Bool // (z01 2 3 (fun v=>z0a (z00 49 v)) = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def zbP:{w : Bool // (z01 2 3 (fun v=>z0a (z00 50 v)) = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def zbO:{w : Bool // (z01 2 3 (fun v=>z0a (z00 51 v)) = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def zbN:{w : Bool // (z01 2 3 (fun v=>z0a (z00 52 v)) = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def zbM:{w : Bool // (z01 2 3 (fun v=>z0a (z00 53 v)) = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def zbL:{w : Bool // (z01 2 3 (fun v=>z0a (z00 54 v)) = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def zbK:{w : Bool // (z01 2 3 (fun v=>z0a (z00 55 v)) = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def zbJ:{w : Bool // (z01 2 3 (fun v=>z0a (z00 56 v)) = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def zbI:{w : Bool // (z01 2 3 (fun v=>z0a (z00 57 v)) = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def zbH:{w : Bool // (z01 2 3 (fun v=>z0a (z00 58 v)) = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def zbG:{w : Bool // (z01 2 3 (fun v=>z0a (z00 59 v)) = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def zbF:{w : Bool // (z01 2 3 (fun v=>z0a (z00 60 v)) = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def zbE:{w : Bool // (z01 2 3 (fun v=>z0a (z00 61 v)) = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def zbD:{w : Bool // (z01 2 3 (fun v=>z0a (z00 62 v)) = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def zbC:{w : Bool // (z01 2 3 (fun v=>z0a (z00 63 v)) = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def zbB:{w : Bool // (z01 2 3 (fun v=>z0a (z00 64 v)) = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def zbA:{w : Bool // (z01 2 3 (fun v=>z0a (z00 65 v)) = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def zbz:{w : Bool // (z01 2 3 (fun v=>z0a (z00 66 v)) = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def zby:{w : Bool // (z01 2 3 (fun v=>z0a (z00 67 v)) = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def zbx:{w : Bool // (z01 2 3 (fun v=>z0a (z00 68 v)) = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def zbw:{w : Bool // (z01 2 3 (fun v=>z0a (z00 69 v)) = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def zbv:{w : Bool // (z01 2 3 (fun v=>z0a (z00 70 v)) = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def zbu:{w : Bool // (z01 2 3 (fun v=>z0a (z00 71 v)) = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def zbt:{w : Bool // (z01 2 3 (fun v=>z0a (z00 72 v)) = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def zbs:{w : Bool // (z01 2 3 (fun v=>z0a (z00 73 v)) = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def zbr:{w : Bool // (z01 2 3 (fun v=>z0a (z00 74 v)) = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def zbq:{w : Bool // (z01 2 3 (fun v=>z0a (z00 75 v)) = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def zbp:{w : Bool // (z01 2 3 (fun v=>z0a (z00 76 v)) = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def zbo:{w : Bool // (z01 2 3 (fun v=>z0a (z00 77 v)) = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def zbn:{w : Bool // (z01 2 3 (fun v=>z0a (z00 78 v)) = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def zbm:{w : Bool // (z01 2 3 (fun v=>z0a (z00 79 v)) = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def zbl:{w : Bool // (z01 2 3 (fun v=>z0a (z00 80 v)) = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def zbk:{w : Bool // (z01 2 3 (fun v=>z0a (z00 81 v)) = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def zbj:{w : Bool // (z01 2 3 (fun v=>z0a (z00 82 v)) = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def zbi:{w : Bool // (z01 2 3 (fun v=>z0a (z00 83 v)) = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def zbh:{w : Bool // (z01 2 3 (fun v=>z0a (z00 84 v)) = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def zbg:{w : Bool // (z01 2 3 (fun v=>z0a (z00 85 v)) = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def zbf:{w : Bool // (z01 2 3 (fun v=>z0a (z00 86 v)) = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def zbe:{w : Bool // (z01 2 3 (fun v=>z0a (z00 87 v)) = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def zbd:{w : Bool // (z01 2 3 (fun v=>z0a (z00 88 v)) = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def zbc:{w : Bool // (z01 2 3 (fun v=>z0a (z00 89 v)) = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def zbb:{w : Bool // (z01 2 3 (fun v=>z0a (z00 90 v)) = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def zba:{w : Bool // (z01 2 3 (fun v=>z0a (z00 91 v)) = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def zb9:{w : Bool // (z01 2 3 (fun v=>z0a (z00 92 v)) = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def zb8:{w : Bool // (z01 2 3 (fun v=>z0a (z00 93 v)) = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def zb7:{w : Bool // (z01 2 3 (fun v=>z0a (z00 94 v)) = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def zb6:{w : Bool // (z01 2 3 (fun v=>z0a (z00 95 v)) = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def zb5:{w : Bool // (z01 2 3 (fun v=>z0a (z00 96 v)) = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def zb4:{w : Bool // (z01 2 3 (fun v=>z0a (z00 97 v)) = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def zb3:{w : Bool // (z01 2 3 (fun v=>z0a (z00 98 v)) = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def zb2:{w : Bool // (z01 2 3 (fun v=>z0a (z00 99 v)) = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def za3:{w : Bool // (z01 2 3 (fun v=>z0a (z00 100 v)) = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def za2:{w : Bool // (z01 2 3 (fun v=>z0a (z00 101 v)) = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def za1:{w : Bool // (z01 2 3 (fun v=>z0a (z00 102 v)) = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def za0:{w : Bool // (z01 2 3 (fun v=>z0a (z00 103 v)) = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def z9Z:{w : Bool // (z01 2 3 (fun v=>z0a (z00 104 v)) = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def z9Y:{w : Bool // (z01 2 3 (fun v=>z0a (z00 105 v)) = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def z9X:{w : Bool // (z01 2 3 (fun v=>z0a (z00 106 v)) = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def z9W:{w : Bool // (z01 2 3 (fun v=>z0a (z00 107 v)) = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def z9V:{w : Bool // (z01 2 3 (fun v=>z0a (z00 108 v)) = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def z9U:{w : Bool // (z01 2 3 (fun v=>z0a (z00 109 v)) = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def z9T:{w : Bool // (z01 2 3 (fun v=>z0a (z00 110 v)) = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def z9S:{w : Bool // (z01 2 3 (fun v=>z0a (z00 111 v)) = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def z9R:{w : Bool // (z01 2 3 (fun v=>z0a (z00 112 v)) = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def z9Q:{w : Bool // (z01 2 3 (fun v=>z0a (z00 113 v)) = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def z9P:{w : Bool // (z01 2 3 (fun v=>z0a (z00 114 v)) = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def z9O:{w : Bool // (z01 2 3 (fun v=>z0a (z00 115 v)) = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def z9N:{w : Bool // (z01 2 3 (fun v=>z0a (z00 116 v)) = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def z9M:{w : Bool // (z01 2 3 (fun v=>z0a (z00 117 v)) = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def z9L:{w : Bool // (z01 2 3 (fun v=>z0a (z00 118 v)) = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def z9K:{w : Bool // (z01 2 3 (fun v=>z0a (z00 119 v)) = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def z9J:{w : Bool // (z01 2 3 (fun v=>z0a (z00 120 v)) = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def z9I:{w : Bool // (z01 2 3 (fun v=>z0a (z00 121 v)) = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def z9H:{w : Bool // (z01 2 3 (fun v=>z0a (z00 122 v)) = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def z9G:{w : Bool // (z01 2 3 (fun v=>z0a (z00 123 v)) = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def z9F:{w : Bool // (z01 2 3 (fun v=>z0a (z00 124 v)) = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def z9E:{w : Bool // (z01 2 3 (fun v=>z0a (z00 125 v)) = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def z9D:{w : Bool // (z01 2 3 (fun v=>z0a (z00 126 v)) = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def z9C:{w : Bool // (z01 2 3 (fun v=>z0a (z00 127 v)) = true)}:=⟨true,by decide +kernel⟩
end z0b


namespace z0b
open scoped BigOperators

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def zkY:{w : Bool // (z01 2 3 (fun v=>z04 (z00 0 v)) = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def zkX:{w : Bool // (z01 2 3 (fun v=>z04 (z00 1 v)) = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def zkW:{w : Bool // (z01 2 3 (fun v=>z04 (z00 2 v)) = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def zkV:{w : Bool // (z01 2 3 (fun v=>z04 (z00 3 v)) = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def zkU:{w : Bool // (z01 2 3 (fun v=>z04 (z00 4 v)) = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def zkT:{w : Bool // (z01 2 3 (fun v=>z04 (z00 5 v)) = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def zkS:{w : Bool // (z01 2 3 (fun v=>z04 (z00 6 v)) = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def zkR:{w : Bool // (z01 2 3 (fun v=>z04 (z00 7 v)) = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def zkQ:{w : Bool // (z01 2 3 (fun v=>z04 (z00 8 v)) = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def zkP:{w : Bool // (z01 2 3 (fun v=>z04 (z00 9 v)) = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def zkb:{w : Bool // (z01 2 3 (fun v=>z04 (z00 10 v)) = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def zka:{w : Bool // (z01 2 3 (fun v=>z04 (z00 11 v)) = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def zk9:{w : Bool // (z01 2 3 (fun v=>z04 (z00 12 v)) = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def zk8:{w : Bool // (z01 2 3 (fun v=>z04 (z00 13 v)) = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def zk7:{w : Bool // (z01 2 3 (fun v=>z04 (z00 14 v)) = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def zk6:{w : Bool // (z01 2 3 (fun v=>z04 (z00 15 v)) = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def zk5:{w : Bool // (z01 2 3 (fun v=>z04 (z00 16 v)) = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def zk4:{w : Bool // (z01 2 3 (fun v=>z04 (z00 17 v)) = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def zk3:{w : Bool // (z01 2 3 (fun v=>z04 (z00 18 v)) = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def zk2:{w : Bool // (z01 2 3 (fun v=>z04 (z00 19 v)) = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def zk1:{w : Bool // (z01 2 3 (fun v=>z04 (z00 20 v)) = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def zk0:{w : Bool // (z01 2 3 (fun v=>z04 (z00 21 v)) = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def zjZ:{w : Bool // (z01 2 3 (fun v=>z04 (z00 22 v)) = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def zjY:{w : Bool // (z01 2 3 (fun v=>z04 (z00 23 v)) = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def zjX:{w : Bool // (z01 2 3 (fun v=>z04 (z00 24 v)) = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def zjW:{w : Bool // (z01 2 3 (fun v=>z04 (z00 25 v)) = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def zjV:{w : Bool // (z01 2 3 (fun v=>z04 (z00 26 v)) = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def zjU:{w : Bool // (z01 2 3 (fun v=>z04 (z00 27 v)) = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def zjT:{w : Bool // (z01 2 3 (fun v=>z04 (z00 28 v)) = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def zjS:{w : Bool // (z01 2 3 (fun v=>z04 (z00 29 v)) = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def zjR:{w : Bool // (z01 2 3 (fun v=>z04 (z00 30 v)) = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def zjQ:{w : Bool // (z01 2 3 (fun v=>z04 (z00 31 v)) = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def zjP:{w : Bool // (z01 2 3 (fun v=>z04 (z00 32 v)) = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def zjO:{w : Bool // (z01 2 3 (fun v=>z04 (z00 33 v)) = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def zjN:{w : Bool // (z01 2 3 (fun v=>z04 (z00 34 v)) = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def zjM:{w : Bool // (z01 2 3 (fun v=>z04 (z00 35 v)) = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def zjL:{w : Bool // (z01 2 3 (fun v=>z04 (z00 36 v)) = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def zjK:{w : Bool // (z01 2 3 (fun v=>z04 (z00 37 v)) = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def zjJ:{w : Bool // (z01 2 3 (fun v=>z04 (z00 38 v)) = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def zjI:{w : Bool // (z01 2 3 (fun v=>z04 (z00 39 v)) = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def zjH:{w : Bool // (z01 2 3 (fun v=>z04 (z00 40 v)) = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def zjG:{w : Bool // (z01 2 3 (fun v=>z04 (z00 41 v)) = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def zjF:{w : Bool // (z01 2 3 (fun v=>z04 (z00 42 v)) = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def zjE:{w : Bool // (z01 2 3 (fun v=>z04 (z00 43 v)) = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def zjD:{w : Bool // (z01 2 3 (fun v=>z04 (z00 44 v)) = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def zjC:{w : Bool // (z01 2 3 (fun v=>z04 (z00 45 v)) = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def zjB:{w : Bool // (z01 2 3 (fun v=>z04 (z00 46 v)) = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def zjA:{w : Bool // (z01 2 3 (fun v=>z04 (z00 47 v)) = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def zjz:{w : Bool // (z01 2 3 (fun v=>z04 (z00 48 v)) = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def zjy:{w : Bool // (z01 2 3 (fun v=>z04 (z00 49 v)) = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def zjx:{w : Bool // (z01 2 3 (fun v=>z04 (z00 50 v)) = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def zjw:{w : Bool // (z01 2 3 (fun v=>z04 (z00 51 v)) = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def zjv:{w : Bool // (z01 2 3 (fun v=>z04 (z00 52 v)) = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def zju:{w : Bool // (z01 2 3 (fun v=>z04 (z00 53 v)) = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def zjt:{w : Bool // (z01 2 3 (fun v=>z04 (z00 54 v)) = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def zjs:{w : Bool // (z01 2 3 (fun v=>z04 (z00 55 v)) = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def zjr:{w : Bool // (z01 2 3 (fun v=>z04 (z00 56 v)) = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def zjq:{w : Bool // (z01 2 3 (fun v=>z04 (z00 57 v)) = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def zjp:{w : Bool // (z01 2 3 (fun v=>z04 (z00 58 v)) = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def zjo:{w : Bool // (z01 2 3 (fun v=>z04 (z00 59 v)) = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def zjn:{w : Bool // (z01 2 3 (fun v=>z04 (z00 60 v)) = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def zjm:{w : Bool // (z01 2 3 (fun v=>z04 (z00 61 v)) = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def zjl:{w : Bool // (z01 2 3 (fun v=>z04 (z00 62 v)) = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def zjk:{w : Bool // (z01 2 3 (fun v=>z04 (z00 63 v)) = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def zjj:{w : Bool // (z01 2 3 (fun v=>z04 (z00 64 v)) = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def zji:{w : Bool // (z01 2 3 (fun v=>z04 (z00 65 v)) = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def zjh:{w : Bool // (z01 2 3 (fun v=>z04 (z00 66 v)) = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def zjg:{w : Bool // (z01 2 3 (fun v=>z04 (z00 67 v)) = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def zjf:{w : Bool // (z01 2 3 (fun v=>z04 (z00 68 v)) = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def zje:{w : Bool // (z01 2 3 (fun v=>z04 (z00 69 v)) = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def zjd:{w : Bool // (z01 2 3 (fun v=>z04 (z00 70 v)) = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def zjc:{w : Bool // (z01 2 3 (fun v=>z04 (z00 71 v)) = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def zjb:{w : Bool // (z01 2 3 (fun v=>z04 (z00 72 v)) = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def zja:{w : Bool // (z01 2 3 (fun v=>z04 (z00 73 v)) = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def zj9:{w : Bool // (z01 2 3 (fun v=>z04 (z00 74 v)) = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def zj8:{w : Bool // (z01 2 3 (fun v=>z04 (z00 75 v)) = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def zj7:{w : Bool // (z01 2 3 (fun v=>z04 (z00 76 v)) = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def zj6:{w : Bool // (z01 2 3 (fun v=>z04 (z00 77 v)) = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def zj5:{w : Bool // (z01 2 3 (fun v=>z04 (z00 78 v)) = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def zj4:{w : Bool // (z01 2 3 (fun v=>z04 (z00 79 v)) = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def zj3:{w : Bool // (z01 2 3 (fun v=>z04 (z00 80 v)) = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def zj2:{w : Bool // (z01 2 3 (fun v=>z04 (z00 81 v)) = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def zj1:{w : Bool // (z01 2 3 (fun v=>z04 (z00 82 v)) = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def zj0:{w : Bool // (z01 2 3 (fun v=>z04 (z00 83 v)) = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def ziZ:{w : Bool // (z01 2 3 (fun v=>z04 (z00 84 v)) = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def ziY:{w : Bool // (z01 2 3 (fun v=>z04 (z00 85 v)) = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def ziX:{w : Bool // (z01 2 3 (fun v=>z04 (z00 86 v)) = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def ziW:{w : Bool // (z01 2 3 (fun v=>z04 (z00 87 v)) = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def ziV:{w : Bool // (z01 2 3 (fun v=>z04 (z00 88 v)) = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def ziU:{w : Bool // (z01 2 3 (fun v=>z04 (z00 89 v)) = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def ziT:{w : Bool // (z01 2 3 (fun v=>z04 (z00 90 v)) = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def ziS:{w : Bool // (z01 2 3 (fun v=>z04 (z00 91 v)) = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def ziR:{w : Bool // (z01 2 3 (fun v=>z04 (z00 92 v)) = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def ziQ:{w : Bool // (z01 2 3 (fun v=>z04 (z00 93 v)) = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def ziP:{w : Bool // (z01 2 3 (fun v=>z04 (z00 94 v)) = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def ziO:{w : Bool // (z01 2 3 (fun v=>z04 (z00 95 v)) = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def ziN:{w : Bool // (z01 2 3 (fun v=>z04 (z00 96 v)) = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def ziM:{w : Bool // (z01 2 3 (fun v=>z04 (z00 97 v)) = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def ziL:{w : Bool // (z01 2 3 (fun v=>z04 (z00 98 v)) = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def ziK:{w : Bool // (z01 2 3 (fun v=>z04 (z00 99 v)) = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def zhy:{w : Bool // (z01 2 3 (fun v=>z04 (z00 100 v)) = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def zhx:{w : Bool // (z01 2 3 (fun v=>z04 (z00 101 v)) = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def zhw:{w : Bool // (z01 2 3 (fun v=>z04 (z00 102 v)) = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def zhv:{w : Bool // (z01 2 3 (fun v=>z04 (z00 103 v)) = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def zhu:{w : Bool // (z01 2 3 (fun v=>z04 (z00 104 v)) = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def zht:{w : Bool // (z01 2 3 (fun v=>z04 (z00 105 v)) = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def zhs:{w : Bool // (z01 2 3 (fun v=>z04 (z00 106 v)) = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def zhr:{w : Bool // (z01 2 3 (fun v=>z04 (z00 107 v)) = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def zhq:{w : Bool // (z01 2 3 (fun v=>z04 (z00 108 v)) = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def zhp:{w : Bool // (z01 2 3 (fun v=>z04 (z00 109 v)) = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def zho:{w : Bool // (z01 2 3 (fun v=>z04 (z00 110 v)) = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def zhn:{w : Bool // (z01 2 3 (fun v=>z04 (z00 111 v)) = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def zhm:{w : Bool // (z01 2 3 (fun v=>z04 (z00 112 v)) = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def zhl:{w : Bool // (z01 2 3 (fun v=>z04 (z00 113 v)) = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def zhk:{w : Bool // (z01 2 3 (fun v=>z04 (z00 114 v)) = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def zhj:{w : Bool // (z01 2 3 (fun v=>z04 (z00 115 v)) = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def zhi:{w : Bool // (z01 2 3 (fun v=>z04 (z00 116 v)) = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def zhh:{w : Bool // (z01 2 3 (fun v=>z04 (z00 117 v)) = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def zhg:{w : Bool // (z01 2 3 (fun v=>z04 (z00 118 v)) = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def zhf:{w : Bool // (z01 2 3 (fun v=>z04 (z00 119 v)) = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def zhe:{w : Bool // (z01 2 3 (fun v=>z04 (z00 120 v)) = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def zhd:{w : Bool // (z01 2 3 (fun v=>z04 (z00 121 v)) = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def zhc:{w : Bool // (z01 2 3 (fun v=>z04 (z00 122 v)) = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def zhb:{w : Bool // (z01 2 3 (fun v=>z04 (z00 123 v)) = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def zha:{w : Bool // (z01 2 3 (fun v=>z04 (z00 124 v)) = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def zh9:{w : Bool // (z01 2 3 (fun v=>z04 (z00 125 v)) = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def zh8:{w : Bool // (z01 2 3 (fun v=>z04 (z00 126 v)) = true)}:=⟨true,by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
def zh7:{w : Bool // (z01 2 3 (fun v=>z04 (z00 127 v)) = true)}:=⟨true,by decide +kernel⟩
end z0b


namespace z0c

def base_checked (p:Fin 8):z5c p.val = true:=by
  fin_cases p
  · exact (zkk.property)
  · exact (zkj.property)
  · exact (zki.property)
  · exact (zkh.property)
  · exact (zkg.property)
  · exact (zkf.property)
  · exact (zke.property)
  · exact (zkd.property)
def base_all (m:ℕ) (hm:m < 512):
    z80 m = zau m:=by
  let p:Fin 8:=⟨m/64,by omega⟩
  have hp:=base_checked p
  have hq:=List.all_eq_true.mp hp (m%64) (List.mem_range.mpr (Nat.mod_lt m (by decide)))
  have he:64*(m/64)+m%64 = m:=by omega
  have hq':=of_decide_eq_true hq
  simpa only [p,he] using hq'
def zf8 (p:Fin 8):z1o p.val = true:=by
  fin_cases p
  · exact (zat.property)
  · exact (zas.property)
  · exact (zar.property)
  · exact (zaq.property)
  · exact (zap.property)
  · exact (zao.property)
  · exact (zan.property)
  · exact (zam.property)
def zkL (m:ℕ) (hm:m < 512):z0m m ∈ reps3.toList:=by
  let p:Fin 8:=⟨m/64,by omega⟩
  have hp:=zf8 p
  have hq:=List.all_eq_true.mp hp (m%64) (List.mem_range.mpr (Nat.mod_lt m (by decide)))
  have he:64*(m/64)+m%64 = m:=by omega
  have hq':=List.contains_iff.mp hq
  simpa only [p,he] using hq'
def ziE (p:Fin 104):z07 p.val = true:=by
  fin_cases p
  · exact (zgd.property)
  · exact (zgc.property)
  · exact (zgb.property)
  · exact (zga.property)
  · exact (zg9.property)
  · exact (zg8.property)
  · exact (zg7.property)
  · exact (zg6.property)
  · exact (zg5.property)
  · exact (zg4.property)
  · exact (zf4.property)
  · exact (zf3.property)
  · exact (zf2.property)
  · exact (zf1.property)
  · exact (zf0.property)
  · exact (zeZ.property)
  · exact (zeY.property)
  · exact (zeX.property)
  · exact (zeW.property)
  · exact (zeV.property)
  · exact (zeU.property)
  · exact (zeT.property)
  · exact (zeS.property)
  · exact (zeR.property)
  · exact (zeQ.property)
  · exact (zeP.property)
  · exact (zeO.property)
  · exact (zeN.property)
  · exact (zeM.property)
  · exact (zeL.property)
  · exact (zeK.property)
  · exact (zeJ.property)
  · exact (zeI.property)
  · exact (zeH.property)
  · exact (zeG.property)
  · exact (zeF.property)
  · exact (zeE.property)
  · exact (zeD.property)
  · exact (zeC.property)
  · exact (zeB.property)
  · exact (zeA.property)
  · exact (zez.property)
  · exact (zey.property)
  · exact (zex.property)
  · exact (zew.property)
  · exact (zev.property)
  · exact (zeu.property)
  · exact (zet.property)
  · exact (zes.property)
  · exact (zer.property)
  · exact (zeq.property)
  · exact (zep.property)
  · exact (zeo.property)
  · exact (zen.property)
  · exact (zem.property)
  · exact (zel.property)
  · exact (zek.property)
  · exact (zej.property)
  · exact (zei.property)
  · exact (zeh.property)
  · exact (zeg.property)
  · exact (zef.property)
  · exact (zee.property)
  · exact (zed.property)
  · exact (zec.property)
  · exact (zeb.property)
  · exact (zea.property)
  · exact (ze9.property)
  · exact (ze8.property)
  · exact (ze7.property)
  · exact (ze6.property)
  · exact (ze5.property)
  · exact (ze4.property)
  · exact (ze3.property)
  · exact (ze2.property)
  · exact (ze1.property)
  · exact (ze0.property)
  · exact (zdZ.property)
  · exact (zdY.property)
  · exact (zdX.property)
  · exact (zdW.property)
  · exact (zdV.property)
  · exact (zdU.property)
  · exact (zdT.property)
  · exact (zdS.property)
  · exact (zdR.property)
  · exact (zdQ.property)
  · exact (zdP.property)
  · exact (zdO.property)
  · exact (zdN.property)
  · exact (zdM.property)
  · exact (zdL.property)
  · exact (zdK.property)
  · exact (zdJ.property)
  · exact (zdI.property)
  · exact (zdH.property)
  · exact (zdG.property)
  · exact (zdF.property)
  · exact (zdE.property)
  · exact (zdD.property)
  · exact (zcI.property)
  · exact (zcH.property)
  · exact (zcG.property)
  · exact (zcF.property)
def z7V (m:ℕ) (hm:m ∈ reps3.toList):z35 m = m:=by
  obtain ⟨i,hi,he⟩:=List.getElem_of_mem hm
  let p:Fin 104:=⟨i,by have hs:reps3.toList.length = 104:=rfl; omega⟩
  have hp:=ziE p
  have hq:=List.all_eq_true.mp hp 0 (by decide)
  have hi':i < reps3.size:=hi
  have he':reps3[i]?.getD 0 = m:=by simp only [Array.getElem?_eq_getElem hi',Option.getD_some]; exact he
  have hq':=of_decide_eq_true hq
  simpa only [p,Nat.add_zero,he'] using hq'
def decode_all (m:ℕ) (hm:m < 512):decoded3 m = z0m m:=
  z7V (z0m m) (zkL m hm)
def z0S (m:ℕ) (tab:List ℕ) (hl:tab.length = 128)
    (hc:∀ p:Fin 8,z05 m tab p.val = true):
    (List.range 128).map (fun b=>zcS (extend m 3 b)) = tab:=by
  apply List.ext_getElem
  · simp only [List.length_map,List.length_range,hl]
  · intro i hi hj
    have hi':i < 128:=by simpa only [List.length_map,List.length_range] using hi
    let p:Fin 8:=⟨i/16,by omega⟩
    have hq:=List.all_eq_true.mp (hc p) (i%16) (List.mem_range.mpr (Nat.mod_lt i (by decide)))
    have he:16*(i/16)+i%16 = i:=by omega
    have hq':=of_decide_eq_true hq
    have hh:zcS (extend m 3 i) = tab[i]?.getD 0:=by simpa only [p,he] using hq'
    simpa only [List.getElem_map,List.getElem_range,List.getElem?_eq_getElem hj,Option.getD_some] using hh
def extChecked_2 (p:Fin 8):z05 2 z34 p.val = true:=by
  fin_cases p
  · exact (zix.property)
  · exact (ziw.property)
  · exact (ziv.property)
  · exact (ziu.property)
  · exact (zit.property)
  · exact (zis.property)
  · exact (zir.property)
  · exact (ziq.property)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def upperCount_2:z1x 2 = 118:=by
  have hh:=z0S 2 z34 (by decide +kernel) extChecked_2
  unfold z1x
  rw [hh]
  decide +kernel
def extChecked_6 (p:Fin 8):z05 6 z33 p.val = true:=by
  fin_cases p
  · exact (zip.property)
  · exact (zio.property)
  · exact (zin.property)
  · exact (zim.property)
  · exact (zil.property)
  · exact (zik.property)
  · exact (zij.property)
  · exact (zii.property)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def zgm:z1x 6 = 78:=by
  have hh:=z0S 6 z33 (by decide +kernel) extChecked_6
  unfold z1x
  rw [hh]
  decide +kernel
def zkJ (p:Fin 8):z05 12 z2c p.val = true:=by
  fin_cases p
  · exact (zh2.property)
  · exact (zh1.property)
  · exact (zh0.property)
  · exact (zgZ.property)
  · exact (zgY.property)
  · exact (zgX.property)
  · exact (zgW.property)
  · exact (zgV.property)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def zko:z1x 12 = 121:=by
  have hh:=z0S 12 z2c (by decide +kernel) zkJ
  unfold z1x
  rw [hh]
  decide +kernel
def ziA (p:Fin 8):z05 275 z1Q p.val = true:=by
  fin_cases p
  · exact (zg2.property)
  · exact (zg1.property)
  · exact (zg0.property)
  · exact (zfZ.property)
  · exact (zfY.property)
  · exact (zfX.property)
  · exact (zfW.property)
  · exact (zfV.property)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def zhG:z1x 275 = 118:=by
  have hh:=z0S 275 z1Q (by decide +kernel) ziA
  unfold z1x
  rw [hh]
  decide +kernel
def ziz (p:Fin 8):z05 279 z1P p.val = true:=by
  fin_cases p
  · exact (zfU.property)
  · exact (zfT.property)
  · exact (zfS.property)
  · exact (zfR.property)
  · exact (zfQ.property)
  · exact (zfP.property)
  · exact (zfO.property)
  · exact (zfN.property)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def zaw:z1x 279 = 78:=by
  have hh:=z0S 279 z1P (by decide +kernel) ziz
  unfold z1x
  rw [hh]
  decide +kernel
def ziy (p:Fin 8):z05 285 z1O p.val = true:=by
  fin_cases p
  · exact (zfM.property)
  · exact (zfL.property)
  · exact (zfK.property)
  · exact (zfJ.property)
  · exact (zfI.property)
  · exact (zfH.property)
  · exact (zfG.property)
  · exact (zfF.property)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
def zhF:z1x 285 = 121:=by
  have hh:=z0S 285 z1O (by decide +kernel) ziy
  unfold z1x
  rw [hh]
  decide +kernel
end z0c


namespace z0c

def z4O (m:ℕ) (hm:m < 512):
    (z2W m = 5 → z0m m = 2 ∨ z0m m = 6 ∨ z0m m = 12 ∨ z0m m = 36) ∧ 
    (z2W m = 2560 → z0m m = 275 ∨ z0m m = 279 ∨ z0m m = 285 ∨ z0m m = 309):=by
  exact of_decide_eq_true (List.all_eq_true.mp (zfD.property) m (List.mem_range.mpr hm))

end z0c


namespace OMA.S_arxiv_1806_09209.z1a
open z0c

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 100000 in
def z7G:∀ a b:Bool,∀ t:Fin 4,
    zcX (zdk a b t) = (if a = b then if t = 1 ∨ t = 2 then 28 else 19 else 30):=by
  unfold zcX zdk z0m reindex extend bit perms3
  decide +kernel

end OMA.S_arxiv_1806_09209.z1a


namespace z0b
open scoped BigOperators

noncomputable def z0D {n:ℕ} (G:SimpleGraph (Fin n)):PairIx n → Fin 2:=by
  classical
  exact fun p=>⟨if G.Adj p.val.1 p.val.2 then 1 else 0,by split_ifs <;> decide⟩
def z3n {n:ℕ} (G:SimpleGraph (Fin n)) [DecidableRel G.Adj] (u v:Fin n):
    weight (z0D G) u v = if G.Adj u v then 1 else 0:=by
  classical
  by_cases hlt:u < v
  · simp [weight,hlt,z0D]
  by_cases hgt:v < u
  · simp [weight,hlt,hgt,z0D,G.adj_comm]
  · have he:u = v:=le_antisymm (le_of_not_gt hgt) (le_of_not_gt hlt)
    subst v
    simp [weight]
def z5Z {n:ℕ} (G:SimpleGraph (Fin n)) [DecidableRel G.Adj] (u:Fin n):
    z4R (z0D G) Finset.univ u = G.degree u:=by
  classical
  simp only [z4R,z3n]
  simp [SimpleGraph.degree,SimpleGraph.neighborFinset_eq_filter]
def z77 {n k:ℕ} (f:PairIx n → Fin k) (s:Finset (Fin n)):
    (∑ u ∈ s,∑ v ∈ s,weight f u v) = 2 * edgeOn f s:=by
  have hsym (u v:Fin n):weight f u v = weight f v u:=by
    rcases lt_trichotomy u v with h | h | h
    · simp [weight,h,not_lt_of_gt h]
    · subst v; rfl
    · simp [weight,h,not_lt_of_gt h]
  have hz (u:Fin n):weight f u u = 0:=by simp [weight]
  have hpair (u v:Fin n):weight f u v = 
      (if u < v then weight f u v else 0) + (if v < u then weight f v u else 0):=by
    rcases lt_trichotomy u v with h | h | h
    · simp [h,not_lt_of_gt h]
    · subst v; simp [hz]
    · simp [h,not_lt_of_gt h,hsym]
  calc
    _ = ∑ u ∈ s,∑ v ∈ s,
        ((if u < v then weight f u v else 0) + (if v < u then weight f v u else 0)):=by
      apply Finset.sum_congr rfl
      intro u _
      apply Finset.sum_congr rfl
      intro v _
      exact hpair u v
    _ = edgeOn f s + edgeOn f s:=by
      simp only [Finset.sum_add_distrib]
      congr 1
      exact Finset.sum_comm
    _ = _:=by omega
def edge_code {n:ℕ} (G:SimpleGraph (Fin n)) [DecidableRel G.Adj] (s:Finset (Fin n)):
    edgeOn (z0D G) s = (G.induce (s:Set (Fin n))).edgeFinset.card:=by
  classical
  let H:=G.induce (s:Set (Fin n))
  have hd (u:s):H.degree u = ∑ v:s,if G.Adj u.val v.val then 1 else 0:=by
    simp [H,SimpleGraph.degree,SimpleGraph.neighborFinset_eq_filter]
  have hs:2 * H.edgeFinset.card = ∑ u ∈ s,∑ v ∈ s,weight (z0D G) u v:=by
    rw [← H.sum_degrees_eq_twice_card_edges]
    calc
      (∑ u:s,H.degree u) = ∑ u:s,∑ v:s,if G.Adj u.val v.val then 1 else 0:=by
        apply Finset.sum_congr rfl
        intro u _
        exact hd u
      _ = ∑ u ∈ s,∑ v ∈ s,if G.Adj u v then 1 else 0:=by
        rw [Finset.sum_coe_sort s (fun u=>∑ v:s,if G.Adj u v.val then 1 else 0)]
        apply Finset.sum_congr rfl
        intro u _
        exact Finset.sum_coe_sort s (fun v=>if G.Adj u v then 1 else 0)
      _ = _:=by simp only [z3n]
  have hw:=z77 (z0D G) s
  change edgeOn (z0D G) s = H.edgeFinset.card
  omega
def max_code {n:ℕ} (G:SimpleGraph (Fin n)) [DecidableRel G.Adj]:
    zdC (z0D G) = G.maxDegree:=by
  classical
  cases isEmpty_or_nonempty (Fin n) with
  | inl h=>simp [zdC,SimpleGraph.maxDegree]
  | inr h=>
    apply Nat.le_antisymm
    · apply Finset.sup_le
      intro v _
      rw [z5Z]
      exact G.degree_le_maxDegree v
    · obtain ⟨v,hv⟩:=G.exists_maximal_degree_vertex
      rw [hv,← z5Z]
      exact Finset.le_sup (Finset.mem_univ v)

end z0b


namespace z0b
open scoped BigOperators

def z37 (k m:ℕ) (f:(Fin m → Fin k) → Bool)
    (h:z01 k m f = true) (v:Fin m → Fin k):f v = true:=by
  induction m with
  | zero=>
    have he:v = (fun i=>Fin.elim0 i):=by ext i; exact Fin.elim0 i
    simpa [z01,he] using h
  | succ m ih=>
    have ha:=List.all_eq_true.mp h (v 0) (by simp)
    have ht:=ih (fun w=>f (Fin.cons (v 0) w)) ha (Fin.tail v)
    simpa using ht
def z2U (b m:ℕ) (hb:0 < b) (v:Fin m → Fin b):
    z0B b m v < b ^ m:=by
  induction m with
  | zero=>simp [z0B]
  | succ m ih=>
    have h:=ih (Fin.tail v)
    have h0:=(v 0).isLt
    simp only [z0B,pow_succ]
    nlinarith
def z1c (b m:ℕ) (hb:0 < b) (v:Fin m → Fin b) (i:Fin m):
    z0B b m v / b ^ i.val % b = (v i).val:=by
  induction m with
  | zero=>exact Fin.elim0 i
  | succ m ih=>
    refine Fin.cases ?_ (fun j=>?_) i
    · simp [z0B,Nat.mod_eq_of_lt (v 0).isLt,Nat.add_mod]
    · have hdiv:z0B b (m+1) v / b = z0B b m (Fin.tail v):=by
        simp [z0B,Nat.add_mul_div_left,Nat.div_eq_of_lt (v 0).isLt,hb]
      calc
        _ = (z0B b (m+1) v / b) / b ^ j.val % b:=by
          change z0B b (m+1) v / b ^ (j.val+1) % b = _
          rw [Nat.div_div_eq_div_mul,pow_succ']
        _ = _:=by rw [hdiv]; exact ih (Fin.tail v) j
def zaQ (p:Fin 128):
    z01 2 3 (fun v=>z02 (z00 p.val v)) = true:=by
  fin_cases p
  · exact (zb0.property)
  · exact (zaZ.property)
  · exact (zaY.property)
  · exact (zaX.property)
  · exact (zaW.property)
  · exact (zaV.property)
  · exact (zaU.property)
  · exact (zaT.property)
  · exact (zaS.property)
  · exact (zaR.property)
  · exact (z9z.property)
  · exact (z9y.property)
  · exact (z9x.property)
  · exact (z9w.property)
  · exact (z9v.property)
  · exact (z9u.property)
  · exact (z9t.property)
  · exact (z9s.property)
  · exact (z9r.property)
  · exact (z9q.property)
  · exact (z9p.property)
  · exact (z9o.property)
  · exact (z9n.property)
  · exact (z9m.property)
  · exact (z9l.property)
  · exact (z9k.property)
  · exact (z9j.property)
  · exact (z9i.property)
  · exact (z9h.property)
  · exact (z9g.property)
  · exact (z9f.property)
  · exact (z9e.property)
  · exact (z9d.property)
  · exact (z9c.property)
  · exact (z9b.property)
  · exact (z9a.property)
  · exact (z99.property)
  · exact (z98.property)
  · exact (z97.property)
  · exact (z96.property)
  · exact (z95.property)
  · exact (z94.property)
  · exact (z93.property)
  · exact (z92.property)
  · exact (z91.property)
  · exact (z90.property)
  · exact (z8Z.property)
  · exact (z8Y.property)
  · exact (z8X.property)
  · exact (z8W.property)
  · exact (z8V.property)
  · exact (z8U.property)
  · exact (z8T.property)
  · exact (z8S.property)
  · exact (z8R.property)
  · exact (z8Q.property)
  · exact (z8P.property)
  · exact (z8O.property)
  · exact (z8N.property)
  · exact (z8M.property)
  · exact (z8L.property)
  · exact (z8K.property)
  · exact (z8J.property)
  · exact (z8I.property)
  · exact (z8H.property)
  · exact (z8G.property)
  · exact (z8F.property)
  · exact (z8E.property)
  · exact (z8D.property)
  · exact (z8C.property)
  · exact (z8B.property)
  · exact (z8A.property)
  · exact (z8z.property)
  · exact (z8y.property)
  · exact (z8x.property)
  · exact (z8w.property)
  · exact (z8v.property)
  · exact (z8u.property)
  · exact (z8t.property)
  · exact (z8s.property)
  · exact (z8r.property)
  · exact (z8q.property)
  · exact (z8p.property)
  · exact (z8o.property)
  · exact (z8n.property)
  · exact (z8m.property)
  · exact (z8l.property)
  · exact (z8k.property)
  · exact (z8j.property)
  · exact (z8i.property)
  · exact (z8h.property)
  · exact (z8g.property)
  · exact (z8f.property)
  · exact (z8e.property)
  · exact (z8d.property)
  · exact (z8c.property)
  · exact (z8b.property)
  · exact (z8a.property)
  · exact (z89.property)
  · exact (z88.property)
  · exact (z7A.property)
  · exact (z7z.property)
  · exact (z7y.property)
  · exact (z7x.property)
  · exact (z7w.property)
  · exact (z7v.property)
  · exact (z7u.property)
  · exact (z7t.property)
  · exact (z7s.property)
  · exact (z7r.property)
  · exact (z7q.property)
  · exact (z7p.property)
  · exact (z7o.property)
  · exact (z7n.property)
  · exact (z7m.property)
  · exact (z7l.property)
  · exact (z7k.property)
  · exact (z7j.property)
  · exact (z7i.property)
  · exact (z7h.property)
  · exact (z7g.property)
  · exact (z7f.property)
  · exact (z7e.property)
  · exact (z7d.property)
  · exact (z7c.property)
  · exact (z7b.property)
  · exact (z7a.property)
  · exact (z79.property)
def zaP (v:Fin 10 → Fin 2):z02 v = true:=by
  let pre:Fin 7 → Fin 2:=fun i=>v ⟨i.val,by omega⟩
  let post:Fin 3 → Fin 2:=fun i=>v ⟨i.val + 7,by omega⟩
  let p:=z0B 2 7 pre
  have hp:p < 128:=z2U 2 7 (by decide) pre
  have he:z00 p post = v:=by
    funext i
    unfold z00
    split_ifs with hi
    · apply Fin.ext
      exact z1c 2 7 (by decide) pre ⟨i.val,hi⟩
    · dsimp [post]
      apply congrArg v
      exact Fin.ext (Nat.sub_add_cancel (Nat.le_of_not_gt hi))
  have h:=z37 2 3 (fun w=>z02 (z00 p w))
    (zaQ ⟨p,hp⟩) post
  rwa [he] at h
def simple_five (f:PairIx 5 → Fin 2):
    (4 ≤ zdC f) ↔ z2f f ∈ z2x:=by
  have h:=zaP (f ∘ z3C.symm)
  simpa [z02,Function.comp_def] using h

end z0b


namespace z0b
open scoped BigOperators

def z1e {n:ℕ} (f g:PairIx n → Fin 2) (h:zcT f g = true):
    z68 f g:=by
  obtain ⟨e,_,he⟩:=List.any_eq_true.mp h
  refine ⟨e,?_⟩
  intro u v
  have hu:=List.all_eq_true.mp he u (by simp)
  exact of_decide_eq_true (List.all_eq_true.mp hu v (by simp))
def shape_four (f:PairIx 4 → Fin 2):
    (z0K f = 536 → z68 f (mask4 11)) ∧ 
    (z0K f = 1152 → z68 f (mask4 31)) ∧ 
    (z0K f = 256 → z68 f (mask4 45)) ∧ 
    (z0K f = 144 → z68 f (mask4 37)):=by
  have hh:=z37 2 6 zkp (zb1.property) (f ∘ zcQ.symm)
  have he:z2P f (mask4 11) 536 = true ∧ (z2P f (mask4 31) 1152 = true ∧ 
      (z2P f (mask4 45) 256 = true ∧ z2P f (mask4 37) 144 = true)):=by
    simpa only [zkp,Function.comp_def,Equiv.symm_apply_apply,Bool.and_eq_true] using hh
  refine ⟨?_,?_,?_,?_⟩
  · intro h; apply z1e; simpa only [z2P,h,ite_true] using he.1
  · intro h; apply z1e; simpa only [z2P,h,ite_true] using he.2.1
  · intro h; apply z1e; simpa only [z2P,h,ite_true] using he.2.2.1
  · intro h; apply z1e; simpa only [z2P,h,ite_true] using he.2.2.2
def zd5 (p:Fin 128):z01 2 3 (fun v=>z0a (z00 p.val v)) = true:=by
  fin_cases p
  · exact (zdf.property)
  · exact (zde.property)
  · exact (zdd.property)
  · exact (zdc.property)
  · exact (zdb.property)
  · exact (zda.property)
  · exact (zd9.property)
  · exact (zd8.property)
  · exact (zd7.property)
  · exact (zd6.property)
  · exact (zct.property)
  · exact (zcs.property)
  · exact (zcr.property)
  · exact (zcq.property)
  · exact (zcp.property)
  · exact (zco.property)
  · exact (zcn.property)
  · exact (zcm.property)
  · exact (zcl.property)
  · exact (zck.property)
  · exact (zcj.property)
  · exact (zci.property)
  · exact (zch.property)
  · exact (zcg.property)
  · exact (zcf.property)
  · exact (zce.property)
  · exact (zcd.property)
  · exact (zcc.property)
  · exact (zcb.property)
  · exact (zca.property)
  · exact (zc9.property)
  · exact (zc8.property)
  · exact (zc7.property)
  · exact (zc6.property)
  · exact (zc5.property)
  · exact (zc4.property)
  · exact (zc3.property)
  · exact (zc2.property)
  · exact (zc1.property)
  · exact (zc0.property)
  · exact (zbZ.property)
  · exact (zbY.property)
  · exact (zbX.property)
  · exact (zbW.property)
  · exact (zbV.property)
  · exact (zbU.property)
  · exact (zbT.property)
  · exact (zbS.property)
  · exact (zbR.property)
  · exact (zbQ.property)
  · exact (zbP.property)
  · exact (zbO.property)
  · exact (zbN.property)
  · exact (zbM.property)
  · exact (zbL.property)
  · exact (zbK.property)
  · exact (zbJ.property)
  · exact (zbI.property)
  · exact (zbH.property)
  · exact (zbG.property)
  · exact (zbF.property)
  · exact (zbE.property)
  · exact (zbD.property)
  · exact (zbC.property)
  · exact (zbB.property)
  · exact (zbA.property)
  · exact (zbz.property)
  · exact (zby.property)
  · exact (zbx.property)
  · exact (zbw.property)
  · exact (zbv.property)
  · exact (zbu.property)
  · exact (zbt.property)
  · exact (zbs.property)
  · exact (zbr.property)
  · exact (zbq.property)
  · exact (zbp.property)
  · exact (zbo.property)
  · exact (zbn.property)
  · exact (zbm.property)
  · exact (zbl.property)
  · exact (zbk.property)
  · exact (zbj.property)
  · exact (zbi.property)
  · exact (zbh.property)
  · exact (zbg.property)
  · exact (zbf.property)
  · exact (zbe.property)
  · exact (zbd.property)
  · exact (zbc.property)
  · exact (zbb.property)
  · exact (zba.property)
  · exact (zb9.property)
  · exact (zb8.property)
  · exact (zb7.property)
  · exact (zb6.property)
  · exact (zb5.property)
  · exact (zb4.property)
  · exact (zb3.property)
  · exact (zb2.property)
  · exact (za3.property)
  · exact (za2.property)
  · exact (za1.property)
  · exact (za0.property)
  · exact (z9Z.property)
  · exact (z9Y.property)
  · exact (z9X.property)
  · exact (z9W.property)
  · exact (z9V.property)
  · exact (z9U.property)
  · exact (z9T.property)
  · exact (z9S.property)
  · exact (z9R.property)
  · exact (z9Q.property)
  · exact (z9P.property)
  · exact (z9O.property)
  · exact (z9N.property)
  · exact (z9M.property)
  · exact (z9L.property)
  · exact (z9K.property)
  · exact (z9J.property)
  · exact (z9I.property)
  · exact (z9H.property)
  · exact (z9G.property)
  · exact (z9F.property)
  · exact (z9E.property)
  · exact (z9D.property)
  · exact (z9C.property)
def zd4 (v:Fin 10 → Fin 2):z0a v = true:=by
  let pre:Fin 7 → Fin 2:=fun i=>v ⟨i.val,by omega⟩
  let post:Fin 3 → Fin 2:=fun i=>v ⟨i.val + 7,by omega⟩
  let p:=z0B 2 7 pre
  have hp:p < 128:=z2U 2 7 (by decide) pre
  have he:z00 p post = v:=by
    funext i
    unfold z00
    split_ifs with hi
    · apply Fin.ext
      exact z1c 2 7 (by decide) pre ⟨i.val,hi⟩
    · dsimp [post]
      apply congrArg v
      exact Fin.ext (Nat.sub_add_cancel (Nat.le_of_not_gt hi))
  have h:=z37 2 3 (fun w=>z0a (z00 p w))
    (zd5 ⟨p,hp⟩) post
  rwa [he] at h
def zl3 (f:PairIx 5 → Fin 2):
    (z0K f = 1104 → z68 f (mask5 143)) ∧ 
    (z0K f = 4352 → z68 f (mask5 591)):=by
  have hh:=zd4 (f ∘ z3C.symm)
  have he:z2P f (mask5 143) 1104 = true ∧ z2P f (mask5 591) 4352 = true:=by
    simpa only [z0a,Function.comp_def,Equiv.symm_apply_apply,Bool.and_eq_true] using hh
  constructor
  · intro h; apply z1e; simpa only [z2P,h,ite_true] using he.1
  · intro h; apply z1e; simpa only [z2P,h,ite_true] using he.2

end z0b


namespace z0b
open scoped BigOperators

def zkO (p:Fin 128):z01 2 3 (fun v=>z04 (z00 p.val v)) = true:=by
  fin_cases p
  · exact (zkY.property)
  · exact (zkX.property)
  · exact (zkW.property)
  · exact (zkV.property)
  · exact (zkU.property)
  · exact (zkT.property)
  · exact (zkS.property)
  · exact (zkR.property)
  · exact (zkQ.property)
  · exact (zkP.property)
  · exact (zkb.property)
  · exact (zka.property)
  · exact (zk9.property)
  · exact (zk8.property)
  · exact (zk7.property)
  · exact (zk6.property)
  · exact (zk5.property)
  · exact (zk4.property)
  · exact (zk3.property)
  · exact (zk2.property)
  · exact (zk1.property)
  · exact (zk0.property)
  · exact (zjZ.property)
  · exact (zjY.property)
  · exact (zjX.property)
  · exact (zjW.property)
  · exact (zjV.property)
  · exact (zjU.property)
  · exact (zjT.property)
  · exact (zjS.property)
  · exact (zjR.property)
  · exact (zjQ.property)
  · exact (zjP.property)
  · exact (zjO.property)
  · exact (zjN.property)
  · exact (zjM.property)
  · exact (zjL.property)
  · exact (zjK.property)
  · exact (zjJ.property)
  · exact (zjI.property)
  · exact (zjH.property)
  · exact (zjG.property)
  · exact (zjF.property)
  · exact (zjE.property)
  · exact (zjD.property)
  · exact (zjC.property)
  · exact (zjB.property)
  · exact (zjA.property)
  · exact (zjz.property)
  · exact (zjy.property)
  · exact (zjx.property)
  · exact (zjw.property)
  · exact (zjv.property)
  · exact (zju.property)
  · exact (zjt.property)
  · exact (zjs.property)
  · exact (zjr.property)
  · exact (zjq.property)
  · exact (zjp.property)
  · exact (zjo.property)
  · exact (zjn.property)
  · exact (zjm.property)
  · exact (zjl.property)
  · exact (zjk.property)
  · exact (zjj.property)
  · exact (zji.property)
  · exact (zjh.property)
  · exact (zjg.property)
  · exact (zjf.property)
  · exact (zje.property)
  · exact (zjd.property)
  · exact (zjc.property)
  · exact (zjb.property)
  · exact (zja.property)
  · exact (zj9.property)
  · exact (zj8.property)
  · exact (zj7.property)
  · exact (zj6.property)
  · exact (zj5.property)
  · exact (zj4.property)
  · exact (zj3.property)
  · exact (zj2.property)
  · exact (zj1.property)
  · exact (zj0.property)
  · exact (ziZ.property)
  · exact (ziY.property)
  · exact (ziX.property)
  · exact (ziW.property)
  · exact (ziV.property)
  · exact (ziU.property)
  · exact (ziT.property)
  · exact (ziS.property)
  · exact (ziR.property)
  · exact (ziQ.property)
  · exact (ziP.property)
  · exact (ziO.property)
  · exact (ziN.property)
  · exact (ziM.property)
  · exact (ziL.property)
  · exact (ziK.property)
  · exact (zhy.property)
  · exact (zhx.property)
  · exact (zhw.property)
  · exact (zhv.property)
  · exact (zhu.property)
  · exact (zht.property)
  · exact (zhs.property)
  · exact (zhr.property)
  · exact (zhq.property)
  · exact (zhp.property)
  · exact (zho.property)
  · exact (zhn.property)
  · exact (zhm.property)
  · exact (zhl.property)
  · exact (zhk.property)
  · exact (zhj.property)
  · exact (zhi.property)
  · exact (zhh.property)
  · exact (zhg.property)
  · exact (zhf.property)
  · exact (zhe.property)
  · exact (zhd.property)
  · exact (zhc.property)
  · exact (zhb.property)
  · exact (zha.property)
  · exact (zh9.property)
  · exact (zh8.property)
  · exact (zh7.property)
def zkM (v:Fin 10 → Fin 2):z04 v = true:=by
  let pre:Fin 7 → Fin 2:=fun i=>v ⟨i.val,by omega⟩
  let post:Fin 3 → Fin 2:=fun i=>v ⟨i.val + 7,by omega⟩
  let p:=z0B 2 7 pre
  have hp:p < 128:=z2U 2 7 (by decide) pre
  have he:z00 p post = v:=by
    funext i
    unfold z00
    split_ifs with hi
    · apply Fin.ext
      exact z1c 2 7 (by decide) pre ⟨i.val,hi⟩
    · dsimp [post]
      apply congrArg v
      exact Fin.ext (Nat.sub_add_cancel (Nat.le_of_not_gt hi))
  have h:=z37 2 3 (fun w=>z04 (z00 p w))
    (zkO ⟨p,hp⟩) post
  rwa [he] at h
def z5r (f:PairIx 5 → Fin 2):
    z2f f = 16388 ↔ 
      ∃ c:Fin 5,z4R f Finset.univ c = 4 ∧ ∀ u,u ≠ c → z4R f Finset.univ u = 2:=by
  have h:=zkM (f ∘ z3C.symm)
  simpa [z04,Function.comp_def] using h

end z0b






namespace OMA.S_arxiv_1806_09209
namespace z03
abbrev classOf (G:FinDigraph):D:=Quot.mk IsIsoRel G
def iso_refl (G:FinDigraph):IsIsoRel G G:=⟨Equiv.refl _,fun _ _=>Iff.rfl⟩
def iso_symm {G H:FinDigraph} (h:IsIsoRel G H):IsIsoRel H G:=by
  obtain ⟨e,he⟩:=h
  refine ⟨e.symm,fun a b=>?_⟩
  simpa using (he (e.symm a) (e.symm b)).symm
def iso_trans {G H K:FinDigraph} (h:IsIsoRel G H) (h':IsIsoRel H K):
    IsIsoRel G K:=by
  obtain ⟨e,he⟩:=h
  obtain ⟨f,hf⟩:=h'
  exact ⟨e.trans f,fun a b=>(he a b).trans (hf (e a) (e b))⟩
def zgQ:Equivalence IsIsoRel:=⟨iso_refl,iso_symm,iso_trans⟩
def z0w (G H:FinDigraph):classOf G = classOf H ↔ IsIsoRel G H:=by
  exact Quot.eq.trans zgQ.eqvGen_iff
def iso_size {G H:FinDigraph} (h:IsIsoRel G H):G.1 + 1 = H.1 + 1:=by
  obtain ⟨e,_⟩:=h
  simpa using Fintype.card_congr e
def rank:D → ℕ:=Quot.lift (fun G:FinDigraph=>G.1 + 1)
  (fun _ _ h=>iso_size h)
@[simp] theorem z2z (G:FinDigraph):rank (classOf G) = G.1 + 1:=rfl
def zhO (x:D):0 < rank x:=by
  induction x using Quot.inductionOn with
  | h G=>exact Nat.succ_pos _
def sub_refl (G:FinDigraph):IsSubstructure G G:=
  ⟨id,Function.injective_id,fun _ _=>Iff.rfl⟩
def zd0 {G H K:FinDigraph} (h:IsSubstructure G H)
    (h':IsSubstructure H K):IsSubstructure G K:=by
  obtain ⟨e,hei,he⟩:=h
  obtain ⟨f,hfi,hf⟩:=h'
  exact ⟨f ∘ e,hfi.comp hei,fun a b=>(he a b).trans (hf (e a) (e b))⟩
def iso_sub {G H:FinDigraph} (h:IsIsoRel G H):IsSubstructure G H:=by
  obtain ⟨e,he⟩:=h
  exact ⟨e,e.injective,he⟩
def z0v (G H:FinDigraph):SubLE (classOf G) (classOf H) ↔ IsSubstructure G H:=by
  constructor
  · rintro ⟨G',H',heG,heH,hs⟩
    exact zd0 (zd0 (iso_sub (iso_symm ((z0w G' G).mp heG))) hs)
      (iso_sub ((z0w H' H).mp heH))
  · intro h
    exact ⟨G,H,rfl,rfl,h⟩
def sub_size {G H:FinDigraph} (h:IsSubstructure G H):G.1 + 1 ≤ H.1 + 1:=by
  obtain ⟨f,hf,_⟩:=h
  simpa using Fintype.card_le_of_injective f hf
def z38 {G H:FinDigraph} (h:IsSubstructure G H)
    (hn:G.1 + 1 = H.1 + 1):IsIsoRel G H:=by
  classical
  obtain ⟨f,hf,he⟩:=h
  have hb:Function.Bijective f:=(Fintype.bijective_iff_injective_and_card f).mpr
    ⟨hf,by simpa using hn⟩
  exact ⟨Equiv.ofBijective f hb,he⟩
def sub_rank {x y:D} (h:SubLE x y):rank x ≤ rank y:=by
  obtain ⟨G,H,rfl,rfl,hs⟩:=h
  exact sub_size hs
def z78 {x y:D} (h:SubLE x y) (hr:rank x = rank y):x = y:=by
  obtain ⟨G,H,rfl,rfl,hs⟩:=h
  exact (z0w G H).mpr (z38 hs hr)
def sub_rank_lt {x y:D} (h:SubLE x y) (hne:x ≠ y):rank x < rank y:=by
  have hle:=sub_rank h
  have hn:rank x ≠ rank y:=by intro he; exact hne (z78 h he)
  omega
def zkq (x:D):SubLE x x:=by
  induction x using Quot.inductionOn with
  | h G=>exact (z0v G G).mpr (sub_refl G)
def zay {x y z:D} (h:SubLE x y) (h':SubLE y z):SubLE x z:=by
  induction x using Quot.inductionOn with
  | h G=>
    induction y using Quot.inductionOn with
    | h H=>
      induction z using Quot.inductionOn with
      | h K=>exact (z0v G K).mpr (zd0 ((z0v G H).mp h) ((z0v H K).mp h'))
def predecessor (x:D) (hx:1 < rank x):
    ∃ y:D,SubLE y x ∧ rank y + 1 = rank x ∧ y ≠ x:=by
  induction x using Quot.inductionOn with
  | h G=>
    rcases G with ⟨n,G⟩
    cases n with
    | zero=>simp [rank] at hx
    | succ n=>
      let H:FinDigraph:=⟨n,⟨fun a b=>G.Adj a.castSucc b.castSucc⟩⟩
      refine ⟨classOf H,(z0v H ⟨n+1,G⟩).mpr ?_,rfl,?_⟩
      · exact ⟨Fin.castSucc,Fin.castSucc_injective _,fun _ _=>Iff.rfl⟩
      · intro he
        have hr:=congrArg rank he
        change n + 1 = n + 1 + 1 at hr
        omega
def zdh (φ:SubLE ≃r SubLE) (x:D):rank x ≤ rank (φ x):=by
  generalize hn:rank x = n
  induction n using Nat.strong_induction_on generalizing x with
  | h n ih=>
    by_cases he:n = 1
    · have hp:=zhO (φ x)
      omega
    have hx:1 < rank x:=by have hp:=zhO x; omega
    obtain ⟨y,hyx,hny,hne⟩:=predecessor x hx
    have hly:rank y < n:=by omega
    have hih:=ih (rank y) hly y rfl
    have hmap:SubLE (φ y) (φ x):=φ.map_rel_iff.mpr hyx
    have hne':φ y ≠ φ x:=fun h=>hne (φ.injective h)
    have hh:=sub_rank_lt hmap hne'
    omega
def z0k (φ:SubLE ≃r SubLE) (x:D):rank (φ x) = rank x:=by
  have h₁:=zdh φ x
  have h₂:=zdh φ.symm (φ x)
  have h₂':rank (φ x) ≤ rank x:=by simpa using h₂
  exact Nat.le_antisymm h₂' h₁
end z03
end OMA.S_arxiv_1806_09209
namespace OMA.S_arxiv_1806_09209
namespace z03
noncomputable def induced (G:FinDigraph) (s:Finset (Fin (G.1+1)))
    (k:ℕ) (hs:s.card = k+1):FinDigraph:=
  ⟨k,⟨fun a b=>G.2.Adj
    ((s.equivFinOfCardEq hs).symm a).val ((s.equivFinOfCardEq hs).symm b).val⟩⟩
def z3g (G:FinDigraph) (s:Finset (Fin (G.1+1)))
    (k:ℕ) (hs:s.card = k+1):IsSubstructure (induced G s k hs) G:=by
  refine ⟨fun v=>((s.equivFinOfCardEq hs).symm v).val,?_,fun _ _=>Iff.rfl⟩
  exact Subtype.val_injective.comp (s.equivFinOfCardEq hs).symm.injective
def z2R {G H:FinDigraph}
    (f:Fin (G.1+1) → Fin (H.1+1)) (hf:Function.Injective f)
    (he:∀ a b,G.2.Adj a b ↔ H.2.Adj (f a) (f b)):
    ∃ s:Finset (Fin (H.1+1)),∃ hs:s.card = G.1+1,
      IsIsoRel G (induced H s G.1 hs):=by
  classical
  let s:=Finset.univ.image f
  have hs:s.card = G.1+1:=by
    simpa [s] using Finset.card_image_of_injective Finset.univ hf
  let f':Fin (G.1+1) → s:=fun a=>⟨f a,by simp [s]⟩
  have hfb:Function.Bijective f':=by
    refine ⟨fun a b h=>hf (congrArg Subtype.val h),?_⟩
    rintro ⟨v,hv⟩
    obtain ⟨a,_,ha⟩:=Finset.mem_image.mp hv
    exact ⟨a,Subtype.ext ha⟩
  let e:Fin (G.1+1) ≃ Fin (G.1+1):=
    (Equiv.ofBijective f' hfb).trans (s.equivFinOfCardEq hs)
  refine ⟨s,hs,e,?_⟩
  intro a b
  change G.2.Adj a b ↔ H.2.Adj
    ((s.equivFinOfCardEq hs).symm (e a)).val
    ((s.equivFinOfCardEq hs).symm (e b)).val
  simpa [e,f'] using he a b
def z2O {G H:FinDigraph}:IsSubstructure G H ↔ 
    ∃ s:Finset (Fin (H.1+1)),∃ hs:s.card = G.1+1,
      IsIsoRel G (induced H s G.1 hs):=by
  constructor
  · rintro ⟨f,hf,he⟩
    exact z2R f hf he
  · rintro ⟨s,hs,hi⟩
    exact zd0 (iso_sub hi) (z3g H s G.1 hs)
end z03
end OMA.S_arxiv_1806_09209
namespace OMA.S_arxiv_1806_09209
namespace z03
noncomputable def deckRaw (k:ℕ) (stat:D → ℕ) (G:FinDigraph):Finset ℕ:=by
  classical
  exact ((Finset.univ:Finset (Fin (G.1+1))).powersetCard (k+1)).biUnion
    (fun s=>if hs:s.card = k+1 then {stat (classOf (induced G s k hs))} else ∅)
def zdp (k:ℕ) (stat:D → ℕ) (G:FinDigraph) (t:ℕ):
    t ∈ deckRaw k stat G ↔ ∃ y:D,rank y = k+1 ∧ SubLE y (classOf G) ∧ stat y = t:=by
  classical
  constructor
  · intro ht
    obtain ⟨s,hs,hst⟩:=Finset.mem_biUnion.mp ht
    have hcard:=(Finset.mem_powersetCard.mp hs).2
    have hval:stat (classOf (induced G s k hcard)) = t:=by
      simpa [hcard,eq_comm] using hst
    exact ⟨classOf (induced G s k hcard),rfl,
      (z0v _ _).mpr (z3g G s k hcard),hval⟩
  · rintro ⟨y,hy,hsub,hstat⟩
    induction y using Quot.inductionOn with
    | h H=>
      have hn:H.1 = k:=by change H.1 + 1 = k + 1 at hy; omega
      obtain ⟨s,hs,hiso⟩:=(z2O.mp ((z0v H G).mp hsub))
      have hcard:s.card = k+1:=by omega
      have heq:classOf H = classOf (induced G s k hcard):=by
        apply (z0w _ _).mpr
        subst k
        exact hiso
      change t ∈ ((Finset.univ:Finset (Fin (G.1+1))).powersetCard (k+1)).biUnion _
      apply Finset.mem_biUnion.mpr
      refine ⟨s,Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,hcard⟩,?_⟩
      simpa [hcard,← heq,hstat]
def deckRaw_iso (k:ℕ) (stat:D → ℕ) {G H:FinDigraph} (h:IsIsoRel G H):
    deckRaw k stat G = deckRaw k stat H:=by
  classical
  ext t
  rw [zdp,zdp,(z0w G H).mpr h]
noncomputable def deck (k:ℕ) (stat:D → ℕ):D → Finset ℕ:=
  Quot.lift (deckRaw k stat) (fun _ _ h=>deckRaw_iso k stat h)
def zgu (k:ℕ) (stat:D → ℕ) (x:D) (t:ℕ):
    t ∈ deck k stat x ↔ ∃ y:D,rank y = k+1 ∧ SubLE y x ∧ stat y = t:=by
  induction x using Quot.inductionOn with
  | h G=>exact zdp k stat G t
def deck_image (φ:SubLE ≃r SubLE) (k:ℕ) (stat:D → ℕ)
    (hstat:∀ y,rank y = k+1 → stat (φ y) = stat y) (x:D):
    deck k stat (φ x) = deck k stat x:=by
  classical
  ext t
  rw [zgu,zgu]
  constructor
  · rintro ⟨y,hyr,hyx,hyt⟩
    refine ⟨φ.symm y,?_,by simpa using φ.symm.map_rel_iff.mpr hyx,?_⟩
    · rwa [z0k φ.symm y]
    · have hy':rank (φ.symm y) = k+1:=by rwa [z0k φ.symm y]
      have hs:stat y = stat (φ.symm y):=by simpa using hstat (φ.symm y) hy'
      exact hs.symm.trans hyt
  · rintro ⟨y,hyr,hyx,hyt⟩
    exact ⟨φ y,(z0k φ y).trans hyr,φ.map_rel_iff.mpr hyx,
      (hstat y hyr).trans hyt⟩
noncomputable def deckKey (k:ℕ) (stat:D → ℕ) (x:D):ℕ:=
  ∑ v ∈ deck k stat x,2 ^ v
def z3U (φ:SubLE ≃r SubLE) (k:ℕ) (stat:D → ℕ)
    (hstat:∀ y,rank y = k+1 → stat (φ y) = stat y) (x:D):
    deckKey k stat (φ x) = deckKey k stat x:=by
  unfold deckKey
  rw [deck_image φ k stat hstat x]
end z03
end OMA.S_arxiv_1806_09209
namespace OMA.S_arxiv_1806_09209
namespace z03
variable {V W:Type} [Fintype V] [Fintype W]
def support (G:Digraph V):SimpleGraph V where
  Adj u v:=u ≠ v ∧ (G.Adj u v ∨ G.Adj v u)
  symm:=⟨by intro u v h; exact ⟨h.1.symm,h.2.symm⟩⟩
  loopless:=⟨by intro v h; exact h.1 rfl⟩
def z69 (G:Digraph V) (H:Digraph W) (e:V ≃ W)
    (he:∀ u v,G.Adj u v ↔ H.Adj (e u) (e v)):support G ≃g support H where
  toEquiv:=e
  map_rel_iff':=by
    intro u v
    change e u ≠ e v ∧ (H.Adj (e u) (e v) ∨ H.Adj (e v) (e u)) ↔ 
      u ≠ v ∧ (G.Adj u v ∨ G.Adj v u)
    rw [e.injective.ne_iff,← he u v,← he v u]
noncomputable def z4x (G:Digraph V):ℕ:=by
  classical
  exact (support G).edgeFinset.card
noncomputable def zcO (G:Digraph V):ℕ:=by
  classical
  exact (support G).maxDegree
noncomputable def z43 (G:Digraph V) (d:ℕ):ℕ:=by
  classical
  exact Fintype.card {v:V // (support G).degree v = d}
noncomputable def z1g (G:Digraph V):ℕ:=by
  classical
  exact Fintype.card {v:V // G.Adj v v}
def zfj (G:Digraph V) (H:Digraph W) (e:V ≃ W)
    (he:∀ u v,G.Adj u v ↔ H.Adj (e u) (e v)):z4x G = z4x H:=by
  classical
  exact (z69 G H e he).card_edgeFinset_eq
def zhI (G:Digraph V) (H:Digraph W) (e:V ≃ W)
    (he:∀ u v,G.Adj u v ↔ H.Adj (e u) (e v)):zcO G = zcO H:=by
  classical
  exact (z69 G H e he).maxDegree_eq
def z5j (G:Digraph V) (H:Digraph W) (e:V ≃ W)
    (he:∀ u v,G.Adj u v ↔ H.Adj (e u) (e v)) (d:ℕ):
    z43 G d = z43 H d:=by
  classical
  let f:=z69 G H e he
  apply Fintype.card_congr
  refine {
    toFun:=fun v=>⟨e v.val,?_⟩
    invFun:=fun v=>⟨e.symm v.val,?_⟩
    left_inv:=?_
    right_inv:=?_ }
  · change (support H).degree (f v.val) = d
    rw [f.degree_eq]
    exact v.property
  · exact (f.symm.degree_eq v.val).trans v.property
  · intro v
    apply Subtype.ext
    exact e.symm_apply_apply v.val
  · intro v
    apply Subtype.ext
    exact e.apply_symm_apply v.val
def zdq (G:Digraph V) (H:Digraph W) (e:V ≃ W)
    (he:∀ u v,G.Adj u v ↔ H.Adj (e u) (e v)):z1g G = z1g H:=by
  classical
  apply Fintype.card_congr
  refine {
    toFun:=fun v=>⟨e v.val,?_⟩
    invFun:=fun v=>⟨e.symm v.val,?_⟩
    left_inv:=?_
    right_inv:=?_ }
  · exact (he _ _).mp v.property
  · apply (he _ _).mpr
    simpa using v.property
  · intro v
    apply Subtype.ext
    exact e.symm_apply_apply v.val
  · intro v
    apply Subtype.ext
    exact e.apply_symm_apply v.val
noncomputable def edgesD:D → ℕ:=Quot.lift
  (fun G:FinDigraph=>z4x G.2) (by
    rintro G H ⟨e,he⟩
    exact zfj _ _ e he)
noncomputable def maxD:D → ℕ:=Quot.lift
  (fun G:FinDigraph=>zcO G.2) (by
    rintro G H ⟨e,he⟩
    exact zhI _ _ e he)
noncomputable def z1y (d:ℕ):D → ℕ:=Quot.lift
  (fun G:FinDigraph=>z43 G.2 d) (by
    rintro G H ⟨e,he⟩
    exact z5j _ _ e he d)
noncomputable def loopsD:D → ℕ:=Quot.lift
  (fun G:FinDigraph=>z1g G.2) (by
    rintro G H ⟨e,he⟩
    exact zdq _ _ e he)
def ziC [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (v:V) (q:ℕ) (hq:q ≤ G.degree v):
    ∃ s:Finset V,∃ hv:v ∈ s,s.card = q+1 ∧ 
      (G.induce (s:Set V)).degree ⟨v,hv⟩ = q:=by
  classical
  obtain ⟨t,ht,hcard⟩:=Finset.exists_subset_card_eq hq
  have hvt:v ∉ t:=by
    intro h
    have hh:=ht h
    simpa using hh
  let s:=insert v t
  have hv:v ∈ s:=by simp [s]
  have hs:s.card = q+1:=by simp [s,hvt,hcard]
  refine ⟨s,hv,hs,?_⟩
  have hu:(G.induce (s:Set V)).IsUniversal ⟨v,hv⟩:=by
    intro u hne
    have huv:u.val ≠ v:=by intro he; apply hne; exact Subtype.ext he.symm
    have hu:u.val ∈ t:=by have h:=u.property; simpa [s,huv] using h
    change G.Adj v u.val
    simpa using ht hu
  have hd:=((G.induce (s:Set V)).degree_eq_card_sub_one ⟨v,hv⟩).mpr hu
  simpa [Fintype.card_coe,hs] using hd
end z03
namespace z03
noncomputable def z1X (G:FinDigraph) (s:Finset (Fin (G.1+1)))
    (k:ℕ) (hs:s.card = k+1):
    support (induced G s k hs).2 ≃g (support G.2).induce (s:Set (Fin (G.1+1))) where
  toEquiv:=(s.equivFinOfCardEq hs).symm
  map_rel_iff':=by
    intro u v
    constructor
    · intro h
      refine ⟨?_,h.2⟩
      intro he
      apply h.1
      exact congrArg (fun a=>((s.equivFinOfCardEq hs).symm a).val) he
    · intro h
      refine ⟨?_,h.2⟩
      intro he
      apply h.1
      apply (s.equivFinOfCardEq hs).symm.injective
      exact Subtype.ext he
def z3q (G:FinDigraph) (s:Finset (Fin (G.1+1)))
    (k:ℕ) (hs:s.card = k+1):
    edgesD (classOf (induced G s k hs)) = 
      z0b.edgeOn (z0b.z0D (support G.2)) s:=by
  classical
  change z4x (induced G s k hs).2 = _
  rw [z0b.edge_code]
  exact (z1X G s k hs).card_edgeFinset_eq
def z3E {G H:FinDigraph}
    (f:Fin (G.1+1) → Fin (H.1+1)) (hf:Function.Injective f)
    (he:∀ a b,G.2.Adj a b ↔ H.2.Adj (f a) (f b))
    (S:Finset (Fin (H.1+1))) (hS:∀ a,f a ∈ S):
    ∃ s:Finset (Fin (H.1+1)),s ⊆ S ∧ ∃ hs:s.card = G.1+1,
      IsIsoRel G (induced H s G.1 hs):=by
  classical
  let s:=Finset.univ.image f
  have hs:s.card = G.1+1:=by
    simpa [s] using Finset.card_image_of_injective Finset.univ hf
  let f':Fin (G.1+1) → s:=fun a=>⟨f a,by simp [s]⟩
  have hfb:Function.Bijective f':=by
    refine ⟨fun a b h=>hf (congrArg Subtype.val h),?_⟩
    rintro ⟨v,hv⟩
    obtain ⟨a,_,ha⟩:=Finset.mem_image.mp hv
    exact ⟨a,Subtype.ext ha⟩
  let e:Fin (G.1+1) ≃ Fin (G.1+1):=
    (Equiv.ofBijective f' hfb).trans (s.equivFinOfCardEq hs)
  refine ⟨s,?_,hs,e,?_⟩
  · rintro v hv
    obtain ⟨a,_,rfl⟩:=Finset.mem_image.mp hv
    exact hS a
  · intro a b
    change G.2.Adj a b ↔ H.2.Adj
      ((s.equivFinOfCardEq hs).symm (e a)).val
      ((s.equivFinOfCardEq hs).symm (e b)).val
    simpa [e,f'] using he a b
def z2Y (G:FinDigraph) (s t:Finset (Fin (G.1+1)))
    (l k:ℕ) (hs:s.card = l+1) (ht:t.card = k+1) (hts:t ⊆ s):
    IsSubstructure (induced G t k ht) (induced G s l hs):=by
  let es:=s.equivFinOfCardEq hs
  let et:=t.equivFinOfCardEq ht
  let f:Fin (k+1) → Fin (l+1):=fun a=>es ⟨(et.symm a).val,hts (et.symm a).property⟩
  refine ⟨f,?_,?_⟩
  · intro a b h
    have hval:(et.symm a).val = (et.symm b).val:=
      congrArg (fun z:s=>z.val) (es.injective h)
    exact et.symm.injective (Subtype.ext hval)
  · intro a b
    change G.2.Adj (et.symm a).val (et.symm b).val ↔ 
      G.2.Adj (es.symm (f a)).val (es.symm (f b)).val
    simp [f]
def z5G {G H:FinDigraph} (s:Finset (Fin (H.1+1)))
    (l:ℕ) (hs:s.card = l+1):IsSubstructure G (induced H s l hs) ↔ 
    ∃ t:Finset (Fin (H.1+1)),t ⊆ s ∧ ∃ ht:t.card = G.1+1,
      IsIsoRel G (induced H t G.1 ht):=by
  constructor
  · rintro ⟨f,hf,he⟩
    let e:=(s.equivFinOfCardEq hs).symm
    let g:Fin (G.1+1) → Fin (H.1+1):=fun a=>(e (f a)).val
    have hgi:Function.Injective g:=Subtype.val_injective.comp (e.injective.comp hf)
    exact z3E g hgi he s (fun a=>(e (f a)).property)
  · rintro ⟨t,hts,ht,hiso⟩
    exact zd0 (iso_sub hiso) (z2Y H s t l G.1 hs ht hts)
noncomputable def z6z:D → ℕ:=deckKey 2 edgesD
noncomputable def keyFour:D → ℕ:=deckKey 3 z6z
def zaI (φ:SubLE ≃r SubLE)
    (hf:∀ y,rank y ≤ 3 → φ y = y) (x:D):z6z (φ x) = z6z x:=by
  apply z3U φ 2 edgesD
  intro y hy
  rw [hf y (by omega)]
def zdu (φ:SubLE ≃r SubLE)
    (hf:∀ y,rank y ≤ 3 → φ y = y) (x:D):keyFour (φ x) = keyFour x:=by
  apply z3U φ 3 z6z
  intro y _
  exact zaI φ hf y
end z03
namespace z03
open z0b
def zcJ (G:FinDigraph) (s:Finset (Fin (G.1+1)))
    (l k:ℕ) (hs:s.card = l+1):
    deck k edgesD (classOf (induced G s l hs)) = 
      (s.powersetCard (k+1)).image (edgeOn (z0D (support G.2))):=by
  classical
  ext z
  constructor
  · intro hz
    obtain ⟨y,hyr,hy,hyz⟩:=(zgu k edgesD _ z).mp hz
    induction y using Quot.inductionOn with
    | h H=>
      have hn:H.1 = k:=by change H.1+1 = k+1 at hyr; omega
      obtain ⟨t,hts,ht,hi⟩:=(z5G s l hs).mp ((z0v _ _).mp hy)
      have hcard:t.card = k+1:=by omega
      have hv:edgesD (classOf H) = edgeOn (z0D (support G.2)) t:=by
        rw [(z0w _ _).mpr hi]
        exact z3q G t H.1 ht
      exact Finset.mem_image.mpr ⟨t,Finset.mem_powersetCard.mpr ⟨hts,hcard⟩,
        hv.symm.trans hyz⟩
  · intro hz
    obtain ⟨t,ht,htz⟩:=Finset.mem_image.mp hz
    obtain ⟨hts,hcard⟩:=Finset.mem_powersetCard.mp ht
    apply (zgu k edgesD _ z).mpr
    exact ⟨classOf (induced G t k hcard),rfl,
      (z0v _ _).mpr (z2Y G s t l k hs hcard hts),
      (z3q G t k hcard).trans htz⟩
def z6y (G:FinDigraph) (s:Finset (Fin (G.1+1)))
    (l:ℕ) (hs:s.card = l+1):
    z6z (classOf (induced G s l hs)) = z2V (z0D (support G.2)) s:=by
  classical
  unfold z6z deckKey
  rw [zcJ G s l 2 hs]
  rfl
def zi8 (G:FinDigraph):
    z6z (classOf G) = z2V (z0D (support G.2)) Finset.univ:=by
  classical
  have hs:(Finset.univ:Finset (Fin (G.1+1))).card = G.1+1:=by simp
  have he:classOf (induced G Finset.univ G.1 hs) = classOf G:=
    z78 ((z0v _ _).mpr (z3g G Finset.univ G.1 hs)) rfl
  rw [← he]
  exact z6y G Finset.univ G.1 hs
def z57 (G:FinDigraph) (k:ℕ) (stat:D → ℕ)
    (value:Finset (Fin (G.1+1)) → ℕ)
    (hv:∀ s (hs:s.card = k+1),stat (classOf (induced G s k hs)) = value s):
    deckRaw k stat G = ((Finset.univ:Finset (Fin (G.1+1))).powersetCard (k+1)).image value:=by
  classical
  ext z
  constructor
  · intro hz
    obtain ⟨s,hs,hsz⟩:=Finset.mem_biUnion.mp hz
    have hcard:=(Finset.mem_powersetCard.mp hs).2
    have hz':value s = z:=by
      have hi:=hv s hcard
      simpa [hcard,hi,eq_comm] using hsz
    exact Finset.mem_image.mpr ⟨s,hs,hz'⟩
  · intro hz
    obtain ⟨s,hs,hsz⟩:=Finset.mem_image.mp hz
    have hcard:=(Finset.mem_powersetCard.mp hs).2
    apply Finset.mem_biUnion.mpr
    refine ⟨s,hs,?_⟩
    simpa [hcard,hv s hcard,hsz]
def z6W (G:FinDigraph):keyFour (classOf G) = 
    ∑ v ∈ ((Finset.univ:Finset (Fin (G.1+1))).powersetCard 4).image
      (z2V (z0D (support G.2))),2 ^ v:=by
  classical
  unfold keyFour deckKey
  change (∑ v ∈ deckRaw 3 z6z G,2 ^ v) = _
  rw [z57 G 3 z6z (z2V (z0D (support G.2)))
    (fun s hs=>z6y G s 3 hs)]
end z03
namespace z03
open z0b
def zgv {x y:D} (h:SubLE x y):maxD x ≤ maxD y:=by
  classical
  obtain ⟨G,H,rfl,rfl,f,hf,he⟩:=h
  let c:SimpleGraph.Copy (support G.2) (support H.2):={
    toHom:={
      toFun:=f
      map_rel':=by
        intro u v h
        exact ⟨fun h'=>h.1 (hf h'),h.2.imp (he _ _).mp (he _ _).mp⟩ }
    injective':=hf }
  exact c.maxDegree_mono
def zhZ (x:D) (q:ℕ):q ≤ maxD x ↔ 
    ∃ y:D,rank y = q+1 ∧ SubLE y x ∧ q ≤ maxD y:=by
  classical
  constructor
  · intro hq
    induction x using Quot.inductionOn with
    | h G=>
      obtain ⟨v,hv⟩:=(support G.2).exists_maximal_degree_vertex
      have hqv:q ≤ (support G.2).degree v:=by simpa only [maxD,zcO,Quot.lift_mk,hv] using hq
      obtain ⟨s,hvs,hs,hd⟩:=ziC (support G.2) v q hqv
      refine ⟨classOf (induced G s q hs),rfl,(z0v _ _).mpr (z3g G s q hs),?_⟩
      have hi:=z1X G s q hs
      change q ≤ (support (induced G s q hs).2).maxDegree
      rw [hi.maxDegree_eq]
      rw [← hd]
      exact ((support G.2).induce (s:Set _)).degree_le_maxDegree _
  · rintro ⟨y,_,hy,hq⟩
    exact hq.trans (zgv hy)
def z6v (x:D) (hx:rank x = 4):
    maxD x = z6L (z6z x):=by
  classical
  induction x using Quot.inductionOn with
  | h G=>
    rcases G with ⟨n,G⟩
    have hn:n = 3:=by change n+1 = 4 at hx; omega
    subst n
    have hm:=max_code (support G)
    have hc:=(simple_four.property) (z0D (support G))
    have hk:=zi8 (⟨3,G⟩:FinDigraph)
    exact hm.symm.trans (hc.trans (congrArg z6L hk.symm))
def z6w (x:D) (hx:rank x = 5):
    (4 ≤ maxD x) ↔ keyFour x ∈ z2x:=by
  classical
  induction x using Quot.inductionOn with
  | h G=>
    rcases G with ⟨n,G⟩
    have hn:n = 4:=by change n+1 = 5 at hx; omega
    subst n
    have hm:=max_code (support G)
    have hc:=simple_five (z0D (support G))
    have hk:keyFour (classOf (⟨4,G⟩:FinDigraph)) = z2f (z0D (support G)):=
      z6W (⟨4,G⟩:FinDigraph)
    exact (Iff.of_eq (congrArg (fun z:ℕ=>4 ≤ z) hm.symm)).trans
      (hc.trans (Iff.of_eq (congrArg (fun z:ℕ=>z ∈ z2x) hk.symm)))
def zi0 (φ:SubLE ≃r SubLE)
    (hf:∀ y,rank y ≤ 3 → φ y = y) (y:D) (hy:rank y = 4):maxD (φ y) = maxD y:=by
  rw [z6v _ ((z0k φ y).trans hy),z6v _ hy,zaI φ hf]
def zi1 (φ:SubLE ≃r SubLE)
    (hf:∀ y,rank y ≤ 3 → φ y = y) (y:D) (hy:rank y = 5):
    (4 ≤ maxD (φ y)) ↔ 4 ≤ maxD y:=by
  rw [z6w _ ((z0k φ y).trans hy),z6w _ hy,zdu φ hf]
def zaa (φ:SubLE ≃r SubLE) (q:ℕ)
    (hloc:∀ y,rank y = q+1 → ((q ≤ maxD (φ y)) ↔ q ≤ maxD y)) (x:D):
    (q ≤ maxD (φ x)) ↔ q ≤ maxD x:=by
  constructor
  · intro hx
    obtain ⟨y,hyr,hy,hq⟩:=(zhZ (φ x) q).mp hx
    have hzr:rank (φ.symm y) = q+1:=(z0k φ.symm y).trans hyr
    have hzq:q ≤ maxD (φ.symm y):=(hloc (φ.symm y) hzr).mp (by simpa using hq)
    have hz:SubLE (φ.symm y) x:=by simpa using φ.symm.map_rel_iff.mpr hy
    exact hzq.trans (zgv hz)
  · intro hx
    obtain ⟨y,hyr,hy,hq⟩:=(zhZ x q).mp hx
    have hyq:q ≤ maxD (φ y):=(hloc y hyr).mpr hq
    exact hyq.trans (zgv (φ.map_rel_iff.mpr hy))
def z1u (φ:SubLE ≃r SubLE)
    (hf:∀ y,rank y ≤ 3 → φ y = y) (x:D) (q:Fin 4):
    (q.val+1 ≤ maxD (φ x)) ↔ q.val+1 ≤ maxD x:=by
  apply zaa φ (q.val+1)
  intro y hy
  fin_cases q <;> dsimp at hy ⊢
  · rw [hf y (by omega)]
  · rw [hf y (by omega)]
  · rw [zi0 φ hf y (by simpa using hy)]
  · exact zi1 φ hf y (by simpa using hy)
def ziF (φ:SubLE ≃r SubLE)
    (hf:∀ y,rank y ≤ 3 → φ y = y) (x:D):maxD (φ x) ≤ 3 ↔ maxD x ≤ 3:=by
  have h:=z1u φ hf x 3
  omega
def z3F (φ:SubLE ≃r SubLE)
    (hf:∀ y,rank y ≤ 3 → φ y = y) (x:D) (hx:maxD x ≤ 3):maxD (φ x) = maxD x:=by
  have hb:=(ziF φ hf x).mpr hx
  have h1:=z1u φ hf x 0
  have h2:=z1u φ hf x 1
  have h3:=z1u φ hf x 2
  omega
end z03
end OMA.S_arxiv_1806_09209
namespace OMA.S_arxiv_1806_09209
namespace z03
noncomputable def z1Y (G:Digraph (Fin (n+1))) (v:Fin (n+1)):ℕ:=by
  classical
  exact (support G).degree v
noncomputable def z0M (G:FinDigraph) (v:Fin (G.1+1)) (hn:1 ≤ G.1):D:=
  classOf (induced G (Finset.univ.erase v) (G.1-1) (by simp; omega))
def z7U (G:FinDigraph) (v:Fin (G.1+1)) (hn:1 ≤ G.1):
    SubLE (z0M G v hn) (classOf G):=
  (z0v _ _).mpr (z3g _ _ _ _)
def z6b (G:FinDigraph) (v:Fin (G.1+1)) (hn:1 ≤ G.1):
    rank (z0M G v hn) + 1 = rank (classOf G):=by
  change G.1-1+1+1 = G.1+1
  omega
def z56 (G:FinDigraph) (v:Fin (G.1+1)) (hn:1 ≤ G.1):
    edgesD (z0M G v hn) + z1Y G.2 v = edgesD (classOf G):=by
  classical
  unfold z0M z1Y
  rw [z3q,z0b.edge_code]
  have hs:((Finset.univ.erase v:Finset (Fin (G.1+1))):Set (Fin (G.1+1))) = {v}ᶜ:=by
    ext u
    simp
  let e:(support G.2).induce (↑(Finset.univ.erase v):Set (Fin (G.1+1))) ≃g
      (support G.2).induce ({v}ᶜ:Set (Fin (G.1+1))):={
    toEquiv:=Equiv.setCongr hs
    map_rel_iff':=by intro a b; rfl }
  calc
    _ = ((support G.2).induce ({v}ᶜ:Set (Fin (G.1+1)))).edgeFinset.card + (support G.2).degree v:=
      congrArg (fun z=>z + (support G.2).degree v) e.card_edgeFinset_eq
    _ = (support G.2).edgeFinset.card - (support G.2).degree v + (support G.2).degree v:=by
      rw [(support G.2).card_edgeFinset_induce_compl_singleton,
        (support G.2).card_edgeFinset_deleteIncidenceSet]
    _ = (support G.2).edgeFinset.card:=Nat.sub_add_cancel ((support G.2).degree_le_card_edgeFinset v)
    _ = edgesD (classOf G):=rfl
def zaf (G:FinDigraph) (s t:Finset (Fin (G.1+1)))
    (k l:ℕ) (hs:s.card = k+1) (ht:t.card = l+1) (hst:s = t) (hkl:k = l):
    classOf (induced G s k hs) = classOf (induced G t l ht):=by
  subst t
  subst l
  rfl
def z2L (G:FinDigraph) (hn:1 ≤ G.1) (y:D)
    (hy:SubLE y (classOf G)) (hr:rank y + 1 = rank (classOf G)):
    ∃ v:Fin (G.1+1),y = z0M G v hn:=by
  classical
  induction y using Quot.inductionOn with
  | h H=>
    have hsize:H.1+1 = G.1:=by change H.1+1+1 = G.1+1 at hr; omega
    obtain ⟨s,hs,hi⟩:=z2O.mp ((z0v _ _).mp hy)
    have hlt:s.card < (Finset.univ:Finset (Fin (G.1+1))).card:=by simp; omega
    obtain ⟨v,_,hvs⟩:=Finset.exists_mem_notMem_of_card_lt_card hlt
    have he:s = Finset.univ.erase v:=by
      apply Finset.eq_of_subset_of_card_le
      · intro u hu
        have huv:u ≠ v:=by intro he; subst u; exact hvs hu
        simp [huv]
      · simp only [Finset.card_erase_of_mem (Finset.mem_univ v),Finset.card_univ,Fintype.card_fin]
        omega
    refine ⟨v,?_⟩
    have hclass:=(z0w _ _).mpr hi
    have hindex:H.1 = G.1-1:=by omega
    exact hclass.trans (zaf G s (Finset.univ.erase v) H.1 (G.1-1) hs _ he hindex)
def z7Z {x y:D} (hy:SubLE y x) (hr:rank y + 1 = rank x):
    edgesD x ≤ edgesD y + maxD x:=by
  classical
  induction x using Quot.inductionOn with
  | h G=>
    have hn:1 ≤ G.1:=by have hp:=zhO y; change rank y+1 = G.1+1 at hr; omega
    obtain ⟨v,rfl⟩:=z2L G hn y hy hr
    have he:=z56 G v hn
    have hm:=(support G.2).degree_le_maxDegree v
    change z1Y G.2 v ≤ maxD (classOf G) at hm
    exact he.symm.trans_le (Nat.add_le_add_left hm _)
def z4P (x:D) (hx:1 < rank x):
    ∃ y:D,SubLE y x ∧ rank y+1 = rank x ∧ edgesD x = edgesD y + maxD x:=by
  classical
  induction x using Quot.inductionOn with
  | h G=>
    have hn:1 ≤ G.1:=by change 1 < G.1+1 at hx; omega
    obtain ⟨v,hv⟩:=(support G.2).exists_maximal_degree_vertex
    refine ⟨z0M G v hn,z7U G v hn,z6b G v hn,?_⟩
    have he:=z56 G v hn
    change maxD (classOf G) = z1Y G.2 v at hv
    exact he.symm.trans (congrArg (fun z=>edgesD (z0M G v hn) + z) hv.symm)
end z03
namespace z03
def zcE (φ:SubLE ≃r SubLE)
    (hf:∀ y,rank y ≤ 3 → φ y = y)
    (hm:∀ y,maxD y ≤ 3 → maxD (φ y) = maxD y) (x:D) (hx:maxD x ≤ 3):
    edgesD (φ x) = edgesD x:=by
  generalize hr:rank x = n
  induction n using Nat.strong_induction_on generalizing x with
  | h n ih=>
    by_cases hs:rank x ≤ 3
    · rw [hf x hs]
    have hbig:1 < rank x:=by omega
    have hmax:=hm x hx
    apply Nat.le_antisymm
    · obtain ⟨y,hy,hyr,hey⟩:=z4P x hbig
      have hym:maxD y ≤ 3:=(zgv hy).trans hx
      have hylt:rank y < n:=by omega
      have hie:=ih (rank y) hylt y hym rfl
      have hr':rank (φ y)+1 = rank (φ x):=by rwa [z0k φ y,z0k φ x]
      have hbe:=z7Z (φ.map_rel_iff.mpr hy) hr'
      rw [hie,hmax] at hbe
      omega
    · have hphi:1 < rank (φ x):=by rwa [z0k φ x]
      obtain ⟨y,hy,hyr,hey⟩:=z4P (φ x) hphi
      let z:=φ.symm y
      have hz:SubLE z x:=by simpa [z] using φ.symm.map_rel_iff.mpr hy
      have hzr:rank z+1 = rank x:=by simpa [z,z0k] using hyr
      have hzm:maxD z ≤ 3:=(zgv hz).trans hx
      have hzlt:rank z < n:=by omega
      have hie:=ih (rank z) hzlt z hzm rfl
      have hye:edgesD y = edgesD z:=by simpa [z] using hie
      have hbe:=z7Z hz hzr
      rw [hye,hmax] at hey
      omega
end z03
end OMA.S_arxiv_1806_09209
namespace z2M
abbrev Profile:=Fin 4 → ℤ
def shift:Profile:=![0,1,-2,1]
def z4p:Fin 3 → Profile:=
  ![![1,-2,0,0],![0,0,-1,0],![0,-1,1,-1]]
def z0Y:Fin 3 → Profile:=
  ![![2,-2,-1,0],![1,0,-2,0],![1,-1,0,-1]]
def z0H:Fin 4 → Profile:=
  ![![1,0,-2,0],![0,1,-1,-1],![0,2,-3,0],![0,0,1,-2]]
def zl2 (c d:Profile) (hc:c 0 = 0) (hd:d 0 = 0)
    (hn:c 0 + c 1 + c 2 + c 3 = d 0 + d 1 + d 2 + d 3)
    (he:c 1 + 2 * c 2 + 3 * c 3 = d 1 + 2 * d 2 + 3 * d 3):
    d = c + (d 3 - c 3) • shift:=by
  funext i
  fin_cases i <;> simp [shift,Pi.add_apply,Pi.smul_apply,smul_eq_mul] <;> omega
def z4J (i j:Fin 3) (t:ℤ) (ht:0 < t)
    (h:z4p i = t • shift + z4p j):
    t = 1 ∧ i = 1 ∧ j = 2:=by
  have h0:=congrFun h (0:Fin 4)
  have h1:=congrFun h (1:Fin 4)
  have h2:=congrFun h (2:Fin 4)
  have h3:=congrFun h (3:Fin 4)
  have htone:t = 1:=by
    fin_cases i <;> fin_cases j <;>
      norm_num [z4p,shift,Pi.add_apply,Pi.smul_apply,smul_eq_mul] at * <;> omega
  have hk:∀ i j:Fin 3,z4p i = shift + z4p j → i = 1 ∧ j = 2:=by
    decide
  exact ⟨htone,hk i j (by simpa [htone] using h)⟩
def z6k (i:Fin 3) (j:Fin 4):
    z0Y i ≠ shift + z0H j:=by
  intro h
  have h0:=congrFun h (0:Fin 4)
  have h1:=congrFun h (1:Fin 4)
  have h2:=congrFun h (2:Fin 4)
  have h3:=congrFun h (3:Fin 4)
  fin_cases i <;> fin_cases j <;>
    norm_num [z0Y,z0H,shift,Pi.add_apply] at *
structure z2e where
  Vertex:Type
  degree:Vertex → ℕ
  c:Profile
  cut:Vertex → Profile
  zero_iff:∀ i:Fin 4,c i = 0 ↔ ∀ v,degree v ≠ i.val
  cut_zero:∀ v,degree v = 0 → cut v = c - ![1,0,0,0]
  z3u:(v:Vertex) → degree v = 1 → Fin 3
  cut_leaf:∀ v (h:degree v = 1),cut v = c + z4p (z3u v h)
  leaf_two:∀ v (h:degree v = 1),z3u v h = 1 → 
    ∃ w,degree w = 2 ∧ ∃ i:Fin 3,cut w = c + z0Y i
  cut_two_no_leaf:(∀ v (h:degree v = 1),z3u v h = 2) → 
    ∀ w,degree w = 2 → ∃ i:Fin 4,cut w = c + z0H i
def zhE (G H:z2e):Prop:=
  ∀ v:G.Vertex,∃ w:H.Vertex,G.degree v = H.degree w ∧ G.cut v = H.cut w
def z3a (G H:z2e)
    (hn:G.c 0 + G.c 1 + G.c 2 + G.c 3 = H.c 0 + H.c 1 + H.c 2 + H.c 3)
    (he:G.c 1 + 2 * G.c 2 + 3 * G.c 3 = H.c 1 + 2 * H.c 2 + 3 * H.c 3)
    (hG0:G.c 0 = 0) (hH0:H.c 0 = 0)
    (hGH:zhE G H) (hHG:zhE H G)
    (hlt:G.c 3 < H.c 3):False:=by
  let t:ℤ:=H.c 3 - G.c 3
  have ht:0 < t:=by dsimp [t]; omega
  have hform:H.c = G.c + t • shift:=zl2 G.c H.c hG0 hH0 hn he
  have some_leaf:∃ v:G.Vertex,G.degree v = 1:=by
    by_contra hno
    have hG1:G.c 1 = 0:=(G.zero_iff 1).mpr (by simpa using hno)
    have hH1:H.c 1 = 0:=(H.zero_iff 1).mpr (by
      intro w hw
      obtain ⟨v,hv,_⟩:=hHG w
      exact hno ⟨v,hv.symm.trans hw⟩)
    have hh:=congrFun hform (1:Fin 4)
    norm_num [shift,Pi.add_apply,Pi.smul_apply,smul_eq_mul,hG1,hH1] at hh
    omega
  have leaf_equation (v:G.Vertex) (hv:G.degree v = 1)
      (w:H.Vertex) (hw:H.degree w = 1) (hc:G.cut v = H.cut w):
      z4p (G.z3u v hv) = t • shift + z4p (H.z3u w hw):=by
    rw [G.cut_leaf v hv,H.cut_leaf w hw,hform] at hc
    exact add_left_cancel (by simpa only [add_assoc] using hc)
  obtain ⟨v,hv⟩:=some_leaf
  obtain ⟨w,hd,hc⟩:=hGH v
  have hw:H.degree w = 1:=hd.symm.trans hv
  obtain ⟨htone,hkindG,_⟩:=z4J _ _ t ht (leaf_equation v hv w hw hc)
  have allH:∀ w (hw:H.degree w = 1),H.z3u w hw = 2:=by
    intro w hw
    obtain ⟨v,hd,hc⟩:=hHG w
    have hv:G.degree v = 1:=hd.symm.trans hw
    exact (z4J _ _ t ht (leaf_equation v hv w hw hc.symm)).2.2
  obtain ⟨v2,hv2,i,hvi⟩:=G.leaf_two v hv hkindG
  obtain ⟨w2,hd2,hc2⟩:=hGH v2
  have hw2:H.degree w2 = 2:=hd2.symm.trans hv2
  obtain ⟨j,hwj⟩:=H.cut_two_no_leaf allH w2 hw2
  have hdel:z0Y i = shift + z0H j:=by
    rw [hvi,hwj,hform,htone,one_smul] at hc2
    exact add_left_cancel (by simpa only [add_assoc] using hc2)
  exact z6k i j hdel
def z3L (G H:z2e)
    (hn:G.c 0 + G.c 1 + G.c 2 + G.c 3 = H.c 0 + H.c 1 + H.c 2 + H.c 3)
    (he:G.c 1 + 2 * G.c 2 + 3 * G.c 3 = H.c 1 + 2 * H.c 2 + 3 * H.c 3)
    (hGH:zhE G H) (hHG:zhE H G):G.c = H.c:=by
  classical
  by_cases hzG:∃ v:G.Vertex,G.degree v = 0
  · obtain ⟨v,hv⟩:=hzG
    obtain ⟨w,hd,hc⟩:=hGH v
    rw [G.cut_zero v hv,H.cut_zero w (hd.symm.trans hv)] at hc
    exact sub_left_inj.mp hc
  by_cases hzH:∃ w:H.Vertex,H.degree w = 0
  · obtain ⟨w,hw⟩:=hzH
    obtain ⟨v,hd,hc⟩:=hHG w
    exact False.elim (hzG ⟨v,hd.symm.trans hw⟩)
  have hG0:G.c 0 = 0:=(G.zero_iff 0).mpr (by simpa using hzG)
  have hH0:H.c 0 = 0:=(H.zero_iff 0).mpr (by simpa using hzH)
  have h3:G.c 3 = H.c 3:=by
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · exact z3a G H hn he hG0 hH0 hGH hHG h
    · exact z3a H G hn.symm he.symm hH0 hG0 hHG hGH h
  have hform:=zl2 G.c H.c hG0 hH0 hn he
  simpa [h3] using hform.symm
open scoped BigOperators
structure z1I (V:Type) [Fintype V] where
  weight:V → V → ℕ
  symm:∀ u v,weight u v = weight v u
  self_zero:∀ v,weight v v = 0
  bound:∀ v,∑ u,weight v u ≤ 3
namespace z1I
variable {V:Type} [Fintype V] [DecidableEq V] (G:z1I V)
def degree (v:V):ℕ:=∑ u,G.weight v u
def counts:Profile:=fun i=>∑ v,if G.degree v = i.val then (1:ℤ) else 0
def deleted (v:V):Profile:=fun i=>
  ∑ u ∈ Finset.univ.erase v,
    if G.degree u - G.weight v u = i.val then (1:ℤ) else 0
def zai (v:V):G.degree v ≤ 3:=G.bound v
def z6o (u v:V):G.weight u v ≤ G.degree u:=by
  exact Finset.single_le_sum (fun i _=>Nat.zero_le (G.weight u i)) (Finset.mem_univ v)
def z1t (u v:V):G.weight u v ≤ G.degree v:=by
  rw [G.symm u v]
  exact G.z6o v u
def zhY (s:Finset V) (f:V → ℕ) (h:∑ u ∈ s,f u = 1):
    ∃ v ∈ s,f v = 1 ∧ ∀ u ∈ s,u ≠ v → f u = 0:=by
  classical
  have ex:∃ v ∈ s,f v ≠ 0:=by
    by_contra! hz
    have he:∑ u ∈ s,f u = 0:=Finset.sum_eq_zero hz
    omega
  obtain ⟨v,hv,hn⟩:=ex
  have hvle:f v ≤ ∑ u ∈ s,f u:=
    Finset.single_le_sum (fun i _=>Nat.zero_le (f i)) hv
  have hvone:f v = 1:=by omega
  refine ⟨v,hv,hvone,?_⟩
  intro u hu hne
  have herase:∑ u ∈ s.erase v,f u = 0:=by
    have he:=Finset.sum_erase_add s f hv
    omega
  have hule:f u ≤ ∑ x ∈ s.erase v,f x:=
    Finset.single_le_sum (fun i _=>Nat.zero_le (f i)) (by simp [hu,hne])
  omega
def zdt (v:V) (hv:G.degree v = 1):
    ∃ u,u ≠ v ∧ G.weight v u = 1 ∧ ∀ w,w ≠ u → G.weight v w = 0:=by
  obtain ⟨u,_,hu,hh⟩:=zhY (Finset.univ:Finset V) (G.weight v) hv
  refine ⟨u,?_,hu,?_⟩
  · intro he
    subst u
    have hz:=G.self_zero v
    omega
  · intro w hw
    exact hh w (Finset.mem_univ w) hw
def deleted_zero (v:V) (hv:G.degree v = 0):
    G.deleted v = G.counts - ![1,0,0,0]:=by
  have hz:∀ u,G.weight v u = 0:=by
    intro u
    have hle:=G.z6o v u
    omega
  funext i
  have he:=Finset.sum_erase_add (Finset.univ:Finset V)
    (fun u=>if G.degree u = i.val then (1:ℤ) else 0) (Finset.mem_univ v)
  have ei:(![1,0,0,0]:Profile) i = if 0 = i.val then 1 else 0:=by
    fin_cases i <;> rfl
  change (∑ u ∈ Finset.univ.erase v,
    if G.degree u - G.weight v u = i.val then (1:ℤ) else 0) = 
    (∑ u,if G.degree u = i.val then (1:ℤ) else 0) - (![1,0,0,0]:Profile) i
  simp only [hz,Nat.sub_zero,ei]
  simp only [hv] at he
  linarith
def mark (d:ℕ):Profile:=fun i=>if d = i.val then 1 else 0
def z5Y (v:V) (s:Finset V) (hv:v ∉ s)
    (hz:∀ u,u ∉ s → G.weight v u = 0):
    G.deleted v = G.counts - mark (G.degree v) +
      ∑ u ∈ s,(mark (G.degree u - G.weight v u) - mark (G.degree u)):=by
  classical
  have hs:s ⊆ Finset.univ.erase v:=by
    intro u hu
    have hne:u ≠ v:=by intro he; subst u; exact hv hu
    simpa [hne]
  have hnew:G.deleted v = ∑ u ∈ Finset.univ.erase v,
      mark (G.degree u - G.weight v u):=by
    ext i
    simp only [deleted,mark,Finset.sum_apply]
  have hold:(∑ u ∈ Finset.univ.erase v,mark (G.degree u)) = 
      G.counts - mark (G.degree v):=by
    apply (eq_sub_iff_add_eq).mpr
    have he:=Finset.sum_erase_add (Finset.univ:Finset V)
      (fun u=>mark (G.degree u)) (Finset.mem_univ v)
    ext i
    have hi:=congrFun he i
    simpa [counts,mark,Finset.sum_apply,Pi.add_apply] using hi
  have hdiff:(∑ u ∈ Finset.univ.erase v,
      (mark (G.degree u - G.weight v u) - mark (G.degree u))) = 
      ∑ u ∈ s,(mark (G.degree u - G.weight v u) - mark (G.degree u)):=by
    symm
    apply Finset.sum_subset hs
    intro u hu hnot
    simp [hz u hnot]
  rw [hnew,← hold,← hdiff,Finset.sum_sub_distrib]
  abel
noncomputable def z1N (v:V) (hv:G.degree v = 1):V:=
  Classical.choose (G.zdt v hv)
def z2G (v:V) (hv:G.degree v = 1):
    G.z1N v hv ≠ v ∧ G.weight v (G.z1N v hv) = 1 ∧ 
      ∀ w,w ≠ G.z1N v hv → G.weight v w = 0:=
  Classical.choose_spec (G.zdt v hv)
noncomputable def z3u (v:V) (hv:G.degree v = 1):Fin 3:=
  ⟨G.degree (G.z1N v hv) - 1,by
    have hd:=G.zai (G.z1N v hv)
    omega⟩
def z52 (v:V) (hv:G.degree v = 1):
    G.degree (G.z1N v hv) = (G.z3u v hv).val + 1:=by
  have hle:=G.z1t v (G.z1N v hv)
  have hw:=(G.z2G v hv).2.1
  simp only [z3u]
  omega
def deleted_leaf (v:V) (hv:G.degree v = 1):
    G.deleted v = G.counts + z4p (G.z3u v hv):=by
  have hp:=G.z2G v hv
  have hdel:=G.z5Y v {G.z1N v hv} (by simpa using hp.1.symm)
    (by intro u hu; exact hp.2.2 u (by simpa using hu))
  simp only [Finset.sum_singleton,hp.2.1] at hdel
  have hd:=G.z52 v hv
  generalize hi:G.z3u v hv = i at *
  rw [hv] at hdel
  fin_cases i <;>
    (norm_num at hd;
     rw [hd] at hdel;
     ext j;
     have hj:=congrFun hdel j;
     fin_cases j <;> simp [mark,z4p] at * <;> omega)
def zh3 (i:Fin 4):
    G.counts i = 0 ↔ ∀ v,G.degree v ≠ i.val:=by
  constructor
  · intro hc v hv
    have hpos:(1:ℤ) ≤ G.counts i:=by
      have hle:=Finset.single_le_sum
        (f:=fun w=>if G.degree w = i.val then (1:ℤ) else 0)
        (by intro w _; split_ifs <;> omega) (Finset.mem_univ v)
      simpa [counts,hv] using hle
    omega
  · intro hall
    unfold counts
    apply Finset.sum_eq_zero
    intro v _
    simp [hall v]
def zgz:
    G.counts 0 + G.counts 1 + G.counts 2 + G.counts 3 = (Fintype.card V:ℤ):=by
  change (∑ v,if G.degree v = 0 then (1:ℤ) else 0) +
      (∑ v,if G.degree v = 1 then (1:ℤ) else 0) +
      (∑ v,if G.degree v = 2 then (1:ℤ) else 0) +
      (∑ v,if G.degree v = 3 then (1:ℤ) else 0) = _
  calc
    _ = ∑ v,((if G.degree v = 0 then (1:ℤ) else 0) +
        (if G.degree v = 1 then (1:ℤ) else 0) +
        (if G.degree v = 2 then (1:ℤ) else 0) +
        (if G.degree v = 3 then (1:ℤ) else 0)):=by simp only [Finset.sum_add_distrib]
    _ = ∑ _v:V,(1:ℤ):=by
      apply Finset.sum_congr rfl
      intro v _
      have hd:=G.zai v
      have cases:G.degree v = 0 ∨ G.degree v = 1 ∨ G.degree v = 2 ∨ G.degree v = 3:=by omega
      rcases cases with h | h | h | h <;> simp [h]
    _ = _:=by simp
def ziG:
    G.counts 1 + 2 * G.counts 2 + 3 * G.counts 3 = ∑ v,(G.degree v:ℤ):=by
  change (∑ v,if G.degree v = 1 then (1:ℤ) else 0) +
      2 * (∑ v,if G.degree v = 2 then (1:ℤ) else 0) +
      3 * (∑ v,if G.degree v = 3 then (1:ℤ) else 0) = _
  rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro v _
  have hd:=G.zai v
  have cases:G.degree v = 0 ∨ G.degree v = 1 ∨ G.degree v = 2 ∨ G.degree v = 3:=by omega
  rcases cases with h | h | h | h <;> simp [h]
def z7C (u v:V) (hu:G.degree u = 2) (huv:G.weight u v = 1):
    ∃ w,w ≠ v ∧ w ≠ u ∧ G.weight u w = 1 ∧ 
      ∀ x,x ≠ v → x ≠ w → G.weight u x = 0:=by
  have hr:∑ x ∈ Finset.univ.erase v,G.weight u x = 1:=by
    have he:=Finset.sum_erase_add (Finset.univ:Finset V)
      (G.weight u) (Finset.mem_univ v)
    change (∑ x ∈ Finset.univ.erase v,G.weight u x) + G.weight u v = G.degree u at he
    omega
  obtain ⟨w,hwmem,hwone,hrest⟩:=zhY (Finset.univ.erase v) (G.weight u) hr
  have hwv:w ≠ v:=(Finset.mem_erase.mp hwmem).1
  refine ⟨w,hwv,?_,hwone,?_⟩
  · intro he
    subst w
    have hz:=G.self_zero u
    omega
  · intro x hxv hxw
    exact hrest x (by simp [hxv]) hxw
def z41 (v:V) (hv:G.degree v = 1)
    (hk:G.z3u v hv = 1):
    ∃ u,G.degree u = 2 ∧ ∃ i:Fin 3,
      G.deleted u = G.counts + z0Y i:=by
  let u:=G.z1N v hv
  have hp:=G.z2G v hv
  have hu:G.degree u = 2:=by
    have h:=G.z52 v hv
    rw [hk] at h
    exact h
  have huv:G.weight u v = 1:=by rw [G.symm]; exact hp.2.1
  obtain ⟨w,hwv,hwu,huw,hrest⟩:=G.z7C u v hu huv
  have hvu:v ≠ u:=hp.1.symm
  have hdel:=G.z5Y u {v,w} (by simp [hvu.symm,hwu.symm]) (by
    intro x hx
    exact hrest x (by simpa using (not_or.mp (by simpa using hx)).1)
      (by simpa using (not_or.mp (by simpa using hx)).2))
  simp [Finset.sum_pair,hwv.symm,hu,huv,huw,hv] at hdel
  have hpos:0 < G.degree w:=by
    have hle:=G.z1t u w
    omega
  have hbound:=G.zai w
  have hc:G.degree w = 1 ∨ G.degree w = 2 ∨ G.degree w = 3:=by omega
  rcases hc with hw | hw | hw
  · refine ⟨u,hu,0,?_⟩
    rw [hw] at hdel
    rw [hdel]
    ext i
    fin_cases i <;> simp [mark,z0Y] <;> ring
  · refine ⟨u,hu,1,?_⟩
    rw [hw] at hdel
    rw [hdel]
    ext i
    fin_cases i <;> simp [mark,z0Y] <;> ring
  · refine ⟨u,hu,2,?_⟩
    rw [hw] at hdel
    rw [hdel]
    ext i
    fin_cases i <;> simp [mark,z0Y] <;> ring
def z6s
    (hall:∀ v (hv:G.degree v = 1),G.z3u v hv = 2)
    (u v:V) (hu:G.degree u = 2) (hv:G.degree v = 1):G.weight u v = 0:=by
  by_contra hn
  have hp:=G.z2G v hv
  have he:u = G.z1N v hv:=by
    by_contra hne
    have hz:=hp.2.2 u hne
    rw [G.symm v u] at hz
    exact hn hz
  have hd:=G.z52 v hv
  rw [hall v hv,← he,hu] at hd
  norm_num at hd
def z4f (hs:∀ u v,G.weight u v ≤ 1)
    (u:V) (hu:G.degree u = 2):
    ∃ v w,v ≠ u ∧ w ≠ u ∧ v ≠ w ∧ G.weight u v = 1 ∧ G.weight u w = 1 ∧ 
      ∀ x,x ≠ v → x ≠ w → G.weight u x = 0:=by
  have ex:∃ v,G.weight u v ≠ 0:=by
    by_contra! hn
    have hz:G.degree u = 0:=by simp [degree,hn]
    omega
  obtain ⟨v,hv⟩:=ex
  have huv:G.weight u v = 1:=by have h:=hs u v; omega
  have hvu:v ≠ u:=by
    intro he
    subst v
    have hz:=G.self_zero u
    omega
  obtain ⟨w,hwv,hwu,huw,hrest⟩:=G.z7C u v hu huv
  exact ⟨v,w,hvu,hwu,hwv.symm,huv,huw,hrest⟩
def zah (hs:∀ u v,G.weight u v ≤ 1)
    (hall:∀ v (hv:G.degree v = 1),G.z3u v hv = 2)
    (u:V) (hu:G.degree u = 2):
    ∃ i:Fin 4,G.deleted u = G.counts + z0H i:=by
  obtain ⟨v,w,hvu,hwu,hvw,huv,huw,hrest⟩:=G.z4f hs u hu
  have hvpos:0 < G.degree v:=by have h:=G.z1t u v; omega
  have hwpos:0 < G.degree w:=by have h:=G.z1t u w; omega
  have hvne:G.degree v ≠ 1:=by
    intro hv
    have hz:=G.z6s hall u v hu hv
    omega
  have hwne:G.degree w ≠ 1:=by
    intro hw
    have hz:=G.z6s hall u w hu hw
    omega
  have hvbd:=G.zai v
  have hwbd:=G.zai w
  have hvc:G.degree v = 2 ∨ G.degree v = 3:=by omega
  have hwc:G.degree w = 2 ∨ G.degree w = 3:=by omega
  have hdel:=G.z5Y u {v,w} (by simp [hvu.symm,hwu.symm]) (by
    intro x hx
    have hn:x ≠ v ∧ x ≠ w:=by simpa using hx
    exact hrest x hn.1 hn.2)
  simp [Finset.sum_pair,hvw,hu,huv,huw] at hdel
  rcases hvc with hv | hv <;> rcases hwc with hw | hw
  · refine ⟨2,?_⟩
    rw [hv,hw] at hdel
    rw [hdel]
    ext i
    fin_cases i <;> simp [mark,z0H] <;> ring
  · refine ⟨1,?_⟩
    rw [hv,hw] at hdel
    rw [hdel]
    ext i
    fin_cases i <;> simp [mark,z0H] <;> ring
  · refine ⟨1,?_⟩
    rw [hv,hw] at hdel
    rw [hdel]
    ext i
    fin_cases i <;> simp [mark,z0H] <;> ring
  · refine ⟨3,?_⟩
    rw [hv,hw] at hdel
    rw [hdel]
    ext i
    fin_cases i <;> simp [mark,z0H] <;> ring
noncomputable def zi5 (hs:∀ u v,G.weight u v ≤ 1):z2e where
  Vertex:=V
  degree:=G.degree
  c:=G.counts
  cut:=G.deleted
  zero_iff:=G.zh3
  cut_zero:=G.deleted_zero
  z3u:=G.z3u
  cut_leaf:=G.deleted_leaf
  leaf_two:=G.z41
  cut_two_no_leaf:=G.zah hs
def z3r {W:Type} [Fintype W] [DecidableEq W]
    (H:z1I W) (hGs:∀ u v,G.weight u v ≤ 1) (hHs:∀ u v,H.weight u v ≤ 1)
    (hn:Fintype.card V = Fintype.card W)
    (he:(∑ v,(G.degree v:ℤ)) = ∑ w,(H.degree w:ℤ))
    (hGH:∀ v,∃ w,G.degree v = H.degree w ∧ G.deleted v = H.deleted w)
    (hHG:∀ w,∃ v,H.degree w = G.degree v ∧ H.deleted w = G.deleted v):
    G.counts = H.counts:=by
  apply z3L (G.zi5 hGs) (H.zi5 hHs)
  · change G.counts 0 + G.counts 1 + G.counts 2 + G.counts 3 = 
      H.counts 0 + H.counts 1 + H.counts 2 + H.counts 3
    rw [G.zgz,H.zgz,hn]
  · change G.counts 1 + 2 * G.counts 2 + 3 * G.counts 3 = 
      H.counts 1 + 2 * H.counts 2 + 3 * H.counts 3
    rw [G.ziG,H.ziG,he]
  · exact hGH
  · exact hHG
end z1I
end z2M
namespace z2M
open scoped BigOperators
variable {V:Type} [Fintype V] [DecidableEq V]
noncomputable def zgt (G:SimpleGraph V) [DecidableRel G.Adj]
    (hb:∀ v,G.degree v ≤ 3):z1I V where
  weight u v:=if G.Adj u v then 1 else 0
  symm:=by intro u v; by_cases h:G.Adj u v <;> simp [h,G.adj_comm]
  self_zero:=by intro v; simp
  bound:=by
    intro v
    simpa [SimpleGraph.degree,SimpleGraph.neighborFinset_eq_filter] using hb v
def z4Y (G:SimpleGraph V) [DecidableRel G.Adj]
    (hb:∀ v,G.degree v ≤ 3) (v:V):(zgt G hb).degree v = G.degree v:=by
  classical
  simp [z1I.degree,zgt,SimpleGraph.degree,SimpleGraph.neighborFinset_eq_filter]
def zgI (G:SimpleGraph V) [DecidableRel G.Adj]
    (hb:∀ v,G.degree v ≤ 3) (i:Fin 4):
    (zgt G hb).counts i = (Fintype.card {v:V // G.degree v = i.val}:ℤ):=by
  classical
  simp [z1I.counts,z4Y,Fintype.card_subtype]
def z1p (G:SimpleGraph V) (v:V):SimpleGraph {u:V // u ≠ v}:=
  G.comap Subtype.val
instance (G:SimpleGraph V) [DecidableRel G.Adj] (v:V):DecidableRel (z1p G v).Adj:=by
  dsimp [z1p]
  infer_instance
def ziD (G:SimpleGraph V) [DecidableRel G.Adj] (v:V) (u:{u:V // u ≠ v}):
    (z1p G v).degree u = G.degree u.val - if G.Adj v u.val then 1 else 0:=by
  classical
  have hrow:(z1p G v).degree u = 
      ∑ w:{w:V // w ≠ v},if G.Adj u.val w.val then 1 else 0:=by
    exact (congrArg Finset.card (SimpleGraph.neighborFinset_eq_filter
      (G:=z1p G v) (v:=u))).trans
      (Finset.sum_boole (fun w:{w:V // w ≠ v}=>G.Adj u.val w.val) Finset.univ).symm
  have hsum:=Finset.sum_erase_add (Finset.univ:Finset V)
    (fun w=>if G.Adj u.val w then (1:ℕ) else 0) (Finset.mem_univ v)
  have hfull:(∑ w:V,if G.Adj u.val w then (1:ℕ) else 0) = G.degree u.val:=by
    simp [z1p,SimpleGraph.degree,SimpleGraph.neighborFinset_eq_filter]
  have hsub:(∑ w ∈ Finset.univ.erase v,if G.Adj u.val w then (1:ℕ) else 0) = 
      ∑ w:{w:V // w ≠ v},if G.Adj u.val w.val then (1:ℕ) else 0:=
    Finset.sum_subtype (Finset.univ.erase v) (by intro w; simp)
      (fun w=>if G.Adj u.val w then (1:ℕ) else 0)
  rw [hsub,← hrow,hfull] at hsum
  have hsym:(if G.Adj u.val v then (1:ℕ) else 0) = if G.Adj v u.val then 1 else 0:=by simp only [G.adj_comm]
  omega
def zfv (G:SimpleGraph V) [DecidableRel G.Adj]
    (hb:∀ v,G.degree v ≤ 3) (v:V) (i:Fin 4):
    (zgt G hb).deleted v i = 
      (Fintype.card {u:{u:V // u ≠ v} // (z1p G v).degree u = i.val}:ℤ):=by
  classical
  have hc:(Fintype.card {u:{u:V // u ≠ v} // (z1p G v).degree u = i.val}:ℤ) = 
      ∑ u:{u:V // u ≠ v},if (z1p G v).degree u = i.val then (1:ℤ) else 0:=by
    simp [Fintype.card_subtype]
  rw [hc]
  unfold z1I.deleted
  rw [Finset.sum_subtype (Finset.univ.erase v) (fun u=>by simp:∀ u,u ∈ Finset.univ.erase v ↔ u ≠ v)]
  apply Finset.sum_congr rfl
  intro u _
  rw [ziD G v u]
  exact congrArg₂ (fun d w:ℕ=>if d-w = i.val then (1:ℤ) else 0)
    (z4Y G hb u.val) rfl
end z2M
namespace OMA.S_arxiv_1806_09209.z03
open z2M
open scoped BigOperators
noncomputable def vectorD (x:D):Profile:=fun i=>(z1y i.val x:ℤ)
noncomputable def z0W (G:FinDigraph) (hb:maxD (classOf G) ≤ 3):
    z1I (Fin (G.1+1)):=by
  classical
  exact zgt (support G.2) (fun v=>((support G.2).degree_le_maxDegree v).trans hb)
def z3J (G:FinDigraph) (hb:maxD (classOf G) ≤ 3) (v:Fin (G.1+1)):
    (z0W G hb).degree v = z1Y G.2 v:=by
  classical
  unfold z0W z1Y
  exact z4Y _ _ v
def z5B (G:FinDigraph) (hb:maxD (classOf G) ≤ 3):
    (z0W G hb).counts = vectorD (classOf G):=by
  classical
  funext i
  exact zgI _ _ i
def z5A (G:FinDigraph) (hb:maxD (classOf G) ≤ 3):
    ∀ u v,(z0W G hb).weight u v ≤ 1:=by
  classical
  intro u v
  dsimp [z0W,zgt]
  split_ifs <;> omega
def z75 (G:FinDigraph) (hb:maxD (classOf G) ≤ 3):
    (∑ v,((z0W G hb).degree v:ℤ)) = 2 * (edgesD (classOf G):ℤ):=by
  classical
  have h:=(support G.2).sum_degrees_eq_twice_card_edges
  have hi:=congrArg (fun n:ℕ=>(n:ℤ)) h
  simpa [z3J,z1Y,edgesD,z4x,Nat.cast_sum] using hi
def z7Y {V W:Type} [Fintype V] [Fintype W]
    (G:SimpleGraph V) (H:SimpleGraph W) [DecidableRel G.Adj] [DecidableRel H.Adj]
    (f:G ≃g H) (d:ℕ):Fintype.card {v:V // G.degree v = d} = 
      Fintype.card {w:W // H.degree w = d}:=by
  classical
  apply Fintype.card_congr
  exact f.toEquiv.subtypeEquiv (fun v=>Iff.of_eq (congrArg (fun n:ℕ=>n = d) (f.degree_eq v).symm))
noncomputable def zfk (G:FinDigraph) (v:Fin (G.1+1)) (hn:1 ≤ G.1):
    support (induced G (Finset.univ.erase v) (G.1-1) (by simp; omega)).2 ≃g
      z1p (support G.2) v:=by
  classical
  let hs:((Finset.univ.erase v:Finset (Fin (G.1+1))):Set (Fin (G.1+1))) = {v}ᶜ:=by
    ext u
    simp
  refine (z1X G (Finset.univ.erase v) (G.1-1) _).trans ?_
  exact {
    toEquiv:=Equiv.setCongr hs
    map_rel_iff':=by intro a b; rfl }
def z5g (G:FinDigraph) (hb:maxD (classOf G) ≤ 3)
    (v:Fin (G.1+1)) (hn:1 ≤ G.1):
    (z0W G hb).deleted v = vectorD (z0M G v hn):=by
  classical
  funext i
  have hcut:=zfv (support G.2)
    (fun w=>((support G.2).degree_le_maxDegree w).trans hb) v i
  have hiso:=z7Y _ _ (zfk G v hn) i.val
  exact hcut.trans (congrArg (fun n:ℕ=>(n:ℤ)) hiso.symm)
def z13 (x:D):∃ G:FinDigraph,classOf G = x:=by
  induction x using Quot.inductionOn with
  | h G=>exact ⟨G,rfl⟩
def z4h (φ:SubLE ≃r SubLE)
    (hf:∀ y,rank y ≤ 3 → φ y = y)
    (hm:∀ y,maxD y ≤ 3 → maxD (φ y) = maxD y)
    (he:∀ y,maxD y ≤ 3 → edgesD (φ y) = edgesD y)
    (x:D) (hx:maxD x ≤ 3):vectorD (φ x) = vectorD x:=by
  classical
  generalize hr:rank x = n
  induction n using Nat.strong_induction_on generalizing x with
  | h n ih=>
    by_cases hs:rank x ≤ 3
    · rw [hf x hs]
    induction x using Quot.inductionOn with
    | h G=>
      change rank (classOf G) = n at hr
      change maxD (classOf G) ≤ 3 at hx
      obtain ⟨H,hH⟩:=z13 (φ (classOf G))
      have hsize:rank (classOf H) = rank (classOf G):=
        (congrArg rank hH).trans (z0k φ _)
      have hmax:maxD (classOf H) = maxD (classOf G):=
        (congrArg maxD hH).trans (hm _ hx)
      have hedge:edgesD (classOf H) = edgesD (classOf G):=
        (congrArg edgesD hH).trans (he _ hx)
      have hHb:maxD (classOf H) ≤ 3:=hmax.trans_le hx
      have hnG:1 ≤ G.1:=by change ¬ G.1+1 ≤ 3 at hs; omega
      have hnH:1 ≤ H.1:=by change H.1+1 = G.1+1 at hsize; omega
      have match_card (v:Fin (G.1+1)) (w:Fin (H.1+1))
          (hmap:φ (z0M G v hnG) = z0M H w hnH):
          (z0W G hx).degree v = (z0W H hHb).degree w ∧ 
            (z0W G hx).deleted v = (z0W H hHb).deleted w:=by
        let y:=z0M G v hnG
        have hy:SubLE y (classOf G):=z7U G v hnG
        have hyr:rank y+1 = rank (classOf G):=z6b G v hnG
        have hyb:maxD y ≤ 3:=(zgv hy).trans hx
        have hyl:rank y < n:=by omega
        have hip:=ih (rank y) hyl y hyb rfl
        have hie:=he y hyb
        have hge:edgesD y + z1Y G.2 v = edgesD (classOf G):=z56 G v hnG
        have hhe:=z56 H w hnH
        have heq:edgesD (z0M H w hnH) = edgesD y:=by
          exact (congrArg edgesD hmap.symm).trans hie
        constructor
        · rw [z3J,z3J]
          omega
        · rw [z5g G hx v hnG,z5g H hHb w hnH]
          exact hip.symm.trans (congrArg vectorD hmap)
      have hGH:∀ v,∃ w,(z0W G hx).degree v = (z0W H hHb).degree w ∧ 
          (z0W G hx).deleted v = (z0W H hHb).deleted w:=by
        intro v
        have hy:=z7U G v hnG
        have hyr:=z6b G v hnG
        have hsub:SubLE (φ (z0M G v hnG)) (classOf H):=by
          exact (congrArg (fun z=>SubLE (φ (z0M G v hnG)) z) hH).mpr (φ.map_rel_iff.mpr hy)
        have hrr:rank (φ (z0M G v hnG))+1 = rank (classOf H):=by
          rw [z0k,hsize]
          exact hyr
        obtain ⟨w,hw⟩:=z2L H hnH _ hsub hrr
        exact ⟨w,match_card v w hw⟩
      have hHG:∀ w,∃ v,(z0W H hHb).degree w = (z0W G hx).degree v ∧ 
          (z0W H hHb).deleted w = (z0W G hx).deleted v:=by
        intro w
        let z:=φ.symm (z0M H w hnH)
        have hz:SubLE z (classOf G):=by
          have hh:=φ.symm.map_rel_iff.mpr (z7U H w hnH)
          simpa [z,hH] using hh
        have hzr:rank z+1 = rank (classOf G):=by
          have hzrank:rank z = rank (z0M H w hnH):=z0k φ.symm _
          exact (congrArg (fun r:ℕ=>r+1) hzrank).trans ((z6b H w hnH).trans hsize)
        obtain ⟨v,hv⟩:=z2L G hnG z hz hzr
        have hmap:φ (z0M G v hnG) = z0M H w hnH:=by
          exact (congrArg φ hv.symm).trans (φ.apply_symm_apply _)
        obtain ⟨hd,hc⟩:=match_card v w hmap
        exact ⟨v,hd.symm,hc.symm⟩
      have hcard:Fintype.card (Fin (G.1+1)) = Fintype.card (Fin (H.1+1)):=by
        simpa only [Fintype.card_fin,z2z] using hsize.symm
      have hmass:(∑ v,((z0W G hx).degree v:ℤ)) = 
          ∑ w,((z0W H hHb).degree w:ℤ):=by
        rw [z75,z75,hedge]
      have hcounts:=(z0W G hx).z3r (z0W H hHb)
        (z5A G hx) (z5A H hHb) hcard hmass hGH hHG
      exact (congrArg vectorD hH).symm.trans ((z5B H hHb).symm.trans
        (hcounts.symm.trans (z5B G hx)))
end OMA.S_arxiv_1806_09209.z03
namespace OMA.S_arxiv_1806_09209.z03
def zf5 (φ:SubLE ≃r SubLE)
    (hf:∀ y,rank y ≤ 3 → φ y = y) (x:D) (hx:maxD x ≤ 3):
    edgesD (φ x) = edgesD x:=
  zcE φ hf (z3F φ hf) x hx
def zaj (φ:SubLE ≃r SubLE)
    (hf:∀ y,rank y ≤ 3 → φ y = y) (x:D) (hx:maxD x ≤ 3):
    vectorD (φ x) = vectorD x:=
  z4h φ hf (z3F φ hf) (zf5 φ hf) x hx
def z3V (φ:SubLE ≃r SubLE)
    (hf:∀ y,rank y ≤ 3 → φ y = y) (x:D) (hx:maxD x ≤ 3) (i:Fin 4):
    z1y i.val (φ x) = z1y i.val x:=
  Int.ofNat.inj (congrFun (zaj φ hf x hx) i)
end OMA.S_arxiv_1806_09209.z03
namespace OMA.S_arxiv_1806_09209
namespace z03
def zhH:FinDigraph:=⟨0,⟨fun _ _=>False⟩⟩
abbrev z3K:D:=classOf zhH
def zav (x:D):Prop:=¬ SubLE z3K x
def zcY (G:FinDigraph):
    SubLE z3K (classOf G) ↔ ∃ v:Fin (G.1+1),¬G.2.Adj v v:=by
  rw [z0v]
  constructor
  · rintro ⟨f,_,he⟩
    exact ⟨f 0,fun h=>(he 0 0).mpr h⟩
  · rintro ⟨v,hv⟩
    letI:Subsingleton (Fin (zhH.1+1)):=by
      change Subsingleton (Fin 1)
      infer_instance
    refine ⟨fun _=>v,fun _ _ _=>Subsingleton.elim _ _,?_⟩
    intro a b
    exact ⟨False.elim,fun h=>hv h⟩
def z82 (G:FinDigraph):zav (classOf G) ↔ ∀ v,G.2.Adj v v:=by
  classical
  simp only [zav,zcY,not_exists,not_not]
def zhB (φ:SubLE ≃r SubLE) (hf:φ z3K = z3K) (x:D):
    zav (φ x) ↔ zav x:=by
  have h:=φ.map_rel_iff (a:=z3K) (b:=x)
  rw [hf] at h
  exact not_congr h
def z81 {x y:D} (hx:zav x) (hy:SubLE x y):rank x ≤ loopsD y:=by
  classical
  obtain ⟨G,H,rfl,rfl,f,hf,he⟩:=hy
  have hall:=(z82 G).mp hx
  let g:Fin (G.1+1) → {v:Fin (H.1+1) // H.2.Adj v v}:=
    fun v=>⟨f v,(he v v).mp (hall v)⟩
  have hgi:Function.Injective g:=fun a b h=>hf (congrArg Subtype.val h)
  simpa [loopsD,z1g] using Fintype.card_le_of_injective g hgi
def loop_witness (x:D) (hx:0 < loopsD x):
    ∃ y:D,zav y ∧ SubLE y x ∧ rank y = loopsD x:=by
  classical
  induction x using Quot.inductionOn with
  | h G=>
    change 0 < loopsD (classOf G) at hx
    let s:Finset (Fin (G.1+1)):=Finset.univ.filter (fun v=>G.2.Adj v v)
    have hs:s.card = loopsD (classOf G):=by simp [s,loopsD,z1g,Fintype.card_subtype]
    have hcard:s.card = loopsD (classOf G)-1+1:=by omega
    let H:=induced G s (loopsD (classOf G)-1) hcard
    refine ⟨classOf H,(z82 H).mpr ?_,
      (z0v _ _).mpr (z3g G s _ hcard),?_⟩
    · intro v
      exact (Finset.mem_filter.mp ((s.equivFinOfCardEq hcard).symm v).property).2
    · change loopsD (classOf G)-1+1 = loopsD (classOf G)
      omega
def zaG (φ:SubLE ≃r SubLE) (hf:φ z3K = z3K) (x:D):
    loopsD x ≤ loopsD (φ x):=by
  by_cases hx:0 < loopsD x
  · obtain ⟨y,hyl,hy,hyr⟩:=loop_witness x hx
    have hyl':=(zhB φ hf y).mpr hyl
    have hb:=z81 hyl' (φ.map_rel_iff.mpr hy)
    rwa [z0k φ y,hyr] at hb
  · omega
def z7N (φ:SubLE ≃r SubLE) (hf:φ z3K = z3K) (x:D):
    loopsD (φ x) = loopsD x:=by
  have h₁:=zaG φ hf x
  have hfs:φ.symm z3K = z3K:=by
    apply φ.injective
    simpa [hf]
  have h₂:=zaG φ.symm hfs (φ x)
  have h₂':loopsD (φ x) ≤ loopsD x:=by simpa using h₂
  exact Nat.le_antisymm h₂' h₁
end z03
end OMA.S_arxiv_1806_09209
namespace z0d
variable {V W:Type} [Fintype V] [Fintype W]
noncomputable def z4d (G:Digraph V):ℕ:=by
  classical
  exact Fintype.card {p:V × V // G.Adj p.1 p.2}
def cone (G:Digraph V):Digraph (Option V) where
  Adj a b:=match a,b with
    | some u,some v=>G.Adj u v
    | _,_=>True
def count_le (G:Digraph V) (H:Digraph W) (e:V ≃ W)
    (hp:∀ u v,G.Adj u v → H.Adj (e u) (e v)):z4d G ≤ z4d H:=by
  classical
  let f:{p:V × V // G.Adj p.1 p.2} → {p:W × W // H.Adj p.1 p.2}:=
    fun p=>⟨(e p.val.1,e p.val.2),hp _ _ p.property⟩
  apply Fintype.card_le_of_injective f
  intro a b he
  apply Subtype.ext
  apply Prod.ext
  · apply e.injective
    exact congrArg (fun p=>p.val.1) he
  · apply e.injective
    exact congrArg (fun p=>p.val.2) he
def zf6 (G:Digraph V) (H:Digraph W) (e:V ≃ W)
    (hp:∀ u v,G.Adj u v → H.Adj (e u) (e v)) (hc:z4d G = z4d H):
    ∀ u v,G.Adj u v ↔ H.Adj (e u) (e v):=by
  classical
  let f:{p:V × V // G.Adj p.1 p.2} → {p:W × W // H.Adj p.1 p.2}:=
    fun p=>⟨(e p.val.1,e p.val.2),hp _ _ p.property⟩
  have hfi:Function.Injective f:=by
    intro a b he
    apply Subtype.ext
    apply Prod.ext
    · apply e.injective
      exact congrArg (fun p=>p.val.1) he
    · apply e.injective
      exact congrArg (fun p=>p.val.2) he
  have hsur:=((Fintype.bijective_iff_injective_and_card f).mpr ⟨hfi,hc⟩).surjective
  intro u v
  refine ⟨hp u v,?_⟩
  intro h
  obtain ⟨a,ha⟩:=hsur ⟨(e u,e v),h⟩
  have hau:a.val.1 = u:=e.injective (congrArg (fun p=>p.val.1) ha)
  have hav:a.val.2 = v:=e.injective (congrArg (fun p=>p.val.2) ha)
  simpa [hau,hav] using a.property
def count_iso (G:Digraph V) (H:Digraph W) (e:V ≃ W)
    (hp:∀ u v,G.Adj u v ↔ H.Adj (e u) (e v)):z4d G = z4d H:=by
  apply Nat.le_antisymm (count_le G H e (fun u v=>(hp u v).mp))
  apply count_le H G e.symm
  intro u v h
  simpa using (hp (e.symm u) (e.symm v)).mpr (by simpa using h)
def count_bound (G:Digraph V):z4d G ≤ Fintype.card V ^ 2:=by
  classical
  have h:=Fintype.card_subtype_le (fun p:V × V=>G.Adj p.1 p.2)
  simpa [z4d,pow_two] using h
def z4r (v:V) (a b:Option V)
    (ha:a ≠ some v) (hb:b ≠ some v) (h:a.getD v = b.getD v):a = b:=by
  cases a <;> cases b <;> simp_all
def cone_hom [Nonempty V] (G:Digraph V) (H:Digraph W)
    (hn:Fintype.card W = Fintype.card V) (f:W → Option V)
    (hf:Function.Injective f)
    (he:∀ u v,H.Adj u v ↔ (cone G).Adj (f u) (f v)):
    ∃ e:V ≃ W,∀ u v,G.Adj u v → H.Adj (e u) (e v):=by
  classical
  have hex:∃ x:Option V,∀ w,f w ≠ x:=by
    by_contra! hnots
    have hs:Function.Surjective f:=hnots
    have hcard:=Fintype.card_le_of_surjective f hs
    simp only [Fintype.card_option,hn] at hcard
    omega
  obtain ⟨x,hx⟩:=hex
  let v₀:V:=x.getD (Classical.arbitrary V)
  let g:W → V:=fun w=>(f w).getD v₀
  have hgi:Function.Injective g:=by
    intro a b hab
    apply hf
    cases x with
    | none=>
      have ha:=hx a
      have hb:=hx b
      cases hfa:f a <;> cases hfb:f b <;> simp_all [g]
    | some v=>
      apply z4r v (f a) (f b) (hx a) (hx b)
      simpa [g,v₀] using hab
  have hgb:Function.Bijective g:=
    (Fintype.bijective_iff_injective_and_card g).mpr ⟨hgi,hn⟩
  let e:W ≃ V:=Equiv.ofBijective g hgb
  have hp:∀ u v,G.Adj (e u) (e v) → H.Adj u v:=by
    intro u v h
    apply (he u v).mpr
    cases hfu:f u <;> cases hfv:f v <;> simpa [cone,e,g,hfu,hfv] using h
  refine ⟨e.symm,?_⟩
  intro u v h
  apply hp
  simpa using h
def z62 [Nonempty V] (G:Digraph V) (H:Digraph W)
    (hn:Fintype.card W = Fintype.card V) (f:W → Option V)
    (hf:Function.Injective f)
    (he:∀ u v,H.Adj u v ↔ (cone G).Adj (f u) (f v)):
    z4d G ≤ z4d H ∧ (z4d G = z4d H → 
      ∃ e:V ≃ W,∀ u v,G.Adj u v ↔ H.Adj (e u) (e v)):=by
  obtain ⟨e,hp⟩:=cone_hom G H hn f hf he
  exact ⟨count_le G H e hp,fun hc=>⟨e,zf6 G H e hp hc⟩⟩
def z6m {A:Type} (f:A → A) (hi:Function.Injective f)
    (rank mass bound:A → ℕ) (hr:∀ x,rank (f x) = rank x)
    (hb:∀ x,mass x ≤ bound x)
    (hbound:∀ x y,rank x = rank y → bound x = bound y)
    (hm:∀ x,mass x ≤ mass (f x))
    (he:∀ x,mass x = mass (f x) → f x = x):∀ x,f x = x:=by
  intro x
  by_contra hx
  have hn:∀ n,f (f^[n] x) ≠ f^[n] x:=by
    intro n
    induction n with
    | zero=>simpa using hx
    | succ n ih=>
      rw [Function.iterate_succ_apply']
      exact fun h=>ih (hi h)
  have hrr:∀ n,rank (f^[n] x) = rank x:=by
    intro n
    induction n with
    | zero=>rfl
    | succ n ih=>simpa only [Function.iterate_succ_apply',hr] using ih
  have hmass:∀ n,mass x + n ≤ mass (f^[n] x):=by
    intro n
    induction n with
    | zero=>simp
    | succ n ih=>
      have hle:=hm (f^[n] x)
      have hne:mass (f^[n] x) ≠ mass (f (f^[n] x)):=fun h=>hn n (he _ h)
      rw [Function.iterate_succ_apply']
      omega
  have hlo:=hmass (bound x + 1)
  have hhi:=hb (f^[bound x + 1] x)
  rw [hbound _ _ (hrr _)] at hhi
  omega
end z0d
namespace OMA.S_arxiv_1806_09209
namespace z03
noncomputable def mass:D → ℕ:=Quot.lift
  (fun G:FinDigraph=>z0d.z4d G.2) (by
    intro G H h
    obtain ⟨e,he⟩:=h
    exact z0d.count_iso G.2 H.2 e he)
@[simp] theorem mass_class (G:FinDigraph):mass (classOf G) = z0d.z4d G.2:=rfl
def mass_bound (x:D):mass x ≤ rank x ^ 2:=by
  induction x using Quot.inductionOn with
  | h G=>simpa using z0d.count_bound G.2
def coneFin (G:FinDigraph):FinDigraph:=
  ⟨G.1+1,⟨fun a b=>(z0d.cone G.2).Adj
    (finSuccEquiv' (0:Fin (G.1+2)) a) (finSuccEquiv' (0:Fin (G.1+2)) b)⟩⟩
def cone_iso {G H:FinDigraph} (h:IsIsoRel G H):IsIsoRel (coneFin G) (coneFin H):=by
  obtain ⟨e,he⟩:=h
  let eG:=finSuccEquiv' (0:Fin (G.1+2))
  let eH:=finSuccEquiv' (0:Fin (H.1+2))
  let eO:=Equiv.optionCongr e
  refine ⟨eG.trans (eO.trans eH.symm),?_⟩
  intro a b
  change (z0d.cone G.2).Adj (eG a) (eG b) ↔ 
    (z0d.cone H.2).Adj (eH (eH.symm (eO (eG a))))
      (eH (eH.symm (eO (eG b))))
  simp only [Equiv.apply_symm_apply]
  generalize eG a = u,eG b = v
  cases u <;> cases v <;> simp [z0d.cone,eO,he]
def z1h:D → D:=Quot.map coneFin (fun _ _ h=>cone_iso h)
@[simp] theorem coneClass_class (G:FinDigraph):z1h (classOf G) = classOf (coneFin G):=rfl
def zhJ (G:FinDigraph):SubLE (classOf G) (z1h (classOf G)):=by
  let e:=finSuccEquiv' (0:Fin (G.1+2))
  apply (z0v G (coneFin G)).mpr
  refine ⟨fun v=>e.symm (some v),?_,?_⟩
  · exact e.symm.injective.comp (Option.some_injective _)
  · intro a b
    change G.2.Adj a b ↔ (z0d.cone G.2).Adj
      (e (e.symm (some a))) (e (e.symm (some b)))
    simp [z0d.cone]
def sub_cone (x:D):SubLE x (z1h x):=by
  induction x using Quot.inductionOn with
  | h G=>exact zhJ G
def ziI {x y:D} (h:SubLE y (z1h x)) (hn:rank y = rank x):
    mass x ≤ mass y ∧ (mass x = mass y → x = y):=by
  induction x using Quot.inductionOn with
  | h G=>
    induction y using Quot.inductionOn with
    | h H=>
      obtain ⟨f,hf,he⟩:=(z0v H (coneFin G)).mp h
      let e:=finSuccEquiv' (0:Fin (G.1+2))
      have hcard:Fintype.card (Fin (H.1+1)) = Fintype.card (Fin (G.1+1)):=by
        simpa using hn
      have hh:=z0d.z62 G.2 H.2 hcard (e ∘ f)
        (e.injective.comp hf) he
      exact ⟨hh.1,fun hm=>(z0w G H).mpr (hh.2 hm)⟩
def zdA (φ:SubLE ≃r SubLE)
    (hc:∀ x,φ (z1h x) = z1h x):∀ x,φ x = x:=by
  have hd (x:D):mass x ≤ mass (φ x) ∧ (mass x = mass (φ x) → x = φ x):=by
    apply ziI
    · have h:=φ.map_rel_iff.mpr (sub_cone x)
      rwa [hc x] at h
    · exact z0k φ x
  exact z0d.z6m φ φ.injective rank mass
    (fun x=>rank x ^ 2) (z0k φ) mass_bound (fun _ _ h=>by rw [h])
    (fun x=>(hd x).1) (fun x h=>((hd x).2 h).symm)
end z03
end OMA.S_arxiv_1806_09209
namespace OMA.S_arxiv_1806_09209.z03
def zae (G:FinDigraph) (s:Finset (Fin (G.1+1))) (k:ℕ)
    (hs:s.card = k+1) (hc:z1y 0 (classOf (induced G s k hs)) = 1):
    ∃ u:s,((support G.2).induce (s:Set (Fin (G.1+1)))).IsIsolated u:=by
  classical
  let H:=induced G s k hs
  have hp:0 < Fintype.card {v:Fin (H.1+1) // (support H.2).degree v = 0}:=by
    change 0 < z1y 0 (classOf H)
    rw [hc]
    decide
  obtain ⟨v,hv⟩:=Classical.choice (Fintype.card_pos_iff.mp hp)
  let e:=z1X G s k hs
  refine ⟨e v,?_⟩
  apply SimpleGraph.IsIsolated.of_degree_eq_zero
  exact (e.degree_eq v).trans hv
end OMA.S_arxiv_1806_09209.z03
namespace z0d
variable {U V W:Type}
def z1D (G:Digraph V) (H:Digraph W):Digraph (V ⊕ W) where
  Adj a b:=match a,b with
    | Sum.inl u,Sum.inl v=>G.Adj u v
    | Sum.inr u,Sum.inr v=>H.Adj u v
    | _,_=>False
end z0d
namespace OMA.S_arxiv_1806_09209.z03
end OMA.S_arxiv_1806_09209.z03
namespace z0d
variable {V W:Type} [Fintype V] [Fintype W] [DecidableEq W]
end z0d
namespace OMA.S_arxiv_1806_09209.z03
def z5L (G:FinDigraph) (h:z1y 0 (classOf G) = 0):
    ∀ v,¬(support G.2).IsIsolated v:=by
  classical
  intro v hv
  have hp:0 < Fintype.card {v:Fin (G.1+1) // (support G.2).degree v = 0}:=
    Fintype.card_pos_iff.mpr ⟨⟨v,hv.degree_eq_zero⟩⟩
  change 0 < z1y 0 (classOf G) at hp
  omega
end OMA.S_arxiv_1806_09209.z03
namespace OMA.S_arxiv_1806_09209.z03
end OMA.S_arxiv_1806_09209.z03
namespace OMA.S_arxiv_1806_09209.z03
def z42 (φ:SubLE ≃r SubLE)
    (hf:∀ x,rank x ≤ 3 → φ x = x):∀ x,rank x ≤ 3 → φ.symm x = x:=by
  intro x hx
  apply φ.injective
  simp only [RelIso.apply_symm_apply,hf x hx]
def z6K (φ:SubLE ≃r SubLE)
    (hf:∀ x,rank x ≤ 3 → φ x = x) (G H:FinDigraph)
    (hφ:φ (classOf G) = classOf H) {n:ℕ} (hn:n ≤ 3) (hnp:0 < n)
    (f:Fin n → Fin (G.1+1)):
    ∃ g:Fin n → Fin (H.1+1),
      (∀ i j,g i = g j ↔ f i = f j) ∧ 
      (∀ i j,H.2.Adj (g i) (g j) ↔ G.2.Adj (f i) (f j)):=by
  classical
  let s:=Finset.univ.image f
  have hspos:0 < s.card:=by
    apply Finset.card_pos.mpr
    exact ⟨f ⟨0,hnp⟩,Finset.mem_image.mpr ⟨⟨0,hnp⟩,Finset.mem_univ _,rfl⟩⟩
  have hsle:s.card ≤ n:=by
    exact (Finset.card_image_le).trans (by simp)
  let k:=s.card-1
  have hs:s.card = k+1:=by dsimp [k]; omega
  let K:=induced G s k hs
  have hkr:rank (classOf K) ≤ 3:=by
    change k+1 ≤ 3
    omega
  have hsub:SubLE (classOf K) (classOf G):=(z0v _ _).mpr (z3g G s k hs)
  have hsub':=φ.map_rel_iff.mpr hsub
  rw [hf _ hkr,hφ] at hsub'
  obtain ⟨a,hai,ha⟩:=(z0v K H).mp hsub'
  let e:=s.equivFinOfCardEq hs
  let f':Fin n → s:=fun i=>⟨f i,Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩⟩
  refine ⟨fun i=>a (e (f' i)),?_,?_⟩
  · intro i j
    constructor
    · intro h
      exact congrArg Subtype.val (e.injective (hai h))
    · intro h
      exact congrArg (fun z:s=>a (e z)) (Subtype.ext h)
  · intro i j
    have hh:=(ha (e (f' i)) (e (f' j))).symm
    simpa [K,induced,e,f'] using hh
def z1w {V:Type} (G:Digraph V) (n:ℕ)
    (P:(Fin n → Fin n → Prop) → (Fin n → Fin n → Prop) → Prop):Prop:=
  ∀ f:Fin n → V,P (fun i j=>f i = f j) (fun i j=>G.Adj (f i) (f j))
def z4t (φ:SubLE ≃r SubLE)
    (hf:∀ x,rank x ≤ 3 → φ x = x) (G H:FinDigraph)
    (hφ:φ (classOf G) = classOf H) {n:ℕ} (hn:n ≤ 3) (hnp:0 < n)
    (P:(Fin n → Fin n → Prop) → (Fin n → Fin n → Prop) → Prop):
    z1w H.2 n P ↔ z1w G.2 n P:=by
  have forward (ψ:SubLE ≃r SubLE) (hψ:∀ x,rank x ≤ 3 → ψ x = x)
      (A B:FinDigraph) (hab:ψ (classOf A) = classOf B)
      (h:z1w B.2 n P):z1w A.2 n P:=by
    intro f
    obtain ⟨g,he,ha⟩:=z6K ψ hψ A B hab hn hnp f
    have he':(fun i j=>g i = g j) = (fun i j=>f i = f j):=by
      funext i j
      exact propext (he i j)
    have ha':(fun i j=>B.2.Adj (g i) (g j)) = (fun i j=>A.2.Adj (f i) (f j)):=by
      funext i j
      exact propext (ha i j)
    simpa only [he',ha'] using h g
  exact ⟨forward φ hf G H hφ,forward φ.symm (z42 φ hf) H G (by simp [← hφ])⟩
def z4e {V:Type} (G:Digraph V):Prop:=
  ∀ u v,u ≠ v → (G.Adj u v ↔ ¬G.Adj v u)
def z0Z {V:Type} (G:Digraph V):Prop:=
  ∀ u v w,u ≠ v → v ≠ w → u ≠ w → G.Adj u v → G.Adj v w → G.Adj u w
def z5i {V:Type} (G:Digraph V):z4e G ↔ 
    z1w G 2 (fun E R=>¬E 0 1 → (R 0 1 ↔ ¬R 1 0)):=by
  constructor
  · intro h f; exact h _ _
  · intro h u v; exact h ![u,v]
def z5h {V:Type} (G:Digraph V):z0Z G ↔ 
    z1w G 3 (fun E R=>¬E 0 1 → ¬E 1 2 → ¬E 0 2 → R 0 1 → R 1 2 → R 0 2):=by
  constructor
  · intro h f; exact h _ _ _
  · intro h u v w; exact h ![u,v,w]
def zfi (φ:SubLE ≃r SubLE)
    (hf:∀ x,rank x ≤ 3 → φ x = x) (G H:FinDigraph)
    (hφ:φ (classOf G) = classOf H):z4e H.2 ↔ z4e G.2:=by
  rw [z5i,z5i]
  exact z4t φ hf G H hφ (by decide) (by decide) _
def zfh (φ:SubLE ≃r SubLE)
    (hf:∀ x,rank x ≤ 3 → φ x = x) (G H:FinDigraph)
    (hφ:φ (classOf G) = classOf H):z0Z H.2 ↔ z0Z G.2:=by
  rw [z5h,z5h]
  exact z4t φ hf G H hφ (by decide) (by decide) _
def forward {V:Type} (G:Digraph V) (u v:V):Prop:=u ≠ v ∧ G.Adj u v
def z5E {V:Type} (G:Digraph V)
    (ht:z4e G) (htr:z0Z G):IsStrictTotalOrder V (forward G) where
  irrefl:=by intro a h; exact h.1 rfl
  trans:=by
    intro a b c hab hbc
    have hac:a ≠ c:=by
      intro he
      subst c
      exact (ht a b hab.1).mp hab.2 hbc.2
    exact ⟨hac,htr a b c hab.1 hbc.1 hac hab.2 hbc.2⟩
  trichotomous:=by
    intro a b hab hba
    by_contra he
    apply hab
    refine ⟨he,(ht a b he).mpr ?_⟩
    intro h
    exact hba ⟨fun h=>he h.symm,h⟩
def z5v (G:FinDigraph)
    (ht:z4e G.2) (htr:z0Z G.2):
    ∃ e:Fin (G.1+1) ≃ Fin (G.1+1),
      ∀ u v,u ≠ v → (G.2.Adj (e u) (e v) ↔ u.val < v.val):=by
  classical
  rcases G with ⟨n,G⟩
  change ∃ e:Fin (n+1) ≃ Fin (n+1),∀ u v,u ≠ v → (G.Adj (e u) (e v) ↔ u.val < v.val)
  let L:Digraph (ULift (Fin (n+1))):=⟨fun u v=>G.Adj u.down v.down⟩
  have nd {u v:ULift (Fin (n+1))} (h:u ≠ v):u.down ≠ v.down:=by
    intro he
    apply h
    simpa using congrArg (ULift.up.{0,0}) he
  have htL:z4e L:=by
    intro u v huv
    exact ht u.down v.down (nd huv)
  have htrL:z0Z L:=by
    intro u v w huv hvw huw
    exact htr u.down v.down w.down (nd huv) (nd hvw) (nd huw)
  letI:=z5E L htL htrL
  letI:LinearOrder (ULift (Fin (n+1))):=linearOrderOfSTO (forward L)
  let e:=Fintype.orderIsoFinOfCardEq (ULift (Fin (n+1))) (by simp:Fintype.card (ULift (Fin (n+1))) = n+1)
  let f:Fin (n+1) ≃ Fin (n+1):=e.toEquiv.trans Equiv.ulift
  refine ⟨f,?_⟩
  intro u v hne
  have hh:=e.map_rel_iff (a:=u) (b:=v)
  change (e u = e v ∨ forward L (e u) (e v)) ↔ u.val ≤ v.val at hh
  change G.Adj (e u).down (e v).down ↔ u.val < v.val
  constructor
  · intro h
    have hle:=hh.mp (Or.inr ⟨e.toEquiv.injective.ne hne,h⟩)
    have hnv:u.val ≠ v.val:=fun h=>hne (Fin.ext h)
    omega
  · intro h
    rcases hh.mpr (Nat.le_of_lt h) with he | he
    · exact (hne (e.toEquiv.injective he)).elim
    · exact he.2
end OMA.S_arxiv_1806_09209.z03
namespace OMA.S_arxiv_1806_09209.z03
def z6G {V W:Type} (G:Digraph V) (H:Digraph W)
    (e:V ≃ W) (he:∀ u v,G.Adj u v ↔ H.Adj (e u) (e v))
    (n:ℕ) (P:(Fin n → Fin n → Prop) → (Fin n → Fin n → Prop) → Prop):
    z1w G n P ↔ z1w H n P:=by
  have pull {A B:Type} (K:Digraph A) (L:Digraph B) (f:A ≃ B)
      (hmap:∀ u v,K.Adj u v ↔ L.Adj (f u) (f v))
      (h:z1w L n P):z1w K n P:=by
    intro a
    have hE:(fun i j=>f (a i) = f (a j)) = (fun i j=>a i = a j):=by
      funext i j
      exact propext f.injective.eq_iff
    have hR:(fun i j=>L.Adj (f (a i)) (f (a j))) = (fun i j=>K.Adj (a i) (a j)):=by
      funext i j
      exact propext (hmap _ _).symm
    simpa only [Function.comp_apply,hE,hR] using h (f ∘ a)
  refine ⟨?_,pull G H e he⟩
  apply pull H G e.symm
  intro u v
  simpa using (he (e.symm u) (e.symm v)).symm
def z44 (n:ℕ)
    (P:(Fin n → Fin n → Prop) → (Fin n → Fin n → Prop) → Prop):D → Prop:=
  Quot.lift (fun G:FinDigraph=>z1w G.2 n P) (by
    rintro G H ⟨e,he⟩
    exact propext (z6G G.2 H.2 e he n P))
def z2p (φ:SubLE ≃r SubLE)
    (hf:∀ x,rank x ≤ 3 → φ x = x) (n:ℕ) (hn:n ≤ 3) (hnp:0 < n)
    (P:(Fin n → Fin n → Prop) → (Fin n → Fin n → Prop) → Prop) (x:D):
    z44 n P (φ x) ↔ z44 n P x:=by
  induction x using Quot.inductionOn with
  | h G=>
    induction hx:φ (classOf G) using Quot.inductionOn with
    | h H=>
      change z1w H.2 n P ↔ z1w G.2 n P
      exact z4t φ hf G H hx hn hnp P
def NoRecip {V:Type} (G:Digraph V):Prop:=
  ∀ u v,u ≠ v → ¬(G.Adj u v ∧ G.Adj v u)
def z3e:D → Prop:=z44 2 (fun E R=>¬E 0 1 → ¬(R 0 1 ∧ R 1 0))
def z6S (G:FinDigraph):z3e (classOf G) ↔ NoRecip G.2:=by
  constructor
  · intro h u v
    exact h ![u,v]
  · intro h f
    exact h _ _
def z59:D → Prop:=z44 2 (fun E R=>¬E 0 1 → R 0 1 ∨ R 1 0)
def z26 {V:Type} (G:Digraph V):Prop:=
  ∀ u v,u ≠ v → G.Adj u v ∨ G.Adj v u
def z64 (G:FinDigraph):z59 (classOf G) ↔ z26 G.2:=by
  constructor
  · intro h u v
    exact h ![u,v]
  · intro h f
    exact h _ _
def zaL:D → Prop:=z44 3 (fun E R=>
  ¬E 0 1 → ¬E 1 2 → ¬E 0 2 → (R 0 1 ∨ R 1 0) → (R 1 2 ∨ R 2 1) → R 0 2 ∨ R 2 0)
def z0L {V:Type} (G:Digraph V):Prop:=
  ∀ u v w,u ≠ v → v ≠ w → u ≠ w → 
    (G.Adj u v ∨ G.Adj v u) → (G.Adj v w ∨ G.Adj w v) → G.Adj u w ∨ G.Adj w u
def z72 (G:FinDigraph):zaL (classOf G) ↔ z0L G.2:=by
  constructor
  · intro h u v w
    exact h ![u,v,w]
  · intro h f
    exact h _ _ _
def z6R (φ:SubLE ≃r SubLE) (hf:∀ x,rank x ≤ 3 → φ x = x) (x:D):
    z3e (φ x) ↔ z3e x:=z2p φ hf 2 (by decide) (by decide) _ x
def zaK (φ:SubLE ≃r SubLE) (hf:∀ x,rank x ≤ 3 → φ x = x) (x:D):
    z59 (φ x) ↔ z59 x:=z2p φ hf 2 (by decide) (by decide) _ x
def z71 (φ:SubLE ≃r SubLE) (hf:∀ x,rank x ≤ 3 → φ x = x) (x:D):
    zaL (φ x) ↔ zaL x:=z2p φ hf 3 (by decide) (by decide) _ x
def z0I (x:D) (n:ℕ):Prop:=
  ∀ y,SubLE y x → z59 y → rank y ≤ n
def z2K (φ:SubLE ≃r SubLE) (hf:∀ x,rank x ≤ 3 → φ x = x)
    (x:D) (n:ℕ):z0I (φ x) n ↔ z0I x n:=by
  constructor
  · intro h y hy hc
    have hb:=h (φ y) (φ.map_rel_iff.mpr hy) ((zaK φ hf y).mpr hc)
    rwa [z0k φ y] at hb
  · intro h y hy hc
    have hy':SubLE (φ.symm y) x:=by simpa using φ.symm.map_rel_iff.mpr hy
    have hc':z59 (φ.symm y):=(zaK φ.symm (z42 φ hf) y).mpr hc
    have hb:=h (φ.symm y) hy' hc'
    rwa [z0k φ.symm y] at hb
end OMA.S_arxiv_1806_09209.z03
namespace OMA.S_arxiv_1806_09209.z03
def ExtBy (P:D → Prop) (marker ambient:D):Prop:=
  ∀ y,rank y = rank marker+1 → SubLE marker y → SubLE y ambient → P y
def zaO (P:D → Prop) (marker ambient:D) (k:ℕ):Prop:=
  rank ambient = rank marker+k ∧ SubLE marker ambient ∧ ExtBy P marker ambient
def z5e (P:D → Prop) (marker x:D):Prop:=
  ∀ k,k < rank x → ∀ ambient,zaO P marker ambient k → ¬SubLE x ambient
def extBy_image (φ:SubLE ≃r SubLE) (P:D → Prop)
    (hP:∀ x,P (φ x) ↔ P x) (marker ambient:D):
    ExtBy P (φ marker) (φ ambient) ↔ ExtBy P marker ambient:=by
  constructor
  · intro h y hyr hym hya
    apply (hP y).mp
    apply h (φ y)
    · rw [z0k φ y,z0k φ marker]; exact hyr
    · exact φ.map_rel_iff.mpr hym
    · exact φ.map_rel_iff.mpr hya
  · intro h y hyr hym hya
    have hyr':rank (φ.symm y) = rank marker+1:=by simpa only [z0k] using hyr
    have hym':SubLE marker (φ.symm y):=by simpa using φ.symm.map_rel_iff.mpr hym
    have hya':SubLE (φ.symm y) ambient:=by simpa using φ.symm.map_rel_iff.mpr hya
    have hh:=(hP (φ.symm y)).mpr (h _ hyr' hym' hya')
    simpa using hh
def z5X (φ:SubLE ≃r SubLE) (P:D → Prop)
    (hP:∀ x,P (φ x) ↔ P x) (marker ambient:D) (k:ℕ):
    zaO P (φ marker) (φ ambient) k ↔ zaO P marker ambient k:=by
  unfold zaO
  rw [z0k φ ambient,z0k φ marker,φ.map_rel_iff,extBy_image φ P hP]
def zgD (φ:SubLE ≃r SubLE) (P:D → Prop)
    (hP:∀ x,P (φ x) ↔ P x) (marker x:D):
    z5e P (φ marker) (φ x) ↔ z5e P marker x:=by
  constructor
  · intro h k hk ambient hfam hs
    apply h k (by rwa [z0k φ x]) (φ ambient)
      ((z5X φ P hP marker ambient k).mpr hfam)
    exact φ.map_rel_iff.mpr hs
  · intro h k hk ambient hfam hs
    have hfam':zaO P marker (φ.symm ambient) k:=by
      have hh:=(z5X φ P hP marker (φ.symm ambient) k).mp
      apply hh
      simpa using hfam
    have hs':SubLE x (φ.symm ambient):=by simpa using φ.symm.map_rel_iff.mpr hs
    exact h k (by rwa [z0k φ x] at hk) (φ.symm ambient) hfam' hs'
def ziB {P:D → Prop} {marker ambient z:D}
    (h:ExtBy P marker ambient) (hz:SubLE z ambient):ExtBy P marker z:=by
  intro y hyr hym hyz
  exact h y hyr hym (zay hyz hz)
def z7D {P:D → Prop} {marker x ambient:D}
    (hr:z5e P marker x) (hext:ExtBy P marker ambient)
    (hm:SubLE marker ambient) (hx:SubLE x ambient):rank marker+rank x ≤ rank ambient:=by
  by_contra h
  have hb:=sub_rank hm
  let k:=rank ambient-rank marker
  have hk:k < rank x:=by dsimp [k]; omega
  have hf:zaO P marker ambient k:=⟨by dsimp [k]; omega,hm,hext⟩
  exact hr k hk ambient hf hx
def z5Q (P:D → Prop) (hP:∀ y,P y → z1y 0 y = 1) (G:FinDigraph) (s:Finset (Fin (G.1+1)))
    (m:ℕ) (hs:s.card = m+1)
    (hm:∀ u ∈ s,∃ w ∈ s,u ≠ w ∧ (G.2.Adj u w ∨ G.2.Adj w u))
    (hf:ExtBy P (classOf (induced G s m hs)) (classOf G)):
    ∀ v,v ∉ s → ∀ u ∈ s,¬G.2.Adj v u ∧ ¬G.2.Adj u v:=by
  classical
  intro v hvs u hus
  let t:=insert v s
  have ht:t.card = (m+1)+1:=by simp [t,hvs,hs]
  have hy:=hf (classOf (induced G t (m+1) ht)) rfl
    ((z0v _ _).mpr (z2Y G t s (m+1) m ht hs (by simp [t])))
    ((z0v _ _).mpr (z3g G t (m+1) ht))
  obtain ⟨a,ha⟩:=zae G t (m+1) ht (hP _ hy)
  have hav:a.val = v:=by
    by_contra hav
    have has:a.val ∈ s:=(Finset.mem_insert.mp a.property).resolve_left hav
    obtain ⟨w,hws,haw,he⟩:=hm a.val has
    have hw:w ∈ t:=Finset.mem_insert_of_mem hws
    exact (ha ⟨w,hw⟩) ⟨haw,he⟩
  have hvu:v ≠ u:=by intro he; subst u; exact hvs hus
  have hu:u ∈ t:=Finset.mem_insert_of_mem hus
  have hna:a.val ≠ u:=by simpa only [hav] using hvu
  constructor
  · intro h
    have hdir:G.2.Adj a.val u ∨ G.2.Adj u a.val:=by simpa only [hav] using (Or.inl h:G.2.Adj v u ∨ G.2.Adj u v)
    exact (ha ⟨u,hu⟩) ⟨hna,hdir⟩
  · intro h
    have hdir:G.2.Adj a.val u ∨ G.2.Adj u a.val:=by simpa only [hav] using (Or.inr h:G.2.Adj v u ∨ G.2.Adj u v)
    exact (ha ⟨u,hu⟩) ⟨hna,hdir⟩
end OMA.S_arxiv_1806_09209.z03
namespace z0d
variable {V W:Type} [Fintype V] [Fintype W] [Nonempty V] [DecidableEq W]
def z63 (G:Digraph V) (H:Digraph W) (s:Finset W)
    (hn:∀ u ∈ s,∀ v ∈ s,u ≠ v → ¬(H.Adj u v ∧ H.Adj v u))
    (hc:∀ v,v ∉ s → ∀ w ∈ s,¬H.Adj v w)
    (f:Option V → W) (hf:Function.Injective f)
    (he:∀ a b,(cone G).Adj a b ↔ H.Adj (f a) (f b)):
    Fintype.card (Option V) ≤ Fintype.card W-s.card:=by
  classical
  have hnone:f none ∉ s:=by
    intro hh
    let v:V:=Classical.choice ‹Nonempty V›
    have ha:H.Adj (f none) (f (some v)):=(he _ _).mp trivial
    have hb:H.Adj (f (some v)) (f none):=(he _ _).mp trivial
    by_cases hv:f (some v) ∈ s
    · exact hn _ hh _ hv (hf.ne (by simp)) ⟨ha,hb⟩
    · exact hc _ hv _ hh hb
  have hout:∀ a,f a ∉ s:=by
    intro a ha
    have hrel:(cone G).Adj none a:=by cases a <;> trivial
    exact hc _ hnone _ ha ((he none a).mp hrel)
  let g:Option V → {w:W // w ∉ s}:=fun a=>⟨f a,hout a⟩
  have hgi:Function.Injective g:=fun a b h=>hf (congrArg Subtype.val h)
  have hb:=Fintype.card_le_of_injective g hgi
  simpa only [Fintype.card_subtype_compl,Fintype.card_coe] using hb
end z0d
namespace OMA.S_arxiv_1806_09209.z03
def zdl (G:FinDigraph) (s:Finset (Fin (G.1+1))) (m:ℕ)
    (hs:s.card = m+1) (hn:z3e (classOf (induced G s m hs))):
    ∀ u ∈ s,∀ v ∈ s,u ≠ v → ¬(G.2.Adj u v ∧ G.2.Adj v u):=by
  classical
  have hh:=(z6S (induced G s m hs)).mp hn
  let e:=s.equivFinOfCardEq hs
  intro u hu v hv huv
  have hne:e ⟨u,hu⟩ ≠ e ⟨v,hv⟩:=by
    intro h
    exact huv (congrArg Subtype.val (e.injective h))
  have hf:=hh (e ⟨u,hu⟩) (e ⟨v,hv⟩) hne
  simpa [induced,e] using hf
def z48 (G:FinDigraph) (s:Finset (Fin (G.1+1))) (m:ℕ)
    (hs:s.card = m+1) (hn:z1y 0 (classOf (induced G s m hs)) = 0):
    ∀ u ∈ s,∃ w ∈ s,u ≠ w ∧ (G.2.Adj u w ∨ G.2.Adj w u):=by
  classical
  let H:=induced G s m hs
  intro u hu
  let e:=z1X G s m hs
  let a:s:=⟨u,hu⟩
  have hna:¬ ((support G.2).induce (s:Set (Fin (G.1+1)))).IsIsolated a:=by
    intro h
    have hzero:=(e.symm.degree_eq a).trans h.degree_eq_zero
    have hiso:(support H.2).IsIsolated (e.symm a):=
      SimpleGraph.IsIsolated.of_degree_eq_zero (support H.2) (e.symm a) hzero
    exact z5L H hn _ hiso
  obtain ⟨b,hb⟩:∃ b:s,((support G.2).induce (s:Set (Fin (G.1+1)))).Adj a b:=by
    by_contra! h
    exact hna h
  exact ⟨b.val,b.property,hb.1,hb.2⟩
def ziH (P:D → Prop) (hP:∀ y,P y → z1y 0 y = 1)
    (marker x:D) (hn:z3e marker) (hni:z1y 0 marker = 0):
    z5e P marker (z1h x):=by
  classical
  intro k hk ambient hfamily hcone
  obtain ⟨hrank,hsub,hext⟩:=hfamily
  obtain ⟨R,H,hR,hH,fR,hfR,heR⟩:=hsub
  obtain ⟨s,hs,hiso⟩:=z2R fR hfR heR
  have hcopy:classOf (induced H s R.1 hs) = marker:=
    ((z0w _ _).mpr hiso).symm.trans hR
  have hn':z3e (classOf (induced H s R.1 hs)):=(congrArg z3e hcopy).mpr hn
  have hni':z1y 0 (classOf (induced H s R.1 hs)) = 0:=by rwa [hcopy]
  have hext':ExtBy P (classOf (induced H s R.1 hs)) (classOf H):=
    (congrArg₂ (ExtBy P) hcopy hH).mpr hext
  have hnonisol:=z48 H s R.1 hs hni'
  have hcross:=z5Q P hP H s R.1 hs hnonisol hext'
  obtain ⟨G,hG⟩:=z13 x
  have hcsub:IsSubstructure (coneFin G) H:=by
    apply (z0v _ _).mp
    exact (congrArg₂ SubLE (congrArg z1h hG) hH).mpr hcone
  obtain ⟨f,hf,he⟩:=hcsub
  let e:=finSuccEquiv' (0:Fin (G.1+2))
  let g:Option (Fin (G.1+1)) → Fin (H.1+1):=f ∘ e.symm
  have hgi:Function.Injective g:=hf.comp e.symm.injective
  have hge:∀ a b,(z0d.cone G.2).Adj a b ↔ H.2.Adj (g a) (g b):=by
    intro a b
    have hh:=he (e.symm a) (e.symm b)
    change (z0d.cone G.2).Adj (e (e.symm a)) (e (e.symm b)) ↔ H.2.Adj (g a) (g b) at hh
    simpa only [Equiv.apply_symm_apply] using hh
  have hb:=z0d.z63 G.2 H.2 s
    (zdl H s R.1 hs hn') (fun v hv u hu=>(hcross v hv u hu).1) g hgi hge
  have hb':G.1+2 ≤ H.1+1-s.card:=by simpa only [Fintype.card_option,Fintype.card_fin] using hb
  have hms:s.card = rank marker:=hs.trans (congrArg rank hR)
  have has:H.1+1 = rank ambient:=congrArg rank hH
  have hxs:G.1+2 = rank (z1h x):=congrArg rank (congrArg z1h hG)
  omega
end OMA.S_arxiv_1806_09209.z03

namespace z0b
def zfd {n k:ℕ} (f:PairIx n → Fin k) (u v:Fin n):
    weight f u v = weight f v u:=by
  rcases lt_trichotomy u v with h | h | h
  · simp [weight,h,not_lt_of_gt h]
  · subst v; rfl
  · simp [weight,h,not_lt_of_gt h]
def z0f {n:ℕ} (f:PairIx n → Fin 2):SimpleGraph (Fin n) where
  Adj u v:=weight f u v = 1
  symm:=⟨fun u v h=>by rwa [zfd f v u]⟩
  loopless:=⟨by intro v; simp [weight]⟩
instance weightGraphDecidable {n:ℕ} (f:PairIx n → Fin 2):DecidableRel (z0f f).Adj:=by
  intro u v
  change Decidable (weight f u v = 1)
  infer_instance
def z0R {n:ℕ} (G:SimpleGraph (Fin n)) (f:PairIx n → Fin 2)
    (h:z68 (z0D G) f):Nonempty (G ≃g z0f f):=by
  classical
  obtain ⟨e,he⟩:=h
  refine ⟨{toEquiv:=e,map_rel_iff':=?_}⟩
  intro u v
  change weight f (e u) (e v) = 1 ↔ G.Adj u v
  rw [← he,z3n]
  by_cases h:G.Adj u v <;> simp [h]
def zgo {n:ℕ} (G:SimpleGraph (Fin n)) [DecidableRel G.Adj]:
    z0K (z0D G) = ∑ u:Fin n,8^(G.degree u):=by
  classical
  simp only [z0K,z5Z]
def z4q (G:SimpleGraph (Fin 4)) [DecidableRel G.Adj]:
    ((∑ u:Fin 4,8^(G.degree u)) = 536 → Nonempty (G ≃g z0f (mask4 11))) ∧ 
    ((∑ u:Fin 4,8^(G.degree u)) = 1152 → Nonempty (G ≃g z0f (mask4 31))) ∧ 
    ((∑ u:Fin 4,8^(G.degree u)) = 256 → Nonempty (G ≃g z0f (mask4 45))) ∧ 
    ((∑ u:Fin 4,8^(G.degree u)) = 144 → Nonempty (G ≃g z0f (mask4 37))):=by
  classical
  have hh:=shape_four (z0D G)
  rw [zgo G] at hh
  exact ⟨fun h=>z0R G _ (hh.1 h),fun h=>z0R G _ (hh.2.1 h),
    fun h=>z0R G _ (hh.2.2.1 h),fun h=>z0R G _ (hh.2.2.2 h)⟩
def zfC (G:SimpleGraph (Fin 5)) [DecidableRel G.Adj]:
    ((∑ u:Fin 5,8^(G.degree u)) = 1104 → Nonempty (G ≃g z0f (mask5 143))) ∧ 
    ((∑ u:Fin 5,8^(G.degree u)) = 4352 → Nonempty (G ≃g z0f (mask5 591))):=by
  classical
  have hh:=zl3 (z0D G)
  rw [zgo G] at hh
  exact ⟨fun h=>z0R G _ (hh.1 h),fun h=>z0R G _ (hh.2 h)⟩
end z0b
namespace OMA.S_arxiv_1806_09209.z03
def z6N {V:Type} [Fintype V] (G:SimpleGraph V)
    [DecidableRel G.Adj] (hb:∀ v,G.degree v ≤ 3):
    (∑ v:V,8^(G.degree v)) = 
      ∑ d:Fin 4,Fintype.card {v:V // G.degree v = d.val}*8^d.val:=by
  classical
  let tag:V → Fin 4:=fun v=>⟨G.degree v,by have:=hb v; omega⟩
  have hh:=Fintype.sum_fiberwise' tag (fun d:Fin 4=>(8:ℕ)^d.val)
  have hc:∀ d:Fin 4,Fintype.card {v:V // tag v = d} = Fintype.card {v:V // G.degree v = d.val}:=by
    intro d
    apply Fintype.card_congr
    exact Equiv.subtypeEquivRight (fun v=>Fin.ext_iff)
  calc
    (∑ v:V,8^(G.degree v)) = 
        ∑ d:Fin 4,Fintype.card {v:V // tag v = d}*8^d.val:=by
      simpa only [tag,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.cast_id] using hh.symm
    _ = ∑ d:Fin 4,Fintype.card {v:V // G.degree v = d.val}*8^d.val:=by
      apply Finset.sum_congr rfl
      intro d hd
      rw [hc d]
noncomputable def zl5 (x:D):ℕ:=∑ d:Fin 4,z1y d.val x*8^d.val
noncomputable def rowRaw (G:FinDigraph):ℕ:=by
  classical
  exact ∑ v:Fin (G.1+1),8^((support G.2).degree v)
def z2m (G:FinDigraph) (hb:maxD (classOf G) ≤ 3):
    zl5 (classOf G) = rowRaw G:=by
  classical
  exact (z6N (support G.2)
    (fun v=>((support G.2).degree_le_maxDegree v).trans hb)).symm
def zhM (φ:SubLE ≃r SubLE) (hf:∀ x,rank x ≤ 3 → φ x = x)
    (x:D) (hx:maxD x ≤ 3):zl5 (φ x) = zl5 x:=by
  apply Finset.sum_congr rfl
  intro d hd
  rw [z3V φ hf x hx d]
def z1K (m c:ℕ) (x:D):Prop:=rank x = m ∧ maxD x ≤ 3 ∧ zl5 x = c
def z61 (φ:SubLE ≃r SubLE) (hf:∀ x,rank x ≤ 3 → φ x = x)
    (m c:ℕ) (x:D) (h:z1K m c x):z1K m c (φ x):=by
  refine ⟨?_,(ziF φ hf x).mpr h.2.1,?_⟩
  · rw [z0k]; exact h.1
  · rw [zhM φ hf x h.2.1]; exact h.2.2
def zge (φ:SubLE ≃r SubLE) (hf:∀ x,rank x ≤ 3 → φ x = x)
    (m c:ℕ) (x:D):z1K m c (φ x) ↔ z1K m c x:=by
  constructor
  · intro h
    simpa only [RelIso.symm_apply_apply] using z61 φ.symm (z42 φ hf) m c (φ x) h
  · exact z61 φ hf m c x
def z5f (m c:ℕ) (x:D):Prop:=∃ y,SubLE y x ∧ z1K m c y
def z4N (φ:SubLE ≃r SubLE) (hf:∀ x,rank x ≤ 3 → φ x = x)
    (m c:ℕ) (x:D):z5f m c (φ x) ↔ z5f m c x:=by
  constructor
  · rintro ⟨y,hy,hs⟩
    refine ⟨φ.symm y,?_,?_⟩
    · simpa using φ.symm.map_rel_iff.mpr hy
    · exact (zge φ hf m c (φ.symm y)).mp (by simpa using hs)
  · rintro ⟨y,hy,hs⟩
    exact ⟨φ y,φ.map_rel_iff.mpr hy,z61 φ hf m c y hs⟩
end OMA.S_arxiv_1806_09209.z03
namespace z09
variable {V:Type} (G:SimpleGraph V)
def diamond:SimpleGraph (Fin 4) where
  Adj i j:=i ≠ j ∧ ¬((i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2))
  symm:=⟨by
    intro i j h
    refine ⟨h.1.symm,?_⟩
    intro hh
    rcases hh with ⟨hj,hi⟩ | ⟨hj,hi⟩
    · exact h.2 (Or.inr ⟨hi,hj⟩)
    · exact h.2 (Or.inl ⟨hi,hj⟩)⟩
  loopless:=⟨by intro i h; exact h.1 rfl⟩
def z2k:Prop:=¬∃ f:Fin 4 → V,Function.Injective f ∧ 
  ∀ i j,diamond.Adj i j ↔ G.Adj (f i) (f j)
def z6p (a b c d:V) (hab:a ≠ b) (hac:a ≠ c) (had:a ≠ d)
    (hbc:b ≠ c) (hbd:b ≠ d) (hcd:c ≠ d):Function.Injective ![a,b,c,d]:=by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp_all
def z3W {m:ℕ} (f:Fin m → V) (hf:Function.Injective f)
    (hcl:∀ a b,a ≠ b → G.Adj (f a) (f b))
    (z:V) (hz:∀ a,z ≠ f a) (hmiss:∃ c,¬G.Adj z (f c)) (hD:z2k G):
    ∀ a b,G.Adj z (f a) → G.Adj z (f b) → a = b:=by
  intro a b ha hb
  by_contra hab
  obtain ⟨c,hc⟩:=hmiss
  have hac:a ≠ c:=by intro h; subst c; exact hc ha
  have hbc:b ≠ c:=by intro h; subst c; exact hc hb
  apply hD
  let t:Fin 4 → V:=![f a,f b,z,f c]
  refine ⟨t,z6p _ _ _ _ (hf.ne hab) (hz a).symm (hf.ne hac)
    (hz b).symm (hf.ne hbc) (hz c),?_⟩
  have h01:=hcl a b hab
  have h03:=hcl a c hac
  have h13:=hcl b c hbc
  have ha':=ha.symm
  have hb':=hb.symm
  have h01':=h01.symm
  have h03':=h03.symm
  have h13':=h13.symm
  have hc':¬G.Adj (f c) z:=fun h=>hc h.symm
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [t,diamond,ha,hb,hc,ha',hb',h01,h03,h13,h01',h03',h13',hc']
end z09
namespace z09
instance diamondDecidable:DecidableRel diamond.Adj:=by
  intro i j
  change Decidable (i ≠ j ∧ ¬((i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2)))
  infer_instance
def diamond_max:{w : Bool // (diamond.maxDegree = 3)}:=⟨true,by decide +kernel⟩
def diamond_row:{w : Bool // ((∑ i:Fin 4,8^(diamond.degree i)) = 1152)}:=⟨true,by decide +kernel⟩
end z09
namespace z0b
def zg3:z0f (mask4 31) = z09.diamond:=by
  ext i j
  fin_cases i <;> fin_cases j <;> decide +kernel
end z0b
namespace OMA.S_arxiv_1806_09209.z03
open z0b z09
def zl4 (G:FinDigraph) {W:Type} [Fintype W] (F:SimpleGraph W)
    [DecidableRel F.Adj] (e:support G.2 ≃g F):rowRaw G = ∑ w:W,8^(F.degree w):=by
  classical
  apply Fintype.sum_equiv e.toEquiv
  intro v
  exact congrArg (fun k:ℕ=>8^k) (e.degree_eq v).symm
def z6l (G:FinDigraph) (h:z1K 4 1152 (classOf G)):
    Nonempty (support G.2 ≃g diamond):=by
  classical
  rcases G with ⟨n,G⟩
  have hn:n = 3:=by have hh:=h.1; change n+1 = 4 at hh; omega
  subst n
  have hc:rowRaw (⟨3,G⟩:FinDigraph) = 1152:=
    (z2m _ h.2.1).symm.trans h.2.2
  change (∑ v:Fin 4,8^((support G).degree v)) = 1152 at hc
  have hi:=(z4q (support G)).2.1 hc
  simpa only [zg3] using hi
def z58 (G:FinDigraph) (e:support G.2 ≃g diamond):
    z1K 4 1152 (classOf G):=by
  classical
  have hc:=Fintype.card_congr e.toEquiv
  have hr:rank (classOf G) = 4:=by simpa only [Fintype.card_fin,z2z] using hc
  have hm:maxD (classOf G) = 3:=e.maxDegree_eq.trans (diamond_max.property)
  refine ⟨hr,by omega,?_⟩
  rw [z2m G (by omega),zl4 G diamond e,(diamond_row.property)]
def z2E (G:FinDigraph):
    z2k (support G.2) ↔ ¬z5f 4 1152 (classOf G):=by
  classical
  constructor
  · intro hND hHas
    obtain ⟨y,hy,hs⟩:=hHas
    obtain ⟨H,hH⟩:=z13 y
    have hsH:z1K 4 1152 (classOf H):=by rwa [hH]
    obtain ⟨e⟩:=z6l H hsH
    have hyH:SubLE (classOf H) (classOf G):=by rwa [hH]
    obtain ⟨f,hfi,he⟩:=(z0v H G).mp hyH
    have hsupp:∀ a b,(support H.2).Adj a b ↔ (support G.2).Adj (f a) (f b):=by
      intro a b
      change (a ≠ b ∧ _) ↔ (f a ≠ f b ∧ _)
      rw [hfi.ne_iff,← he,← he]
    apply hND
    refine ⟨fun i=>f (e.symm i),hfi.comp e.symm.injective,?_⟩
    intro i j
    exact (e.symm.map_adj_iff (v:=i) (w:=j)).symm.trans (hsupp _ _)
  · intro hNo hD
    obtain ⟨f,hfi,he⟩:=hD
    let H:FinDigraph:=⟨3,⟨fun i j=>G.2.Adj (f i) (f j)⟩⟩
    have hsub:SubLE (classOf H) (classOf G):=
      (z0v H G).mpr ⟨f,hfi,fun _ _=>Iff.rfl⟩
    have hiso:support H.2 ≃g diamond:={
      toEquiv:=Equiv.refl _
      map_rel_iff':=by
        intro i j
        change diamond.Adj i j ↔ (i ≠ j ∧ (G.2.Adj (f i) (f j) ∨ G.2.Adj (f j) (f i)))
        have hh:=he i j
        change diamond.Adj i j ↔ (f i ≠ f j ∧ _) at hh
        rwa [hfi.ne_iff] at hh }
    exact hNo ⟨classOf H,hsub,z58 H hiso⟩
def z7J (φ:SubLE ≃r SubLE) (hf:∀ x,rank x ≤ 3 → φ x = x)
    (G H:FinDigraph) (hH:classOf H = φ (classOf G)):
    z2k (support H.2) ↔ z2k (support G.2):=by
  rw [z2E,z2E,hH,z4N φ hf 4 1152]
end OMA.S_arxiv_1806_09209.z03
namespace OMA.S_arxiv_1806_09209.z03
def z6D (n:ℕ) (p:Fin (n+1) → Prop):FinDigraph:=
  ⟨n,⟨fun u v=>u.val < v.val ∨ u = v ∧ p u⟩⟩
abbrev z0t (n:ℕ) (i:Fin (n+1)):FinDigraph:=z6D n (fun u=>u = i)
@[simp] theorem chain_loop (n:ℕ) (p:Fin (n+1) → Prop) (u:Fin (n+1)):
    (z6D n p).2.Adj u u ↔ p u:=by simp [z6D]
def zgi (n:ℕ) (p:Fin (n+1) → Prop):z4e (z6D n p).2:=by
  intro u v hne
  change (u.val < v.val ∨ u = v ∧ p u) ↔ ¬(v.val < u.val ∨ v = u ∧ p v)
  constructor
  · rintro (h | ⟨h,_⟩)
    · rintro (h' | ⟨h',_⟩) <;> omega
    · exact (hne h).elim
  · intro h
    exact Or.inl (by have:=u.isLt; have:=v.isLt; omega)
def zgh (n:ℕ) (p:Fin (n+1) → Prop):
    z0Z (z6D n p).2:=by
  intro u v w huv hvw huw h₁ h₂
  have h₁':u.val < v.val:=h₁.resolve_right (fun h=>huv h.1)
  have h₂':v.val < w.val:=h₂.resolve_right (fun h=>hvw h.1)
  exact Or.inl (lt_trans h₁' h₂')
@[simp] theorem zaB (n:ℕ) (i:Fin (n+1)):loopsD (classOf (z0t n i)) = 1:=by
  classical
  let e:{v:Fin ((z0t n i).1+1) // (z0t n i).2.Adj v v} ≃ Fin 1:={
    toFun:=fun _=>0
    invFun:=fun _=>⟨i,Or.inr ⟨rfl,rfl⟩⟩
    left_inv:=by
      intro v
      apply Subtype.ext
      have hh:=v.property
      change v.val.val < v.val.val ∨ v.val = v.val ∧ v.val = i at hh
      exact ((hh.resolve_left (Nat.lt_irrefl _)).2).symm
    right_inv:=by intro v; exact Subsingleton.elim _ _ }
  simpa only [loopsD,z1g,Fintype.card_fin] using Fintype.card_congr e
def zft (G:FinDigraph) (ht:z4e G.2)
    (htr:z0Z G.2) (hl:loopsD (classOf G) = 1):
    ∃ i:Fin (G.1+1),IsIsoRel (z0t G.1 i) G:=by
  classical
  rcases G with ⟨n,G⟩
  change ∃ i:Fin (n+1),IsIsoRel (z0t n i) ⟨n,G⟩
  obtain ⟨e,he⟩:=z5v ⟨n,G⟩ ht htr
  change Fin (n+1) ≃ Fin (n+1) at e
  change ∀ u v:Fin (n+1),u ≠ v → (G.Adj (e u) (e v) ↔ u.val < v.val) at he
  have hc:Fintype.card {v:Fin (n+1) // G.Adj v v} = 1:=hl
  obtain ⟨v,hv⟩:=Fintype.card_eq_one_iff.mp hc
  let i:Fin (n+1):=e.symm v.val
  have hp:∀ u,G.Adj (e u) (e u) ↔ u = i:=by
    intro u
    constructor
    · intro h
      have hval:=congrArg Subtype.val (hv ⟨e u,h⟩)
      exact e.injective (hval.trans (e.apply_symm_apply v.val).symm)
    · rintro rfl
      simpa [i] using v.property
  refine ⟨i,?_⟩
  change ∃ e:Fin (n+1) ≃ Fin (n+1),∀ u w:Fin (n+1),
    (u.val < w.val ∨ u = w ∧ u = i) ↔ G.Adj (e u) (e w)
  refine ⟨e,?_⟩
  intro u w
  by_cases huw:u = w
  · subst w
    change (u.val < u.val ∨ u = u ∧ u = i) ↔ G.Adj (e u) (e u)
    simpa using (hp u).symm
  · change (u.val < w.val ∨ u = w ∧ u = i) ↔ G.Adj (e u) (e w)
    simpa only [huw,false_and,or_false] using (he u w huw).symm
def z18 {m n:ℕ} {p:Fin (m+1) → Prop} {q:Fin (n+1) → Prop}
    (f:Fin (m+1) → Fin (n+1)) (hfi:Function.Injective f)
    (hf:∀ u v,(z6D m p).2.Adj u v ↔ (z6D n q).2.Adj (f u) (f v)):
    StrictMono f:=by
  intro u v huv
  change u.val < v.val at huv
  change (f u).val < (f v).val
  have h:(z6D n q).2.Adj (f u) (f v):=(hf u v).mp (Or.inl huv)
  exact h.resolve_right (fun h=>(ne_of_lt huv) (congrArg Fin.val (hfi h.1)))
def z1l {m n:ℕ} (f:Fin m → Fin n) (hf:StrictMono f) (i:Fin m):
    i.val ≤ (f i).val:=by
  classical
  have hs:(Finset.Iio i).image f ⊆ Finset.Iio (f i):=by
    intro v hv
    obtain ⟨u,hu,rfl⟩:=Finset.mem_image.mp hv
    exact Finset.mem_Iio.mpr (hf (Finset.mem_Iio.mp hu))
  have hh:=Finset.card_le_card hs
  simpa only [Finset.card_image_of_injective _ hf.injective,Fin.card_Iio] using hh
def z1U {m n:ℕ} (f:Fin (m+1) → Fin (n+1))
    (hf:StrictMono f) (i:Fin (m+1)):m-i.val ≤ n-(f i).val:=by
  let g:Fin (m+1) → Fin (n+1):=fun u=>Fin.rev (f (Fin.rev u))
  have hg:StrictMono g:=by
    intro u v huv
    have hh:Fin.rev v < Fin.rev u:=by simpa using huv
    have hh':=hf hh
    change Fin.rev (f (Fin.rev u)) < Fin.rev (f (Fin.rev v))
    simpa using hh'
  have hh:=z1l g hg (Fin.rev i)
  simpa [g,Fin.val_rev] using hh
def z4l {m n:ℕ} (i:Fin (m+1)) (j:Fin (n+1)):
    IsSubstructure (z0t m i) (z0t n j) ↔ 
      i.val ≤ j.val ∧ m-i.val ≤ n-j.val:=by
  change (∃ f:Fin (m+1) → Fin (n+1),Function.Injective f ∧ 
    ∀ u v,(u.val < v.val ∨ u = v ∧ u = i) ↔ ((f u).val < (f v).val ∨ f u = f v ∧ f u = j)) ↔ _
  constructor
  · rintro ⟨f,hfi,hf⟩
    have hmono:=z18 (m:=m) (n:=n)
      (p:=fun u=>u = i) (q:=fun u=>u = j) f hfi hf
    have hloop:f i = j:=by
      have hh:=(hf i i).mp (Or.inr ⟨rfl,rfl⟩)
      simpa using hh
    exact ⟨by simpa [hloop] using z1l f hmono i,
      by simpa [hloop] using z1U f hmono i⟩
  · rintro ⟨hij,hends⟩
    let f:Fin (m+1) → Fin (n+1):=fun u=>⟨u.val+(j.val-i.val),by
      have hu:=u.isLt; have hi:=i.isLt; have hj:=j.isLt
      omega⟩
    have hfi:Function.Injective f:=by
      intro u v h
      apply Fin.ext
      have:=congrArg Fin.val h
      dsimp [f] at this
      omega
    refine ⟨f,hfi,?_⟩
    intro u v
    change (u.val < v.val ∨ u = v ∧ u = i) ↔ 
      ((f u).val < (f v).val ∨ f u = f v ∧ f u = j)
    have hlt:(f u).val < (f v).val ↔ u.val < v.val:=by change u.val+_ < v.val+_ ↔ u.val < v.val; omega
    have heq:f u = f v ↔ u = v:=hfi.eq_iff
    have hlo:f u = j ↔ u = i:=by
      constructor
      · intro h; apply Fin.ext
        have:=congrArg Fin.val h
        dsimp [f] at this
        omega
      · intro hu; apply Fin.ext
        have hval:=congrArg Fin.val hu
        change u.val+(j.val-i.val) = j.val
        omega
    rw [hlt,heq,hlo]
def z31 {n:ℕ} (i j:Fin (n+1)):
    IsIsoRel (z0t n i) (z0t n j) ↔ i = j:=by
  constructor
  · intro h
    obtain ⟨hij,hr⟩:=(z4l i j).mp (iso_sub h)
    apply Fin.ext
    have hi:=i.isLt; have hj:=j.isLt
    omega
  · rintro rfl
    exact iso_refl _
def z66 {n:ℕ} (hn:2 ≤ n) (i j:Fin (n+1))
    (h:∀ k:Fin n,(i.val = k.val ∨ i.val = k.val+1) ↔ (j.val = k.val ∨ j.val = k.val+1)):i = j:=by
  have no_lt (a b:Fin (n+1))
      (hab:∀ k:Fin n,(a.val = k.val ∨ a.val = k.val+1) ↔ (b.val = k.val ∨ b.val = k.val+1))
      (hlt:a.val < b.val):False:=by
    have han:a.val < n:=by have:=b.isLt; omega
    have hb:=(hab ⟨a.val,han⟩).mp (Or.inl rfl)
    change b.val = a.val ∨ b.val = a.val+1 at hb
    have hba:b.val = a.val+1:=by omega
    by_cases hap:0 < a.val
    · have hk:a.val-1 < n:=by omega
      have hh:b.val = a.val-1 ∨ b.val = a.val-1+1:=
        (hab ⟨a.val-1,hk⟩).mp (Or.inr (by change a.val = a.val-1+1; omega))
      omega
    · have hh:a.val = 1 ∨ a.val = 2:=
        (hab ⟨1,by omega⟩).mpr (Or.inl (by change b.val = 1; omega))
      omega
  apply Fin.ext
  have h₁:¬ (i.val < j.val):=no_lt i j h
  have h₂:¬ (j.val < i.val):=no_lt j i (fun k=>(h k).symm)
  omega
def z0u (x:D):∃ G:FinDigraph,classOf G = x:=by
  induction x using Quot.inductionOn with
  | h G=>exact ⟨G,rfl⟩
def z3c (φ:SubLE ≃r SubLE)
    (hf:∀ x,rank x ≤ 3 → φ x = x):
    ∀ n (i:Fin (n+1)),φ (classOf (z0t n i)) = classOf (z0t n i):=by
  intro N
  induction N using Nat.strong_induction_on with
  | h N ih=>
    intro i
    by_cases hsmall:N+1 ≤ 3
    · exact hf _ hsmall
    cases N with
    | zero=>omega
    | succ n=>
      obtain ⟨⟨m,H⟩,hH⟩:=z0u (φ (classOf (z0t (n+1) i)))
      have hm:m = n+1:=by
        have hh:=(congrArg rank hH).trans (z0k φ _)
        change m+1 = n+1+1 at hh
        omega
      subst m
      have ht:=(zfi φ hf (z0t (n+1) i) ⟨n+1,H⟩ hH.symm).mpr
        (zgi _ _)
      have htr:=(zfh φ hf (z0t (n+1) i) ⟨n+1,H⟩ hH.symm).mpr
        (zgh _ _)
      have hl:loopsD (classOf ⟨n+1,H⟩) = 1:=by
        rw [hH,z7N φ (hf z3K (by change 1 ≤ 3; decide)),zaB]
      obtain ⟨j,hj⟩:=zft ⟨n+1,H⟩ ht htr hl
      change Fin (n+1+1) at j
      have heq:φ (classOf (z0t (n+1) i)) = classOf (z0t (n+1) j):=
        hH.symm.trans ((z0w _ _).mpr hj).symm
      have hij:i = j:=by
        apply z66 (by omega)
        intro k
        have hh:=φ.map_rel_iff (a:=classOf (z0t n k)) (b:=classOf (z0t (n+1) i))
        rw [ih n (by omega) k,heq,z0v,z0v,z4l,z4l] at hh
        have hk:=k.isLt; have hi:=i.isLt; have hj:=j.isLt
        constructor
        · intro hi'
          have hki:k.val ≤ i.val ∧ n-k.val ≤ n+1-i.val:=by omega
          have hkj:=hh.mpr hki
          omega
        · intro hj'
          have hkj:k.val ≤ j.val ∧ n-k.val ≤ n+1-j.val:=by omega
          have hki:=hh.mp hkj
          omega
      subst j
      exact heq
end OMA.S_arxiv_1806_09209.z03
namespace OMA.S_arxiv_1806_09209.z03
section Packaging
variable {V W:Type} [Fintype V] [Fintype W] [Nonempty V] [Nonempty W]
noncomputable def z0j (V:Type) [Fintype V] [Nonempty V]:
    V ≃ Fin (Fintype.card V-1+1):=
  Fintype.equivFinOfCardEq (by have:=Fintype.card_pos (α:=V); omega)
noncomputable def z4D (G:Digraph V):FinDigraph:=
  ⟨Fintype.card V-1,⟨fun a b=>G.Adj ((z0j V).symm a) ((z0j V).symm b)⟩⟩
noncomputable def classOn (G:Digraph V):D:=classOf (z4D G)
@[simp] theorem z0E (G:Digraph V):rank (classOn G) = Fintype.card V:=by
  change Fintype.card V-1+1 = Fintype.card V
  have:=Fintype.card_pos (α:=V)
  omega
def z11 (G:Digraph V) (H:Digraph W) (e:V ≃ W)
    (he:∀ u v,G.Adj u v ↔ H.Adj (e u) (e v)):classOn G = classOn H:=by
  apply (z0w _ _).mpr
  let f:=(z0j V).symm.trans (e.trans (z0j W))
  refine ⟨f,?_⟩
  intro a b
  change G.Adj ((z0j V).symm a) ((z0j V).symm b) ↔ 
    H.Adj ((z0j W).symm (f a)) ((z0j W).symm (f b))
  simpa [f,Function.comp_def] using he ((z0j V).symm a) ((z0j V).symm b)
def z0x (G:Digraph V) (H:Digraph W) (f:V → W)
    (hf:Function.Injective f) (he:∀ u v,G.Adj u v ↔ H.Adj (f u) (f v)):
    SubLE (classOn G) (classOn H):=by
  apply (z0v _ _).mpr
  let g:=(z0j W) ∘ f ∘ (z0j V).symm
  refine ⟨g,(z0j W).injective.comp (hf.comp (z0j V).symm.injective),?_⟩
  intro a b
  change G.Adj ((z0j V).symm a) ((z0j V).symm b) ↔ 
    H.Adj ((z0j W).symm (g a)) ((z0j W).symm (g b))
  simpa [g,Function.comp_def] using he ((z0j V).symm a) ((z0j V).symm b)
def z0r (G:Digraph V) (H:Digraph W):
    SubLE (classOn G) (classOn H) ↔ 
      ∃ f:V → W,Function.Injective f ∧ ∀ u v,G.Adj u v ↔ H.Adj (f u) (f v):=by
  constructor
  · intro h
    obtain ⟨f,hf,he⟩:=(z0v _ _).mp h
    let g:=(z0j W).symm ∘ f ∘ (z0j V)
    refine ⟨g,(z0j W).symm.injective.comp (hf.comp (z0j V).injective),?_⟩
    intro u v
    have hh:=he (z0j V u) (z0j V v)
    change G.Adj u v ↔ H.Adj ((z0j W).symm (f (z0j V u))) ((z0j W).symm (f (z0j V v)))
    change G.Adj ((z0j V).symm (z0j V u)) ((z0j V).symm (z0j V v)) ↔ H.Adj ((z0j W).symm (f (z0j V u))) ((z0j W).symm (f (z0j V v))) at hh
    simpa only [Equiv.symm_apply_apply] using hh
  · rintro ⟨f,hf,he⟩
    exact z0x G H f hf he
def z20 (G:Digraph V) (n:ℕ)
    (P:(Fin n → Fin n → Prop) → (Fin n → Fin n → Prop) → Prop):
    z44 n P (classOn G) ↔ z1w G n P:=
  z6G (z4D G).2 G (z0j V).symm (fun _ _=>Iff.rfl) n P
def z2X (G:Digraph V):loopsD (classOn G) = z1g G:=
  zdq (z4D G).2 G (z0j V).symm (fun _ _=>Iff.rfl)
def z7E (G:Digraph V) (d:ℕ):z1y d (classOn G) = z43 G d:=
  z5j (z4D G).2 G (z0j V).symm (fun _ _=>Iff.rfl) d
end Packaging
def z0q (G:FinDigraph):classOn G.2 = classOf G:=by
  apply (z0w _ _).mpr
  exact ⟨(z0j (Fin (G.1+1))).symm,fun _ _=>Iff.rfl⟩
def z5q (G:FinDigraph) {N:ℕ} (hB:z0I (classOf G) N)
    (s:Finset (Fin (G.1+1)))
    (hc:∀ u ∈ s,∀ v ∈ s,u ≠ v → G.2.Adj u v ∨ G.2.Adj v u):s.card ≤ N:=by
  classical
  by_cases hz:s.card = 0
  · omega
  have hspos:0 < s.card:=by omega
  letI:Nonempty s:=Fintype.card_pos_iff.mp (by simpa using hspos)
  let K:Digraph s:=⟨fun u v=>G.2.Adj u.val v.val⟩
  have hsub:SubLE (classOn K) (classOf G):=by
    rw [← z0q G]
    exact z0x K G.2 Subtype.val Subtype.val_injective (fun _ _=>Iff.rfl)
  have hcomp:z59 (classOn K):=by
    change z44 2 (fun E R=>¬E 0 1 → R 0 1 ∨ R 1 0) (classOn K)
    apply (z20 K 2 (fun E R=>¬E 0 1 → R 0 1 ∨ R 1 0)).mpr
    intro f hne
    exact hc (f 0).val (f 0).property (f 1).val (f 1).property
      (fun h=>hne (Subtype.ext h))
  have hh:=hB _ hsub hcomp
  simpa only [z0E,Fintype.card_coe] using hh
def z2T (G:FinDigraph) {N:ℕ}
    (hcl:z0L G.2) (hB:z0I (classOf G) N)
    (s:Finset (Fin (G.1+1))) (hs:s.card = N)
    (hc:∀ u ∈ s,∀ v ∈ s,u ≠ v → G.2.Adj u v ∨ G.2.Adj v u):
    ∀ v,v ∉ s → ∀ u ∈ s,¬G.2.Adj v u ∧ ¬G.2.Adj u v:=by
  classical
  intro v hvs u hus
  have hnvu:v ≠ u:=fun h=>hvs (h ▸ hus)
  have no_edge:¬(G.2.Adj v u ∨ G.2.Adj u v):=by
    intro he
    have hall:∀ w ∈ s,G.2.Adj v w ∨ G.2.Adj w v:=by
      intro w hws
      by_cases huw:u = w
      · simpa [huw] using he
      · exact hcl v u w hnvu huw (fun h=>hvs (h ▸ hws)) he (hc u hus w hws huw)
    have hcomp:∀ a ∈ insert v s,∀ b ∈ insert v s,a ≠ b → G.2.Adj a b ∨ G.2.Adj b a:=by
      intro a ha b hb hab
      rcases Finset.mem_insert.mp ha with hav | has
      · subst a
        have hbs:=(Finset.mem_insert.mp hb).resolve_left (Ne.symm hab)
        exact hall b hbs
      · rcases Finset.mem_insert.mp hb with hbv | hbs
        · subst b
          exact (hall a has).symm
        · exact hc a has b hbs hab
    have hh:=z5q G hB (insert v s) hcomp
    rw [Finset.card_insert_of_notMem hvs,hs] at hh
    omega
  exact ⟨fun h=>no_edge (Or.inl h),fun h=>no_edge (Or.inr h)⟩
def z2y (G:FinDigraph) {N:ℕ}
    (hcl:z0L G.2) (hB:z0I (classOf G) N)
    (s t:Finset (Fin (G.1+1))) (hs:s.card = N) (ht:t.card = N)
    (hsc:∀ u ∈ s,∀ v ∈ s,u ≠ v → G.2.Adj u v ∨ G.2.Adj v u)
    (htc:∀ u ∈ t,∀ v ∈ t,u ≠ v → G.2.Adj u v ∨ G.2.Adj v u):
    Disjoint s t ∨ s = t:=by
  classical
  by_cases hd:Disjoint s t
  · exact Or.inl hd
  obtain ⟨u,hus,hut⟩:=Finset.not_disjoint_iff.mp hd
  have hsub:t ⊆ s:=by
    intro v hvt
    by_contra hvs
    have hneq:v ≠ u:=fun h=>hvs (h ▸ hus)
    have hno:=z2T G hcl hB s hs hsc v hvs u hus
    exact (htc v hvt u hut hneq).elim hno.1 hno.2
  have heq:t = s:=Finset.eq_of_subset_of_card_le hsub (by omega)
  exact Or.inr heq.symm
end OMA.S_arxiv_1806_09209.z03
namespace OMA.S_arxiv_1806_09209.z03
def zfE (A B C:FinDigraph)
    (f:Fin (A.1+1) → Fin (C.1+1)) (g:Fin (B.1+1) → Fin (C.1+1))
    (hf:Function.Injective f) (hg:Function.Injective g)
    (he:∀ a b,A.2.Adj a b ↔ C.2.Adj (f a) (f b))
    (he':∀ a b,B.2.Adj a b ↔ C.2.Adj (g a) (g b))
    (hinc:∀ a,∃ b,g b = f a):IsSubstructure A B:=by
  classical
  choose k hk using hinc
  refine ⟨k,?_,?_⟩
  · intro a b hab
    apply hf
    exact (hk a).symm.trans ((congrArg g hab).trans (hk b))
  · intro a b
    rw [he,he',hk,hk]
section Markers
variable {I:Type} [Fintype I] [Nonempty I]
def z0e (N:ℕ) (color:I → Fin (N+1)):Digraph (I × Fin (N+1)) where
  Adj a b:=a.1 = b.1 ∧ (a.2.val < b.2.val ∨ a.2 = b.2 ∧ a.2 = color a.1)
def z5R (N:ℕ) (color:I → Fin (N+1)) (hcolor:Function.Injective color)
    (G:FinDigraph) (hcl:z0L G.2) (hB:z0I (classOf G) (N+1))
    (hemb:∀ i:I,∃ f:Fin (N+1) → Fin (G.1+1),Function.Injective f ∧ 
      ∀ a b,(a.val < b.val ∨ a = b ∧ a = color i) ↔ G.2.Adj (f a) (f b)):
    ∃ g:I × Fin (N+1) → Fin (G.1+1),Function.Injective g ∧ 
      (∀ a b,(z0e N color).Adj a b ↔ G.2.Adj (g a) (g b)) ∧ 
      (∀ v,(∀ a,v ≠ g a) → ∀ a,¬G.2.Adj v (g a) ∧ ¬G.2.Adj (g a) v):=by
  classical
  choose f hfi he using hemb
  let s:I → Finset (Fin (G.1+1)):=fun i=>Finset.univ.image (f i)
  have hmem (i:I) (a:Fin (N+1)):f i a ∈ s i:=
    Finset.mem_image.mpr ⟨a,Finset.mem_univ _,rfl⟩
  have hs (i:I):(s i).card = N+1:=by
    simpa [s] using Finset.card_image_of_injective Finset.univ (hfi i)
  have hcomp (i:I):∀ u ∈ s i,∀ v ∈ s i,u ≠ v → G.2.Adj u v ∨ G.2.Adj v u:=by
    intro u hu v hv huv
    obtain ⟨a,_,rfl⟩:=Finset.mem_image.mp hu
    obtain ⟨b,_,rfl⟩:=Finset.mem_image.mp hv
    have hab:a.val ≠ b.val:=by intro h; exact huv (congrArg (f i) (Fin.ext h))
    rcases Nat.lt_or_gt_of_ne hab with hab | hba
    · exact Or.inl ((he i a b).mp (Or.inl hab))
    · exact Or.inr ((he i b a).mp (Or.inl hba))
  have hsat (i:I):=z2T G hcl hB (s i) (hs i) (hcomp i)
  have hdisj:∀ i j,i ≠ j → Disjoint (s i) (s j):=by
    intro i j hij
    rcases z2y G hcl hB (s i) (s j)
        (hs i) (hs j) (hcomp i) (hcomp j) with hd | hsame
    · exact hd
    · have hinc:∀ a:Fin (N+1),∃ b:Fin (N+1),f j b = f i a:=by
        intro a
        have hh:f i a ∈ s j:=by rw [← hsame]; exact hmem i a
        obtain ⟨b,_,hb⟩:=Finset.mem_image.mp hh
        exact ⟨b,hb⟩
      have hsub:=zfE (z0t N (color i)) (z0t N (color j)) G
        (f i) (f j) (hfi i) (hfi j) (he i) (he j) hinc
      have hc:color i = color j:=(z31 _ _).mp (z38 hsub rfl)
      exact (hij (hcolor hc)).elim
  have hcross:∀ i j,i ≠ j → ∀ a b,¬G.2.Adj (f i a) (f j b):=by
    intro i j hij a b
    have hout:f i a ∉ s j:=by
      intro h
      exact Finset.disjoint_left.mp (hdisj i j hij) (hmem i a) h
    exact (hsat j _ hout _ (hmem j b)).1
  let g:I × Fin (N+1) → Fin (G.1+1):=fun v=>f v.1 v.2
  have hgi:Function.Injective g:=by
    rintro ⟨i,a⟩ ⟨j,b⟩ h
    change f i a = f j b at h
    by_cases hij:i = j
    · subst j
      exact Prod.ext rfl (hfi i h)
    · have hh:f i a ∈ s j:=by rw [h]; exact hmem j b
      exact (Finset.disjoint_left.mp (hdisj i j hij) (hmem i a) hh).elim
  have hg:∀ a b,(z0e N color).Adj a b ↔ G.2.Adj (g a) (g b):=by
    rintro ⟨i,a⟩ ⟨j,b⟩
    by_cases hij:i = j
    · subst j
      change (i = i ∧ (a.val < b.val ∨ a = b ∧ a = color i)) ↔ G.2.Adj (f i a) (f i b)
      simpa only [true_and] using he i a b
    · change (i = j ∧ _) ↔ G.2.Adj (f i a) (f j b)
      simp only [hij,false_and,false_iff]
      exact hcross i j hij a b
  refine ⟨g,hgi,hg,?_⟩
  intro v hv ⟨i,a⟩
  apply hsat i v
  · intro h
    obtain ⟨b,_,hb⟩:=Finset.mem_image.mp h
    exact hv (i,b) hb.symm
  · exact hmem i a
def zku (N:ℕ) (color:I → Fin (N+1)) (hcolor:Function.Injective color)
    (G:FinDigraph) (hcl:z0L G.2) (hB:z0I (classOf G) (N+1))
    (hcard:G.1+1 = Fintype.card I*(N+1))
    (hemb:∀ i:I,∃ f:Fin (N+1) → Fin (G.1+1),Function.Injective f ∧ 
      ∀ a b,(a.val < b.val ∨ a = b ∧ a = color i) ↔ G.2.Adj (f a) (f b)):
    classOn (z0e N color) = classOf G:=by
  classical
  obtain ⟨g,hgi,hg,_⟩:=z5R N color hcolor G hcl hB hemb
  have hgc:Fintype.card (I × Fin (N+1)) = Fintype.card (Fin (G.1+1)):=by
    simp only [Fintype.card_prod,Fintype.card_fin]
    exact hcard.symm
  let e:=Equiv.ofBijective g ((Fintype.bijective_iff_injective_and_card g).mpr ⟨hgi,hgc⟩)
  exact (z11 (z0e N color) G.2 e hg).trans (z0q G)
end Markers
end OMA.S_arxiv_1806_09209.z03
namespace OMA.S_arxiv_1806_09209.z03
section ClassOnPredicates
variable {V:Type} [Fintype V] [Nonempty V]
def z2J (G:Digraph V):zaL (classOn G) ↔ z0L G:=by
  unfold zaL
  rw [z20]
  constructor
  · intro h u v w
    exact h ![u,v,w]
  · intro h f
    exact h _ _ _
def z2D (G:Digraph V):z3e (classOn G) ↔ NoRecip G:=by
  unfold z3e
  rw [z20]
  constructor
  · intro h u v
    exact h ![u,v]
  · intro h f
    exact h _ _
end ClassOnPredicates
section MarkerSource
variable {I:Type} [Fintype I] [Nonempty I]
def zaE (N:ℕ) (color:I → Fin (N+1)):
    z0L (z0e N color):=by
  rintro ⟨i,a⟩ ⟨j,b⟩ ⟨k,c⟩ hab hbc hac h₁ h₂
  have hij:i = j:=h₁.elim (fun h=>h.1) (fun h=>h.1.symm)
  have hjk:j = k:=h₂.elim (fun h=>h.1) (fun h=>h.1.symm)
  subst j
  subst k
  have hval:a.val ≠ c.val:=by
    intro h
    exact hac (Prod.ext rfl (Fin.ext h))
  rcases Nat.lt_or_gt_of_ne hval with h | h
  · exact Or.inl ⟨rfl,Or.inl h⟩
  · exact Or.inr ⟨rfl,Or.inl h⟩
def zi2 (N:ℕ) (color:I → Fin (N+1)):
    NoRecip (z0e N color):=by
  rintro ⟨i,a⟩ ⟨j,b⟩ hab ⟨h₁,h₂⟩
  have hij:i = j:=h₁.1
  subst j
  have hne:a ≠ b:=fun h=>hab (Prod.ext rfl h)
  have hlt:a.val < b.val:=h₁.2.resolve_right (fun h=>hne h.1)
  have hgt:b.val < a.val:=h₂.2.resolve_right (fun h=>hne h.1.symm)
  omega
def marker_sub (N:ℕ) (color:I → Fin (N+1)) (i:I):
    SubLE (classOf (z0t N (color i))) (classOn (z0e N color)):=by
  rw [← z0q (z0t N (color i))]
  apply z0x (z0t N (color i)).2 (z0e N color) (fun v=>(i,v))
  · intro a b h
    exact congrArg Prod.snd h
  · intro a b
    change (a.val < b.val ∨ a = b ∧ a = color i) ↔ (i = i ∧ (a.val < b.val ∨ a = b ∧ a = color i))
    exact ⟨fun h=>⟨rfl,h⟩,fun h=>h.2⟩
def z5n (N:ℕ) (color:I → Fin (N+1)):
    z0I (classOn (z0e N color)) (N+1):=by
  classical
  intro x hx hc
  obtain ⟨H,hH⟩:=z0u x
  have hs:SubLE (classOn H.2) (classOn (z0e N color)):=by
    rw [z0q,hH]
    exact hx
  obtain ⟨f,hf,he⟩:=(z0r H.2 (z0e N color)).mp hs
  have hcomplete:z26 H.2:=(z64 H).mp (by rwa [hH])
  let v0:Fin (H.1+1):=0
  have hconst:∀ u,(f u).1 = (f v0).1:=by
    intro u
    by_cases hu:u = v0
    · rw [hu]
    · rcases hcomplete u v0 hu with h | h
      · exact ((he u v0).mp h).1
      · exact ((he v0 u).mp h).1.symm
  let g:Fin (H.1+1) → Fin (N+1):=fun u=>(f u).2
  have hgi:Function.Injective g:=by
    intro u v h
    apply hf
    exact Prod.ext ((hconst u).trans (hconst v).symm) h
  have hh:=Fintype.card_le_of_injective g hgi
  have hh':H.1+1 ≤ N+1:=by simpa only [Fintype.card_fin] using hh
  have hh'':rank (classOf H) ≤ N+1:=hh'
  simpa only [hH] using hh''
def z6a (φ:SubLE ≃r SubLE) (hf:∀ x,rank x ≤ 3 → φ x = x)
    (N:ℕ) (color:I → Fin (N+1)) (hcolor:Function.Injective color):
    φ (classOn (z0e N color)) = classOn (z0e N color):=by
  classical
  let M:=classOn (z0e N color)
  obtain ⟨G,hG⟩:=z0u (φ M)
  have hcl:z0L G.2:=(z72 G).mp (by
    rw [hG]
    exact (z71 φ hf M).mpr ((z2J _).mpr (zaE N color)))
  have hB:z0I (classOf G) (N+1):=by
    rw [hG]
    exact (z2K φ hf M (N+1)).mpr (z5n N color)
  have hcard:G.1+1 = Fintype.card I*(N+1):=by
    have hh:=(congrArg rank hG).trans (z0k φ M)
    simpa only [M,z2z,z0E,Fintype.card_prod,Fintype.card_fin] using hh
  have hemb:∀ i:I,∃ f:Fin (N+1) → Fin (G.1+1),Function.Injective f ∧ 
      ∀ a b,(a.val < b.val ∨ a = b ∧ a = color i) ↔ G.2.Adj (f a) (f b):=by
    intro i
    have hs:=φ.map_rel_iff.mpr (marker_sub N color i)
    rw [z3c φ hf N (color i),← hG] at hs
    have hh:=(z0v _ _).mp hs
    change (∃ f:Fin (N+1) → Fin (G.1+1),Function.Injective f ∧ 
      ∀ a b,(a.val < b.val ∨ a = b ∧ a = color i) ↔ G.2.Adj (f a) (f b)) at hh
    exact hh
  have heq:=zku N color hcolor G hcl hB hcard hemb
  exact hG.symm.trans heq.symm
end MarkerSource
end OMA.S_arxiv_1806_09209.z03
namespace OMA.S_arxiv_1806_09209.z03
section OneExtra
variable {V W:Type} [Fintype V] [Fintype W] [Nonempty V] [Nonempty W]
def z0i (G:Digraph V) (b:Prop):Digraph (Option V) where
  Adj u v:=match u,v with
    | none,none=>b
    | some u,some v=>G.Adj u v
    | _,_=>False
def z1F (G:Digraph V) (H:Digraph W)
    (f:V → W) (hf:Function.Injective f)
    (he:∀ u v,G.Adj u v ↔ H.Adj (f u) (f v))
    (hc:Fintype.card W = Fintype.card V+1)
    (hx:∀ w,(∀ v,w ≠ f v) → ∀ v,¬H.Adj w (f v) ∧ ¬H.Adj (f v) w):
    ∃ b:Prop,classOn (z0i G b) = classOn H:=by
  classical
  letI:Nonempty W:=Nonempty.map f inferInstance
  obtain ⟨z,hz0,hzu⟩:=Fintype.existsUnique_notMem_image_of_injective_of_card_eq_add_one f hf hc
  have hz:∀ v,z ≠ f v:=by
    intro v h
    apply hz0
    exact Finset.mem_image.mpr ⟨v,Finset.mem_univ _,h.symm⟩
  let g:Option V → W:=fun a=>a.elim z f
  have hgi:Function.Injective g:=by
    intro a b h
    cases a with
    | none=>
      cases b with
      | none=>rfl
      | some b=>exact (hz b h).elim
    | some a=>
      cases b with
      | none=>exact (hz a h.symm).elim
      | some b=>exact congrArg some (hf h)
  have hgc:Fintype.card (Option V) = Fintype.card W:=by simpa using hc.symm
  let e:=Equiv.ofBijective g ((Fintype.bijective_iff_injective_and_card g).mpr ⟨hgi,hgc⟩)
  refine ⟨H.Adj z z,z11 _ _ e ?_⟩
  intro a b
  cases a with
  | none=>
    cases b with
    | none=>rfl
    | some b=>exact ⟨False.elim,fun h=>(hx z hz b).1 h⟩
  | some a=>
    cases b with
    | none=>exact ⟨False.elim,fun h=>(hx z hz a).2 h⟩
    | some b=>exact he a b
def z1H (G:Digraph V) (b:Prop) [Decidable b]:
    z1g (z0i G b) = z1g G+(if b then 1 else 0):=by
  classical
  unfold z1g
  rw [Fintype.card_subtype,Fintype.card_subtype]
  by_cases hb:b
  · have he:(Finset.univ.filter (fun v:Option V=>(z0i G b).Adj v v)) = 
        Finset.insertNone (Finset.univ.filter (fun v:V=>G.Adj v v)):=by
      ext v
      cases v <;> simp [z0i,hb]
    rw [he,Finset.card_insertNone]
    simp [hb]
  · have he:(Finset.univ.filter (fun v:Option V=>(z0i G b).Adj v v)) = 
        (Finset.univ.filter (fun v:V=>G.Adj v v)).map Function.Embedding.some:=by
      ext v
      cases v <;> simp [z0i,hb]
    rw [he,Finset.card_map]
    simp [hb]
end OneExtra
end OMA.S_arxiv_1806_09209.z03
namespace OMA.S_arxiv_1806_09209.z03
section AddIsolatedPredicates
variable {V:Type} [Fintype V] [Nonempty V]
def z4U (G:Digraph V) (b:Prop) (hcl:z0L G):
    z0L (z0i G b):=by
  rintro (_|u) (_|v) (_|w) huv hvw huw h₁ h₂ <;> simp_all [z0i]
  exact hcl u v w huv hvw huw h₁ h₂
def zhC (G:Digraph V) (b:Prop):
    SubLE (classOn G) (classOn (z0i G b)):=
  z0x G (z0i G b) some (Option.some_injective V) (fun _ _=>Iff.rfl)
def z67 (G:Digraph V) (b:Prop) (N:ℕ) (hN:1 ≤ N)
    (hB:z0I (classOn G) N):z0I (classOn (z0i G b)) N:=by
  classical
  intro x hx hc
  by_cases hr:rank x ≤ N
  · exact hr
  obtain ⟨H,hH⟩:=z0u x
  have hsize:2 ≤ H.1+1:=by have hh:=congrArg rank hH; simp only [z2z] at hh; omega
  have hs:SubLE (classOn H.2) (classOn (z0i G b)):=by rwa [z0q,hH]
  obtain ⟨f,hf,he⟩:=(z0r H.2 (z0i G b)).mp hs
  have hcomplete:z26 H.2:=(z64 H).mp (by rwa [hH])
  have hsome:∀ u,∃ v:V,f u = some v:=by
    intro u
    cases hfu:f u with
    | some v=>exact ⟨v,rfl⟩
    | none=>
      let v:Fin (H.1+1):=if u.val = 0 then ⟨1,by omega⟩ else ⟨0,by omega⟩
      have huv:u ≠ v:=by
        intro hh
        have hv:=congrArg Fin.val hh
        have hv0:v.val = (if u.val = 0 then (1:ℕ) else 0):=by
          by_cases hu:u.val = 0 <;> simp [v,hu]
        rw [hv0] at hv
        split_ifs at hv <;> omega
      have hfv:f v ≠ none:=fun h=>huv (hf (hfu.trans h.symm))
      rcases hcomplete u v huv with hh | hh
      · have hh':=(he u v).mp hh
        cases hfv':f v with
        | none=>exact (hfv hfv').elim
        | some w=>simpa only [hfu,hfv',z0i] using hh'
      · have hh':=(he v u).mp hh
        cases hfv':f v with
        | none=>exact (hfv hfv').elim
        | some w=>simpa only [hfu,hfv',z0i] using hh'
  choose g hg using hsome
  have hgi:Function.Injective g:=by
    intro u v h
    apply hf
    rw [hg u,hg v,h]
  have hge:∀ u v,H.2.Adj u v ↔ G.Adj (g u) (g v):=by
    intro u v
    have hh:=he u v
    simpa only [hg u,hg v,z0i] using hh
  have hsub:SubLE x (classOn G):=by
    rw [← hH,← z0q H]
    exact z0x H.2 G g hgi hge
  exact hB x hsub hc
end AddIsolatedPredicates
section MarkerExtra
variable {I:Type} [Fintype I] [Nonempty I]
def z3p (φ:SubLE ≃r SubLE) (hf:∀ x,rank x ≤ 3 → φ x = x)
    (N:ℕ) (color:I → Fin (N+1)) (hcolor:Function.Injective color) (b:Prop):
    φ (classOn (z0i (z0e N color) b)) = 
      classOn (z0i (z0e N color) b):=by
  classical
  let M:=z0e N color
  let S:=classOn (z0i M b)
  obtain ⟨G,hG⟩:=z0u (φ S)
  have hcl:z0L G.2:=(z72 G).mp (by
    rw [hG]
    exact (z71 φ hf S).mpr ((z2J _).mpr
      (z4U M b (zaE N color))))
  have hB:z0I (classOf G) (N+1):=by
    rw [hG]
    exact (z2K φ hf S (N+1)).mpr
      (z67 M b (N+1) (by omega) (z5n N color))
  have hcard:G.1+1 = Fintype.card (I × Fin (N+1))+1:=by
    have hh:=(congrArg rank hG).trans (z0k φ S)
    simpa only [S,z2z,z0E,Fintype.card_option] using hh
  have hemb:∀ i:I,∃ f:Fin (N+1) → Fin (G.1+1),Function.Injective f ∧ 
      ∀ a c,(a.val < c.val ∨ a = c ∧ a = color i) ↔ G.2.Adj (f a) (f c):=by
    intro i
    have hs:=φ.map_rel_iff.mpr (zay (marker_sub N color i) (zhC M b))
    rw [z3c φ hf N (color i),← hG] at hs
    exact (z0v _ _).mp hs
  obtain ⟨f,hfi,he,hx⟩:=z5R N color hcolor G hcl hB hemb
  obtain ⟨c,hc⟩:=z1F M G.2 f hfi he (by simpa using hcard) hx
  have hl:z1g (z0i M c) = z1g (z0i M b):=by
    have hh:=congrArg loopsD (hc.trans (z0q G))
    rw [z2X,hG,z7N φ (hf z3K (by decide)),z2X] at hh
    exact hh
  rw [z1H,z1H] at hl
  have hcb:(if c then 1 else 0:ℕ) = (if b then 1 else 0):=Nat.add_left_cancel hl
  have hp:c = b:=by
    apply propext
    by_cases hb:b <;> by_cases hc:c <;> simp_all only [hb,hc,ite_true,ite_false,zero_ne_one,one_ne_zero,iff_self]
  rw [hp] at hc
  exact hG.symm.trans (hc.trans (z0q G)).symm
end MarkerExtra
end OMA.S_arxiv_1806_09209.z03
namespace OMA.S_arxiv_1806_09209.z03
section MarkedGraph
variable {I:Type} [Fintype I] [Nonempty I]
def z0o (N:ℕ) (color:I → Fin (N+1)) (G:Digraph I):
    Digraph ((I × Fin (N+2)) ⊕ I) where
  Adj u v:=match u,v with
    | Sum.inl (i,a),Sum.inl (j,b)=>
      i = j ∧ (a.val < b.val ∨ a = b ∧ a = (color i).succ)
    | Sum.inl (i,a),Sum.inr j=>i = j ∧ a.val = 0
    | Sum.inr _,Sum.inl _=>False
    | Sum.inr i,Sum.inr j=>G.Adj i j
def zi3 (N:ℕ) (color:I → Fin (N+1)) (G:Digraph I):
    rank (classOn (z0o N color G)) = Fintype.card I*(N+3):=by
  rw [z0E,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin]
  ring
def z2d (N:ℕ):(I × Fin (N+1)) ⊕ I → (I × Fin (N+2)) ⊕ I
  | Sum.inl (i,a)=>Sum.inl (i,a.succ)
  | Sum.inr i=>Sum.inr i
def z3Z (N:ℕ):Function.Injective (z2d (I:=I) N):=by
  intro u v h
  cases u with
  | inl u=>
    rcases u with ⟨i,a⟩
    cases v with
    | inl v=>
      rcases v with ⟨j,b⟩
      have hh:=Sum.inl.inj h
      have hij:i = j:=congrArg Prod.fst hh
      have hab:a = b:=Fin.succ_inj.mp (congrArg Prod.snd hh)
      exact congrArg Sum.inl (Prod.ext hij hab)
    | inr v=>cases h
  | inr u=>
    cases v with
    | inl v=>cases h
    | inr v=>exact congrArg Sum.inr (Sum.inr.inj h)
def z4X (N:ℕ) (color:I → Fin (N+1)) (G:Digraph I):
    ∀ u v,(z0d.z1D (z0e N color) G).Adj u v ↔ 
      (z0o N color G).Adj (z2d N u) (z2d N v):=by
  intro u v
  cases u with
  | inl u=>
    rcases u with ⟨i,a⟩
    cases v with
    | inl v=>
      rcases v with ⟨j,b⟩
      change (i = j ∧ (a.val < b.val ∨ a = b ∧ a = color i)) ↔ 
        (i = j ∧ (a.succ.val < b.succ.val ∨ a.succ = b.succ ∧ a.succ = (color i).succ))
      simp only [Fin.val_succ,Fin.succ_inj,Nat.add_lt_add_iff_right]
    | inr v=>
      change False ↔ (i = v ∧ a.val+1 = 0)
      simp
  | inr u=>
    cases v with
    | inl v=>rfl
    | inr v=>rfl
def z4g (N:ℕ) (color:I → Fin (N+1)) (G:Digraph I):
    SubLE (classOn (z0d.z1D (z0e N color) G))
      (classOn (z0o N color G)):=
  z0x _ _ (z2d N) (z3Z N) (z4X N color G)
end MarkedGraph
end OMA.S_arxiv_1806_09209.z03
namespace OMA.S_arxiv_1806_09209.z03
section LeafGraphs
def z0g (N:ℕ) (color:Fin (N+1)) (b:Prop):Digraph (Option (Fin (N+1))) where
  Adj u v:=match u,v with
    | none,none=>b
    | some u,some v=>u.val < v.val ∨ u = v ∧ u = color
    | some u,none=>u.val = 0
    | none,some _=>False
def z74 {V:Type} (G:Digraph V):Prop:=∀ u v w,
  u ≠ v → v ≠ w → u ≠ w → G.Adj u v → G.Adj v w → 
  ¬G.Adj v u → ¬G.Adj w v → ¬G.Adj u w → ¬G.Adj w u → False
def z5t {V:Type} (G:Digraph V):Prop:=∀ u v w,
  u ≠ v → v ≠ w → u ≠ w → G.Adj u v → G.Adj w v → 
  ¬G.Adj v u → ¬G.Adj v w → ¬G.Adj u w → ¬G.Adj w u → False
def zi7 (N:ℕ) (color:Fin (N+1)) (b:Prop):z74 (z0g N color b):=by
  intro u v w huv hvw huw huvD hvwD hvu hwv huwD hwu
  cases u with
  | none=>
    cases v with
    | none=>exact huv rfl
    | some v=>exact huvD
  | some u=>
    cases v with
    | none=>
      cases w with
      | none=>exact hvw rfl
      | some w=>exact hvwD
    | some v=>
      have huv':u ≠ v:=fun h=>huv (congrArg some h)
      have huLt:u.val < v.val:=huvD.resolve_right (fun h=>huv' h.1)
      cases w with
      | none=>
        have hz:v.val = 0:=hvwD
        omega
      | some w=>
        have hvw':v ≠ w:=fun h=>hvw (congrArg some h)
        have hvLt:v.val < w.val:=hvwD.resolve_right (fun h=>hvw' h.1)
        exact huwD (Or.inl (huLt.trans hvLt))
def zds (N:ℕ) (color:Fin (N+1)) (b:Prop):z5t (z0g N color b):=by
  intro u v w huv hvw huw huvD hwvD hvu hvwD huwD hwu
  cases v with
  | none=>
    cases u with
    | none=>exact huv rfl
    | some u=>
      cases w with
      | none=>exact hvw rfl
      | some w=>
        have hu0:u.val = 0:=huvD
        have hw0:w.val = 0:=hwvD
        exact huw (congrArg some (Fin.ext (hu0.trans hw0.symm)))
  | some v=>
    cases u with
    | none=>exact huvD
    | some u=>
      cases w with
      | none=>exact hwvD
      | some w=>
        have hne:u.val ≠ w.val:=fun h=>huw (congrArg some (Fin.ext h))
        rcases Nat.lt_or_gt_of_ne hne with h | h
        · exact huwD (Or.inl h)
        · exact hwu (Or.inl h)
def zgw (N:ℕ) (color:Fin (N+1)) (b:Prop):NoRecip (z0g N color b):=by
  intro u v huv ⟨huvD,hvuD⟩
  cases u with
  | none=>
    cases v with
    | none=>exact huv rfl
    | some v=>exact huvD
  | some u=>
    cases v with
    | none=>exact hvuD
    | some v=>
      have hne:u ≠ v:=fun h=>huv (congrArg some h)
      have huLt:u.val < v.val:=huvD.resolve_right (fun h=>hne h.1)
      have hvLt:v.val < u.val:=hvuD.resolve_right (fun h=>hne h.1.symm)
      omega
def zgP (N:ℕ) (color:Fin (N+1)) (b:Prop) [Decidable b]:
    z1g (z0g N color b) = 1+(if b then 1 else 0):=by
  classical
  have hh:z1g (z0g N color b) = z1g (z0i (z0t N color).2 b):=by
    unfold z1g
    apply Fintype.card_congr
    exact Equiv.subtypeEquivRight (fun v=>by cases v <;> rfl)
  rw [hh,z1H]
  have hm:z1g (z0t N color).2 = 1:=zaB N color
  rw [hm]
end LeafGraphs
section MarkedLeaves
variable {I:Type} [Fintype I] [Nonempty I]
def zgN (N:ℕ) (color:I → Fin (N+1)) (G:Digraph I) (i:I):
    SubLE (classOn (z0g (N+1) (color i).succ (G.Adj i i)))
      (classOn (z0o N color G)):=by
  let f:Option (Fin (N+2)) → (I × Fin (N+2)) ⊕ I:=
    fun v=>match v with | none=>Sum.inr i | some a=>Sum.inl (i,a)
  apply z0x _ _ f
  · intro u v h
    cases u with
    | none=>
      cases v with
      | none=>rfl
      | some v=>cases h
    | some u=>
      cases v with
      | none=>cases h
      | some v=>exact congrArg some (congrArg Prod.snd (Sum.inl.inj h))
  · intro u v
    cases u <;> cases v <;> simp only [f,z0g,z0o,true_and]
end MarkedLeaves
end OMA.S_arxiv_1806_09209.z03
namespace OMA.S_arxiv_1806_09209.z03
def z3j (E R:Fin 3 → Fin 3 → Prop):Prop:=
  ¬E 0 1 → ¬E 1 2 → ¬E 0 2 → R 0 1 → R 1 2 → ¬R 1 0 → ¬R 2 1 → ¬R 0 2 → ¬R 2 0 → False
def z2h (E R:Fin 3 → Fin 3 → Prop):Prop:=
  ¬E 0 1 → ¬E 1 2 → ¬E 0 2 → R 0 1 → R 2 1 → ¬R 1 0 → ¬R 1 2 → ¬R 0 2 → ¬R 2 0 → False
def zgK (G:FinDigraph):z44 3 z3j (classOf G) ↔ z74 G.2:=by
  change z1w G.2 3 z3j ↔ z74 G.2
  constructor
  · intro h u v w
    exact h ![u,v,w]
  · intro h f
    exact h (f 0) (f 1) (f 2)
def zaC (G:FinDigraph):z44 3 z2h (classOf G) ↔ z5t G.2:=by
  change z1w G.2 3 z2h ↔ z5t G.2
  constructor
  · intro h u v w
    exact h ![u,v,w]
  · intro h f
    exact h (f 0) (f 1) (f 2)
section OrientLeaf
variable {V:Type} (G:Digraph V)
def z5D (N:ℕ) (hN:1 ≤ N) (color:Fin (N+1))
    (f:Fin (N+1) → V) (hf:Function.Injective f)
    (he:∀ a b,(a.val < b.val ∨ a = b ∧ a = color) ↔ G.Adj (f a) (f b))
    (z:V) (hz:∀ a,z ≠ f a) (r:Fin (N+1))
    (hs:∀ a,(support G).Adj z (f a) ↔ a = r)
    (hnr:NoRecip G) (hp:z74 G) (hF:z5t G):
    r.val = 0 ∧ G.Adj (f r) z ∧ ¬G.Adj z (f r):=by
  have harc:∀ a b,a ≠ b → (G.Adj (f a) (f b) ↔ a.val < b.val):=by
    intro a b hab
    rw [← he]
    simp only [hab,false_and,or_false]
  have hnone:∀ a,a ≠ r → ¬G.Adj z (f a) ∧ ¬G.Adj (f a) z:=by
    intro a har
    have hno:¬(support G).Adj z (f a):=fun h=>har ((hs a).mp h)
    exact ⟨fun h=>hno ⟨hz a,Or.inl h⟩,fun h=>hno ⟨hz a,Or.inr h⟩⟩
  have hin:¬G.Adj z (f r):=by
    intro hin
    have hout:¬G.Adj (f r) z:=fun h=>hnr z (f r) (hz r) ⟨hin,h⟩
    let a:Fin (N+1):=if r.val = 0 then ⟨1,by omega⟩ else ⟨0,by omega⟩
    have har:a ≠ r:=by
      intro h
      have hv:a.val = (if r.val = 0 then (1:ℕ) else 0):=by
        by_cases hr:r.val = 0 <;> simp [a,hr]
      have hh:=congrArg Fin.val h
      rw [hv] at hh
      split_ifs at hh <;> omega
    have hno:=hnone a har
    have hne:a.val ≠ r.val:=fun h=>har (Fin.ext h)
    rcases Nat.lt_or_gt_of_ne hne with h | h
    · have ha:=(harc a r har).mpr h
      have hb:¬G.Adj (f r) (f a):=fun hh=>(not_lt_of_gt h) ((harc r a har.symm).mp hh)
      exact hF z (f r) (f a) (hz r) (hf.ne har.symm) (hz a) hin ha hout hb hno.1 hno.2
    · have ha:=(harc r a har.symm).mpr h
      have hb:¬G.Adj (f a) (f r):=fun hh=>(not_lt_of_gt h) ((harc a r har).mp hh)
      exact hp z (f r) (f a) (hz r) (hf.ne har.symm) (hz a) hin ha hout hb hno.1 hno.2
  have hout:G.Adj (f r) z:=((hs r).mpr rfl).2.resolve_left hin
  have hr0:r.val = 0:=by
    by_contra hzero
    let a:Fin (N+1):=⟨0,Nat.succ_pos N⟩
    have har:a ≠ r:=by intro h; exact hzero (congrArg Fin.val h).symm
    have hlt:a.val < r.val:=by change 0 < r.val; omega
    have ha:=(harc a r har).mpr hlt
    have hb:¬G.Adj (f r) (f a):=fun h=>(not_lt_of_gt hlt) ((harc r a har.symm).mp h)
    have hno:=hnone a har
    exact hp (f a) (f r) z (hf.ne har) (hz r).symm (hz a).symm ha hout hb hin hno.2 hno.1
  exact ⟨hr0,hout,hin⟩
end OrientLeaf
end OMA.S_arxiv_1806_09209.z03
namespace z09
def z3S:∀ i:Fin 4,∃ j k:Fin 4,j ≠ k ∧ diamond.Adj i j ∧ diamond.Adj i k:=by
  intro i
  fin_cases i
  · exact ⟨1,2,by decide,by simp [diamond],by simp [diamond]⟩
  · exact ⟨0,2,by decide,by simp [diamond],by simp [diamond]⟩
  · exact ⟨0,1,by decide,by simp [diamond],by simp [diamond]⟩
  · exact ⟨0,1,by decide,by simp [diamond],by simp [diamond]⟩
end z09
namespace OMA.S_arxiv_1806_09209.z03
open z09
def zaH (N:ℕ) (color:Fin (N+1)) (b:Prop):
    z2k (support (z0g N color b)):=by
  classical
  rintro ⟨f,hf,he⟩
  let z:Fin (N+1):=⟨0,Nat.succ_pos N⟩
  have hn:∀ v,(support (z0g N color b)).Adj none v → v = some z:=by
    intro v hv
    cases v with
    | none=>exact (hv.1 rfl).elim
    | some v=>
      have hz:v.val = 0:=hv.2.resolve_left (fun h=>h)
      exact congrArg some (Fin.ext hz)
  by_cases hnone:∃ i,f i = none
  · obtain ⟨i,hi⟩:=hnone
    obtain ⟨j,k,hjk,hij,hik⟩:=z3S i
    have hj:f j = some z:=hn _ (by rw [← hi]; exact (he i j).mp hij)
    have hk:f k = some z:=hn _ (by rw [← hi]; exact (he i k).mp hik)
    exact hjk (hf (hj.trans hk.symm))
  · have hsome:∀ i,∃ a,f i = some a:=by
      intro i
      cases hi:f i with
      | none=>exact (hnone ⟨i,hi⟩).elim
      | some a=>exact ⟨a,rfl⟩
    choose g hg using hsome
    have hne:g 2 ≠ g 3:=by
      intro h
      have heq:(2:Fin 4) = 3:=hf (by rw [hg 2,hg 3,h])
      exact (by decide:(2:Fin 4) ≠ 3) heq
    have hval:(g 2).val ≠ (g 3).val:=fun h=>hne (Fin.ext h)
    have hs:(support (z0g N color b)).Adj (f 2) (f 3):=by
      rw [hg 2,hg 3]
      refine ⟨fun h=>hne (Option.some.inj h),?_⟩
      rcases Nat.lt_or_gt_of_ne hval with h | h
      · exact Or.inl (Or.inl h)
      · exact Or.inr (Or.inl h)
    have hmiss:¬diamond.Adj 2 3:=by simp [diamond]
    exact hmiss ((he 2 3).mpr hs)
def zfA (N:ℕ) (hN:1 ≤ N) (color:Fin (N+1)) (b:Prop):
    ¬z0L (z0g N color b):=by
  intro hc
  let a:Fin (N+1):=⟨0,Nat.succ_pos N⟩
  let c:Fin (N+1):=⟨1,by omega⟩
  have hca:c ≠ a:=by intro h; have hh:=congrArg Fin.val h; change 1 = 0 at hh; omega
  have he:(z0g N color b).Adj (some a) (some c):=Or.inl (by change 0 < 1; decide)
  have hf:(z0g N color b).Adj (some a) none:=rfl
  have hn:=hc (some c) (some a) none (fun h=>hca (Option.some.inj h))
    (by intro h; cases h) (by intro h; cases h) (Or.inr he) (Or.inl hf)
  rcases hn with hn | hn
  · change 1 = 0 at hn
    omega
  · exact hn
def zdr (N:ℕ) (hN:1 ≤ N) (color:Fin (N+1)) (b:Prop):
    ¬z26 (z0g N color b):=by
  intro hc
  let c:Fin (N+1):=⟨1,by omega⟩
  have hn:=hc none (some c) (by intro h; cases h)
  rcases hn with hn | hn
  · exact hn
  · change 1 = 0 at hn
    omega
end OMA.S_arxiv_1806_09209.z03
namespace OMA.S_arxiv_1806_09209.z03
open z09
def z65 (G:FinDigraph) (N:ℕ)
    (hB:z0I (classOf G) (N+1)) (f:Fin (N+1) → Fin (G.1+1))
    (hf:Function.Injective f) (hc:∀ a b,a ≠ b → (support G.2).Adj (f a) (f b))
    (z:Fin (G.1+1)) (hz:∀ a,z ≠ f a):∃ a,¬(support G.2).Adj z (f a):=by
  classical
  by_contra! hfull
  let s:=Finset.univ.image f
  have hs:s.card = N+1:=by simpa [s] using Finset.card_image_of_injective Finset.univ hf
  have hzs:z ∉ s:=by
    intro h
    obtain ⟨a,_,ha⟩:=Finset.mem_image.mp h
    exact hz a ha.symm
  have hcl:∀ u ∈ insert z s,∀ v ∈ insert z s,u ≠ v → G.2.Adj u v ∨ G.2.Adj v u:=by
    intro u hu v hv huv
    rcases Finset.mem_insert.mp hu with huz | hus
    · subst u
      have hvs:=(Finset.mem_insert.mp hv).resolve_left huv.symm
      obtain ⟨a,_,rfl⟩:=Finset.mem_image.mp hvs
      exact (hfull a).2
    · rcases Finset.mem_insert.mp hv with hvz | hvs
      · subst v
        obtain ⟨a,_,rfl⟩:=Finset.mem_image.mp hus
        exact (hfull a).2.symm
      · obtain ⟨a,_,rfl⟩:=Finset.mem_image.mp hus
        obtain ⟨b,_,rfl⟩:=Finset.mem_image.mp hvs
        have hab:a ≠ b:=fun h=>huv (congrArg f h)
        exact (hc a b hab).2
  have hh:=z5q G hB (insert z s) hcl
  rw [Finset.card_insert_of_notMem hzs,hs] at hh
  omega
def z1Z (G:FinDigraph) (N:ℕ)
    (hB:z0I (classOf G) (N+1)) (hD:z2k (support G.2))
    (f:Fin (N+1) → Fin (G.1+1)) (hf:Function.Injective f)
    (hc:∀ a b,a ≠ b → (support G.2).Adj (f a) (f b))
    (z:Fin (G.1+1)) (hz:∀ a,z ≠ f a):
    ∀ a b,(support G.2).Adj z (f a) → (support G.2).Adj z (f b) → a = b:=
  z3W (support G.2) f hf hc z hz (z65 G N hB f hf hc z hz) hD
end OMA.S_arxiv_1806_09209.z03
namespace OMA.S_arxiv_1806_09209.z03
open z09
def zfu (N:ℕ) (color:Fin (N+1)):z0L (z0t N color).2:=by
  intro u v w huv hvw huw huvD hvwD
  have hne:u.val ≠ w.val:=fun h=>huw (Fin.ext h)
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · exact Or.inl (Or.inl h)
  · exact Or.inr (Or.inl h)
def z6V (N:ℕ) (hN:1 ≤ N) (color:Fin (N+1)) (G:FinDigraph)
    (hsize:G.1+1 = N+2) (hB:z0I (classOf G) (N+1))
    (hD:z2k (support G.2)) (hcl:¬z0L G.2)
    (hnr:NoRecip G.2) (hp:z74 G.2) (hF:z5t G.2)
    (f:Fin (N+1) → Fin (G.1+1)) (hf:Function.Injective f)
    (he:∀ a b,(a.val < b.val ∨ a = b ∧ a = color) ↔ G.2.Adj (f a) (f b)):
    ∃ b:Prop,classOf G = classOn (z0g N color b):=by
  classical
  have hcard:Fintype.card (Fin (G.1+1)) = Fintype.card (Fin (N+1))+1:=by
    calc
      Fintype.card (Fin (G.1+1)) = G.1+1:=Fintype.card_fin _
      _ = N+2:=hsize
      _ = Fintype.card (Fin (N+1))+1:=by rw [Fintype.card_fin]
  obtain ⟨z,hz0,hzu⟩:=Fintype.existsUnique_notMem_image_of_injective_of_card_eq_add_one f hf hcard
  have hz:∀ a,z ≠ f a:=by
    intro a h
    exact hz0 (Finset.mem_image.mpr ⟨a,Finset.mem_univ _,h.symm⟩)
  have hcomplete:∀ a b,a ≠ b → (support G.2).Adj (f a) (f b):=by
    intro a b hab
    refine ⟨hf.ne hab,?_⟩
    have hne:a.val ≠ b.val:=fun h=>hab (Fin.ext h)
    rcases Nat.lt_or_gt_of_ne hne with h | h
    · exact Or.inl ((he a b).mp (Or.inl h))
    · exact Or.inr ((he b a).mp (Or.inl h))
  have hsome:∃ r,(support G.2).Adj z (f r):=by
    by_contra! hnone
    have hno:∀ a,¬G.2.Adj z (f a) ∧ ¬G.2.Adj (f a) z:=fun a=>
      ⟨fun h=>hnone a ⟨hz a,Or.inl h⟩,fun h=>hnone a ⟨hz a,Or.inr h⟩⟩
    have hx:∀ w,(∀ a,w ≠ f a) → ∀ a,¬G.2.Adj w (f a) ∧ ¬G.2.Adj (f a) w:=by
      intro w hw a
      have hw0:w ∉ Finset.univ.image f:=by
        intro h
        obtain ⟨i,_,hi⟩:=Finset.mem_image.mp h
        exact hw i hi.symm
      have hwz:=hzu w hw0
      simpa only [hwz] using hno a
    obtain ⟨b,hb⟩:=z1F (z0t N color).2 G.2 f hf he hcard hx
    have hc:=(z2J _).mpr
      (z4U (z0t N color).2 b (zfu N color))
    have hc':zaL (classOn G.2):=(congrArg zaL hb).mp hc
    exact hcl ((z2J G.2).mp hc')
  obtain ⟨r,hr⟩:=hsome
  have huniq:=z1Z G N hB hD f hf hcomplete z hz
  have hs:∀ a,(support G.2).Adj z (f a) ↔ a = r:=by
    intro a
    constructor
    · intro ha
      exact huniq a r ha hr
    · intro h
      rwa [h]
  obtain ⟨hr0,hout,hin⟩:=z5D G.2 N hN color f hf he z hz r hs hnr hp hF
  have hinall:∀ a,¬G.2.Adj z (f a):=by
    intro a h
    by_cases ha:a = r
    · exact hin (by rwa [ha] at h)
    · exact ha ((hs a).mp ⟨hz a,Or.inl h⟩)
  let g:Option (Fin (N+1)) → Fin (G.1+1):=fun a=>a.elim z f
  have hgi:Function.Injective g:=by
    intro a b h
    cases a with
    | none=>
      cases b with
      | none=>rfl
      | some b=>exact (hz b h).elim
    | some a=>
      cases b with
      | none=>exact (hz a h.symm).elim
      | some b=>exact congrArg some (hf h)
  have hgc:Fintype.card (Option (Fin (N+1))) = Fintype.card (Fin (G.1+1)):=by
    simpa only [Fintype.card_option] using hcard.symm
  let e:=Equiv.ofBijective g ((Fintype.bijective_iff_injective_and_card g).mpr ⟨hgi,hgc⟩)
  let b:=G.2.Adj z z
  have hge:∀ u v,(z0g N color b).Adj u v ↔ G.2.Adj (e u) (e v):=by
    intro u v
    cases u with
    | none=>
      cases v with
      | none=>rfl
      | some a=>exact ⟨False.elim,fun h=>hinall a h⟩
    | some a=>
      cases v with
      | none=>
        change a.val = 0 ↔ G.2.Adj (f a) z
        constructor
        · intro ha
          have har:a = r:=Fin.ext (ha.trans hr0.symm)
          rwa [har]
        · intro ha
          have har:a = r:=(hs a).mp ⟨hz a,Or.inr ha⟩
          rwa [har]
      | some a'=>exact he a a'
  have hh:=z11 (z0g N color b) G.2 e hge
  exact ⟨b,(z0q G).symm.trans hh.symm⟩
end OMA.S_arxiv_1806_09209.z03
namespace z09
def zdn {V W:Type} (G:SimpleGraph V) (H:SimpleGraph W) (e:G ≃g H):
    z2k G ↔ z2k H:=by
  constructor
  · intro hG hH
    obtain ⟨f,hfi,he⟩:=hH
    apply hG
    refine ⟨e.symm ∘ f,e.symm.injective.comp hfi,?_⟩
    intro i j
    exact (he i j).trans (e.symm.map_adj_iff).symm
  · intro hH hG
    obtain ⟨f,hfi,he⟩:=hG
    apply hH
    refine ⟨e ∘ f,e.injective.comp hfi,?_⟩
    intro i j
    exact (he i j).trans (e.map_adj_iff).symm
end z09
namespace OMA.S_arxiv_1806_09209.z03
open z09
section ClassOnSmallPatterns
variable {V:Type} [Fintype V] [Nonempty V]
def zgf (G:Digraph V):z59 (classOn G) ↔ z26 G:=by
  unfold z59
  rw [z20]
  constructor
  · intro h u v
    exact h ![u,v]
  · intro h f
    exact h _ _
def zdm (G:Digraph V):z44 3 z3j (classOn G) ↔ z74 G:=by
  rw [z20]
  constructor
  · intro h u v w
    exact h ![u,v,w]
  · intro h f
    exact h (f 0) (f 1) (f 2)
def z6t (G:Digraph V):z44 3 z2h (classOn G) ↔ z5t G:=by
  rw [z20]
  constructor
  · intro h u v w
    exact h ![u,v,w]
  · intro h f
    exact h (f 0) (f 1) (f 2)
end ClassOnSmallPatterns
def zkC (N:ℕ) (color:Fin (N+1)) (b:Prop):
    rank (classOn (z0g N color b)) = N+2:=by
  rw [z0E,Fintype.card_option,Fintype.card_fin]
def zgO (N:ℕ) (color:Fin (N+1)) (b:Prop):
    SubLE (classOf (z0t N color)) (classOn (z0g N color b)):=by
  rw [← z0q (z0t N color)]
  exact z0x (z0t N color).2 _ some (Option.some_injective _) (fun _ _=>Iff.rfl)
def z6x (N:ℕ) (hN:1 ≤ N) (color:Fin (N+1)) (b:Prop):
    z0I (classOn (z0g N color b)) (N+1):=by
  intro x hx hc
  have hb:rank x ≤ N+2:=(sub_rank hx).trans_eq (zkC N color b)
  by_contra h
  have hr:rank x = rank (classOn (z0g N color b)):=by rw [zkC]; omega
  have hxs:=z78 hx hr
  have hsource:z59 (classOn (z0g N color b)):=by rw [← hxs]; exact hc
  exact zdr N hN color b ((zgf _).mp hsource)
def z51 (φ:SubLE ≃r SubLE) (hf:∀ x,rank x ≤ 3 → φ x = x)
    (N:ℕ) (hN:1 ≤ N) (color:Fin (N+1)) (b:Prop):
    φ (classOn (z0g N color b)) = classOn (z0g N color b):=by
  classical
  let L:=z0g N color b
  let S:=classOn L
  let R:=z4D L
  obtain ⟨G,hG⟩:=z13 (φ S)
  have hsize:G.1+1 = N+2:=
    (congrArg rank hG).trans ((z0k φ S).trans (zkC N color b))
  have hB:z0I (classOf G) (N+1):=
    (congrArg (fun x=>z0I x (N+1)) hG).mpr
      ((z2K φ hf S (N+1)).mpr (z6x N hN color b))
  have e:support R.2 ≃g support L:=z69 R.2 L (z0j (Option (Fin (N+1)))).symm (fun _ _=>Iff.rfl)
  have hDR:z2k (support R.2):=(zdn _ _ e).mpr (zaH N color b)
  have hD:z2k (support G.2):=(z7J φ hf R G hG).mpr hDR
  have hcl:¬z0L G.2:=by
    intro hc
    have hh:=(z72 G).mpr hc
    have hh':=(congrArg zaL hG).mp hh
    have hs:=(z71 φ hf S).mp hh'
    exact zfA N hN color b ((z2J L).mp hs)
  have hnr:NoRecip G.2:=(z6S G).mp
    ((congrArg z3e hG).mpr ((z6R φ hf S).mpr
      ((z2D L).mpr (zgw N color b))))
  have hp:z74 G.2:=(zgK G).mp
    ((congrArg (z44 3 z3j) hG).mpr
      ((z2p φ hf 3 (by decide) (by decide) z3j S).mpr
        ((zdm L).mpr (zi7 N color b))))
  have hF:z5t G.2:=(zaC G).mp
    ((congrArg (z44 3 z2h) hG).mpr
      ((z2p φ hf 3 (by decide) (by decide) z2h S).mpr
        ((z6t L).mpr (zds N color b))))
  have hs:=φ.map_rel_iff.mpr (zgO N color b)
  rw [z3c φ hf N color,← hG] at hs
  obtain ⟨f,hfi,hfe⟩:=(z0v (z0t N color) G).mp hs
  obtain ⟨c,hc⟩:=z6V N hN color G hsize hB hD hcl hnr hp hF f hfi hfe
  have heq:φ S = classOn (z0g N color c):=hG.symm.trans hc
  have hl0:loopsD (φ S) = 1+(if b then 1 else 0):=
    (z7N φ (hf z3K (by decide)) S).trans ((z2X L).trans (zgP N color b))
  have hl1:loopsD (classOn (z0g N color c)) = 1+(if c then 1 else 0):=
    (z2X _).trans (zgP N color c)
  have hbit:=Nat.add_left_cancel (hl0.symm.trans ((congrArg loopsD heq).trans hl1))
  have hcb:c = b:=by
    apply propext
    by_cases hb:b <;> by_cases hc:c <;>
      simp_all only [hb,hc,ite_true,ite_false,zero_ne_one,one_ne_zero,iff_self]
  simpa only [hcb] using heq
end OMA.S_arxiv_1806_09209.z03
namespace OMA.S_arxiv_1806_09209.z03
section OutPendant
variable {V:Type}
def z0C (G:Digraph V) (root:V) (b:Prop):Digraph (Option V) where
  Adj u v:=match u,v with
    | none,none=>b
    | some u,some v=>G.Adj u v
    | some u,none=>u = root
    | none,some _=>False
def zcx (G:Digraph V) (root:V) (b:Prop) (hn:NoRecip G):
    NoRecip (z0C G root b):=by
  intro u v huv ⟨huvD,hvuD⟩
  cases u with
  | none=>
    cases v with
    | none=>exact huv rfl
    | some v=>exact huvD
  | some u=>
    cases v with
    | none=>exact hvuD
    | some v=>exact hn u v (fun h=>huv (congrArg some h)) ⟨huvD,hvuD⟩
def za8 (G:Digraph V) (root:V) (b:Prop) (hn:z5t G):
    z5t (z0C G root b):=by
  intro u v w huv hvw huw huvD hwvD hvu hvwD huwD hwu
  cases v with
  | none=>
    cases u with
    | none=>exact huv rfl
    | some u=>
      cases w with
      | none=>exact hvw rfl
      | some w=>
        have hu:u = root:=huvD
        have hw:w = root:=hwvD
        exact huw (congrArg some (hu.trans hw.symm))
  | some v=>
    cases u with
    | none=>exact huvD
    | some u=>
      cases w with
      | none=>exact hwvD
      | some w=>
        exact hn u v w (fun h=>huv (congrArg some h))
          (fun h=>hvw (congrArg some h)) (fun h=>huw (congrArg some h)) huvD hwvD hvu hvwD huwD hwu
end OutPendant
section FinitePendant
variable {V:Type} [Fintype V] [Nonempty V]
def zhT (G:Digraph V) (root:V) (b:Prop):
    SubLE (classOn G) (classOn (z0C G root b)):=
  z0x G _ some (Option.some_injective V) (fun _ _=>Iff.rfl)
def zfs (G:Digraph V) (root:V) (b:Prop) [Decidable b]:
    z1g (z0C G root b) = z1g G+(if b then 1 else 0):=by
  classical
  have hh:z1g (z0C G root b) = z1g (z0i G b):=by
    unfold z1g
    apply Fintype.card_congr
    exact Equiv.subtypeEquivRight (fun v=>by cases v <;> rfl)
  exact hh.trans (z1H G b)
end FinitePendant
def z0V (N:ℕ) (color:Fin (N+1)) (b c:Prop):
    Digraph (Option (Option (Fin (N+1)))):=z0C (z0g N color b) none c
def male_noRecip (N:ℕ) (color:Fin (N+1)) (b c:Prop):NoRecip (z0V N color b c):=
  zcx _ _ _ (zgw N color b)
def zkx (N:ℕ) (color:Fin (N+1)) (b c:Prop):z5t (z0V N color b c):=
  za8 _ _ _ (zds N color b)
def zky (N:ℕ) (color:Fin (N+1)) (b c:Prop):
    SubLE (classOn (z0g N color b)) (classOn (z0V N color b c)):=
  zhT _ _ _
def male_loops (N:ℕ) (color:Fin (N+1)) (b c:Prop) [Decidable b] [Decidable c]:
    z1g (z0V N color b c) = 1+(if b then 1 else 0)+(if c then 1 else 0):=by
  rw [z0V,zfs,zgP]
section MarkedMale
variable {I:Type} [Fintype I] [Nonempty I]
end MarkedMale
end OMA.S_arxiv_1806_09209.z03
namespace z09
def z0s {V W:Type} (G:SimpleGraph V) (F:SimpleGraph W):Prop:=
  ¬∃ f:W → V,Function.Injective f ∧ ∀ i j,F.Adj i j ↔ G.Adj (f i) (f j)
end z09
namespace z0b
def claw_max:{w : Bool // ((z0f (mask4 11)).maxDegree ≤ 3)}:=⟨true,by decide +kernel⟩
def claw_row:{w : Bool // ((∑ i:Fin 4,8^((z0f (mask4 11)).degree i)) = 536)}:=⟨true,by decide +kernel⟩
def square_max:{w : Bool // ((z0f (mask4 45)).maxDegree ≤ 3)}:=⟨true,by decide +kernel⟩
def square_row:{w : Bool // ((∑ i:Fin 4,8^((z0f (mask4 45)).degree i)) = 256)}:=⟨true,by decide +kernel⟩
def bull_max:{w : Bool // ((z0f (mask5 143)).maxDegree ≤ 3)}:=⟨true,by decide +kernel⟩
def bull_row:{w : Bool // ((∑ i:Fin 5,8^((z0f (mask5 143)).degree i)) = 1104)}:=⟨true,by decide +kernel⟩
end z0b
namespace OMA.S_arxiv_1806_09209.z03
open z0b z09
def z4S (n c:ℕ) (F:SimpleGraph (Fin (n+1))) [DecidableRel F.Adj]
    (hbound:F.maxDegree ≤ 3) (hrow:(∑ i:Fin (n+1),8^(F.degree i)) = c)
    (G:FinDigraph) (e:support G.2 ≃g F):z1K (n+1) c (classOf G):=by
  classical
  have hc:=Fintype.card_congr e.toEquiv
  have hr:rank (classOf G) = n+1:=by simpa only [Fintype.card_fin,z2z] using hc
  have hm:maxD (classOf G) ≤ 3:=e.maxDegree_eq.trans_le hbound
  refine ⟨hr,hm,?_⟩
  rw [z2m G hm,zl4 G F e,hrow]
def z2r (n c:ℕ) (F:SimpleGraph (Fin (n+1))) [DecidableRel F.Adj]
    (hbound:F.maxDegree ≤ 3) (hrow:(∑ i:Fin (n+1),8^(F.degree i)) = c)
    (hclass:∀ H:FinDigraph,z1K (n+1) c (classOf H) → Nonempty (support H.2 ≃g F))
    (G:FinDigraph):z0s (support G.2) F ↔ ¬z5f (n+1) c (classOf G):=by
  classical
  constructor
  · intro hNo hHas
    obtain ⟨y,hy,hs⟩:=hHas
    obtain ⟨H,hH⟩:=z13 y
    have hsH:z1K (n+1) c (classOf H):=by rwa [hH]
    obtain ⟨e⟩:=hclass H hsH
    have hyH:SubLE (classOf H) (classOf G):=by rwa [hH]
    obtain ⟨f,hfi,he⟩:=(z0v H G).mp hyH
    have hsupp:∀ a b,(support H.2).Adj a b ↔ (support G.2).Adj (f a) (f b):=by
      intro a b
      change (a ≠ b ∧ _) ↔ (f a ≠ f b ∧ _)
      rw [hfi.ne_iff,← he,← he]
    apply hNo
    refine ⟨fun i=>f (e.symm i),hfi.comp e.symm.injective,?_⟩
    intro i j
    exact (e.symm.map_adj_iff (v:=i) (w:=j)).symm.trans (hsupp _ _)
  · intro hNo hF
    obtain ⟨f,hfi,he⟩:=hF
    let H:FinDigraph:=⟨n,⟨fun i j=>G.2.Adj (f i) (f j)⟩⟩
    have hsub:SubLE (classOf H) (classOf G):=
      (z0v H G).mpr ⟨f,hfi,fun _ _=>Iff.rfl⟩
    have hiso:support H.2 ≃g F:={
      toEquiv:=Equiv.refl _
      map_rel_iff':=by
        intro i j
        change F.Adj i j ↔ (i ≠ j ∧ (G.2.Adj (f i) (f j) ∨ G.2.Adj (f j) (f i)))
        have hh:=he i j
        change F.Adj i j ↔ (f i ≠ f j ∧ _) at hh
        rwa [hfi.ne_iff] at hh }
    exact hNo ⟨classOf H,hsub,z4S n c F hbound hrow H hiso⟩
def z4m (φ:SubLE ≃r SubLE) (hf:∀ x,rank x ≤ 3 → φ x = x)
    (n c:ℕ) (F:SimpleGraph (Fin (n+1))) [DecidableRel F.Adj]
    (hbound:F.maxDegree ≤ 3) (hrow:(∑ i:Fin (n+1),8^(F.degree i)) = c)
    (hclass:∀ H:FinDigraph,z1K (n+1) c (classOf H) → Nonempty (support H.2 ≃g F))
    (G H:FinDigraph) (hH:classOf H = φ (classOf G)):
    z0s (support H.2) F ↔ z0s (support G.2) F:=by
  rw [z2r n c F hbound hrow hclass,
    z2r n c F hbound hrow hclass,hH,z4N φ hf (n+1) c]
def zh4 (G:FinDigraph) (h:z1K 4 536 (classOf G)):
    Nonempty (support G.2 ≃g z0f (mask4 11)):=by
  classical
  rcases G with ⟨n,G⟩
  have hn:n = 3:=by have hh:=h.1; change n+1 = 4 at hh; omega
  subst n
  have hc:rowRaw (⟨3,G⟩:FinDigraph) = 536:=(z2m _ h.2.1).symm.trans h.2.2
  exact (z4q (support G)).1 hc
def zd2 (G:FinDigraph) (h:z1K 4 256 (classOf G)):
    Nonempty (support G.2 ≃g z0f (mask4 45)):=by
  classical
  rcases G with ⟨n,G⟩
  have hn:n = 3:=by have hh:=h.1; change n+1 = 4 at hh; omega
  subst n
  have hc:rowRaw (⟨3,G⟩:FinDigraph) = 256:=(z2m _ h.2.1).symm.trans h.2.2
  exact (z4q (support G)).2.2.1 hc
def zh6 (G:FinDigraph) (h:z1K 5 1104 (classOf G)):
    Nonempty (support G.2 ≃g z0f (mask5 143)):=by
  classical
  rcases G with ⟨n,G⟩
  have hn:n = 4:=by have hh:=h.1; change n+1 = 5 at hh; omega
  subst n
  have hc:rowRaw (⟨4,G⟩:FinDigraph) = 1104:=(z2m _ h.2.1).symm.trans h.2.2
  exact (zfC (support G)).1 hc
def noClaw_image (φ:SubLE ≃r SubLE) (hf:∀ x,rank x ≤ 3 → φ x = x)
    (G H:FinDigraph) (hH:classOf H = φ (classOf G)):
    z0s (support H.2) (z0f (mask4 11)) ↔ z0s (support G.2) (z0f (mask4 11)):=
  z4m φ hf 3 536 _ (claw_max.property) (claw_row.property) zh4 G H hH
def zhW (φ:SubLE ≃r SubLE) (hf:∀ x,rank x ≤ 3 → φ x = x)
    (G H:FinDigraph) (hH:classOf H = φ (classOf G)):
    z0s (support H.2) (z0f (mask4 45)) ↔ z0s (support G.2) (z0f (mask4 45)):=
  z4m φ hf 3 256 _ (square_max.property) (square_row.property) zd2 G H hH
def noBull_image (φ:SubLE ≃r SubLE) (hf:∀ x,rank x ≤ 3 → φ x = x)
    (G H:FinDigraph) (hH:classOf H = φ (classOf G)):
    z0s (support H.2) (z0f (mask5 143)) ↔ z0s (support G.2) (z0f (mask5 143)):=
  z4m φ hf 4 1104 _ (bull_max.property) (bull_row.property) zh6 G H hH
end OMA.S_arxiv_1806_09209.z03
namespace z0b
def zd1:{w : Bool // (∀ i:Fin 4,∃ j k:Fin 4,j ≠ k ∧ 
    (z0f (mask4 45)).Adj i j ∧ (z0f (mask4 45)).Adj i k)}:=⟨true,by decide +kernel⟩
def zhK:{w : Bool // (¬(z0f (mask4 45)).Adj 0 2)}:=⟨true,by decide +kernel⟩
def zgj:{w : Bool // (∀ i:Fin 5,∃ j k:Fin 5,j ≠ k ∧ j ≠ i ∧ k ≠ i ∧ 
    ¬(z0f (mask5 143)).Adj j k)}:=⟨true,by decide +kernel⟩
end z0b
namespace OMA.S_arxiv_1806_09209.z03
open z0b z09
section AvoidPendant
variable {V:Type} (G:Digraph V)
def z1r {n:ℕ} (F:SimpleGraph (Fin n))
    (hmin:∀ i,∃ j k,j ≠ k ∧ F.Adj i j ∧ F.Adj i k)
    (root:V) (b:Prop) (hNo:z0s (support G) F):
    z0s (support (z0C G root b)) F:=by
  classical
  rintro ⟨f,hf,he⟩
  have hn:∀ v,(support (z0C G root b)).Adj none v → v = some root:=by
    intro v hv
    cases v with
    | none=>exact (hv.1 rfl).elim
    | some v=>
      have hr:v = root:=hv.2.resolve_left (fun h=>h)
      exact congrArg some hr
  by_cases hnone:∃ i,f i = none
  · obtain ⟨i,hi⟩:=hnone
    obtain ⟨j,k,hjk,hij,hik⟩:=hmin i
    have hj:f j = some root:=hn _ (by rw [← hi]; exact (he i j).mp hij)
    have hk:f k = some root:=hn _ (by rw [← hi]; exact (he i k).mp hik)
    exact hjk (hf (hj.trans hk.symm))
  · have hsome:∀ i,∃ a,f i = some a:=by
      intro i
      cases hi:f i with
      | none=>exact (hnone ⟨i,hi⟩).elim
      | some a=>exact ⟨a,rfl⟩
    choose g hg using hsome
    apply hNo
    refine ⟨g,?_,?_⟩
    · intro i j h
      apply hf
      rw [hg i,hg j,h]
    · intro i j
      have hh:=he i j
      rw [hg i,hg j] at hh
      simpa only [support,z0C,ne_eq,Option.some.injEq] using hh
def z3b {n:ℕ} (hn:0 < n) (F:SimpleGraph (Fin n))
    (hdel:∀ i,∃ j k,j ≠ k ∧ j ≠ i ∧ k ≠ i ∧ ¬F.Adj j k)
    (hcomplete:∀ u v,u ≠ v → (support G).Adj u v) (root:V) (b:Prop):
    z0s (support (z0C G root b)) F:=by
  classical
  rintro ⟨f,hf,he⟩
  have hi:∃ i:Fin n,∀ j,j ≠ i → f j ≠ none:=by
    by_cases hnone:∃ i,f i = none
    · obtain ⟨i,hi⟩:=hnone
      exact ⟨i,fun j hji hj=>hji (hf (hj.trans hi.symm))⟩
    · exact ⟨⟨0,hn⟩,fun j hji hj=>hnone ⟨j,hj⟩⟩
  obtain ⟨i,hi⟩:=hi
  obtain ⟨j,k,hjk,hji,hki,hmiss⟩:=hdel i
  cases hj:f j with
  | none=>exact (hi j hji hj).elim
  | some a=>
    cases hk:f k with
    | none=>exact (hi k hki hk).elim
    | some b'=>
      have hab:a ≠ b':=by
        intro h
        exact hjk (hf (hj.trans ((congrArg some h).trans hk.symm)))
      have habD:=hcomplete a b' hab
      have hadj:(support (z0C G root b)).Adj (f j) (f k):=by
        rw [hj,hk]
        exact ⟨fun h=>hab (Option.some.inj h),habD.2⟩
      exact hmiss ((he j k).mpr hadj)
end AvoidPendant
def z5p (N:ℕ) (color:Fin (N+1)) (b:Prop):
    z0g N color b = z0C (z0t N color).2 ⟨0,Nat.succ_pos N⟩ b:=by
  ext u v
  cases u with
  | none=>cases v <;> rfl
  | some u=>
    cases v with
    | none=>
      change u.val = 0 ↔ u = (⟨0,Nat.succ_pos N⟩:Fin (N+1))
      constructor
      · intro h; exact Fin.ext h
      · intro h; exact congrArg Fin.val h
    | some v=>rfl
def z2C (N:ℕ) (color:Fin (N+1)):
    ∀ u v,u ≠ v → (support (z0t N color).2).Adj u v:=by
  intro u v huv
  refine ⟨huv,?_⟩
  have hne:u.val ≠ v.val:=fun h=>huv (Fin.ext h)
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · exact Or.inl (Or.inl h)
  · exact Or.inr (Or.inl h)
def leaf_noBull (N:ℕ) (color:Fin (N+1)) (b:Prop):
    z0s (support (z0g N color b)) (z0f (mask5 143)):=by
  rw [z5p]
  exact z3b _ (by decide) _ (zgj.property) (z2C N color) _ _
def zkD (N:ℕ) (color:Fin (N+1)) (b:Prop):
    z0s (support (z0g N color b)) (z0f (mask4 45)):=by
  rw [z5p]
  apply z1r _ _ (zd1.property)
  rintro ⟨f,hfi,he⟩
  exact (zhK.property) ((he 0 2).mpr (z2C N color _ _ (hfi.ne (by decide))))
def zkw (N:ℕ) (color:Fin (N+1)) (b c:Prop):
    z0s (support (z0V N color b c)) (z0f (mask4 45)):=
  z1r _ _ (zd1.property) _ _ (zkD N color b)
end OMA.S_arxiv_1806_09209.z03
namespace z09
def z3X {n:ℕ} (F:SimpleGraph (Fin n)):Prop:=∀ i,
  (∃ j k,j ≠ k ∧ F.Adj i j ∧ F.Adj i k) ∨ 
  (∃ j a b c,F.Adj i j ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ F.Adj j a ∧ F.Adj j b ∧ F.Adj j c)
end z09
namespace z0b
open z09
def ziJ:z3X (z0f (mask5 143)):=by
  unfold z3X
  decide +kernel
end z0b
namespace OMA.S_arxiv_1806_09209.z03
open z0b z09
section ProtectedPendant
variable {V:Type} (G:Digraph V) (root:V) (bit:Prop)
def z3M
    (hroot:∀ a b,(support G).Adj root a → (support G).Adj root b → a = b):
    ∀ u v w,(support (z0C G root bit)).Adj (some root) u → 
      (support (z0C G root bit)).Adj (some root) v → 
      (support (z0C G root bit)).Adj (some root) w → u = v ∨ u = w ∨ v = w:=by
  have hold:∀ a,(support (z0C G root bit)).Adj (some root) (some a) → (support G).Adj root a:=by
    intro a h
    exact ⟨fun hh=>h.1 (congrArg some hh),h.2⟩
  intro u v w hu hv hw
  cases u with
  | none=>
    cases v with
    | none=>exact Or.inl rfl
    | some v=>
      cases w with
      | none=>exact Or.inr (Or.inl rfl)
      | some w=>exact Or.inr (Or.inr (congrArg some (hroot v w (hold v hv) (hold w hw))))
  | some u=>
    cases v with
    | none=>
      cases w with
      | none=>exact Or.inr (Or.inr rfl)
      | some w=>exact Or.inr (Or.inl (congrArg some (hroot u w (hold u hu) (hold w hw))))
    | some v=>exact Or.inl (congrArg some (hroot u v (hold u hu) (hold v hv)))
def z4k {n:ℕ} (F:SimpleGraph (Fin n)) (hprot:z3X F)
    (hroot:∀ a b,(support G).Adj root a → (support G).Adj root b → a = b)
    (hNo:z0s (support G) F):z0s (support (z0C G root bit)) F:=by
  classical
  rintro ⟨f,hf,he⟩
  have hn:∀ v,(support (z0C G root bit)).Adj none v → v = some root:=by
    intro v hv
    cases v with
    | none=>exact (hv.1 rfl).elim
    | some v=>
      have hr:v = root:=hv.2.resolve_left (fun h=>h)
      exact congrArg some hr
  by_cases hnone:∃ i,f i = none
  · obtain ⟨i,hi⟩:=hnone
    rcases hprot i with ⟨j,k,hjk,hij,hik⟩ | ⟨j,a,b,c,hij,hab,hac,hbc,hja,hjb,hjc⟩
    · have hj:f j = some root:=hn _ (by rw [← hi]; exact (he i j).mp hij)
      have hk:f k = some root:=hn _ (by rw [← hi]; exact (he i k).mp hik)
      exact hjk (hf (hj.trans hk.symm))
    · have hj:f j = some root:=hn _ (by rw [← hi]; exact (he i j).mp hij)
      have ha':=(he j a).mp hja
      have hb':=(he j b).mp hjb
      have hc':=(he j c).mp hjc
      rw [hj] at ha' hb' hc'
      rcases z3M G root bit hroot (f a) (f b) (f c) ha' hb' hc' with h | h | h
      · exact hab (hf h)
      · exact hac (hf h)
      · exact hbc (hf h)
  · have hsome:∀ i,∃ a,f i = some a:=by
      intro i
      cases hi:f i with
      | none=>exact (hnone ⟨i,hi⟩).elim
      | some a=>exact ⟨a,rfl⟩
    choose g hg using hsome
    apply hNo
    refine ⟨g,?_,?_⟩
    · intro i j h
      apply hf
      rw [hg i,hg j,h]
    · intro i j
      have hh:=he i j
      rw [hg i,hg j] at hh
      simpa only [support,z0C,ne_eq,Option.some.injEq] using hh
end ProtectedPendant
def z4I (N:ℕ) (color:Fin (N+1)) (bit:Prop):
    ∀ u v,(support (z0g N color bit)).Adj none u → 
      (support (z0g N color bit)).Adj none v → u = v:=by
  intro u v hu hv
  cases u with
  | none=>exact (hu.1 rfl).elim
  | some u=>
    cases v with
    | none=>exact (hv.1 rfl).elim
    | some v=>
      have hu0:u.val = 0:=hu.2.resolve_left (fun h=>h)
      have hv0:v.val = 0:=hv.2.resolve_left (fun h=>h)
      exact congrArg some (Fin.ext (hu0.trans hv0.symm))
def male_noBull (N:ℕ) (color:Fin (N+1)) (b c:Prop):
    z0s (support (z0V N color b c)) (z0f (mask5 143)):=
  z4k _ _ _ _ ziJ (z4I N color b) (leaf_noBull N color b)
end OMA.S_arxiv_1806_09209.z03
namespace z0O
open Function
variable {V:Type} [Fintype V] (G:SimpleGraph V)
def z15 (i j:ℕ):Prop:=i+1 = j ∨ j+1 = i
def PathMap {m:ℕ} (f:Fin m → V):Prop:=
  Function.Injective f ∧ ∀ i j,G.Adj (f i) (f j) ↔ z15 i.val j.val
def z4W [DecidableRel G.Adj] {v a b:V}
    (ha:G.Adj v a) (hb:G.Adj v b) (hab:a ≠ b):2 ≤ G.degree v:=by
  classical
  have hs:({a,b}:Finset V) ⊆ G.neighborFinset v:=by
    intro w hw
    simp only [Finset.mem_insert,Finset.mem_singleton] at hw
    rcases hw with rfl | rfl
    · simpa using ha
    · simpa using hb
  have hc:=Finset.card_le_card hs
  simpa only [Finset.card_pair hab,SimpleGraph.card_neighborFinset_eq_degree] using hc
def zgL [DecidableRel G.Adj] {v a b c:V}
    (hd:G.degree v ≤ 2) (ha:G.Adj v a) (hb:G.Adj v b) (hab:a ≠ b)
    (hc:G.Adj v c):c = a ∨ c = b:=by
  classical
  by_contra! h
  have hs:({a,b,c}:Finset V) ⊆ G.neighborFinset v:=by
    intro w hw
    simp only [Finset.mem_insert,Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl
    · simpa using ha
    · simpa using hb
    · simpa using hc
  have hcard:({a,b,c}:Finset V).card = 3:=by simp [hab,Ne.symm h.1,Ne.symm h.2]
  have hh:=Finset.card_le_card hs
  rw [hcard,SimpleGraph.card_neighborFinset_eq_degree] at hh
  omega
def z4j [DecidableRel G.Adj] {n:ℕ} (f:Fin (n+2) → V)
    (hp:PathMap G f) (hd:∀ v,G.degree v ≤ 2) (z:V)
    (hz:∀ i,z ≠ f i) (i:Fin (n+2)) (ha:G.Adj z (f i)):
    i.val = 0 ∨ i.val = n+1:=by
  by_contra! hi
  let a:Fin (n+2):=⟨i.val-1,by have:=i.isLt; omega⟩
  let b:Fin (n+2):=⟨i.val+1,by have:=i.isLt; omega⟩
  have hia:G.Adj (f i) (f a):=(hp.2 _ _).mpr (Or.inr (by dsimp [a]; omega))
  have hib:G.Adj (f i) (f b):=(hp.2 _ _).mpr (Or.inl rfl)
  have hab:f a ≠ f b:=by
    intro h
    have hh:=congrArg Fin.val (hp.1 h)
    dsimp [a,b] at hh
    omega
  rcases zgL G (hd _) hia hib hab ha.symm with h | h
  · exact hz a h
  · exact hz b h
def zgp {m:ℕ} (f:Fin m → V) (hp:PathMap G f) (z:V)
    (hz:∀ i,z ≠ f i) (ha:∀ i,G.Adj z (f i) ↔ i.val = 0):
    PathMap G (Fin.cons z f):=by
  constructor
  · apply Fin.cons_injective_of_injective
    · rintro ⟨i,hi⟩
      exact hz i hi.symm
    · exact hp.1
  · intro i j
    cases i using Fin.cases with
    | zero=>
      cases j using Fin.cases with
      | zero=>simp [z15]
      | succ j=>
        simp only [Fin.cons_zero,Fin.cons_succ,Fin.val_zero,Fin.val_succ,ha]
        unfold z15
        omega
    | succ i=>
      cases j using Fin.cases with
      | zero=>
        simp only [Fin.cons_zero,Fin.cons_succ,Fin.val_zero,Fin.val_succ]
        rw [G.adj_comm,ha]
        unfold z15
        omega
      | succ j=>
        simp only [Fin.cons_succ,Fin.val_succ,hp.2]
        unfold z15
        omega
def zgn {m:ℕ} (f:Fin m → V) (hp:PathMap G f):
    PathMap G (fun i=>f (Fin.rev i)):=by
  refine ⟨hp.1.comp Fin.rev_injective,?_⟩
  intro i j
  rw [hp.2]
  unfold z15
  simp only [Fin.val_rev]
  have hi:=i.isLt; have hj:=j.isLt
  omega
def extend_path [DecidableRel G.Adj] {n:ℕ} (f:Fin (n+2) → V)
    (hp:PathMap G f) (hd:∀ v,G.degree v ≤ 2)
    (hni:∀ v,∃ w,G.Adj v w) (hleaf:∃ v,G.degree v = 1)
    (hcard:Fintype.card V = n+3):∃ g:Fin (n+3) → V,PathMap G g:=by
  classical
  obtain ⟨z,hz0,hzu⟩:=Fintype.existsUnique_notMem_image_of_injective_of_card_eq_add_one f hp.1
    (by simpa using hcard)
  have hz:∀ i,z ≠ f i:=by
    intro i he
    apply hz0
    exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,he.symm⟩
  have cover:∀ v,v = z ∨ ∃ i,f i = v:=by
    intro v
    by_cases hv:v ∈ Finset.univ.image f
    · right
      obtain ⟨i,_,hi⟩:=Finset.mem_image.mp hv
      exact ⟨i,hi⟩
    · exact Or.inl (hzu v hv)
  let first:Fin (n+2):=⟨0,by omega⟩
  let last:Fin (n+2):=⟨n+1,by omega⟩
  have hfl:f first ≠ f last:=by
    intro h
    have hh:=congrArg Fin.val (hp.1 h)
    dsimp [first,last] at hh
    omega
  have heither:G.Adj z (f first) ∨ G.Adj z (f last):=by
    obtain ⟨w,hw⟩:=hni z
    rcases cover w with rfl | ⟨i,rfl⟩
    · exact (G.ne_of_adj hw rfl).elim
    · rcases z4j G f hp hd z hz i hw with hi | hi
      · have he:i = first:=Fin.ext hi
        exact Or.inl (by rwa [he] at hw)
      · have he:i = last:=Fin.ext hi
        exact Or.inr (by rwa [he] at hw)
  have hnotboth:¬(G.Adj z (f first) ∧ G.Adj z (f last)):=by
    rintro ⟨hf,hl⟩
    have all_two:∀ v,2 ≤ G.degree v:=by
      intro v
      rcases cover v with rfl | ⟨i,rfl⟩
      · exact z4W G hf hl hfl
      · by_cases hi0:i.val = 0
        · have he:i = first:=Fin.ext hi0
          let j:Fin (n+2):=⟨1,by omega⟩
          have hij:G.Adj (f i) (f j):=(hp.2 _ _).mpr (Or.inl (by change i.val+1 = 1; omega))
          exact z4W G hij (by simpa [he] using hf.symm) (Ne.symm (hz j))
        · by_cases hil:i.val = n+1
          · have he:i = last:=Fin.ext hil
            let j:Fin (n+2):=⟨n,by omega⟩
            have hij:G.Adj (f i) (f j):=(hp.2 _ _).mpr (Or.inr (by change n+1 = i.val; omega))
            exact z4W G hij (by simpa [he] using hl.symm) (Ne.symm (hz j))
          · let a:Fin (n+2):=⟨i.val-1,by have:=i.isLt; omega⟩
            let b:Fin (n+2):=⟨i.val+1,by have:=i.isLt; omega⟩
            have hia:G.Adj (f i) (f a):=(hp.2 _ _).mpr (Or.inr (by dsimp [a]; omega))
            have hib:G.Adj (f i) (f b):=(hp.2 _ _).mpr (Or.inl rfl)
            have hab:f a ≠ f b:=by
              intro h
              have hh:=congrArg Fin.val (hp.1 h)
              dsimp [a,b] at hh
              omega
            exact z4W G hia hib hab
    obtain ⟨v,hv⟩:=hleaf
    have hh:=all_two v
    omega
  by_cases hfirst:G.Adj z (f first)
  · have hadj:∀ i,G.Adj z (f i) ↔ i.val = 0:=by
      intro i
      constructor
      · intro h
        rcases z4j G f hp hd z hz i h with hi | hi
        · exact hi
        · have he:i = last:=Fin.ext hi
          exact (hnotboth ⟨hfirst,by simpa [he] using h⟩).elim
      · intro hi
        have he:i = first:=Fin.ext hi
        simpa [he] using hfirst
    exact ⟨Fin.cons z f,zgp G f hp z hz hadj⟩
  · have hlast:=heither.resolve_left hfirst
    let g:Fin (n+2) → V:=fun i=>f (Fin.rev i)
    have hpg:PathMap G g:=zgn G f hp
    have hzg:∀ i,z ≠ g i:=fun i=>hz (Fin.rev i)
    have hadj:∀ i,G.Adj z (g i) ↔ i.val = 0:=by
      intro i
      constructor
      · intro h
        rcases z4j G f hp hd z hz (Fin.rev i) h with hi | hi
        · have he:Fin.rev i = first:=Fin.ext hi
          exact (hfirst (by simpa [g,he] using h)).elim
        · have hi':=i.isLt
          simp only [Fin.val_rev] at hi
          omega
      · intro hi
        have he:Fin.rev i = last:=by apply Fin.ext; simp [last,Fin.val_rev,hi]
        simpa [g,he] using hlast
    exact ⟨Fin.cons z g,zgp G g hpg z hzg hadj⟩
end z0O
namespace z0O
variable {V:Type} [Fintype V] (G:SimpleGraph V)
def zhP [DecidableRel G.Adj] {m:ℕ} (f:Fin m → V)
    (hp:PathMap G f) (hs:Function.Surjective f) (v:V):G.degree v ≤ 2:=by
  classical
  let e:=Equiv.ofBijective f ⟨hp.1,hs⟩
  let i:=e.symm v
  let code:G.neighborSet v → Fin 2:=fun w=>
    if (e.symm w.val).val < i.val then 0 else 1
  have relation (w:G.neighborSet v):z15 i.val (e.symm w.val).val:=by
    apply (hp.2 i (e.symm w.val)).mp
    change G.Adj (e (e.symm v)) (e (e.symm w.val))
    have hw:G.Adj v w.val:=w.property
    simpa only [Equiv.apply_symm_apply] using hw
  have hcode:Function.Injective code:=by
    intro u w h
    apply Subtype.ext
    apply e.symm.injective
    apply Fin.ext
    have hu:=relation u
    have hw:=relation w
    unfold z15 at hu hw
    change (if (e.symm u.val).val < i.val then (0:Fin 2) else 1) = 
      (if (e.symm w.val).val < i.val then 0 else 1) at h
    by_cases hu':(e.symm u.val).val < i.val <;>
      by_cases hw':(e.symm w.val).val < i.val <;> simp only [hu',hw',ite_true,ite_false] at h <;> omega
  have hcard:=Fintype.card_le_of_injective code hcode
  simpa only [SimpleGraph.card_neighborSet_eq_degree,Fintype.card_fin] using hcard
def zfp {n:ℕ} (f:Fin (n+2) → V)
    (hp:PathMap G f) (hs:Function.Surjective f):∀ v,∃ w,G.Adj v w:=by
  intro v
  obtain ⟨i,rfl⟩:=hs v
  by_cases hi:i.val = 0
  · let j:Fin (n+2):=⟨1,by omega⟩
    exact ⟨f j,(hp.2 i j).mpr (Or.inl (by change i.val+1 = 1; omega))⟩
  · let j:Fin (n+2):=⟨i.val-1,by have:=i.isLt; omega⟩
    exact ⟨f j,(hp.2 i j).mpr (Or.inr (by change i.val-1+1 = i.val; omega))⟩
def zks [DecidableRel G.Adj] {n:ℕ} (f:Fin (n+2) → V)
    (hp:PathMap G f) (hs:Function.Surjective f):∃ v,G.degree v = 1:=by
  let first:Fin (n+2):=⟨0,by omega⟩
  let second:Fin (n+2):=⟨1,by omega⟩
  refine ⟨f first,SimpleGraph.degree_eq_one_iff_existsUnique_adj.mpr ?_⟩
  refine ⟨f second,(hp.2 first second).mpr (Or.inl rfl),?_⟩
  intro w hw
  obtain ⟨i,rfl⟩:=hs w
  have h:=(hp.2 first i).mp hw
  have he:i = second:=by apply Fin.ext; change i.val = 1; unfold z15 at h; change 0+1 = i.val ∨ i.val+1 = 0 at h; omega
  exact congrArg f he
end z0O
namespace OMA.S_arxiv_1806_09209.z03
open z0O
def z5l:ℕ → D → Prop
  | 0,_=>False
  | 1,x=>rank x = 1
  | 2,x=>rank x = 2 ∧ maxD x = 1
  | n+3,x=>rank x = n+3 ∧ maxD x ≤ 2 ∧ z1y 0 x = 0 ∧ 0 < z1y 1 x ∧ 
      ∃ y,SubLE y x ∧ z5l (n+2) y
 theorem pathTest_rank {m:ℕ} {x:D} (h:z5l m x):rank x = m:=by
  cases m with
  | zero=>exact h.elim
  | succ m=>
    cases m with
    | zero=>exact h
    | succ m=>
      cases m with
      | zero=>exact h.1
      | succ m=>exact h.1
def zgq (φ:SubLE ≃r SubLE) (hf:∀ x,rank x ≤ 3 → φ x = x)
    (m:ℕ) (x:D) (h:z5l m x):z5l m (φ x):=by
  induction m using Nat.strong_induction_on generalizing x with
  | h m ih=>
    rcases m with _ | _ | _ | n
    · exact h.elim
    · change rank (φ x) = 1
      rw [z0k φ x]
      exact h
    · change rank (φ x) = 2 ∧ maxD (φ x) = 1
      refine ⟨by rw [z0k φ x]; exact h.1,?_⟩
      rw [z3F φ hf x (by have:=h.2; omega)]
      exact h.2
    · obtain ⟨hr,hm,h0,h1,y,hy,hp⟩:=h
      change rank (φ x) = n+3 ∧ maxD (φ x) ≤ 2 ∧ z1y 0 (φ x) = 0 ∧ 
        0 < z1y 1 (φ x) ∧ ∃ y,SubLE y (φ x) ∧ z5l (n+2) y
      have hb:maxD x ≤ 3:=by omega
      refine ⟨by rwa [z0k],by rwa [z3F φ hf x hb],?_,?_,φ y,φ.map_rel_iff.mpr hy,?_⟩
      · rwa [z3V φ hf x hb ⟨0,by decide⟩]
      · rwa [z3V φ hf x hb ⟨1,by decide⟩]
      · exact ih (n+2) (by omega) y hp
def zaA (φ:SubLE ≃r SubLE) (hf:∀ x,rank x ≤ 3 → φ x = x)
    (m:ℕ) (x:D):z5l m (φ x) ↔ z5l m x:=by
  constructor
  · intro h
    simpa using zgq φ.symm (z42 φ hf) m (φ x) h
  · exact zgq φ hf m x
def zhQ (m:ℕ) (G:FinDigraph) (h:z5l m (classOf G)):
    ∃ f:Fin m → Fin (G.1+1),PathMap (support G.2) f ∧ Function.Surjective f:=by
  classical
  induction m using Nat.strong_induction_on generalizing G with
  | h m ih=>
    rcases m with _ | _ | _ | n
    · exact h.elim
    · rcases G with ⟨k,G⟩
      have hk:k = 0:=by have:=pathTest_rank h; change k+1 = 1 at this; omega
      subst k
      refine ⟨id,⟨Function.injective_id,?_⟩,Function.surjective_id⟩
      intro u v
      fin_cases u
      fin_cases v
      simp [z15]
    · rcases G with ⟨k,G⟩
      have hk:k = 1:=by have:=pathTest_rank h; change k+1 = 2 at this; omega
      subst k
      have hm:(support G).maxDegree = 1:=h.2
      have hadj:(support G).Adj (0:Fin 2) 1:=by
        by_contra hn
        have hn':¬(support G).Adj (1:Fin 2) 0:=fun h=>hn h.symm
        have he:support G = ⊥:=by
          ext u v
          fin_cases u <;> fin_cases v <;> simp [hn,hn']
        simp [he] at hm
      have hadj':=hadj.symm
      refine ⟨id,⟨Function.injective_id,?_⟩,Function.surjective_id⟩
      intro u v
      fin_cases u <;> fin_cases v <;> simp [z15,hadj,hadj']
    · obtain ⟨hr,hm,h0,h1,y,hy,hp⟩:=h
      obtain ⟨K,hK⟩:=z13 y
      have hpK:z5l (n+2) (classOf K):=by rwa [hK]
      obtain ⟨f,hf,hfs⟩:=ih (n+2) (by omega) K hpK
      have hyK:SubLE (classOf K) (classOf G):=by rwa [hK]
      obtain ⟨e,hei,he⟩:=(z0v K G).mp hyK
      let p:=e ∘ f
      have hpe:PathMap (support G.2) p:=by
        refine ⟨hei.comp hf.1,?_⟩
        intro i j
        change (e (f i) ≠ e (f j) ∧ (G.2.Adj (e (f i)) (e (f j)) ∨ G.2.Adj (e (f j)) (e (f i)))) ↔ _
        rw [hei.ne_iff,← he,← he]
        exact hf.2 i j
      have hd:∀ v,(support G.2).degree v ≤ 2:=by
        intro v
        exact ((support G.2).degree_le_maxDegree v).trans hm
      have hni:∀ v,∃ w,(support G.2).Adj v w:=by
        intro v
        by_contra! hn
        have hiso:(support G.2).IsIsolated v:=hn
        have hz:(support G.2).degree v = 0:=hiso.degree_eq_zero
        have hpz:0 < Fintype.card {v:Fin (G.1+1) // (support G.2).degree v = 0}:=
          Fintype.card_pos_iff.mpr ⟨⟨v,hz⟩⟩
        change Fintype.card {v:Fin (G.1+1) // (support G.2).degree v = 0} = 0 at h0
        omega
      have hleaf:∃ v,(support G.2).degree v = 1:=by
        change 0 < Fintype.card {v:Fin (G.1+1) // (support G.2).degree v = 1} at h1
        obtain ⟨v⟩:=Fintype.card_pos_iff.mp h1
        exact ⟨v.val,v.property⟩
      have hcard:Fintype.card (Fin (G.1+1)) = n+3:=by simpa using hr
      obtain ⟨g,hg⟩:=extend_path (support G.2) p hpe hd hni hleaf hcard
      have hgs:Function.Surjective g:=
        ((Fintype.bijective_iff_injective_and_card g).mpr ⟨hg.1,by simpa using hcard.symm⟩).2
      exact ⟨g,hg,hgs⟩
end OMA.S_arxiv_1806_09209.z03
namespace OMA.S_arxiv_1806_09209.z03
open z0O
def zdj (m:ℕ) (G:FinDigraph)
    (f:Fin m → Fin (G.1+1)) (hp:PathMap (support G.2) f) (hs:Function.Surjective f):
    z5l m (classOf G):=by
  classical
  induction m using Nat.strong_induction_on generalizing G with
  | h m ih=>
      have hcard:Fintype.card (Fin (G.1+1)) = m:=by
        simpa only [Fintype.card_fin] using (Fintype.card_congr (Equiv.ofBijective f ⟨hp.1,hs⟩)).symm
      have hr:rank (classOf G) = m:=by simpa only [Fintype.card_fin,z2z] using hcard
      rcases m with _ | _ | _ | n
      · obtain ⟨i,hi⟩:=hs 0
        exact Fin.elim0 i
      · exact hr
      · have hd:∀ v,(support G.2).degree v ≤ 1:=by
          intro v
          have hh:=(support G.2).degree_lt_card_verts v
          rw [hcard] at hh
          omega
        have hb:(support G.2).maxDegree ≤ 1:=(support G.2).maxDegree_le_of_forall_degree_le 1 hd
        have ha:(support G.2).Adj (f 0) (f 1):=(hp.2 _ _).mpr (Or.inl rfl)
        have hh:0 < (support G.2).maxDegree:=
          lt_of_lt_of_le ha.degree_pos_left ((support G.2).degree_le_maxDegree _)
        exact ⟨hr,by change (support G.2).maxDegree = 1; omega⟩
      · have hd:=zhP (support G.2) f hp hs
        have hbound:maxD (classOf G) ≤ 2:=(support G.2).maxDegree_le_of_forall_degree_le 2 hd
        have hno:=zfp (support G.2) f hp hs
        have hzero:z1y 0 (classOf G) = 0:=by
          change Fintype.card {v:Fin (G.1+1) // (support G.2).degree v = 0} = 0
          apply Fintype.card_eq_zero_iff.mpr
          refine ⟨?_⟩
          rintro ⟨v,hv⟩
          obtain ⟨w,hw⟩:=hno v
          have hh:=hw.degree_pos_left
          omega
        have hone:0 < z1y 1 (classOf G):=by
          obtain ⟨v,hv⟩:=zks (support G.2) f hp hs
          change 0 < Fintype.card {v:Fin (G.1+1) // (support G.2).degree v = 1}
          exact Fintype.card_pos_iff.mpr ⟨⟨v,hv⟩⟩
        let H:Digraph (Fin (n+2)):=⟨fun i j=>G.2.Adj (f i.castSucc) (f j.castSucc)⟩
        have hH:PathMap (support H) id:=by
          refine ⟨Function.injective_id,?_⟩
          intro i j
          have hh:=hp.2 i.castSucc j.castSucc
          change (f i.castSucc ≠ f j.castSucc ∧ _) ↔ _ at hh
          change (i ≠ j ∧ (G.2.Adj (f i.castSucc) (f j.castSucc) ∨ G.2.Adj (f j.castSucc) (f i.castSucc))) ↔ _
          simpa only [hp.1.ne_iff,(Fin.castSucc_injective (n+2)).ne_iff,Fin.val_castSucc] using hh
        let K:=z4D H
        let e:=z0j (Fin (n+2))
        have hpK:PathMap (support K.2) e:=by
          refine ⟨e.injective,?_⟩
          intro i j
          change (e i ≠ e j ∧ (H.Adj (e.symm (e i)) (e.symm (e j)) ∨ H.Adj (e.symm (e j)) (e.symm (e i)))) ↔ _
          have hh:=hH.2 i j
          change (i ≠ j ∧ (H.Adj i j ∨ H.Adj j i)) ↔ _ at hh
          simpa only [e.injective.ne_iff,Equiv.symm_apply_apply] using hh
        have hh:=ih (n+2) (by omega) K e hpK e.surjective
        have hle:SubLE (classOn H) (classOf G):=by
          rw [← z0q G]
          apply z0x H G.2 (fun i=>f i.castSucc) (hp.1.comp (Fin.castSucc_injective (n+2)))
          intro i j
          rfl
        exact ⟨hr,hbound,hzero,hone,classOn H,hle,hh⟩
end OMA.S_arxiv_1806_09209.z03
namespace OMA.S_arxiv_1806_09209.z03
open z0O
def z3m (m:ℕ) (x:D):Prop:=∃ y,SubLE y x ∧ z5l m y
def zdw (φ:SubLE ≃r SubLE) (hf:∀ x,rank x ≤ 3 → φ x = x)
    (m:ℕ) (x:D):z3m m (φ x) ↔ z3m m x:=by
  constructor
  · rintro ⟨y,hy,hp⟩
    refine ⟨φ.symm y,?_,?_⟩
    · simpa using φ.symm.map_rel_iff.mpr hy
    · exact (zaA φ hf m (φ.symm y)).mp (by simpa using hp)
  · rintro ⟨y,hy,hp⟩
    exact ⟨φ y,φ.map_rel_iff.mpr hy,(zaA φ hf m y).mpr hp⟩
def z4M {V:Type} [Fintype V] [Nonempty V] (G:Digraph V)
    (m:ℕ) (hm:0 < m) (p:Fin m → V) (hp:PathMap (support G) p):
    z3m m (classOn G):=by
  classical
  letI:Nonempty (Fin m):=⟨⟨0,hm⟩⟩
  let H:Digraph (Fin m):=⟨fun i j=>G.Adj (p i) (p j)⟩
  let K:=z4D H
  let e:=z0j (Fin m)
  have hH:PathMap (support H) id:=by
    refine ⟨Function.injective_id,?_⟩
    intro i j
    have hh:=hp.2 i j
    change (p i ≠ p j ∧ (G.Adj (p i) (p j) ∨ G.Adj (p j) (p i))) ↔ _ at hh
    change (i ≠ j ∧ (G.Adj (p i) (p j) ∨ G.Adj (p j) (p i))) ↔ _
    simpa only [hp.1.ne_iff] using hh
  have hK:PathMap (support K.2) e:=by
    refine ⟨e.injective,?_⟩
    intro i j
    change (e i ≠ e j ∧ (H.Adj (e.symm (e i)) (e.symm (e j)) ∨ H.Adj (e.symm (e j)) (e.symm (e i)))) ↔ _
    have hh:=hH.2 i j
    change (i ≠ j ∧ (H.Adj i j ∨ H.Adj j i)) ↔ _ at hh
    simpa only [e.injective.ne_iff,Equiv.symm_apply_apply] using hh
  refine ⟨classOn H,?_,zdj m K e hK e.surjective⟩
  exact z0x H G p hp.1 (fun _ _=>Iff.rfl)
def z6X (m:ℕ) (hm:0 < m) (G:FinDigraph):
    z3m m (classOf G) ↔ ∃ p:Fin m → Fin (G.1+1),PathMap (support G.2) p:=by
  classical
  constructor
  · rintro ⟨y,hy,hpy⟩
    obtain ⟨H,hH⟩:=z13 y
    have hpH:z5l m (classOf H):=by rwa [hH]
    obtain ⟨p,hp,_⟩:=zhQ m H hpH
    have hyH:SubLE (classOf H) (classOf G):=by rwa [hH]
    obtain ⟨f,hfi,he⟩:=(z0v H G).mp hyH
    refine ⟨f ∘ p,⟨hfi.comp hp.1,?_⟩⟩
    intro i j
    change (f (p i) ≠ f (p j) ∧ (G.2.Adj (f (p i)) (f (p j)) ∨ G.2.Adj (f (p j)) (f (p i)))) ↔ _
    rw [hfi.ne_iff,← he,← he]
    exact hp.2 i j
  · rintro ⟨p,hp⟩
    rw [← z0q G]
    exact z4M G.2 m hm p hp
def zkz (N:ℕ) (hN:1 ≤ N) (color:Fin (N+1)) (b c:Prop):
    z3m 4 (classOn (z0V N color b c)):=by
  classical
  let a0:Fin (N+1):=⟨0,Nat.succ_pos N⟩
  let a1:Fin (N+1):=⟨1,by omega⟩
  let p:Fin 4 → Option (Option (Fin (N+1))):=
    ![some (some a1),some (some a0),some none,none]
  apply z4M _ 4 (by decide) p
  constructor
  · intro i j h
    fin_cases i <;> fin_cases j <;> simp_all [p,a0,a1]
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [p,support,z0V,z0C,z0g,a0,a1,z15] <;>
      change (0:ℕ) < 1 <;> decide
end OMA.S_arxiv_1806_09209.z03
namespace z09
open OMA.S_arxiv_1806_09209.z03 z0b z0O
def zfg {V:Type} (a b c d e:V)
    (hab:a ≠ b) (hac:a ≠ c) (had:a ≠ d) (hae:a ≠ e)
    (hbc:b ≠ c) (hbd:b ≠ d) (hbe:b ≠ e)
    (hcd:c ≠ d) (hce:c ≠ e) (hde:d ≠ e):Function.Injective ![a,b,c,d,e]:=by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp_all
def z4K {V:Type} (G:SimpleGraph V)
    {M:ℕ} (f:Fin M → V) (hf:Function.Injective f)
    (hcl:∀ a b,a ≠ b → G.Adj (f a) (f b))
    (p:Fin 4 → V) (hp:PathMap G p) (a b c:Fin M)
    (ha:p 1 = f a) (hb:p 2 = f b) (hc1:c ≠ a) (hc2:c ≠ b)
    (hout0:∀ i,p 0 ≠ f i) (hout3:∀ i,p 3 ≠ f i)
    (hone0:∀ i j,G.Adj (p 0) (f i) → G.Adj (p 0) (f j) → i = j)
    (hone3:∀ i j,G.Adj (p 3) (f i) → G.Adj (p 3) (f j) → i = j):
    ¬z0s G (z0f (mask5 143)):=by
  intro hNo
  have hp01:G.Adj (p 0) (f a):=by rw [← ha]; exact (hp.2 0 1).mpr (Or.inl rfl)
  have hp32:G.Adj (p 3) (f b):=by rw [← hb]; exact (hp.2 3 2).mpr (Or.inr rfl)
  have hpc0:¬G.Adj (p 0) (f c):=fun h=>hc1 (hone0 c a h hp01)
  have hpc3:¬G.Adj (p 3) (f c):=fun h=>hc2 (hone3 c b h hp32)
  have hcp0:¬G.Adj (f c) (p 0):=fun h=>hpc0 h.symm
  have hcp3:¬G.Adj (f c) (p 3):=fun h=>hpc3 h.symm
  have hpc1:G.Adj (p 1) (f c):=by rw [ha]; exact hcl a c hc1.symm
  have hpc2:G.Adj (p 2) (f c):=by rw [hb]; exact hcl b c hc2.symm
  have hcp1:=hpc1.symm
  have hcp2:=hpc2.symm
  have hneq:∀ i j:Fin 4,i ≠ j → p i ≠ p j:=fun i j hij=>hp.1.ne hij
  have h1c:p 1 ≠ f c:=by rw [ha]; exact hf.ne hc1.symm
  have h2c:p 2 ≠ f c:=by rw [hb]; exact hf.ne hc2.symm
  let g:Fin 5 → V:=![p 1,p 2,f c,p 0,p 3]
  apply hNo
  refine ⟨g,zfg _ _ _ _ _ (hneq 1 2 (by decide)) h1c (hneq 1 0 (by decide))
    (hneq 1 3 (by decide)) h2c (hneq 2 0 (by decide)) (hneq 2 3 (by decide))
    (hout0 c).symm (hout3 c).symm (hneq 0 3 (by decide)),?_⟩
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [g,z0f,mask5,z3C,pairIndex5,weight,hp.2,z15,
      hpc0,hpc3,hcp0,hcp3,hpc1,hpc2,hcp1,hcp2]
end z09
namespace z0O
variable {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V)
def zfo {m:ℕ} (p:Fin m → V) (hp:PathMap G p) (i j k:Fin m)
    (hij:G.Adj (p i) (p j)) (hik:G.Adj (p i) (p k)) (hjk:G.Adj (p j) (p k)):False:=by
  have h1:=(hp.2 i j).mp hij
  have h2:=(hp.2 i k).mp hik
  have h3:=(hp.2 j k).mp hjk
  unfold z15 at h1 h2 h3
  omega
def zfq {m:ℕ} (p:Fin m → V) (hp:PathMap G p) (S:Finset V)
    (hcl:∀ u ∈ S,∀ v ∈ S,u ≠ v → G.Adj u v):
    (Finset.univ.filter (fun i=>p i ∈ S)).card ≤ 2:=by
  classical
  by_contra h
  obtain ⟨i,j,k,hi,hj,hk,hij,hik,hjk⟩:=Finset.two_lt_card_iff.mp (by omega:2 < (Finset.univ.filter (fun i=>p i ∈ S)).card)
  have hi':=(Finset.mem_filter.mp hi).2
  have hj':=(Finset.mem_filter.mp hj).2
  have hk':=(Finset.mem_filter.mp hk).2
  exact zfo G p hp i j k (hcl _ hi' _ hj' (hp.1.ne hij))
    (hcl _ hi' _ hk' (hp.1.ne hik)) (hcl _ hj' _ hk' (hp.1.ne hjk))
end z0O
namespace z0O
variable {V:Type} (G:SimpleGraph V)
end z0O
namespace z0O
variable {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V)
def z45 (k:ℕ) (p:Fin (k+2) → V) (hp:PathMap G p)
    (S:Finset V) (hS:∀ u ∈ S,∀ v ∈ S,u ≠ v → G.Adj u v)
    (hout:(Finset.univ \ S).card = k):
    (Finset.univ.filter (fun i=>p i ∈ S)).card = 2 ∧ 
    (Finset.univ.filter (fun i=>p i ∉ S)).image p = Finset.univ \ S:=by
  classical
  let A:=Finset.univ.filter (fun i=>p i ∈ S)
  let C:=Finset.univ.filter (fun i=>p i ∉ S)
  have hd:Disjoint A C:=by
    apply Finset.disjoint_left.mpr
    intro i hi hj
    exact (Finset.mem_filter.mp hj).2 ((Finset.mem_filter.mp hi).2)
  have hcover:A ∪ C = Finset.univ:=by ext i; by_cases hs:p i ∈ S <;> simp [A,C,hs]
  have hcards:A.card+C.card = k+2:=by
    rw [← Finset.card_union_of_disjoint hd,hcover]
    exact Finset.card_fin _
  have hsub:C.image p ⊆ Finset.univ \ S:=by
    intro v hv
    obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp hv
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hi).2⟩
  have hci:(C.image p).card = C.card:=Finset.card_image_of_injective C hp.1
  have hcb:C.card ≤ k:=by
    calc
      C.card = (C.image p).card:=hci.symm
      _ ≤ (Finset.univ \ S).card:=Finset.card_le_card hsub
      _ = k:=hout
  have hab:A.card ≤ 2:=zfq G p hp S hS
  have ha:A.card = 2:=by omega
  have hc:C.card = k:=by omega
  refine ⟨ha,Finset.eq_of_subset_of_card_le hsub ?_⟩
  rw [hout,hci,hc]
end z0O
namespace z09
open z0O z0b
def z3A {V:Type} (G:SimpleGraph V)
    {M:ℕ} (f:Fin M → V) (hf:Function.Injective f)
    (hcl:∀ a b,a ≠ b → G.Adj (f a) (f b)) (p:Fin 4 → V) (hp:PathMap G p)
    (r:Fin M) (hr:p 1 = f r)
    (hout2:∀ i,p 2 ≠ f i) (hout3:∀ i,p 3 ≠ f i)
    (hone:∀ i j,G.Adj (p 2) (f i) → G.Adj (p 2) (f j) → i = j)
    (hNo:z0s G (z0f (mask4 45))):∀ t,¬G.Adj (p 3) (f t):=by
  intro t ht
  have h13:¬G.Adj (p 1) (p 3):=by
    intro h
    have hh:=(hp.2 1 3).mp h
    norm_num [z15] at hh
  have htr:t ≠ r:=by intro h; rw [h,← hr] at ht; exact h13 ht.symm
  have h2r:G.Adj (p 2) (f r):=by
    rw [← hr]
    exact (hp.2 2 1).mpr (Or.inr rfl)
  have h2t:¬G.Adj (p 2) (f t):=fun h=>htr (hone t r h h2r)
  have ht2:¬G.Adj (f t) (p 2):=fun h=>h2t h.symm
  have h1t:G.Adj (p 1) (f t):=by rw [hr]; exact hcl r t htr.symm
  have ht1:=h1t.symm
  have ht3:=ht.symm
  have h31:¬G.Adj (p 3) (p 1):=fun h=>h13 h.symm
  have h1ne:p 1 ≠ f t:=by rw [hr]; exact hf.ne htr.symm
  let g:Fin 4 → V:=![p 1,p 2,p 3,f t]
  apply hNo
  refine ⟨g,z6p _ _ _ _ (hp.1.ne (by decide:(1:Fin 4) ≠ 2))
    (hp.1.ne (by decide:(1:Fin 4) ≠ 3)) h1ne (hp.1.ne (by decide:(2:Fin 4) ≠ 3))
    (hout2 t) (hout3 t),?_⟩
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [g,z0f,mask4,zcQ,pairIndex4,weight,hp.2,z15,h13,h31,h1t,ht1,h2t,ht2,ht,ht3]
end z09
namespace z09
open z0O z0b
def third_fin (M:ℕ) (hM:3 ≤ M) (a b:Fin M):∃ c:Fin M,c ≠ a ∧ c ≠ b:=by
  classical
  by_contra h
  have hs:(Finset.univ:Finset (Fin M)) ⊆ {a,b}:=by
    intro c hc
    by_cases ha:c = a
    · exact Finset.mem_insert.mpr (Or.inl ha)
    · by_cases hb:c = b
      · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr hb))
      · exact (h ⟨c,ha,hb⟩).elim
  have hh:=Finset.card_le_card hs
  have hp:({a,b}:Finset (Fin M)).card ≤ 2:=Finset.card_le_two
  simp only [Finset.card_univ,Fintype.card_fin] at hh
  omega
def zfr {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V)
    (M:ℕ) (hM:3 ≤ M) (f:Fin M → V) (hf:Function.Injective f)
    (hcl:∀ a b,a ≠ b → G.Adj (f a) (f b))
    (p:Fin 4 → V) (hp:PathMap G p)
    (htwo:(Finset.univ.filter (fun i=>p i ∈ Finset.univ.image f)).card = 2)
    (hone:∀ z,(∀ i,z ≠ f i) → ∀ i j,G.Adj z (f i) → G.Adj z (f j) → i = j)
    (hNo:z0s G (z0f (mask5 143))):
    ∃ q:Fin 4 → V,PathMap G q ∧ q 0 ∈ Finset.univ.image f ∧ q 1 ∈ Finset.univ.image f ∧ 
      q 2 ∉ Finset.univ.image f ∧ q 3 ∉ Finset.univ.image f:=by
  classical
  let S:=Finset.univ.image f
  have hnotmid:¬(p 1 ∈ S ∧ p 2 ∈ S ∧ p 0 ∉ S ∧ p 3 ∉ S):=by
    rintro ⟨h1,h2,h0,h3⟩
    obtain ⟨a,_,ha⟩:=Finset.mem_image.mp h1
    obtain ⟨b,_,hb⟩:=Finset.mem_image.mp h2
    obtain ⟨c,hca,hcb⟩:=third_fin M hM a b
    have hout0:∀ i,p 0 ≠ f i:=by
      intro i h
      apply h0
      rw [h]
      exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩
    have hout3:∀ i,p 3 ≠ f i:=by
      intro i h
      apply h3
      rw [h]
      exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩
    exact z4K G f hf hcl p hp a b c ha.symm hb.symm hca hcb
      hout0 hout3 (hone (p 0) hout0) (hone (p 3) hout3) hNo
  have htwo':(Finset.univ.filter (fun i=>p i ∈ S)).card = 2:=htwo
  obtain ⟨i,j,hij,heq⟩:=Finset.card_eq_two.mp htwo'
  have hmem:∀ t:Fin 4,p t ∈ S ↔ t = i ∨ t = j:=by
    intro t
    have hh:=Finset.ext_iff.mp heq t
    simpa only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_insert,Finset.mem_singleton] using hh
  have hi:p i ∈ S:=(hmem i).mpr (Or.inl rfl)
  have hj:p j ∈ S:=(hmem j).mpr (Or.inr rfl)
  obtain ⟨a,_,ha⟩:=Finset.mem_image.mp hi
  obtain ⟨b,_,hb⟩:=Finset.mem_image.mp hj
  have hab:a ≠ b:=by
    intro h
    apply hij
    apply hp.1
    exact ha.symm.trans ((congrArg f h).trans hb)
  have hadj:G.Adj (p i) (p j):=by rw [← ha,← hb]; exact hcl a b hab
  have hcon:=(hp.2 i j).mp hadj
  change ∃ q:Fin 4 → V,PathMap G q ∧ q 0 ∈ S ∧ q 1 ∈ S ∧ q 2 ∉ S ∧ q 3 ∉ S
  have hcases:(p 0 ∈ S ∧ p 1 ∈ S ∧ p 2 ∉ S ∧ p 3 ∉ S) ∨ 
      (p 3 ∈ S ∧ p 2 ∈ S ∧ p 1 ∉ S ∧ p 0 ∉ S):=by
    fin_cases i <;> fin_cases j <;> norm_num [z15] at hcon
    all_goals simp_all [hmem]
  rcases hcases with ⟨h0,h1,h2,h3⟩ | ⟨h3,h2,h1,h0⟩
  · exact ⟨p,hp,h0,h1,h2,h3⟩
  · exact ⟨fun t=>p (Fin.rev t),zgn G p hp,
      by change p 3 ∈ S; exact h3,by change p 2 ∈ S; exact h2,
      by change p 1 ∉ S; exact h1,by change p 0 ∉ S; exact h0⟩
end z09
namespace OMA.S_arxiv_1806_09209.z03
section PendantCliqueBound
variable {V:Type} [Fintype V] [Nonempty V]
def z6d (G:Digraph V) (root:V) (b:Prop) (M:ℕ) (hM:2 ≤ M)
    (hB:z0I (classOn G) M):z0I (classOn (z0C G root b)) M:=by
  classical
  intro x hx hc
  by_cases hr:rank x ≤ M
  · exact hr
  obtain ⟨H,hH⟩:=z13 x
  have hsize:3 ≤ H.1+1:=by have hh:=congrArg rank hH; simp only [z2z] at hh; omega
  have hs:SubLE (classOn H.2) (classOn (z0C G root b)):=by rwa [z0q,hH]
  obtain ⟨f,hf,he⟩:=(z0r H.2 (z0C G root b)).mp hs
  have hcomplete:z26 H.2:=(z64 H).mp (by rwa [hH])
  have hsome:∀ u,∃ v:V,f u = some v:=by
    intro u
    cases hfu:f u with
    | some v=>exact ⟨v,rfl⟩
    | none=>
      have hrange:∀ v,f v = none ∨ f v = some root:=by
        intro v
        cases hfv:f v with
        | none=>exact Or.inl rfl
        | some a=>
          have hvu:v ≠ u:=by intro h; have hh:=h ▸ hfv; rw [hfu] at hh; cases hh
          rcases hcomplete u v hvu.symm with hh | hh
          · have hadj:=(he u v).mp hh
            rw [hfu,hfv] at hadj
            exact hadj.elim
          · have hadj:=(he v u).mp hh
            rw [hfv,hfu] at hadj
            have ha:a = root:=hadj
            exact Or.inr (by simpa only [ha] using hfv)
      let code:Fin (H.1+1) → Fin 2:=fun v=>if f v = none then 0 else 1
      have hci:Function.Injective code:=by
        intro a c h
        apply hf
        rcases hrange a with ha | ha <;> rcases hrange c with hc | hc
        · exact ha.trans hc.symm
        · simp [code,ha,hc] at h
        · simp [code,ha,hc] at h
        · exact ha.trans hc.symm
      have hh:=Fintype.card_le_of_injective code hci
      simp only [Fintype.card_fin] at hh
      omega
  choose g hg using hsome
  have hgi:Function.Injective g:=by
    intro u v h
    apply hf
    rw [hg u,hg v,h]
  have hge:∀ u v,H.2.Adj u v ↔ G.Adj (g u) (g v):=by
    intro u v
    have hh:=he u v
    simpa only [hg u,hg v,z0C] using hh
  have hsub:SubLE x (classOn G):=by
    rw [← hH,← z0q H]
    exact z0x H.2 G g hgi hge
  exact hB x hsub hc
end PendantCliqueBound
def zfz (N:ℕ) (hN:1 ≤ N) (color:Fin (N+1)) (b c:Prop):
    z0I (classOn (z0V N color b c)) (N+1):=
  z6d _ _ _ _ (by omega) (z6x N hN color b)
end OMA.S_arxiv_1806_09209.z03
namespace OMA.S_arxiv_1806_09209.z03
open z0b z09 z0O
def zi4 (N:ℕ) (color:Fin (N+1)) (b c:Prop):
    z2k (support (z0V N color b c)):=
  z1r _ diamond z3S _ _ (zaH N color b)
def z6U (N:ℕ) (hN:2 ≤ N) (color:Fin (N+1)) (b c:Prop)
    [Decidable b] [Decidable c] (G:FinDigraph) (hsize:G.1+1 = N+3)
    (hB:z0I (classOf G) (N+1)) (hD:z2k (support G.2))
    (hBull:z0s (support G.2) (z0f (mask5 143)))
    (hSquare:z0s (support G.2) (z0f (mask4 45)))
    (hnr:NoRecip G.2) (hF:z5t G.2) (hPath:z3m 4 (classOf G))
    (hLeaf:SubLE (classOn (z0g N color b)) (classOf G))
    (hLoops:loopsD (classOf G) = 1+(if b then 1 else 0)+(if c then 1 else 0)):
    classOf G = classOn (z0V N color b c):=by
  classical
  have hLeaf':SubLE (classOn (z0g N color b)) (classOn G.2):=by rwa [z0q]
  obtain ⟨g,hgi,hge⟩:=(z0r (z0g N color b) G.2).mp hLeaf'
  let f:Fin (N+1) → Fin (G.1+1):=fun i=>g (some i)
  let a:=g none
  have hfi:Function.Injective f:=hgi.comp (Option.some_injective _)
  have ha:∀ i,a ≠ f i:=by
    intro i h
    have hh:=hgi h
    cases hh
  have hcomplete:∀ i j,i ≠ j → (support G.2).Adj (f i) (f j):=by
    intro i j hij
    refine ⟨hfi.ne hij,?_⟩
    have hne:i.val ≠ j.val:=fun h=>hij (Fin.ext h)
    rcases Nat.lt_or_gt_of_ne hne with h | h
    · exact Or.inl ((hge (some i) (some j)).mp (Or.inl h))
    · exact Or.inr ((hge (some j) (some i)).mp (Or.inl h))
  let S:=Finset.univ.image f
  have hScl:∀ u ∈ S,∀ v ∈ S,u ≠ v → (support G.2).Adj u v:=by
    intro u hu v hv huv
    obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp hu
    obtain ⟨j,_,rfl⟩:=Finset.mem_image.mp hv
    exact hcomplete i j (fun h=>huv (congrArg f h))
  have hScard:S.card = N+1:=by simpa [S] using Finset.card_image_of_injective Finset.univ hfi
  have hOut:(Finset.univ \ S).card = 2:=by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ S),Finset.card_univ,Fintype.card_fin,hScard,hsize]
    omega
  have hone:∀ z,(∀ i,z ≠ f i) → ∀ i j,(support G.2).Adj z (f i) → (support G.2).Adj z (f j) → i = j:=
    fun z hz=>z1Z G N hB hD f hfi hcomplete z hz
  obtain ⟨p,hp⟩:=(z6X 4 (by decide) G).mp hPath
  have htwo:=(z45 (support G.2) 2 p hp S hScl hOut).1
  obtain ⟨q,hq,hq0,hq1,hq2,hq3⟩:=zfr (support G.2) (N+1) (by omega)
    f hfi hcomplete p hp htwo hone hBull
  obtain ⟨r,_,hr⟩:=Finset.mem_image.mp hq1
  have hout2:∀ i,q 2 ≠ f i:=by
    intro i h
    apply hq2
    rw [h]
    exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩
  have hout3:∀ i,q 3 ≠ f i:=by
    intro i h
    apply hq3
    rw [h]
    exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩
  have hlast:=z3A (support G.2) f hfi hcomplete q hq r hr.symm
    hout2 hout3 (hone (q 2) hout2) hSquare
  have haS:a ∉ S:=by
    intro h
    obtain ⟨i,_,hi⟩:=Finset.mem_image.mp h
    exact ha i hi.symm
  have hfill:=(z45 (support G.2) 2 q hq S hScl hOut).2
  have hamem:a ∈ (Finset.univ.filter (fun i=>q i ∉ S)).image q:=by
    rw [hfill]
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,haS⟩
  obtain ⟨i,hi,hqa⟩:=Finset.mem_image.mp hamem
  have hiout:=(Finset.mem_filter.mp hi).2
  have haeq:q 2 = a ∨ q 3 = a:=by
    fin_cases i
    · exact (hiout hq0).elim
    · exact (hiout hq1).elim
    · exact Or.inl hqa
    · exact Or.inr hqa
  let root:Fin (N+1):=⟨0,Nat.succ_pos N⟩
  have hRoot:G.2.Adj (f root) a:=(hge (some root) none).mp rfl
  have hIncoming:∀ i,¬G.2.Adj a (f i):=fun i h=>(hge none (some i)).mpr h
  have hRootSupp:(support G.2).Adj a (f root):=⟨ha root,Or.inr hRoot⟩
  have hnot3a:q 3 ≠ a:=by
    intro h
    apply hlast root
    simpa only [h] using hRootSupp
  have h2a:q 2 = a:=haeq.resolve_right hnot3a
  let z:=q 3
  have hNoMark:∀ i,¬G.2.Adj z (f i) ∧ ¬G.2.Adj (f i) z:=fun i=>
    ⟨fun h=>hlast i ⟨hout3 i,Or.inl h⟩,fun h=>hlast i ⟨hout3 i,Or.inr h⟩⟩
  have hAZ:(support G.2).Adj a z:=by
    rw [← h2a]
    exact (hq.2 2 3).mpr (Or.inl rfl)
  have hin:¬G.2.Adj z a:=by
    intro hin
    have hout:¬G.2.Adj a z:=fun h=>hnr a z hAZ.1 ⟨h,hin⟩
    exact hF (f root) a z (ha root).symm hAZ.1 (hout3 root).symm
      hRoot hin (hIncoming root) hout (hNoMark root).2 (hNoMark root).1
  have hout:G.2.Adj a z:=hAZ.2.resolve_right hin
  have hz:∀ v,z ≠ g v:=by
    intro v
    cases v with
    | none=>exact hAZ.1.symm
    | some i=>exact hout3 i
  let k:Option (Option (Fin (N+1))) → Fin (G.1+1):=fun v=>v.elim z g
  have hki:Function.Injective k:=by
    intro u v h
    cases u with
    | none=>
      cases v with
      | none=>rfl
      | some v=>exact (hz v h).elim
    | some u=>
      cases v with
      | none=>exact (hz u h.symm).elim
      | some v=>exact congrArg some (hgi h)
  have hkcard:Fintype.card (Option (Option (Fin (N+1)))) = Fintype.card (Fin (G.1+1)):=by
    simp only [Fintype.card_option,Fintype.card_fin,hsize]
  let e:=Equiv.ofBijective k ((Fintype.bijective_iff_injective_and_card k).mpr ⟨hki,hkcard⟩)
  let bit:=G.2.Adj z z
  have he:∀ u v,(z0V N color b bit).Adj u v ↔ G.2.Adj (e u) (e v):=by
    intro u v
    cases u with
    | none=>
      cases v with
      | none=>rfl
      | some v=>
        cases v with
        | none=>exact ⟨False.elim,fun h=>hin h⟩
        | some i=>exact ⟨False.elim,fun h=>(hNoMark i).1 h⟩
    | some u=>
      cases v with
      | some v=>exact hge u v
      | none=>
        cases u with
        | none=>exact ⟨fun _=>hout,fun _=>rfl⟩
        | some i=>
          constructor
          · intro h; cases h
          · intro h; exact ((hNoMark i).2 h).elim
  have hiso:classOf G = classOn (z0V N color b bit):=
    (z0q G).symm.trans (z11 _ G.2 e he).symm
  have hl:loopsD (classOf G) = 1+(if b then 1 else 0)+(if bit then 1 else 0):=
    (congrArg loopsD hiso).trans ((z2X _).trans (male_loops N color b bit))
  have hbit:=Nat.add_left_cancel (hLoops.symm.trans hl)
  have hbc:bit = c:=by
    apply propext
    by_cases hc:c <;> by_cases hb:bit <;>
      simp_all only [hc,hb,ite_true,ite_false,zero_ne_one,one_ne_zero,iff_self]
  simpa only [hbc] using hiso
end OMA.S_arxiv_1806_09209.z03
namespace z09
def z47 {V W U:Type} (G:SimpleGraph V) (H:SimpleGraph W)
    (F:SimpleGraph U) (e:G ≃g H):z0s G F ↔ z0s H F:=by
  constructor
  · intro hG hH
    obtain ⟨f,hfi,he⟩:=hH
    apply hG
    refine ⟨e.symm ∘ f,e.symm.injective.comp hfi,?_⟩
    intro i j
    exact (he i j).trans (e.symm.map_adj_iff).symm
  · intro hH hG
    obtain ⟨f,hfi,he⟩:=hG
    apply hH
    refine ⟨e ∘ f,e.injective.comp hfi,?_⟩
    intro i j
    exact (he i j).trans (e.map_adj_iff).symm
end z09
namespace OMA.S_arxiv_1806_09209.z03
open z0b z09
def male_rank (N:ℕ) (color:Fin (N+1)) (b c:Prop):
    rank (classOn (z0V N color b c)) = N+3:=by
  rw [z0E,Fintype.card_option,Fintype.card_option,Fintype.card_fin]
def male_image (φ:SubLE ≃r SubLE) (hf:∀ x,rank x ≤ 3 → φ x = x)
    (N:ℕ) (hN:2 ≤ N) (color:Fin (N+1)) (b c:Prop):
    φ (classOn (z0V N color b c)) = classOn (z0V N color b c):=by
  classical
  let L:=z0V N color b c
  let S:=classOn L
  let R:=z4D L
  obtain ⟨G,hG⟩:=z13 (φ S)
  have hsize:G.1+1 = N+3:=
    (congrArg rank hG).trans ((z0k φ S).trans (male_rank N color b c))
  have hB:z0I (classOf G) (N+1):=
    (congrArg (fun x=>z0I x (N+1)) hG).mpr
      ((z2K φ hf S (N+1)).mpr (zfz N (by omega) color b c))
  have e:support R.2 ≃g support L:=z69 R.2 L
    (z0j (Option (Option (Fin (N+1))))).symm (fun _ _=>Iff.rfl)
  have hDR:z2k (support R.2):=(zdn _ _ e).mpr (zi4 N color b c)
  have hD:z2k (support G.2):=(z7J φ hf R G hG).mpr hDR
  have hBR:z0s (support R.2) (z0f (mask5 143)):=
    (z47 _ _ _ e).mpr (male_noBull N color b c)
  have hBull:z0s (support G.2) (z0f (mask5 143)):=(noBull_image φ hf R G hG).mpr hBR
  have hSR:z0s (support R.2) (z0f (mask4 45)):=
    (z47 _ _ _ e).mpr (zkw N color b c)
  have hSquare:z0s (support G.2) (z0f (mask4 45)):=(zhW φ hf R G hG).mpr hSR
  have hnr:NoRecip G.2:=(z6S G).mp
    ((congrArg z3e hG).mpr ((z6R φ hf S).mpr
      ((z2D L).mpr (male_noRecip N color b c))))
  have hF:z5t G.2:=(zaC G).mp
    ((congrArg (z44 3 z2h) hG).mpr
      ((z2p φ hf 3 (by decide) (by decide) z2h S).mpr
        ((z6t L).mpr (zkx N color b c))))
  have hPath:z3m 4 (classOf G):=
    (congrArg (z3m 4) hG).mpr ((zdw φ hf 4 S).mpr (zkz N (by omega) color b c))
  have hLeaf:=φ.map_rel_iff.mpr (zky N color b c)
  rw [z51 φ hf N (by omega) color b,← hG] at hLeaf
  have hLoops:loopsD (classOf G) = 1+(if b then 1 else 0)+(if c then 1 else 0):=
    (congrArg loopsD hG).trans ((z7N φ (hf z3K (by decide)) S).trans
      ((z2X L).trans (male_loops N color b c)))
  exact hG.symm.trans (z6U N hN color b c G hsize hB hD hBull hSquare hnr hF hPath hLeaf hLoops)
end OMA.S_arxiv_1806_09209.z03
namespace OMA.S_arxiv_1806_09209.z03
section OneExtraEquiv
variable {V W:Type} [Fintype V] [Fintype W] [Nonempty V] [Nonempty W]
def zgH (f:V → W) (hf:Function.Injective f)
    (hc:Fintype.card W = Fintype.card V+1):
    ∃ e:Option V ≃ W,∀ a,e (some a) = f a:=by
  classical
  obtain ⟨z,hz0,hzu⟩:=Fintype.existsUnique_notMem_image_of_injective_of_card_eq_add_one f hf hc
  have hz:∀ v,z ≠ f v:=by
    intro v h
    exact hz0 (Finset.mem_image.mpr ⟨v,Finset.mem_univ _,h.symm⟩)
  let g:Option V → W:=fun a=>a.elim z f
  have hgi:Function.Injective g:=by
    intro a b h
    cases a with
    | none=>
      cases b with
      | none=>rfl
      | some b=>exact (hz b h).elim
    | some a=>
      cases b with
      | none=>exact (hz a h.symm).elim
      | some b=>exact congrArg some (hf h)
  have hgc:Fintype.card (Option V) = Fintype.card W:=by simpa using hc.symm
  exact ⟨Equiv.ofBijective g ((Fintype.bijective_iff_injective_and_card g).mpr ⟨hgi,hgc⟩),fun _=>rfl⟩
end OneExtraEquiv
end OMA.S_arxiv_1806_09209.z03
namespace OMA.S_arxiv_1806_09209.z03
section MarkedMarkerRigid
variable {I:Type} [Fintype I] [Nonempty I]
def z46 (N:ℕ) (color:I → Fin (N+1))
    (hcolor:Function.Injective color) (G:Digraph I) (hsize:2*Fintype.card I < N+2)
    (i:I) (f:Fin (N+2) → (I × Fin (N+2)) ⊕ I) (hf:Function.Injective f)
    (he:∀ a b,(a.val < b.val ∨ a = b ∧ a = (color i).succ) ↔ 
      (z0o N color G).Adj (f a) (f b)):∀ a,f a = Sum.inl (i,a):=by
  classical
  have hnonroot:∃ u j a,f u = Sum.inl (j,a) ∧ a.val ≠ 0:=by
    by_contra h
    have hzero:∀ u j a,f u = Sum.inl (j,a) → a.val = 0:=by
      intro u j a ha
      by_contra hn
      exact h ⟨u,j,a,ha,hn⟩
    let code:Fin (N+2) → I ⊕ I:=fun u=>match f u with
      | Sum.inl (j,_)=>Sum.inl j
      | Sum.inr j=>Sum.inr j
    have hci:Function.Injective code:=by
      intro u v hcode
      cases hu:f u with
      | inl x=>
        rcases x with ⟨j,a⟩
        cases hv:f v with
        | inl y=>
          rcases y with ⟨k,b⟩
          simp only [code,hu,hv] at hcode
          have hjk:j = k:=Sum.inl.inj hcode
          have hab:a = b:=Fin.ext ((hzero u j a hu).trans (hzero v k b hv).symm)
          apply hf
          rw [hu,hv,hjk,hab]
        | inr k=>
          simp only [code,hu,hv] at hcode
          cases hcode
      | inr j=>
        cases hv:f v with
        | inl y=>
          rcases y with ⟨k,b⟩
          simp only [code,hu,hv] at hcode
          cases hcode
        | inr k=>
          simp only [code,hu,hv] at hcode
          have hjk:j = k:=Sum.inr.inj hcode
          apply hf
          rw [hu,hv,hjk]
    have hh:=Fintype.card_le_of_injective code hci
    simp only [Fintype.card_fin,Fintype.card_sum] at hh
    omega
  obtain ⟨u0,j,a0,hu0,ha0⟩:=hnonroot
  have hpair:∀ a,a ≠ u0 → (z0o N color G).Adj (f u0) (f a) ∨ 
      (z0o N color G).Adj (f a) (f u0):=by
    intro a ha
    have hne:u0.val ≠ a.val:=fun h=>ha (Fin.ext h).symm
    rcases Nat.lt_or_gt_of_ne hne with h | h
    · exact Or.inl ((he u0 a).mp (Or.inl h))
    · exact Or.inr ((he a u0).mp (Or.inl h))
  have hleft:∀ a,∃ v:Fin (N+2),f a = Sum.inl (j,v):=by
    intro a
    by_cases ha:a = u0
    · exact ⟨a0,by rwa [ha]⟩
    have hadj:=hpair a ha
    cases hfa:f a with
    | inl p=>
      rcases p with ⟨k,v⟩
      rw [hu0,hfa] at hadj
      rcases hadj with h | h
      · exact ⟨v,by simpa only [h.1] using hfa⟩
      · exact ⟨v,by simpa only [h.1] using hfa⟩
    | inr k=>
      rw [hu0,hfa] at hadj
      rcases hadj with h | h
      · exact (ha0 h.2).elim
      · exact h.elim
  choose g hg using hleft
  have hgi:Function.Injective g:=by
    intro a b h
    apply hf
    rw [hg a,hg b,h]
  have hge:∀ a b,(a.val < b.val ∨ a = b ∧ a = (color i).succ) ↔ 
      ((g a).val < (g b).val ∨ g a = g b ∧ g a = (color j).succ):=by
    intro a b
    have hh:=he a b
    rw [hg a,hg b] at hh
    simpa only [z0o,true_and] using hh
  have hc:(color i).succ = (color j).succ:=(z31 _ _).mp
    (z38 (G:=z0t (N+1) (color i).succ) (H:=z0t (N+1) (color j).succ) ⟨g,hgi,hge⟩ rfl)
  have hij:i = j:=hcolor (Fin.succ_inj.mp hc)
  have hm:=z18 (m:=N+1) (n:=N+1)
    (p:=fun a=>a = (color i).succ) (q:=fun a=>a = (color j).succ) g hgi hge
  intro a
  have hlo:=z1l g hm a
  have hhi:=z1U g hm a
  have ha:=a.isLt
  have hga:=(g a).isLt
  have hga':g a = a:=Fin.ext (by omega)
  rw [hg a,hga',← hij]
end MarkedMarkerRigid
end OMA.S_arxiv_1806_09209.z03
namespace OMA.S_arxiv_1806_09209.z03
section MarkedOneExtra
variable {I V:Type} [Fintype I] [Nonempty I] [Fintype V] [Nonempty V]
def z6h (N:ℕ) (color:I → Fin (N+1))
    (hcolor:Function.Injective color) (G:Digraph I) (hsize:2*Fintype.card I < N+2)
    (i:I) (H:Digraph V) (hcard:Fintype.card V = N+3)
    (a:Fin (N+2) → V) (ha:Function.Injective a)
    (he:∀ u v,(u.val < v.val ∨ u = v ∧ u = (color i).succ) ↔ H.Adj (a u) (a v))
    (q:V → (I × Fin (N+2)) ⊕ I) (hq:Function.Injective q)
    (hqe:∀ u v,H.Adj u v ↔ (z0o N color G).Adj (q u) (q v)):
    (∃ b:Prop,classOn H = classOn (z0i (z0t (N+1) (color i).succ).2 b)) ∨ 
    classOn H = classOn (z0g (N+1) (color i).succ (G.Adj i i)):=by
  classical
  have hqa:∀ u,q (a u) = Sum.inl (i,u):=z46 N color hcolor G hsize i
    (q ∘ a) (hq.comp ha) (fun u v=>(he u v).trans (hqe (a u) (a v)))
  obtain ⟨e,heq⟩:=zgH a ha (by simpa only [Fintype.card_fin] using hcard)
  let z:=e none
  have hza:∀ u,z ≠ a u:=by
    intro u h
    have hh:(none:Option (Fin (N+2))) = some u:=e.injective (h.trans (heq u).symm)
    cases hh
  have hqz:∀ u,q z ≠ Sum.inl (i,u):=by
    intro u h
    exact hza u (hq (h.trans (hqa u).symm))
  have hiso (hsep:∀ u,¬H.Adj z (a u) ∧ ¬H.Adj (a u) z):
      ∃ b:Prop,classOn H = classOn (z0i (z0t (N+1) (color i).succ).2 b):=by
    refine ⟨H.Adj z z,(z11 _ H e ?_).symm⟩
    intro u v
    cases u with
    | none=>
      cases v with
      | none=>rfl
      | some v=>
        change False ↔ H.Adj z (e (some v))
        rw [heq v]
        exact (iff_false_intro (hsep v).1).symm
    | some u=>
      cases v with
      | none=>
        change False ↔ H.Adj (e (some u)) z
        rw [heq u]
        exact (iff_false_intro (hsep u).2).symm
      | some v=>simpa only [heq u,heq v,z0i,z0t,z6D] using he u v
  cases hz:q z with
  | inl p=>
    rcases p with ⟨j,b⟩
    have hij:i ≠ j:=by
      intro h
      apply hqz b
      simpa only [h] using hz
    left
    apply hiso
    intro u
    constructor
    · intro hadj
      have hh:=(hqe z (a u)).mp hadj
      rw [hz,hqa u] at hh
      exact hij hh.1.symm
    · intro hadj
      have hh:=(hqe (a u) z).mp hadj
      rw [hz,hqa u] at hh
      exact hij hh.1
  | inr j=>
    by_cases hij:i = j
    · subst j
      right
      apply (z11 _ H e ?_).symm
      intro u v
      have hh:=hqe (e u) (e v)
      cases u with
      | none=>
        cases v with
        | none=>
          change G.Adj i i ↔ H.Adj z z
          exact ((hqe z z).trans (by rw [hz]; rfl)).symm
        | some v=>
          rw [heq v] at hh
          rw [hqa v] at hh
          change False ↔ H.Adj z (e (some v))
          rw [heq v]
          exact ((hqe z (a v)).trans (by rw [hz,hqa v]; rfl)).symm
      | some u=>
        rw [heq u] at hh
        cases v with
        | none=>
          rw [hqa u] at hh
          change u.val = 0 ↔ H.Adj (e (some u)) z
          rw [heq u]
          exact (hh.trans (by rw [hz]; simp only [z0o,true_and])).symm
        | some v=>simpa only [heq u,heq v,z0g] using he u v
    · left
      apply hiso
      intro u
      constructor
      · intro hadj
        have hh:=(hqe z (a u)).mp hadj
        rw [hz,hqa u] at hh
        exact hh
      · intro hadj
        have hh:=(hqe (a u) z).mp hadj
        rw [hz,hqa u] at hh
        exact hij hh.1
end MarkedOneExtra
end OMA.S_arxiv_1806_09209.z03
namespace OMA.S_arxiv_1806_09209.z03
def ExtOver (marker:D) (k:ℕ) (y:D):Prop:=rank y = rank marker+k ∧ SubLE marker y
def AllOver (marker:D) (k:ℕ) (P:D → Prop) (x:D):Prop:=
  ∀ y,ExtOver marker k y → SubLE y x → P y
def z70 (φ:SubLE ≃r SubLE) (marker:D) (k:ℕ) (y:D):
    ExtOver (φ marker) k (φ y) ↔ ExtOver marker k y:=by
  simp only [ExtOver,z0k,φ.map_rel_iff]
def zl1 (φ:SubLE ≃r SubLE) (P:D → Prop) (hP:∀ y,P (φ y) ↔ P y)
    (marker:D) (k:ℕ) (x:D):AllOver (φ marker) k P (φ x) ↔ AllOver marker k P x:=by
  constructor
  · intro h y hy hyx
    exact (hP y).mp (h (φ y) ((z70 φ marker k y).mpr hy) (φ.map_rel_iff.mpr hyx))
  · intro h y hy hyx
    have hy':ExtOver marker k (φ.symm y):=
      (z70 φ marker k (φ.symm y)).mp (by simpa only [RelIso.apply_symm_apply] using hy)
    have hyx':SubLE (φ.symm y) x:=by simpa using φ.symm.map_rel_iff.mpr hyx
    have hh:=(hP (φ.symm y)).mpr (h _ hy' hyx')
    simpa only [RelIso.apply_symm_apply] using hh
def z3H (marker left right:D) (k:ℕ) (y:D):Prop:=
  ExtOver marker k y ∧ SubLE left y ∧ SubLE right y
def ReadAt (marker left right:D) (k:ℕ) (P:D → Prop) (x:D):Prop:=
  ∃ y,z3H marker left right k y ∧ P y ∧ SubLE y x
def z6F (φ:SubLE ≃r SubLE) (marker left right:D) (k:ℕ) (y:D):
    z3H (φ marker) (φ left) (φ right) k (φ y) ↔ z3H marker left right k y:=by
  simp only [z3H,z70,φ.map_rel_iff]
def za5 (φ:SubLE ≃r SubLE) (P:D → Prop) (hP:∀ y,P (φ y) ↔ P y)
    (marker left right:D) (k:ℕ) (x:D):
    ReadAt (φ marker) (φ left) (φ right) k P (φ x) ↔ ReadAt marker left right k P x:=by
  constructor
  · rintro ⟨y,hy,hpy,hyx⟩
    refine ⟨φ.symm y,?_,?_,?_⟩
    · exact (z6F φ marker left right k (φ.symm y)).mp
        (by simpa only [RelIso.apply_symm_apply] using hy)
    · exact (hP (φ.symm y)).mp (by simpa only [RelIso.apply_symm_apply] using hpy)
    · simpa using φ.symm.map_rel_iff.mpr hyx
  · rintro ⟨y,hy,hpy,hyx⟩
    exact ⟨φ y,(z6F φ marker left right k y).mpr hy,(hP y).mpr hpy,φ.map_rel_iff.mpr hyx⟩
def z1J (marker left right x:D):Prop:=ReadAt marker left right 1 (fun _=>True) x
def zkn (marker left right tail x:D):Prop:=ReadAt marker left right 2 (SubLE tail) x
def BidiAt (marker left right x:D):Prop:=ReadAt marker left right 2 (fun y=>¬z3e y) x
def z9B (φ:SubLE ≃r SubLE) (marker left right:D)
    (hm:φ marker = marker) (hl:φ left = left) (hr:φ right = right) (x:D):
    z1J marker left right (φ x) ↔ z1J marker left right x:=by
  simpa only [z1J,hm,hl,hr] using za5 φ (fun _=>True) (fun _=>Iff.rfl) marker left right 1 x
def zhU (φ:SubLE ≃r SubLE) (marker left right tail:D)
    (hm:φ marker = marker) (hl:φ left = left) (hr:φ right = right) (ht:φ tail = tail) (x:D):
    zkn marker left right tail (φ x) ↔ zkn marker left right tail x:=by
  have hp:∀ y,SubLE tail (φ y) ↔ SubLE tail y:=by
    intro y
    have hh:SubLE (φ tail) (φ y) ↔ SubLE tail y:=φ.map_rel_iff
    simpa only [ht] using hh
  simpa only [zkn,hm,hl,hr] using za5 φ (SubLE tail) hp marker left right 2 x
def bidiAt_image (φ:SubLE ≃r SubLE) (hf:∀ y,rank y ≤ 3 → φ y = y)
    (marker left right:D) (hm:φ marker = marker) (hl:φ left = left) (hr:φ right = right) (x:D):
    BidiAt marker left right (φ x) ↔ BidiAt marker left right x:=by
  have hp:∀ y,(¬z3e (φ y)) ↔ ¬z3e y:=fun y=>not_congr (z6R φ hf y)
  simpa only [BidiAt,hm,hl,hr] using za5 φ (fun y=>¬z3e y) hp marker left right 2 x
end OMA.S_arxiv_1806_09209.z03
namespace OMA.S_arxiv_1806_09209.z03
def z27 (N:ℕ) (color:Fin (N+1)) (bit:Prop) (y:D):Prop:=
  (∃ b:Prop,y = classOn (z0i (z0t N color).2 b)) ∨ 
    y = classOn (z0g N color bit)
def zgl (φ:SubLE ≃r SubLE) (N:ℕ) (color:Fin (N+1)) (bit:Prop)
    (hiso:∀ b:Prop,φ (classOn (z0i (z0t N color).2 b)) = 
      classOn (z0i (z0t N color).2 b))
    (hleaf:φ (classOn (z0g N color bit)) = classOn (z0g N color bit)) (y:D):
    z27 N color bit (φ y) ↔ z27 N color bit y:=by
  constructor
  · rintro (⟨b,hb⟩|hl)
    · exact Or.inl ⟨b,φ.injective (hb.trans (hiso b).symm)⟩
    · exact Or.inr (φ.injective (hl.trans hleaf.symm))
  · rintro (⟨b,rfl⟩|rfl)
    · exact Or.inl ⟨b,hiso b⟩
    · exact Or.inr hleaf
section MarkedAllowedOne
variable {I:Type} [Fintype I] [Nonempty I]
def zkv (N:ℕ) (color:I → Fin (N+1))
    (hcolor:Function.Injective color) (G:Digraph I) (hsize:2*Fintype.card I < N+2) (i:I):
    AllOver (classOn (z0t (N+1) (color i).succ).2) 1
      (z27 (N+1) (color i).succ (G.Adj i i)) (classOn (z0o N color G)):=by
  intro y hy hyx
  obtain ⟨H,hH⟩:=z0u y
  have hcy:classOn H.2 = y:=(z0q H).trans hH
  have hcard:Fintype.card (Fin (H.1+1)) = N+3:=by
    have hrm:rank (classOn (z0t (N+1) (color i).succ).2) = N+2:=by
      rw [z0E]
      exact Fintype.card_fin _
    calc
      Fintype.card (Fin (H.1+1)) = rank (classOn H.2):=(z0E _).symm
      _ = rank y:=congrArg rank hcy
      _ = N+3:=by simpa only [hrm] using hy.1
  have hmarker:SubLE (classOn (z0t (N+1) (color i).succ).2) (classOn H.2):=by
    rw [hcy]
    exact hy.2
  obtain ⟨a,ha,he⟩:=(z0r _ _).mp hmarker
  have hsub:SubLE (classOn H.2) (classOn (z0o N color G)):=by
    rwa [hcy]
  obtain ⟨q,hq,hqe⟩:=(z0r _ _).mp hsub
  have he':∀ u v,(u.val < v.val ∨ u = v ∧ u = (color i).succ) ↔ H.2.Adj (a u) (a v):=he
  have hh:=z6h N color hcolor G hsize i H.2 hcard a ha he' q hq hqe
  exact (congrArg (z27 (N+1) (color i).succ (G.Adj i i)) hcy).mp hh
end MarkedAllowedOne
end OMA.S_arxiv_1806_09209.z03
namespace OMA.S_arxiv_1806_09209.z03
section IsolatedCongr
variable {V W:Type} [Fintype V] [Fintype W] [Nonempty V] [Nonempty W]
def z5d (G:Digraph V) (H:Digraph W) (e:V ≃ W)
    (he:∀ u v,G.Adj u v ↔ H.Adj (e u) (e v)) (b:Prop):
    classOn (z0i G b) = classOn (z0i H b):=by
  apply z11 _ _ (Equiv.optionCongr e)
  intro u v
  cases u with
  | none=>cases v <;> rfl
  | some u=>
    cases v with
    | none=>rfl
    | some v=>exact he u v
end IsolatedCongr
def z7H (φ:SubLE ≃r SubLE) (hf:∀ y,rank y ≤ 3 → φ y = y)
    (N:ℕ) (color:Fin (N+1)) (b:Prop):
    φ (classOn (z0i (z0t N color).2 b)) = classOn (z0i (z0t N color).2 b):=by
  let c:Unit → Fin (N+1):=fun _=>color
  let e:Unit × Fin (N+1) ≃ Fin (N+1):={
    toFun:=Prod.snd
    invFun:=fun v=>((),v)
    left_inv:=by
      rintro ⟨u,v⟩
      cases u
      rfl
    right_inv:=fun _=>rfl }
  have he:∀ u v,(z0e N c).Adj u v ↔ (z0t N color).2.Adj (e u) (e v):=by
    rintro ⟨a,u⟩ ⟨b,v⟩
    cases a
    cases b
    change (Unit.unit = Unit.unit ∧ _) ↔ _
    simp only [true_and]
    rfl
  have hcong:=z5d (z0e N c) (z0t N color).2 e he b
  have hfix:=z3p φ hf N c (fun u v h=>Subsingleton.elim _ _) b
  exact (congrArg φ hcong.symm).trans (hfix.trans hcong)
end OMA.S_arxiv_1806_09209.z03
namespace OMA.S_arxiv_1806_09209.z03
section MarkedAllOneImage
variable {I:Type} [Fintype I] [Nonempty I]
def zab (φ:SubLE ≃r SubLE) (hf:∀ x,rank x ≤ 3 → φ x = x)
    (N:ℕ) (hN:1 ≤ N) (color:I → Fin (N+1))
    (hcolor:Function.Injective color) (G:Digraph I) (hsize:2*Fintype.card I < N+2) (i:I):
    AllOver (classOn (z0t (N+1) (color i).succ).2) 1
      (z27 (N+1) (color i).succ (G.Adj i i)) (φ (classOn (z0o N color G))):=by
  have hm:φ (classOn (z0t (N+1) (color i).succ).2) = classOn (z0t (N+1) (color i).succ).2:=by
    rw [z0q]
    exact z3c φ hf (N+1) (color i).succ
  have hp:∀ y,z27 (N+1) (color i).succ (G.Adj i i) (φ y) ↔ 
      z27 (N+1) (color i).succ (G.Adj i i) y:=
    zgl φ (N+1) (color i).succ (G.Adj i i)
      (z7H φ hf (N+1) (color i).succ)
      (z51 φ hf (N+1) (by omega) (color i).succ (G.Adj i i))
  have hh:=zl1 φ _ hp (classOn (z0t (N+1) (color i).succ).2) 1
    (classOn (z0o N color G))
  rw [hm] at hh
  exact hh.mpr (zkv N color hcolor G hsize i)
end MarkedAllOneImage
end OMA.S_arxiv_1806_09209.z03
namespace OMA.S_arxiv_1806_09209.z03
section WeakMarkedGraph
variable {I E:Type} [Fintype I] [Nonempty I] [Fintype E]
def z06 (N:ℕ) (color:I → Fin (N+1)) (G:Digraph E) (attach:I → E → Prop):
    Digraph ((I × Fin (N+2)) ⊕ E) where
  Adj u v:=match u,v with
    | Sum.inl (i,a),Sum.inl (j,b)=>i = j ∧ (a.val < b.val ∨ a = b ∧ a = (color i).succ)
    | Sum.inl (i,a),Sum.inr e=>attach i e ∧ a.val = 0
    | Sum.inr _,Sum.inl _=>False
    | Sum.inr e,Sum.inr f=>G.Adj e f
def z1S (N:ℕ) (color:I → Fin (N+1))
    (hcolor:Function.Injective color) (G:Digraph E) (attach:I → E → Prop)
    (hsize:Fintype.card I+Fintype.card E < N+2)
    (i:I) (f:Fin (N+2) → (I × Fin (N+2)) ⊕ E) (hf:Function.Injective f)
    (he:∀ a b,(a.val < b.val ∨ a = b ∧ a = (color i).succ) ↔ 
      (z06 N color G attach).Adj (f a) (f b)):∀ a,f a = Sum.inl (i,a):=by
  classical
  have hnonroot:∃ u j a,f u = Sum.inl (j,a) ∧ a.val ≠ 0:=by
    by_contra h
    have hzero:∀ u j a,f u = Sum.inl (j,a) → a.val = 0:=by
      intro u j a ha
      by_contra hn
      exact h ⟨u,j,a,ha,hn⟩
    let code:Fin (N+2) → I ⊕ E:=fun u=>match f u with
      | Sum.inl (j,_)=>Sum.inl j
      | Sum.inr j=>Sum.inr j
    have hci:Function.Injective code:=by
      intro u v hcode
      cases hu:f u with
      | inl x=>
        rcases x with ⟨j,a⟩
        cases hv:f v with
        | inl y=>
          rcases y with ⟨k,b⟩
          simp only [code,hu,hv] at hcode
          have hjk:j = k:=Sum.inl.inj hcode
          have hab:a = b:=Fin.ext ((hzero u j a hu).trans (hzero v k b hv).symm)
          apply hf
          rw [hu,hv,hjk,hab]
        | inr k=>
          simp only [code,hu,hv] at hcode
          cases hcode
      | inr j=>
        cases hv:f v with
        | inl y=>
          rcases y with ⟨k,b⟩
          simp only [code,hu,hv] at hcode
          cases hcode
        | inr k=>
          simp only [code,hu,hv] at hcode
          have hjk:j = k:=Sum.inr.inj hcode
          apply hf
          rw [hu,hv,hjk]
    have hh:=Fintype.card_le_of_injective code hci
    simp only [Fintype.card_fin,Fintype.card_sum] at hh
    omega
  obtain ⟨u0,j,a0,hu0,ha0⟩:=hnonroot
  have hpair:∀ a,a ≠ u0 → (z06 N color G attach).Adj (f u0) (f a) ∨ 
      (z06 N color G attach).Adj (f a) (f u0):=by
    intro a ha
    have hne:u0.val ≠ a.val:=fun h=>ha (Fin.ext h).symm
    rcases Nat.lt_or_gt_of_ne hne with h | h
    · exact Or.inl ((he u0 a).mp (Or.inl h))
    · exact Or.inr ((he a u0).mp (Or.inl h))
  have hleft:∀ a,∃ v:Fin (N+2),f a = Sum.inl (j,v):=by
    intro a
    by_cases ha:a = u0
    · exact ⟨a0,by rwa [ha]⟩
    have hadj:=hpair a ha
    cases hfa:f a with
    | inl p=>
      rcases p with ⟨k,v⟩
      rw [hu0,hfa] at hadj
      rcases hadj with h | h
      · exact ⟨v,by simpa only [h.1] using hfa⟩
      · exact ⟨v,by simpa only [h.1] using hfa⟩
    | inr k=>
      rw [hu0,hfa] at hadj
      rcases hadj with h | h
      · exact (ha0 h.2).elim
      · exact h.elim
  choose g hg using hleft
  have hgi:Function.Injective g:=by
    intro a b h
    apply hf
    rw [hg a,hg b,h]
  have hge:∀ a b,(a.val < b.val ∨ a = b ∧ a = (color i).succ) ↔ 
      ((g a).val < (g b).val ∨ g a = g b ∧ g a = (color j).succ):=by
    intro a b
    have hh:=he a b
    rw [hg a,hg b] at hh
    simpa only [z06,true_and] using hh
  have hc:(color i).succ = (color j).succ:=(z31 _ _).mp
    (z38 (G:=z0t (N+1) (color i).succ) (H:=z0t (N+1) (color j).succ) ⟨g,hgi,hge⟩ rfl)
  have hij:i = j:=hcolor (Fin.succ_inj.mp hc)
  have hm:=z18 (m:=N+1) (n:=N+1)
    (p:=fun a=>a = (color i).succ) (q:=fun a=>a = (color j).succ) g hgi hge
  intro a
  have hlo:=z1l g hm a
  have hhi:=z1U g hm a
  have ha:=a.isLt
  have hga:=(g a).isLt
  have hga':g a = a:=Fin.ext (by omega)
  rw [hg a,hga',← hij]
end WeakMarkedGraph
end OMA.S_arxiv_1806_09209.z03
namespace OMA.S_arxiv_1806_09209.z03
def z0P (N:ℕ) (color:Fin (N+1)) (attach bit:Prop):
    Digraph (Option (Fin (N+2))) where
  Adj u v:=match u,v with
    | some a,some b=>a.val < b.val ∨ a = b ∧ a = color.succ
    | some a,none=>attach ∧ a.val = 0
    | none,some _=>False
    | none,none=>bit
def z2n (N:ℕ):Option (Fin (N+2)) ≃ (Unit × Fin (N+2)) ⊕ Unit where
  toFun v:=match v with | some a=>Sum.inl ((),a) | none=>Sum.inr ()
  invFun v:=match v with | Sum.inl (_,a)=>some a | Sum.inr _=>none
  left_inv v:=by cases v <;> rfl
  right_inv v:=by
    cases v with
    | inl p=>rcases p with ⟨u,a⟩; cases u; rfl
    | inr u=>cases u; rfl
def zfm (N:ℕ) (color:Fin (N+1)) (attach bit:Prop):
    ∀ u v,(z0P N color attach bit).Adj u v ↔ 
      (z06 N (fun _:Unit=>color) (⟨fun _ _:Unit=>bit⟩:Digraph Unit)
        (fun _ _=>attach)).Adj (z2n N u) (z2n N v):=by
  intro u v
  cases u <;> cases v <;> simp only [z0P,z06,z2n,Equiv.coe_fn_mk,true_and]
def z5P (N:ℕ) (hN:1 ≤ N) (color:Fin (N+1)) (attach bit:Prop)
    (f:Fin (N+2) → Option (Fin (N+2))) (hf:Function.Injective f)
    (he:∀ a b,(a.val < b.val ∨ a = b ∧ a = color.succ) ↔ (z0P N color attach bit).Adj (f a) (f b)):
    ∀ a,f a = some a:=by
  have hh:=z1S N (fun _:Unit=>color) (fun _ _ _=>Subsingleton.elim _ _)
    (⟨fun _ _:Unit=>bit⟩:Digraph Unit) (fun _ _=>attach)
    (by simp only [Fintype.card_unit]; omega) () ((z2n N) ∘ f)
    ((z2n N).injective.comp hf)
    (fun a b=>(he a b).trans (zfm N color attach bit (f a) (f b)))
  intro a
  exact (z2n N).injective (hh a)
end OMA.S_arxiv_1806_09209.z03
namespace OMA.S_arxiv_1806_09209.z03
def z5k (N:ℕ) (hN:1 ≤ N) (color:Fin (N+1)) (attach bit:Prop)
    (H:Digraph (Option (Fin (N+2))))
    (hmarker:∀ a b,(a.val < b.val ∨ a = b ∧ a = color.succ) ↔ H.Adj (some a) (some b))
    (hclass:classOn H = classOn (z0P N color attach bit)):
    (H.Adj none none ↔ bit) ∧ (∀ a,¬H.Adj none (some a)) ∧ 
      (∀ a,H.Adj (some a) none ↔ attach ∧ a.val = 0):=by
  have hs:SubLE (classOn H) (classOn (z0P N color attach bit)):=by
    rw [hclass]
    exact zkq _
  obtain ⟨q,hq,hqe⟩:=(z0r _ _).mp hs
  have hsome:∀ a,q (some a) = some a:=z5P N hN color attach bit
    (q ∘ some) (hq.comp (Option.some_injective _)) (fun a b=>(hmarker a b).trans (hqe _ _))
  have hnone:q none = none:=by
    cases hh:q none with
    | none=>rfl
    | some a=>
      have hh':(none:Option (Fin (N+2))) = some a:=hq (hh.trans (hsome a).symm)
      cases hh'
  refine ⟨?_,?_,?_⟩
  · simpa only [hnone,z0P] using hqe none none
  · intro a ha
    have hh:=(hqe none (some a)).mp ha
    simpa only [hnone,hsome a,z0P] using hh
  · intro a
    simpa only [hnone,hsome a,z0P] using hqe (some a) none
end OMA.S_arxiv_1806_09209.z03
namespace OMA.S_arxiv_1806_09209.z03
def zcA (N:ℕ) (color:Fin (N+1)) (b:Prop):
    classOn (z0i (z0t (N+1) color.succ).2 b) = classOn (z0P N color False b):=by
  apply z11 _ _ (Equiv.refl _)
  intro u v
  change (z0i (z0t (N+1) color.succ).2 b).Adj u v ↔ (z0P N color False b).Adj u v
  cases u <;> cases v <;> simp [z0i,z0t,z6D,z0P]
def zi6 (N:ℕ) (color:Fin (N+1)) (b:Prop):
    classOn (z0g (N+1) color.succ b) = classOn (z0P N color True b):=by
  apply z11 _ _ (Equiv.refl _)
  intro u v
  change (z0g (N+1) color.succ b).Adj u v ↔ (z0P N color True b).Adj u v
  cases u <;> cases v <;> simp [z0g,z0P]
def z6n (N:ℕ) (hN:1 ≤ N) (color:Fin (N+1)) (bit:Prop)
    (H:Digraph (Option (Fin (N+2))))
    (hmarker:∀ a b,(a.val < b.val ∨ a = b ∧ a = color.succ) ↔ H.Adj (some a) (some b))
    (hAllow:z27 (N+1) color.succ bit (classOn H)):
    (∀ a,¬H.Adj none (some a)) ∧ 
      ((∀ a,¬H.Adj (some a) none) ∨ 
       ((H.Adj none none ↔ bit) ∧ (∀ a,H.Adj (some a) none ↔ a.val = 0))):=by
  rcases hAllow with ⟨b,hb⟩ | hb
  · have hh:=z5k N hN color False b H hmarker (hb.trans (zcA N color b))
    refine ⟨hh.2.1,Or.inl ?_⟩
    intro a ha
    exact ((hh.2.2 a).mp ha).1
  · have hh:=z5k N hN color True bit H hmarker (hb.trans (zi6 N color bit))
    refine ⟨hh.2.1,Or.inr ⟨hh.1,?_⟩⟩
    intro a
    simpa only [true_and] using hh.2.2 a
end OMA.S_arxiv_1806_09209.z03
namespace OMA.S_arxiv_1806_09209.z03
section AllOneAttachment
variable {V:Type} [Fintype V] [Nonempty V]
def zfc (N:ℕ) (hN:1 ≤ N) (color:Fin (N+1)) (bit:Prop)
    (H:Digraph V)
    (hAll:AllOver (classOn (z0t (N+1) color.succ).2) 1
      (z27 (N+1) color.succ bit) (classOn H))
    (f:Fin (N+2) → V) (hf:Function.Injective f)
    (hfe:∀ a b,(a.val < b.val ∨ a = b ∧ a = color.succ) ↔ H.Adj (f a) (f b))
    (z:V) (hz:∀ a,z ≠ f a):
    (∀ a,¬H.Adj z (f a)) ∧ 
      ((∀ a,¬H.Adj (f a) z) ∨ 
       ((H.Adj z z ↔ bit) ∧ (∀ a,H.Adj (f a) z ↔ a.val = 0))):=by
  let e:Option (Fin (N+2)) → V:=fun a=>a.elim z f
  let K:Digraph (Option (Fin (N+2))):=⟨fun a b=>H.Adj (e a) (e b)⟩
  have hei:Function.Injective e:=by
    intro a b h
    cases a with
    | none=>
      cases b with
      | none=>rfl
      | some b=>exact (hz b h).elim
    | some a=>
      cases b with
      | none=>exact (hz a h.symm).elim
      | some b=>exact congrArg some (hf h)
  have hsub:SubLE (classOn K) (classOn H):=z0x K H e hei (fun _ _=>Iff.rfl)
  have hmark:SubLE (classOn (z0t (N+1) color.succ).2) (classOn K):=
    z0x _ K some (Option.some_injective _) hfe
  have hr:rank (classOn K) = rank (classOn (z0t (N+1) color.succ).2)+1:=by
    rw [z0E,z0E,Fintype.card_option]
    rfl
  have hallow:=hAll _ ⟨hr,hmark⟩ hsub
  exact z6n N hN color bit K hfe hallow
end AllOneAttachment
end OMA.S_arxiv_1806_09209.z03
namespace OMA.S_arxiv_1806_09209.z03
abbrev Outside {A V:Type} (f:A → V):={v:V // ∀ a,v ≠ f a}
noncomputable instance outsideFintype {A V:Type} [Fintype V] (f:A → V):Fintype (Outside f):=by
  classical
  infer_instance
noncomputable def z24 {A V:Type} (f:A → V) (hf:Function.Injective f):
    A ⊕ Outside f ≃ V:=by
  classical
  let g:A ⊕ Outside f → V:=Sum.elim f Subtype.val
  apply Equiv.ofBijective g
  constructor
  · intro a b h
    cases a with
    | inl a=>
      cases b with
      | inl b=>exact congrArg Sum.inl (hf h)
      | inr b=>exact (b.2 a h.symm).elim
    | inr a=>
      cases b with
      | inl b=>exact (a.2 b h).elim
      | inr b=>exact congrArg Sum.inr (Subtype.ext h)
  · intro v
    by_cases h:∃ a,f a = v
    · obtain ⟨a,ha⟩:=h
      exact ⟨Sum.inl a,ha⟩
    · exact ⟨Sum.inr ⟨v,fun a ha=>h ⟨a,ha.symm⟩⟩,rfl⟩
@[simp] theorem jointSplitEquiv_inl {A V:Type} (f:A → V) (hf:Function.Injective f) (a:A):
    z24 f hf (Sum.inl a) = f a:=rfl
@[simp] theorem jointSplitEquiv_inr {A V:Type} (f:A → V) (hf:Function.Injective f) (v:Outside f):
    z24 f hf (Sum.inr v) = v.val:=rfl
def outside_card {A V:Type} [Fintype A] [Fintype V] (f:A → V) (hf:Function.Injective f):
    Fintype.card A+Fintype.card (Outside f) = Fintype.card V:=by
  simpa only [Fintype.card_sum] using Fintype.card_congr (z24 f hf)
end OMA.S_arxiv_1806_09209.z03
namespace OMA.S_arxiv_1806_09209.z03
section WeakSplit
variable {I V:Type} [Fintype I] [Nonempty I] [Fintype V] [Nonempty V]
def zcP (H:Digraph V) {N:ℕ} (f:I × Fin (N+2) → V):Digraph (Outside f):=
  ⟨fun u v=>H.Adj u.val v.val⟩
def z4y (N:ℕ) (H:Digraph V) (f:I × Fin (N+2) → V) (i:I) (e:Outside f):Prop:=
  H.Adj (f (i,0)) e.val
def zcU (N:ℕ) (hN:1 ≤ N) (color:I → Fin (N+1)) (bit:I → Prop)
    (H:Digraph V) (f:I × Fin (N+2) → V) (hf:Function.Injective f)
    (he:∀ u v,(z0e (N+1) (fun i=>(color i).succ)).Adj u v ↔ H.Adj (f u) (f v))
    (hA:∀ i,AllOver (classOn (z0t (N+1) (color i).succ).2) 1
      (z27 (N+1) (color i).succ (bit i)) (classOn H)):
    ∀ u v,(z06 N color (zcP H f) (z4y N H f)).Adj u v ↔ 
      H.Adj (z24 f hf u) (z24 f hf v):=by
  have ha (i:I) (e:Outside f):=zfc N hN (color i) (bit i) H (hA i)
    (fun a=>f (i,a)) (fun _ _ h=>congrArg Prod.snd (hf h))
    (fun a b=>by simpa only [z0e,true_and] using he (i,a) (i,b)) e.val
    (fun a=>e.2 (i,a))
  have hroot (i:I) (e:Outside f) (a:Fin (N+2)):
      H.Adj (f (i,a)) e.val ↔ z4y N H f i e ∧ a.val = 0:=by
    rcases (ha i e).2 with hn | ⟨hb,hr⟩
    · constructor
      · intro h
        exact (hn a h).elim
      · intro h
        exact (hn 0 h.1).elim
    · have hz:z4y N H f i e:=(hr 0).mpr rfl
      constructor
      · intro h
        exact ⟨hz,(hr a).mp h⟩
      · intro h
        exact (hr a).mpr h.2
  intro u v
  cases u with
  | inl u=>
    rcases u with ⟨i,a⟩
    cases v with
    | inl v=>exact he (i,a) v
    | inr e=>exact (hroot i e a).symm
  | inr e=>
    cases v with
    | inl v=>
      rcases v with ⟨i,a⟩
      exact (iff_false_intro ((ha i e).1 a)).symm
    | inr e'=>rfl
def zfe (N:ℕ) (hN:1 ≤ N) (color:I → Fin (N+1)) (bit:I → Prop)
    (H:Digraph V) (f:I × Fin (N+2) → V) (hf:Function.Injective f)
    (he:∀ u v,(z0e (N+1) (fun i=>(color i).succ)).Adj u v ↔ H.Adj (f u) (f v))
    (hA:∀ i,AllOver (classOn (z0t (N+1) (color i).succ).2) 1
      (z27 (N+1) (color i).succ (bit i)) (classOn H)):
    classOn (z06 N color (zcP H f) (z4y N H f)) = classOn H:=
  z11 _ _ (z24 f hf) (zcU N hN color bit H f hf he hA)
end WeakSplit
end OMA.S_arxiv_1806_09209.z03
namespace OMA.S_arxiv_1806_09209.z03
section WeakLabels
variable {I E:Type} [Fintype I] [Nonempty I] [Fintype E]
def z4v (N:ℕ) (color:I → Fin (N+1)) (hcolor:Function.Injective color)
    (G:Digraph E) (attach:I → E → Prop) (hsize:Fintype.card I+Fintype.card E < N+2)
    (i:I) (bit:Prop) (f:Option (Fin (N+2)) → (I × Fin (N+2)) ⊕ E)
    (hf:Function.Injective f)
    (he:∀ u v,(z0g (N+1) (color i).succ bit).Adj u v ↔ 
      (z06 N color G attach).Adj (f u) (f v)):
    ∃ e:E,f none = Sum.inr e ∧ attach i e ∧ (G.Adj e e ↔ bit) ∧ 
      ∀ a,f (some a) = Sum.inl (i,a):=by
  have hmarker:∀ a,f (some a) = Sum.inl (i,a):=
    z1S N color hcolor G attach hsize i (fun a=>f (some a))
      (hf.comp (Option.some_injective _)) (fun a b=>he (some a) (some b))
  have harc:(z06 N color G attach).Adj (f (some 0)) (f none):=
    (he (some 0) none).mp rfl
  cases hn:f none with
  | inl p=>
    rcases p with ⟨j,a⟩
    rw [hmarker 0,hn] at harc
    have hij:i = j:=harc.1
    have heq:f none = f (some a):=by rw [hn,hmarker a,hij]
    have hh:(none:Option (Fin (N+2))) = some a:=hf heq
    cases hh
  | inr e=>
    refine ⟨e,rfl,?_,?_,hmarker⟩
    · rw [hmarker 0,hn] at harc
      exact harc.1
    · have hh:=he none none
      rw [hn] at hh
      exact hh.symm
def z1E (N:ℕ) (color:I → Fin (N+1)) (hcolor:Function.Injective color)
    (G:Digraph E) (attach:I → E → Prop) (hsize:Fintype.card I+Fintype.card E < N+2)
    (label:I → E) (hlabel:∀ i e,attach i e ↔ e = label i)
    (i:I) (bit:Prop) (f:Option (Fin (N+2)) → (I × Fin (N+2)) ⊕ E)
    (hf:Function.Injective f)
    (he:∀ u v,(z0g (N+1) (color i).succ bit).Adj u v ↔ 
      (z06 N color G attach).Adj (f u) (f v)):
    f none = Sum.inr (label i) ∧ ∀ a,f (some a) = Sum.inl (i,a):=by
  obtain ⟨e,he,hA,hbit,hm⟩:=z4v N color hcolor G attach hsize i bit f hf he
  exact ⟨he.trans (congrArg Sum.inr ((hlabel i e).mp hA)),hm⟩
def z86 (N:ℕ) (color:I → Fin (N+1)) (hcolor:Function.Injective color)
    (G:Digraph E) (attach:I → E → Prop) (hsize:Fintype.card I+Fintype.card E < N+2)
    (i:I) (bit:Prop)
    (hsub:SubLE (classOn (z0g (N+1) (color i).succ bit))
      (classOn (z06 N color G attach))):
    ∃ e:E,attach i e ∧ (G.Adj e e ↔ bit):=by
  obtain ⟨f,hf,he⟩:=(z0r _ _).mp hsub
  obtain ⟨e,_,ha,hb,_⟩:=z4v N color hcolor G attach hsize i bit f hf he
  exact ⟨e,ha,hb⟩
def z85 (N:ℕ) (color:I → Fin (N+1)) (hcolor:Function.Injective color)
    (G:Digraph E) (attach:I → E → Prop) (hsize:Fintype.card I+Fintype.card E < N+2)
    (label:I → E) (hlabel:∀ i e,attach i e ↔ e = label i)
    (i:I) (b c:Prop)
    (f:Option (Option (Fin (N+2))) → (I × Fin (N+2)) ⊕ E) (hf:Function.Injective f)
    (he:∀ u v,(z0V (N+1) (color i).succ b c).Adj u v ↔ 
      (z06 N color G attach).Adj (f u) (f v)):
    ∃ e:E,f none = Sum.inr e ∧ e ≠ label i ∧ G.Adj (label i) e ∧ ¬G.Adj e (label i) ∧ 
      (G.Adj e e ↔ c) ∧ f (some none) = Sum.inr (label i) ∧ 
      ∀ a,f (some (some a)) = Sum.inl (i,a):=by
  have hleaf:=z1E N color hcolor G attach hsize label hlabel i b
    (fun a=>f (some a)) (hf.comp (Option.some_injective _)) (fun u v=>he (some u) (some v))
  have harc:(z06 N color G attach).Adj (f (some none)) (f none):=
    (he (some none) none).mp rfl
  cases hn:f none with
  | inl p=>
    rw [hleaf.1,hn] at harc
    exact harc.elim
  | inr e=>
    refine ⟨e,rfl,?_,?_,?_,?_,hleaf.1,hleaf.2⟩
    · intro h
      have hh:(none:Option (Option (Fin (N+2)))) = some none:=
        hf (by rw [hn,hleaf.1,h])
      cases hh
    · rwa [hleaf.1,hn] at harc
    · intro hback
      have hh:(z06 N color G attach).Adj (f none) (f (some none)):=by
        rw [hn,hleaf.1]
        exact hback
      exact (he none (some none)).mpr hh
    · have hh:=he none none
      rw [hn] at hh
      exact hh.symm
end WeakLabels
end OMA.S_arxiv_1806_09209.z03
namespace z09
def z0G {m:ℕ} (F:SimpleGraph (Fin m)):Prop:=
  ∀ s:Finset (Fin m),m-2 ≤ s.card → 
    (∀ i ∈ s,∀ j ∈ s,i ≠ j → F.Adj i j) → 
    ∃ a b,a ∉ s ∧ b ∉ s ∧ a ≠ b ∧ 
      (∃ i ∈ s,F.Adj a i) ∧ (∃ i ∈ s,F.Adj b i)
end z09
namespace z0b
open z09
def zal:z0G (z0f (mask4 11)):=by
  unfold z0G
  decide +kernel
def z73:z0G (z0f (mask5 591)):=by
  unfold z0G
  decide +kernel
end z0b
namespace z09
section NearClique
variable {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V)
def zcy {m:ℕ} (F:SimpleGraph (Fin m)) (hcert:z0G F)
    (C:Finset V) (hsmall:(Finset.univ \ C).card ≤ 2)
    (hcl:∀ u ∈ C,∀ v ∈ C,u ≠ v → G.Adj u v)
    (huni:∀ z w,z ∉ C → w ∉ C → 
      (∃ c ∈ C,G.Adj z c) → (∃ c ∈ C,G.Adj w c) → z = w):z0s G F:=by
  classical
  rintro ⟨f,hf,he⟩
  let s:=Finset.univ.filter (fun i=>f i ∈ C)
  have hmem:∀ i,i ∈ s ↔ f i ∈ C:=by intro i; simp only [s,Finset.mem_filter,Finset.mem_univ,true_and]
  have hcount:(Finset.univ \ s).card ≤ 2:=by
    apply le_trans (Finset.card_le_card_of_injOn f ?_ (fun _ _ _ _ h=>hf h)) hsmall
    intro i hi
    have hnot:i ∉ s:=(Finset.mem_sdiff.mp hi).2
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,fun h=>hnot ((hmem i).mpr h)⟩
  have hsum:(Finset.univ \ s).card+s.card = m:=by
    simpa only [Finset.card_univ,Fintype.card_fin] using
      Finset.card_sdiff_add_card_eq_card (Finset.subset_univ s)
  obtain ⟨a,b,ha,hb,hab,hac,hbc⟩:=hcert s (by omega) (by
    intro i hi j hj hij
    exact (he i j).mpr (hcl (f i) ((hmem i).mp hi) (f j) ((hmem j).mp hj) (hf.ne hij)))
  have hfa:f a ∉ C:=fun h=>ha ((hmem a).mpr h)
  have hfb:f b ∉ C:=fun h=>hb ((hmem b).mpr h)
  have hadj:∃ c ∈ C,G.Adj (f a) c:=by
    obtain ⟨i,hi,hai⟩:=hac
    exact ⟨f i,(hmem i).mp hi,(he a i).mp hai⟩
  have hbadj:∃ c ∈ C,G.Adj (f b) c:=by
    obtain ⟨i,hi,hbi⟩:=hbc
    exact ⟨f i,(hmem i).mp hi,(he b i).mp hbi⟩
  exact hab (hf (huni (f a) (f b) hfa hfb hadj hbadj))
end NearClique
end z09
namespace OMA.S_arxiv_1806_09209.z03
open z09
section MarkedTwoExtra
variable {I V:Type} [Fintype I] [Nonempty I] [Fintype V] [Nonempty V]
def z2Q (N:ℕ) (color:I → Fin (N+1)) (G:Digraph I)
    (i:I) (H:Digraph V) (a:Fin (N+2) → V)
    (q:V → (I × Fin (N+2)) ⊕ I) (hq:Function.Injective q)
    (hqe:∀ u v,H.Adj u v ↔ (z0o N color G).Adj (q u) (q v))
    (hqa:∀ u,q (a u) = Sum.inl (i,u))
    (z:V) (hz:∀ u,z ≠ a u) (u:Fin (N+2)) (hadj:(support H).Adj z (a u)):
    q z = Sum.inr i:=by
  cases hh:q z with
  | inl p=>
    rcases p with ⟨j,b⟩
    have hij:i ≠ j:=by
      intro h
      have hqzb:q z = q (a b):=by rw [hqa b,hh,h]
      exact hz b (hq hqzb)
    rcases hadj.2 with h | h
    · have he:=(hqe z (a u)).mp h
      rw [hh,hqa u] at he
      exact (hij he.1.symm).elim
    · have he:=(hqe (a u) z).mp h
      rw [hh,hqa u] at he
      exact (hij he.1).elim
  | inr j=>
    rcases hadj.2 with h | h
    · have he:=(hqe z (a u)).mp h
      rw [hh,hqa u] at he
      exact he.elim
    · have he:=(hqe (a u) z).mp h
      rw [hh,hqa u] at he
      simpa only [he.1] using hh
def z5S (N:ℕ) (color:I → Fin (N+1))
    (hcolor:Function.Injective color) (G:Digraph I) (hsize:2*Fintype.card I < N+2)
    (i:I) (H:Digraph V) (hcard:Fintype.card V = N+4)
    (a:Fin (N+2) → V) (ha:Function.Injective a)
    (he:∀ u v,(u.val < v.val ∨ u = v ∧ u = (color i).succ) ↔ H.Adj (a u) (a v))
    (q:V → (I × Fin (N+2)) ⊕ I) (hq:Function.Injective q)
    (hqe:∀ u v,H.Adj u v ↔ (z0o N color G).Adj (q u) (q v))
    {m:ℕ} (F:SimpleGraph (Fin m)) (hcert:z0G F):
    z0s (support H) F:=by
  classical
  have hqa:∀ u,q (a u) = Sum.inl (i,u):=z46 N color hcolor G hsize i
    (q ∘ a) (hq.comp ha) (fun u v=>(he u v).trans (hqe (a u) (a v)))
  let C:=Finset.univ.image a
  have hC:C.card = N+2:=(Finset.card_image_of_injective _ ha).trans (by simp)
  apply zcy (support H) F hcert C
  · have hc:(Finset.univ \ C).card = Fintype.card V-C.card:=by
      simpa only [Finset.card_univ] using Finset.card_sdiff_of_subset (Finset.subset_univ C)
    exact le_of_eq (hc.trans (by rw [hcard,hC]; omega))
  · intro u hu v hv huv
    obtain ⟨b,_,rfl⟩:=Finset.mem_image.mp hu
    obtain ⟨c,_,rfl⟩:=Finset.mem_image.mp hv
    refine ⟨huv,?_⟩
    have hbc:b.val ≠ c.val:=fun h=>huv (congrArg a (Fin.ext h))
    rcases Nat.lt_or_gt_of_ne hbc with h | h
    · exact Or.inl ((he b c).mp (Or.inl h))
    · exact Or.inr ((he c b).mp (Or.inl h))
  · intro z w hz hw hzc hwc
    obtain ⟨v,hv,hzv⟩:=hzc
    obtain ⟨b,_,rfl⟩:=Finset.mem_image.mp hv
    obtain ⟨v,hv,hwv⟩:=hwc
    obtain ⟨c,_,rfl⟩:=Finset.mem_image.mp hv
    have hz':∀ u,z ≠ a u:=by
      intro u h
      exact hz (Finset.mem_image.mpr ⟨u,Finset.mem_univ _,h.symm⟩)
    have hw':∀ u,w ≠ a u:=by
      intro u h
      exact hw (Finset.mem_image.mpr ⟨u,Finset.mem_univ _,h.symm⟩)
    exact hq ((z2Q N color G i H a q hq hqe hqa z hz' b hzv).trans
      (z2Q N color G i H a q hq hqe hqa w hw' c hwv).symm)
end MarkedTwoExtra
end OMA.S_arxiv_1806_09209.z03

namespace OMA.S_arxiv_1806_09209.z03
open z0b z09
def HasOf (P:D → Prop) (x:D):Prop:=∃ y,SubLE y x ∧ P y
def z3d (n:ℕ) (F:SimpleGraph (Fin (n+1))) (P:D → Prop)
    (hclass:∀ H:FinDigraph,P (classOf H) → Nonempty (support H.2 ≃g F))
    (hfrom:∀ H:FinDigraph,(support H.2 ≃g F) → P (classOf H))
    (G:FinDigraph):z0s (support G.2) F ↔ ¬HasOf P (classOf G):=by
  classical
  constructor
  · intro hNo hHas
    obtain ⟨y,hy,hs⟩:=hHas
    obtain ⟨H,hH⟩:=z13 y
    have hsH:P (classOf H):=by rwa [hH]
    obtain ⟨e⟩:=hclass H hsH
    have hyH:SubLE (classOf H) (classOf G):=by rwa [hH]
    obtain ⟨f,hfi,he⟩:=(z0v H G).mp hyH
    have hsupp:∀ a b,(support H.2).Adj a b ↔ (support G.2).Adj (f a) (f b):=by
      intro a b
      change (a ≠ b ∧ _) ↔ (f a ≠ f b ∧ _)
      rw [hfi.ne_iff,← he,← he]
    apply hNo
    refine ⟨fun i=>f (e.symm i),hfi.comp e.symm.injective,?_⟩
    intro i j
    exact (e.symm.map_adj_iff (v:=i) (w:=j)).symm.trans (hsupp _ _)
  · intro hNo hF
    obtain ⟨f,hfi,he⟩:=hF
    let H:FinDigraph:=⟨n,⟨fun i j=>G.2.Adj (f i) (f j)⟩⟩
    have hsub:SubLE (classOf H) (classOf G):=
      (z0v H G).mpr ⟨f,hfi,fun _ _=>Iff.rfl⟩
    have hiso:support H.2 ≃g F:={
      toEquiv:=Equiv.refl _
      map_rel_iff':=by
        intro i j
        change F.Adj i j ↔ (i ≠ j ∧ (G.2.Adj (f i) (f j) ∨ G.2.Adj (f j) (f i)))
        have hh:=he i j
        change F.Adj i j ↔ (f i ≠ f j ∧ _) at hh
        rwa [hfi.ne_iff] at hh }
    exact hNo ⟨classOf H,hsub,hfrom H hiso⟩
def hasOf_image (φ:SubLE ≃r SubLE) (P:D → Prop) (hP:∀ x,P (φ x) ↔ P x)
    (x:D):HasOf P (φ x) ↔ HasOf P x:=by
  constructor
  · rintro ⟨y,hy,hpy⟩
    refine ⟨φ.symm y,?_,?_⟩
    · simpa using φ.symm.map_rel_iff.mpr hy
    · exact (hP (φ.symm y)).mp (by simpa using hpy)
  · rintro ⟨y,hy,hpy⟩
    exact ⟨φ y,φ.map_rel_iff.mpr hy,(hP y).mpr hpy⟩
def z5x (φ:SubLE ≃r SubLE) (n:ℕ) (F:SimpleGraph (Fin (n+1)))
    (P:D → Prop) (hP:∀ x,P (φ x) ↔ P x)
    (hclass:∀ H:FinDigraph,P (classOf H) → Nonempty (support H.2 ≃g F))
    (hfrom:∀ H:FinDigraph,(support H.2 ≃g F) → P (classOf H))
    (G H:FinDigraph) (hH:classOf H = φ (classOf G)):
    z0s (support H.2) F ↔ z0s (support G.2) F:=by
  rw [z3d n F P hclass hfrom,z3d n F P hclass hfrom,
    hH,hasOf_image φ P hP]
end OMA.S_arxiv_1806_09209.z03
namespace z0b
def zaM:{w : Bool // (∀ v:Fin 5,(z0f (mask5 591)).degree v = if v = 0 then 4 else 2)}:=⟨true,by decide +kernel⟩
def zcK (f:PairIx 5 → Fin 2) (c:Fin 5)
    (hc:z4R f Finset.univ c = 4) (hd:∀ u,u ≠ c → z4R f Finset.univ u = 2):
    z0K f = 4352:=by
  classical
  unfold z0K
  calc
    (∑ u:Fin 5,8^(z4R f Finset.univ u)) = 
        ∑ u:Fin 5,if u = c then (8:ℕ)^4 else 8^2:=by
      apply Finset.sum_congr rfl
      intro u hu
      by_cases h:u = c
      · simp only [h,hc,ite_true]
      · simp only [hd u h,h,ite_false]
    _ = 4352:=by
      rw [Finset.sum_ite]
      have h₁:(Finset.univ.filter (fun u:Fin 5=>u = c)) = {c}:=by ext u; simp
      have h₂:(Finset.univ.filter (fun u:Fin 5=>u ≠ c)) = Finset.univ.erase c:=by ext u; simp
      rw [h₁,h₂]
      simp
end z0b
namespace OMA.S_arxiv_1806_09209.z03
open z0b z09
def z4V (x:D):Prop:=rank x = 5 ∧ keyFour x = 16388
def zfa (φ:SubLE ≃r SubLE) (hf:∀ x,rank x ≤ 3 → φ x = x) (x:D):
    z4V (φ x) ↔ z4V x:=by
  unfold z4V
  rw [z0k,zdu φ hf x]
def zf9 (G:FinDigraph) (h:z4V (classOf G)):
    Nonempty (support G.2 ≃g z0f (mask5 591)):=by
  classical
  rcases G with ⟨n,G⟩
  have hn:n = 4:=by have hh:=h.1; change n+1 = 5 at hh; omega
  subst n
  let f:=z0D (support G)
  have hk:z2f f = 16388:=(z6W (⟨4,G⟩:FinDigraph)).symm.trans h.2
  obtain ⟨c,hc,hd⟩:=(z5r f).mp hk
  exact z0R (support G) _ ((zl3 f).2 (zcK f c hc hd))
def zkN (G:FinDigraph) (e:support G.2 ≃g z0f (mask5 591)):
    z4V (classOf G):=by
  classical
  have hcard:=Fintype.card_congr e.toEquiv
  have hr:rank (classOf G) = 5:=by simpa only [z2z,Fintype.card_fin] using hcard
  rcases G with ⟨n,G⟩
  have hn:n = 4:=by change n+1 = 5 at hr; omega
  subst n
  let f:=z0D (support G)
  let c:=e.symm (0:Fin 5)
  have hc:(support G).degree c = 4:=by
    have hh:=(e.degree_eq c).symm
    simpa only [c,RelIso.apply_symm_apply,(zaM.property),eq_self_iff_true,ite_true] using hh
  have hd:∀ u,u ≠ c → (support G).degree u = 2:=by
    intro u hu
    have heu:e u ≠ (0:Fin 5):=by
      intro h
      apply hu
      apply e.injective
      exact h.trans (e.apply_symm_apply _).symm
    have hh:=(e.degree_eq u).symm
    simpa only [(zaM.property),if_neg heu] using hh
  have hcf:z4R f Finset.univ c = 4:=(z5Z (support G) c).trans hc
  have hdf:∀ u,u ≠ c → z4R f Finset.univ u = 2:=
    fun u hu=>(z5Z (support G) u).trans (hd u hu)
  have hk:z2f f = 16388:=(z5r f).mpr ⟨c,hcf,hdf⟩
  exact ⟨hr,(z6W (⟨4,G⟩:FinDigraph)).trans hk⟩
def zhX (φ:SubLE ≃r SubLE) (hf:∀ x,rank x ≤ 3 → φ x = x)
    (G H:FinDigraph) (hH:classOf H = φ (classOf G)):
    z0s (support H.2) (z0f (mask5 591)) ↔ z0s (support G.2) (z0f (mask5 591)):=
  z5x φ 4 _ z4V (zfa φ hf) zf9 zkN G H hH
end OMA.S_arxiv_1806_09209.z03
namespace OMA.S_arxiv_1806_09209.z03
open z0b z09
section MarkedTwoExtraImage
variable {I:Type} [Fintype I] [Nonempty I]
def z3N (φ:SubLE ≃r SubLE) (hf:∀ x,rank x ≤ 3 → φ x = x)
    (N:ℕ) (color:I → Fin (N+1)) (hcolor:Function.Injective color)
    (G:Digraph I) (hsize:2*Fintype.card I < N+2) (i:I)
    (K:FinDigraph) (hcard:K.1+1 = N+4)
    (hmark:SubLE (classOn (z0t (N+1) (color i).succ).2) (classOf K))
    (hsub:SubLE (classOf K) (φ (classOn (z0o N color G)))):
    z0s (support K.2) (z0f (mask4 11)) ∧ 
      z0s (support K.2) (z0f (mask5 591)):=by
  classical
  obtain ⟨H,hH⟩:=z13 (φ.symm (classOf K))
  have hHK:classOf K = φ (classOf H):=by rw [hH]; simp only [RelIso.apply_symm_apply]
  have hcardH:Fintype.card (Fin (H.1+1)) = N+4:=by
    calc
      Fintype.card (Fin (H.1+1)) = rank (classOf H):=Fintype.card_fin _
      _ = rank (classOf K):=(congrArg rank hH).trans (z0k φ.symm _)
      _ = N+4:=hcard
  have hm:φ (classOn (z0t (N+1) (color i).succ).2) = classOn (z0t (N+1) (color i).succ).2:=by
    rw [z0q]
    exact z3c φ hf (N+1) (color i).succ
  have hmarkH:SubLE (classOn (z0t (N+1) (color i).succ).2) (classOn H.2):=by
    have hKH:classOf K = φ (classOn H.2):=by rw [z0q]; exact hHK
    apply φ.map_rel_iff.mp
    rw [hm,← hKH]
    exact hmark
  have hsubH:SubLE (classOn H.2) (classOn (z0o N color G)):=by
    have hKH:classOf K = φ (classOn H.2):=by rw [z0q]; exact hHK
    apply φ.map_rel_iff.mp
    rw [← hKH]
    exact hsub
  obtain ⟨a,ha,he⟩:=(z0r _ _).mp hmarkH
  obtain ⟨q,hq,hqe⟩:=(z0r _ _).mp hsubH
  have hh (m:ℕ) (F:SimpleGraph (Fin m)) (hc:z0G F):z0s (support H.2) F:=
    z5S N color hcolor G hsize i H.2 hcardH a ha he q hq hqe F hc
  exact ⟨(noClaw_image φ hf H K hHK).mpr (hh 4 _ zal),
    (zhX φ hf H K hHK).mpr (hh 5 _ z73)⟩
end MarkedTwoExtraImage
end OMA.S_arxiv_1806_09209.z03
namespace OMA.S_arxiv_1806_09209.z03
section JointMarkers
variable {I:Type} [Fintype I] [Nonempty I]
def z6T (N:ℕ) (color:I → Fin (N+1)) (G:Digraph I):
    SubLE (classOn (z0e (N+1) (fun i=>(color i).succ)))
      (classOn (z0o N color G)):=
  z0x _ _ Sum.inl (fun _ _ h=>Sum.inl.inj h) (fun _ _=>Iff.rfl)
def z4H (φ:SubLE ≃r SubLE)
    (hφ:∀ x,rank x ≤ 3 → φ x = x)
    (N:ℕ) (color:I → Fin (N+1)) (hcolor:Function.Injective color)
    (G:Digraph I) (H:FinDigraph) (hH:classOf H = φ (classOn (z0o N color G))):
    ∃ f:I × Fin (N+2) → Fin (H.1+1),Function.Injective f ∧ 
      (∀ u v,(u.1 = v.1 ∧ (u.2.val < v.2.val ∨ u.2 = v.2 ∧ u.2 = (color u.1).succ)) ↔ 
        H.2.Adj (f u) (f v)) ∧ 
      (Finset.univ \ Finset.univ.image f).card = Fintype.card I:=by
  classical
  have hc:Function.Injective (fun i=>(color i).succ):=by
    intro i j h
    exact hcolor (Fin.succ_inj.mp h)
  have hs:=φ.map_rel_iff.mpr (z6T N color G)
  rw [z6a φ hφ (N+1) (fun i=>(color i).succ) hc,← hH,← z0q H] at hs
  obtain ⟨f,hfi,hfe⟩:=(z0r _ _).mp hs
  refine ⟨f,hfi,hfe,?_⟩
  have hsize:H.1+1 = Fintype.card I*(N+3):=by
    have hh:=(congrArg rank hH).trans (z0k φ _)
    exact hh.trans (zi3 N color G)
  have hs:(Finset.univ.image f).card = Fintype.card I*(N+2):=by
    rw [Finset.card_image_of_injective _ hfi]
    simp only [Finset.card_univ,Fintype.card_prod,Fintype.card_fin]
  have hcount:(Finset.univ \ Finset.univ.image f).card = H.1+1-Fintype.card I*(N+2):=by
    simpa only [Finset.card_univ,Fintype.card_fin,hs] using
      Finset.card_sdiff_of_subset (Finset.subset_univ (Finset.univ.image f))
  have harith:Fintype.card I*(N+3) = Fintype.card I*(N+2)+Fintype.card I:=by ring
  exact hcount.trans (by rw [hsize,harith]; omega)
end JointMarkers
end OMA.S_arxiv_1806_09209.z03
namespace z0b
def zkK:{w : Bool // (∀ i j:Fin 4,(z0f (mask4 11)).Adj i j ↔ 
    i ≠ j ∧ (i = 0 ∨ j = 0))}:=⟨true,by decide +kernel⟩
def zhz:{w : Bool // (∀ i j:Fin 5,(z0f (mask5 591)).Adj i j ↔ 
    i ≠ j ∧ (i = 0 ∨ j = 0 ∨ (i = 1 ∨ i = 2) ∧ (j = 1 ∨ j = 2) ∨ (i = 3 ∨ i = 4) ∧ (j = 3 ∨ j = 4)))}:=⟨true,by decide +kernel⟩
end z0b
namespace z09
open z0b
section PairAttached
variable {V:Type} (G:SimpleGraph V)
def z76 (r u v z w:V)
    (hru:r ≠ u) (hrv:r ≠ v) (huv:u ≠ v)
    (hzr:z ≠ r) (hzu:z ≠ u) (hzv:z ≠ v)
    (hwr:w ≠ r) (hwu:w ≠ u) (hwv:w ≠ v) (hzw:z ≠ w)
    (eru:G.Adj r u) (erv:G.Adj r v) (euv:G.Adj u v)
    (erz:G.Adj r z) (erw:G.Adj r w)
    (nzu:¬G.Adj z u) (nzv:¬G.Adj z v) (nwu:¬G.Adj w u) (nwv:¬G.Adj w v)
    (hC:z0s G (z0f (mask4 11)))
    (hB:z0s G (z0f (mask5 591))):False:=by
  classical
  have eur:=G.adj_symm eru
  have evr:=G.adj_symm erv
  have evu:=G.adj_symm euv
  have ezr:=G.adj_symm erz
  have ewr:=G.adj_symm erw
  have nuz:¬G.Adj u z:=fun h=>nzu (G.adj_symm h)
  have nvz:¬G.Adj v z:=fun h=>nzv (G.adj_symm h)
  have nuw:¬G.Adj u w:=fun h=>nwu (G.adj_symm h)
  have nvw:¬G.Adj v w:=fun h=>nwv (G.adj_symm h)
  by_cases ezw:G.Adj z w
  · have ewz:=G.adj_symm ezw
    apply hB
    refine ⟨![r,u,v,z,w],?_,?_⟩
    · intro i j h
      fin_cases i <;> fin_cases j <;> simp_all
    · intro i j
      rw [(zhz.property)]
      fin_cases i <;> fin_cases j <;> simp_all
  · have ewz:¬G.Adj w z:=fun h=>ezw (G.adj_symm h)
    apply hC
    refine ⟨![r,u,z,w],?_,?_⟩
    · intro i j h
      fin_cases i <;> fin_cases j <;> simp_all
    · intro i j
      rw [(zkK.property)]
      fin_cases i <;> fin_cases j <;> simp_all
end PairAttached
end z09
namespace OMA.S_arxiv_1806_09209.z03
open z09 z0b
section WeakAttachmentUnique
variable {I E:Type} [Fintype I] [Nonempty I] [Fintype E]
def z1L (N:ℕ) (i:I) (z w:E):Fin (N+2) ⊕ Fin 2 → (I × Fin (N+2)) ⊕ E
  | Sum.inl a=>Sum.inl (i,a)
  | Sum.inr j=>Sum.inr (if j = 0 then z else w)
def z1W (N:ℕ) (color:I → Fin (N+1)) (G:Digraph E) (attach:I → E → Prop)
    (i:I) (z w:E):Digraph (Fin (N+2) ⊕ Fin 2):=
  ⟨fun u v=>(z06 N color G attach).Adj (z1L N i z w u) (z1L N i z w v)⟩
def z6J (N:ℕ) (i:I) (z w:E) (hzw:z ≠ w):
    Function.Injective (z1L N i z w):=by
  intro a b h
  cases a with
  | inl a=>
    cases b with
    | inl b=>exact congrArg Sum.inl (congrArg Prod.snd (Sum.inl.inj h))
    | inr b=>cases h
  | inr a=>
    cases b with
    | inl b=>cases h
    | inr b=>
      fin_cases a <;> fin_cases b <;> simp_all [z1L]
def z6c (N:ℕ) (hN:1 ≤ N) (color:I → Fin (N+1))
    (G:Digraph E) (attach:I → E → Prop) (i:I)
    (hB:∀ z w:E,z ≠ w → 
      z0s (support (z1W N color G attach i z w)) (z0f (mask4 11)) ∧ 
      z0s (support (z1W N color G attach i z w)) (z0f (mask5 591))):
    ∀ z w:E,attach i z → attach i w → z = w:=by
  classical
  intro z w hz hw
  by_contra hzw
  let K:=z1W N color G attach i z w
  let r:Fin (N+2):=⟨0,by omega⟩
  let u:Fin (N+2):=⟨1,by omega⟩
  let v:Fin (N+2):=⟨2,by omega⟩
  have hno:=hB z w hzw
  apply z76 (support K) (Sum.inl r) (Sum.inl u) (Sum.inl v) (Sum.inr 0) (Sum.inr 1)
  · simp [r,u]
  · simp [r,v]
  · simp [u,v]
  · intro h; cases h
  · intro h; cases h
  · intro h; cases h
  · intro h; cases h
  · intro h; cases h
  · intro h; cases h
  · intro h
    exact (by decide:(0:Fin 2) ≠ 1) (Sum.inr.inj h)
  · simp [K,z1W,z1L,z06,support,r,u]
  · refine ⟨by simp [r,v],Or.inl ?_⟩
    change i = i ∧ ((0:ℕ) < 2 ∨ _)
    exact ⟨rfl,Or.inl (by decide)⟩
  · refine ⟨by simp [u,v],Or.inl ?_⟩
    change i = i ∧ ((1:ℕ) < 2 ∨ _)
    exact ⟨rfl,Or.inl (by decide)⟩
  · simp [K,z1W,z1L,z06,support,r,hz]
  · simp [K,z1W,z1L,z06,support,r,hw]
  · simp [K,z1W,z1L,z06,support,u]
  · simp [K,z1W,z1L,z06,support,v]
  · simp [K,z1W,z1L,z06,support,u]
  · simp [K,z1W,z1L,z06,support,v]
  · exact hno.1
  · exact hno.2
end WeakAttachmentUnique
end OMA.S_arxiv_1806_09209.z03
namespace OMA.S_arxiv_1806_09209.z03
section ImageWeakSetup
variable {I:Type} [Fintype I] [Nonempty I]
def zfB (φ:SubLE ≃r SubLE) (hf:∀ x,rank x ≤ 3 → φ x = x)
    (N:ℕ) (hN:1 ≤ N) (color:I → Fin (N+1)) (hcolor:Function.Injective color)
    (G:Digraph I) (hsize:2*Fintype.card I < N+2)
    (H:FinDigraph) (hH:classOf H = φ (classOn (z0o N color G))):
    ∃ f:I × Fin (N+2) → Fin (H.1+1),∃ hfi:Function.Injective f,
      (∀ u v,(z0e (N+1) (fun i=>(color i).succ)).Adj u v ↔ H.2.Adj (f u) (f v)) ∧ 
      Fintype.card (Outside f) = Fintype.card I ∧ 
      classOn (z06 N color (zcP H.2 f) (z4y N H.2 f)) = 
        φ (classOn (z0o N color G)):=by
  classical
  obtain ⟨f,hfi,hfe,hfc⟩:=z4H φ hf N color hcolor G H hH
  have hfe':∀ u v,(z0e (N+1) (fun i=>(color i).succ)).Adj u v ↔ H.2.Adj (f u) (f v):=hfe
  have hcard:Fintype.card (Outside f) = Fintype.card I:=by
    have hh:=outside_card f hfi
    have hsizeH:H.1+1 = Fintype.card I*(N+3):=
      (congrArg rank hH).trans ((z0k φ _).trans (zi3 N color G))
    have hh':Fintype.card I*(N+2)+Fintype.card (Outside f) = Fintype.card I*(N+3):=by
      simpa only [Fintype.card_prod,Fintype.card_fin,hsizeH] using hh
    have harith:Fintype.card I*(N+3) = Fintype.card I*(N+2)+Fintype.card I:=by ring
    rw [harith] at hh'
    omega
  have hA:∀ i,AllOver (classOn (z0t (N+1) (color i).succ).2) 1
      (z27 (N+1) (color i).succ (G.Adj i i)) (classOn H.2):=by
    intro i
    have hCH:classOn H.2 = φ (classOn (z0o N color G)):=(z0q H).trans hH
    exact (congrArg (fun x=>AllOver (classOn (z0t (N+1) (color i).succ).2) 1
      (z27 (N+1) (color i).succ (G.Adj i i)) x) hCH).mpr
        (zab φ hf N hN color hcolor G hsize i)
  exact ⟨f,hfi,hfe',hcard,(zfe N hN color (fun i=>G.Adj i i) H.2 f hfi hfe' hA).trans
    ((z0q H).trans hH)⟩
end ImageWeakSetup
end OMA.S_arxiv_1806_09209.z03
namespace OMA.S_arxiv_1806_09209.z03
open z09 z0b
section WeakImageLabels
variable {I E:Type} [Fintype I] [Nonempty I] [Fintype E]
def z3Y (φ:SubLE ≃r SubLE) (hf:∀ x,rank x ≤ 3 → φ x = x)
    (N:ℕ) (hN:1 ≤ N) (color:I → Fin (N+1)) (hcolor:Function.Injective color)
    (G:Digraph I) (hsize:2*Fintype.card I < N+2)
    (F:Digraph E) (attach:I → E → Prop)
    (hclass:classOn (z06 N color F attach) = φ (classOn (z0o N color G))):
    ∀ i z w,attach i z → attach i w → z = w:=by
  classical
  intro i
  apply z6c N hN color F attach i
  intro z w hzw
  let K:=z1W N color F attach i z w
  let R:=z4D K
  have hrank:R.1+1 = N+4:=by
    change rank (classOn K) = N+4
    simp only [z0E,Fintype.card_sum,Fintype.card_fin]
  have hmark:SubLE (classOn (z0t (N+1) (color i).succ).2) (classOf R):=by
    apply z0x _ K Sum.inl (fun _ _ h=>Sum.inl.inj h)
    intro a b
    change (a.val < b.val ∨ a = b ∧ a = (color i).succ) ↔ 
      i = i ∧ (a.val < b.val ∨ a = b ∧ a = (color i).succ)
    simp only [true_and]
  have hsub:SubLE (classOf R) (φ (classOn (z0o N color G))):=by
    have hh:SubLE (classOf R) (classOn (z06 N color F attach)):=
      z0x K _ (z1L N i z w) (z6J N i z w hzw) (fun _ _=>Iff.rfl)
    exact (congrArg (SubLE (classOf R)) hclass).mp hh
  have hNo:=z3N φ hf N color hcolor G hsize i R hrank hmark hsub
  let e:support R.2 ≃g support K:=z69 R.2 K (z0j (Fin (N+2) ⊕ Fin 2)).symm (fun _ _=>Iff.rfl)
  exact ⟨(z47 _ _ _ e).mp hNo.1,(z47 _ _ _ e).mp hNo.2⟩
def zcV (φ:SubLE ≃r SubLE) (hf:∀ x,rank x ≤ 3 → φ x = x)
    (N:ℕ) (hN:1 ≤ N) (color:I → Fin (N+1)) (hcolor:Function.Injective color)
    (G:Digraph I) (hsize:2*Fintype.card I < N+2)
    (F:Digraph E) (attach:I → E → Prop) (hcard:Fintype.card E = Fintype.card I)
    (hclass:classOn (z06 N color F attach) = φ (classOn (z0o N color G))):
    ∃ label:I → E,(∀ i e,attach i e ↔ e = label i) ∧ ∀ i,F.Adj (label i) (label i) ↔ G.Adj i i:=by
  classical
  have hlarge:Fintype.card I+Fintype.card E < N+2:=by rw [hcard]; omega
  have hex:∀ i,∃ e:E,attach i e ∧ (F.Adj e e ↔ G.Adj i i):=by
    intro i
    have hh:=φ.map_rel_iff.mpr (zgN N color G i)
    rw [z51 φ hf (N+1) (by omega) (color i).succ (G.Adj i i)] at hh
    have hsub:SubLE (classOn (z0g (N+1) (color i).succ (G.Adj i i)))
        (classOn (z06 N color F attach)):=
      (congrArg (SubLE (classOn (z0g (N+1) (color i).succ (G.Adj i i)))) hclass).mpr hh
    exact z86 N color hcolor F attach hlarge i (G.Adj i i) hsub
  choose label hlabel hloop using hex
  have huni:=z3Y φ hf N hN color hcolor G hsize F attach hclass
  refine ⟨label,?_,hloop⟩
  intro i e
  constructor
  · intro he
    exact huni i e (label i) he (hlabel i)
  · intro he
    simpa only [he] using hlabel i
end WeakImageLabels
end OMA.S_arxiv_1806_09209.z03
namespace OMA.S_arxiv_1806_09209.z03
section PairPick
variable {A:Type}
def z14 (i j:A) (p:Fin 2):A:=if p = 0 then i else j
def z1j (i j:A) (hij:i ≠ j):Function.Injective (z14 i j):=by
  intro p q h
  fin_cases p <;> fin_cases q <;> simp_all [z14]
end PairPick
section PairAnchorRange
variable {I E V:Type} [Fintype I] [Nonempty I] [Fintype E] [Fintype V] [Nonempty V]
def z12 (N:ℕ) (color:I → Fin (N+1)) (i j:I):Digraph (Fin 2 × Fin (N+2)):=
  z0e (N+1) (fun p=>(color (z14 i j p)).succ)
def z1z (N:ℕ) (i j:I) (x y:E):(Fin 2 × Fin (N+2)) ⊕ Fin 2 → (I × Fin (N+2)) ⊕ E
  | Sum.inl (p,a)=>Sum.inl (z14 i j p,a)
  | Sum.inr p=>Sum.inr (z14 x y p)
def z21 (N:ℕ) (i j:I) (hij:i ≠ j) (x y:E) (hxy:x ≠ y):
    Function.Injective (z1z N i j x y):=by
  intro a b h
  cases a with
  | inl a=>
    rcases a with ⟨p,a⟩
    cases b with
    | inl b=>
      rcases b with ⟨q,b⟩
      have hh:=Sum.inl.inj h
      have hpq:p = q:=z1j i j hij (congrArg (fun t:I × Fin (N+2)=>t.1) hh)
      have hab:a = b:=congrArg (fun t:I × Fin (N+2)=>t.2) hh
      exact congrArg Sum.inl (Prod.ext hpq hab)
    | inr q=>cases h
  | inr p=>
    cases b with
    | inl b=>cases h
    | inr q=>exact congrArg Sum.inr (z1j x y hxy (Sum.inr.inj h))
def z4i (N:ℕ) (color:I → Fin (N+1)) (hcolor:Function.Injective color)
    (G:Digraph E) (attach:I → E → Prop) (hsize:Fintype.card I+Fintype.card E < N+2)
    (i j:I) (f:Fin 2 × Fin (N+2) → (I × Fin (N+2)) ⊕ E) (hf:Function.Injective f)
    (he:∀ u v,(z12 N color i j).Adj u v ↔ (z06 N color G attach).Adj (f u) (f v)):
    ∀ p a,f (p,a) = Sum.inl (z14 i j p,a):=by
  intro p a
  exact z1S N color hcolor G attach hsize (z14 i j p)
    (fun b=>f (p,b)) (fun _ _ h=>congrArg Prod.snd (hf h))
    (fun b c=>by simpa only [z12,z0e,true_and] using he (p,b) (p,c)) a
def z5N (φ:SubLE ≃r SubLE) (hf:∀ x,rank x ≤ 3 → φ x = x)
    (N:ℕ) (color:I → Fin (N+1)) (hcolor:Function.Injective color) (i j:I) (hij:i ≠ j):
    φ (classOn (z12 N color i j)) = classOn (z12 N color i j):=by
  apply z6a φ hf (N+1) (fun p=>(color (z14 i j p)).succ)
  intro p q h
  exact z1j i j hij (hcolor (Fin.succ_inj.mp h))
def z5s (N:ℕ) (color:I → Fin (N+1)) (hcolor:Function.Injective color)
    (G:Digraph E) (attach:I → E → Prop) (hsize:Fintype.card I+Fintype.card E < N+2)
    (label:I → E) (hlabel:∀ i e,attach i e ↔ e = label i)
    (i j:I) (bi bj:Prop) (K:Digraph V)
    (q:V → (I × Fin (N+2)) ⊕ E) (hq:Function.Injective q)
    (hqe:∀ u v,K.Adj u v ↔ (z06 N color G attach).Adj (q u) (q v))
    (hM:SubLE (classOn (z12 N color i j)) (classOn K))
    (hL:SubLE (classOn (z0g (N+1) (color i).succ bi)) (classOn K))
    (hR:SubLE (classOn (z0g (N+1) (color j).succ bj)) (classOn K)):
    ∀ p:(Fin 2 × Fin (N+2)) ⊕ Fin 2,∃ v:V,
      q v = z1z N i j (label i) (label j) p:=by
  obtain ⟨m,hmi,hme⟩:=(z0r _ _).mp hM
  have hm:=z4i N color hcolor G attach hsize i j (q ∘ m) (hq.comp hmi)
    (fun u v=>(hme u v).trans (hqe (m u) (m v)))
  obtain ⟨l,hli,hle⟩:=(z0r _ _).mp hL
  obtain ⟨r,hri,hre⟩:=(z0r _ _).mp hR
  have hl:=z1E N color hcolor G attach hsize label hlabel i bi
    (q ∘ l) (hq.comp hli) (fun u v=>(hle u v).trans (hqe (l u) (l v)))
  have hr:=z1E N color hcolor G attach hsize label hlabel j bj
    (q ∘ r) (hq.comp hri) (fun u v=>(hre u v).trans (hqe (r u) (r v)))
  intro p
  cases p with
  | inl p=>exact ⟨m p,hm p.1 p.2⟩
  | inr p=>
    fin_cases p
    · exact ⟨l none,hl.1⟩
    · exact ⟨r none,hr.1⟩
end PairAnchorRange
section RangeCover
variable {A V W:Type} [Fintype A] [Fintype V]
def zfn (q:V → W) (r:A → W) (hr:Function.Injective r)
    (hc:∀ a,∃ v,q v = r a):Fintype.card A ≤ Fintype.card V:=by
  classical
  choose f hf using hc
  have hfi:Function.Injective f:=by
    intro a b h
    exact hr ((hf a).symm.trans ((congrArg q h).trans (hf b)))
  exact Fintype.card_le_of_injective f hfi
def z6P (q:V → W) (r:A → W) (hr:Function.Injective r)
    (hc:∀ a,∃ v,q v = r a) (hcard:Fintype.card V = Fintype.card A):
    ∀ v,∃ a,q v = r a:=by
  classical
  choose f hf using hc
  have hfi:Function.Injective f:=by
    intro a b h
    exact hr ((hf a).symm.trans ((congrArg q h).trans (hf b)))
  have hs:=((Fintype.bijective_iff_injective_and_card f).mpr ⟨hfi,hcard.symm⟩).2
  intro v
  obtain ⟨a,ha⟩:=hs v
  exact ⟨a,by rw [← ha]; exact hf a⟩
end RangeCover
end OMA.S_arxiv_1806_09209.z03
namespace OMA.S_arxiv_1806_09209.z03
section SharedLabel
variable {I E:Type} [Fintype I] [Nonempty I] [Fintype E]
def zfy (N:ℕ) (color:I → Fin (N+1)) (hcolor:Function.Injective color)
    (G:Digraph E) (attach:I → E → Prop) (hsize:Fintype.card I+Fintype.card E < N+2)
    (label:I → E) (hlabel:∀ i e,attach i e ↔ e = label i)
    (i j:I) (hij:i ≠ j) (hlabels:label i ≠ label j) (bi bj:Prop):
    ¬z1J (classOn (z12 N color i j))
      (classOn (z0g (N+1) (color i).succ bi)) (classOn (z0g (N+1) (color j).succ bj))
      (classOn (z06 N color G attach)):=by
  rintro ⟨y,hy,_,hyX⟩
  obtain ⟨K,hK⟩:=z0u y
  have hcy:classOn K.2 = y:=(z0q K).trans hK
  have hsub:SubLE (classOn K.2) (classOn (z06 N color G attach)):=by rwa [hcy]
  obtain ⟨q,hq,hqe⟩:=(z0r _ _).mp hsub
  have hM:SubLE (classOn (z12 N color i j)) (classOn K.2):=by rw [hcy]; exact hy.1.2
  have hL:SubLE (classOn (z0g (N+1) (color i).succ bi)) (classOn K.2):=by rw [hcy]; exact hy.2.1
  have hR:SubLE (classOn (z0g (N+1) (color j).succ bj)) (classOn K.2):=by rw [hcy]; exact hy.2.2
  have hcov:=z5s N color hcolor G attach hsize label hlabel i j bi bj K.2 q hq hqe hM hL hR
  have hbound:=zfn q (z1z N i j (label i) (label j))
    (z21 N i j hij (label i) (label j) hlabels) hcov
  have hbound':2*(N+2)+2 ≤ Fintype.card (Fin (K.1+1)):=by
    simpa only [Fintype.card_sum,Fintype.card_prod,Fintype.card_fin] using hbound
  have hmarkerRank:rank (classOn (z12 N color i j)) = 2*(N+2):=by
    simp only [z0E,Fintype.card_prod,Fintype.card_fin]
  have hrank:Fintype.card (Fin (K.1+1)) = 2*(N+2)+1:=by
    calc
      Fintype.card (Fin (K.1+1)) = rank (classOn K.2):=(z0E _).symm
      _ = rank y:=congrArg rank hcy
      _ = rank (classOn (z12 N color i j))+1:=hy.1.1
      _ = 2*(N+2)+1:=by rw [hmarkerRank]
  omega
def z6M (N:ℕ) (i j:I) (x:E):Option (Fin 2 × Fin (N+2)) → (I × Fin (N+2)) ⊕ E
  | none=>Sum.inr x
  | some (p,a)=>Sum.inl (z14 i j p,a)
def z5H (N:ℕ) (color:I → Fin (N+1)) (G:Digraph E) (attach:I → E → Prop)
    (i j:I) (x:E):Digraph (Option (Fin 2 × Fin (N+2))):=
  ⟨fun u v=>(z06 N color G attach).Adj (z6M N i j x u) (z6M N i j x v)⟩
def z9A (N:ℕ) (i j:I) (hij:i ≠ j) (x:E):
    Function.Injective (z6M N i j x):=by
  intro u v h
  cases u with
  | none=>cases v <;> simp_all [z6M]
  | some u=>
    rcases u with ⟨p,a⟩
    cases v with
    | none=>cases h
    | some v=>
      rcases v with ⟨q,b⟩
      have hh:=Sum.inl.inj h
      have hpq:p = q:=z1j i j hij (congrArg (fun t:I × Fin (N+2)=>t.1) hh)
      have hab:a = b:=congrArg (fun t:I × Fin (N+2)=>t.2) hh
      exact congrArg some (Prod.ext hpq hab)
def zd3 (N:ℕ) (color:I → Fin (N+1)) (G:Digraph E) (attach:I → E → Prop)
    (i j:I) (hij:i ≠ j) (x:E):
    SubLE (classOn (z12 N color i j)) (classOn (z5H N color G attach i j x)):=by
  apply z0x _ _ some (Option.some_injective _)
  rintro ⟨p,a⟩ ⟨q,b⟩
  change (p = q ∧ _) ↔ (z14 i j p = z14 i j q ∧ _)
  rw [(z1j i j hij).eq_iff]
def z7B (N:ℕ) (color:I → Fin (N+1)) (G:Digraph E) (attach:I → E → Prop)
    (i j:I) (x:E) (p:Fin 2) (bit:Prop) (hA:attach (z14 i j p) x) (hbit:G.Adj x x ↔ bit):
    SubLE (classOn (z0g (N+1) (color (z14 i j p)).succ bit))
      (classOn (z5H N color G attach i j x)):=by
  let f:Option (Fin (N+2)) → Option (Fin 2 × Fin (N+2)):=Option.map (fun a=>(p,a))
  apply z0x _ _ f
  · intro u v h
    cases u with
    | none=>cases v <;> simp_all [f]
    | some u=>
      cases v with
      | none=>cases h
      | some v=>exact congrArg some (congrArg Prod.snd (Option.some.inj h))
  · intro u v
    cases u with
    | none=>
      cases v with
      | none=>exact hbit.symm
      | some v=>rfl
    | some u=>
      cases v with
      | none=>simpa only [f,Option.map_some,Option.map_none,z5H,z6M,z0g,z06,hA,true_and]
      | some v=>simp only [f,Option.map_some,Option.map_none,z5H,z6M,z0g,z06,true_and]
def z4z (N:ℕ) (color:I → Fin (N+1))
    (G:Digraph E) (attach:I → E → Prop) (label:I → E) (hlabel:∀ i e,attach i e ↔ e = label i)
    (i j:I) (hij:i ≠ j) (hc:label i = label j) (bi bj:Prop)
    (hbi:G.Adj (label i) (label i) ↔ bi) (hbj:G.Adj (label j) (label j) ↔ bj):
    z1J (classOn (z12 N color i j))
      (classOn (z0g (N+1) (color i).succ bi)) (classOn (z0g (N+1) (color j).succ bj))
      (classOn (z06 N color G attach)):=by
  let K:=z5H N color G attach i j (label i)
  have hsub:SubLE (classOn K) (classOn (z06 N color G attach)):=
    z0x K _ (z6M N i j (label i)) (z9A N i j hij (label i)) (fun _ _=>Iff.rfl)
  refine ⟨classOn K,⟨⟨?_,zd3 N color G attach i j hij (label i)⟩,?_,?_⟩,trivial,hsub⟩
  · simp only [z0E,Fintype.card_option,Fintype.card_prod,Fintype.card_fin]
  · have hh:=z7B N color G attach i j (label i) 0 bi ((hlabel i (label i)).mpr rfl) hbi
    simpa only [z14,ite_true] using hh
  · have hj:G.Adj (label i) (label i) ↔ bj:=by rw [hc]; exact hbj
    have ha:attach j (label i):=(hlabel j (label i)).mpr hc
    have hh:=z7B N color G attach i j (label i) 1 bj ha hj
    simpa [z14] using hh
end SharedLabel
end OMA.S_arxiv_1806_09209.z03
namespace OMA.S_arxiv_1806_09209.z03
section ImageLabelsInjective
variable {I E:Type} [Fintype I] [Nonempty I] [Fintype E]
def z5T (N:ℕ) (color:I → Fin (N+1)) (hcolor:Function.Injective color)
    (G:Digraph I) (hsize:2*Fintype.card I < N+2) (i j:I) (hij:i ≠ j) (bi bj:Prop):
    ¬z1J (classOn (z12 N color i j))
      (classOn (z0g (N+1) (color i).succ bi)) (classOn (z0g (N+1) (color j).succ bj))
      (classOn (z0o N color G)):=by
  have hgraph:z0o N color G = z06 N color G (fun i e=>i = e):=by
    ext u v
    cases u <;> cases v <;> rfl
  rw [hgraph]
  exact zfy N color hcolor G (fun i e=>i = e) (by omega) id
    (fun _ _=>⟨Eq.symm,Eq.symm⟩) i j hij hij bi bj
def z2l (φ:SubLE ≃r SubLE) (hf:∀ x,rank x ≤ 3 → φ x = x)
    (N:ℕ) (color:I → Fin (N+1)) (hcolor:Function.Injective color)
    (G:Digraph I) (hsize:2*Fintype.card I < N+2)
    (F:Digraph E) (attach:I → E → Prop) (label:I → E)
    (hlabel:∀ i e,attach i e ↔ e = label i) (hloop:∀ i,F.Adj (label i) (label i) ↔ G.Adj i i)
    (hclass:classOn (z06 N color F attach) = φ (classOn (z0o N color G))):
    Function.Injective label:=by
  intro i j hc
  by_contra hij
  let M:=classOn (z12 N color i j)
  let Li:=classOn (z0g (N+1) (color i).succ (G.Adj i i))
  let Lj:=classOn (z0g (N+1) (color j).succ (G.Adj j j))
  have hPos:z1J M Li Lj (classOn (z06 N color F attach)):=
    z4z N color F attach label hlabel i j hij hc (G.Adj i i) (G.Adj j j) (hloop i) (hloop j)
  have hImage:z1J M Li Lj (φ (classOn (z0o N color G))):=
    (congrArg (z1J M Li Lj) hclass).mp hPos
  have hm:φ M = M:=z5N φ hf N color hcolor i j hij
  have hi:φ Li = Li:=z51 φ hf (N+1) (by omega) (color i).succ (G.Adj i i)
  have hj:φ Lj = Lj:=z51 φ hf (N+1) (by omega) (color j).succ (G.Adj j j)
  have hOrig:=(z9B φ M Li Lj hm hi hj (classOn (z0o N color G))).mp hImage
  exact z5T N color hcolor G hsize i j hij (G.Adj i i) (G.Adj j j) hOrig
end ImageLabelsInjective
end OMA.S_arxiv_1806_09209.z03
namespace OMA.S_arxiv_1806_09209.z03
section PairedGraph
variable {I E:Type} [Fintype I] [Nonempty I] [Fintype E]
def z19 (N:ℕ) (color:I → Fin (N+1)) (G:Digraph E) (attach:I → E → Prop)
    (i j:I) (x y:E):Digraph ((Fin 2 × Fin (N+2)) ⊕ Fin 2):=
  ⟨fun u v=>(z06 N color G attach).Adj (z1z N i j x y u) (z1z N i j x y v)⟩
def z5M (N:ℕ) (color:I → Fin (N+1)) (G:Digraph E) (attach:I → E → Prop)
    (i j:I) (hij:i ≠ j) (x y:E):
    SubLE (classOn (z12 N color i j)) (classOn (z19 N color G attach i j x y)):=by
  apply z0x _ _ Sum.inl (fun _ _ h=>Sum.inl.inj h)
  rintro ⟨p,a⟩ ⟨q,b⟩
  change (p = q ∧ _) ↔ (z14 i j p = z14 i j q ∧ _)
  rw [(z1j i j hij).eq_iff]
def z3B (N:ℕ) (color:I → Fin (N+1)) (G:Digraph E) (attach:I → E → Prop)
    (i j:I) (x y:E) (p:Fin 2) (bit:Prop)
    (hA:attach (z14 i j p) (z14 x y p)) (hbit:G.Adj (z14 x y p) (z14 x y p) ↔ bit):
    SubLE (classOn (z0g (N+1) (color (z14 i j p)).succ bit))
      (classOn (z19 N color G attach i j x y)):=by
  let f:Option (Fin (N+2)) → (Fin 2 × Fin (N+2)) ⊕ Fin 2:=
    fun u=>match u with | none=>Sum.inr p | some a=>Sum.inl (p,a)
  apply z0x _ _ f
  · intro u v h
    cases u with
    | none=>cases v <;> simp_all [f]
    | some u=>
      cases v with
      | none=>cases h
      | some v=>exact congrArg some (congrArg Prod.snd (Sum.inl.inj h))
  · intro u v
    cases u with
    | none=>cases v with
      | none=>exact hbit.symm
      | some v=>rfl
    | some u=>cases v with
      | none=>simp only [f,z19,z1z,z0g,z06,hA,true_and]
      | some v=>simp only [f,z19,z1z,z0g,z06,true_and]
def z2B (N:ℕ):Option (Option (Fin (N+2))) → (Fin 2 × Fin (N+2)) ⊕ Fin 2
  | none=>Sum.inr 1
  | some none=>Sum.inr 0
  | some (some a)=>Sum.inl (0,a)
def z6Q (N:ℕ):Function.Injective (z2B N):=by
  intro u v h
  cases u with
  | none=>
    cases v with
    | none=>rfl
    | some v=>cases v with
      | none=>exact ((by decide:(1:Fin 2) ≠ 0) (Sum.inr.inj h)).elim
      | some v=>cases h
  | some u=>cases u with
    | none=>cases v with
      | none=>exact ((by decide:(0:Fin 2) ≠ 1) (Sum.inr.inj h)).elim
      | some v=>cases v with
        | none=>rfl
        | some v=>cases h
    | some u=>cases v with
      | none=>cases h
      | some v=>cases v with
        | none=>cases h
        | some v=>exact congrArg some (congrArg some (congrArg Prod.snd (Sum.inl.inj h)))
def zgF (N:ℕ) (color:I → Fin (N+1))
    (G:Digraph E) (attach:I → E → Prop) (label:I → E) (hlabel:∀ i e,attach i e ↔ e = label i)
    (i j:I) (hlabels:label i ≠ label j) (bi bj:Prop)
    (hbi:G.Adj (label i) (label i) ↔ bi) (hbj:G.Adj (label j) (label j) ↔ bj)
    (harc:G.Adj (label i) (label j)) (hback:¬G.Adj (label j) (label i)):
    SubLE (classOn (z0V (N+1) (color i).succ bi bj))
      (classOn (z19 N color G attach i j (label i) (label j))):=by
  apply z0x _ _ (z2B N) (z6Q N)
  intro u v
  have hji:label j ≠ label i:=Ne.symm hlabels
  cases u with
  | none=>cases v with
    | none=>simpa [z0V,z0C,z19,z1z,z2B,z14,z06] using hbj.symm
    | some v=>cases v <;> simp [z0V,z0C,z0g,z19,z1z,z2B,z14,z06,hlabel,hlabels,hji,hback]
  | some u=>cases u with
    | none=>cases v with
      | none=>simp [z0V,z0C,z19,z1z,z2B,z14,z06,harc]
      | some v=>cases v with
        | none=>simpa [z0V,z0C,z0g,z19,z1z,z2B,z14,z06] using hbi.symm
        | some v=>simp [z0V,z0C,z0g,z19,z1z,z2B,z14,z06]
    | some u=>cases v with
      | none=>simp [z0V,z0C,z0g,z19,z1z,z2B,z14,z06,hlabel,hlabels,hji]
      | some v=>cases v <;> simp [z0V,z0C,z0g,z19,z1z,z2B,z14,z06,hlabel]
end PairedGraph
end OMA.S_arxiv_1806_09209.z03
namespace OMA.S_arxiv_1806_09209.z03
section OneWayReadout
variable {I E V:Type} [Fintype I] [Nonempty I] [Fintype E] [Fintype V] [Nonempty V]
def z2g (N:ℕ) (i j:I) (x y e:E)
    (p:(Fin 2 × Fin (N+2)) ⊕ Fin 2) (h:z1z N i j x y p = Sum.inr e):e = x ∨ e = y:=by
  cases p with
  | inl p=>cases h
  | inr p=>
    fin_cases p
    · exact Or.inl (Sum.inr.inj h).symm
    · exact Or.inr (Sum.inr.inj h).symm
def z3x (N:ℕ) (color:I → Fin (N+1)) (hcolor:Function.Injective color)
    (G:Digraph E) (attach:I → E → Prop) (hsize:Fintype.card I+Fintype.card E < N+2)
    (label:I → E) (hlabel:∀ i e,attach i e ↔ e = label i)
    (i j:I) (hij:i ≠ j) (hlabels:label i ≠ label j) (bi bj:Prop)
    (K:Digraph V) (q:V → (I × Fin (N+2)) ⊕ E) (hq:Function.Injective q)
    (hqe:∀ u v,K.Adj u v ↔ (z06 N color G attach).Adj (q u) (q v))
    (ha:z3H (classOn (z12 N color i j)) (classOn (z0g (N+1) (color i).succ bi))
      (classOn (z0g (N+1) (color j).succ bj)) 2 (classOn K)):
    ∀ v,∃ p,q v = z1z N i j (label i) (label j) p:=by
  apply z6P q _ (z21 N i j hij (label i) (label j) hlabels)
  · exact z5s N color hcolor G attach hsize label hlabel i j bi bj K q hq hqe ha.1.2 ha.2.1 ha.2.2
  · calc
      Fintype.card V = rank (classOn K):=(z0E _).symm
      _ = rank (classOn (z12 N color i j))+2:=ha.1.1
      _ = Fintype.card ((Fin 2 × Fin (N+2)) ⊕ Fin 2):=by
        simp only [z0E,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin]
end OneWayReadout
section OneWayEquivalence
variable {I E:Type} [Fintype I] [Nonempty I] [Fintype E]
def zgs (N:ℕ) (color:I → Fin (N+1)) (hcolor:Function.Injective color)
    (G:Digraph E) (attach:I → E → Prop) (hsize:Fintype.card I+Fintype.card E < N+2)
    (label:I → E) (hlabel:∀ i e,attach i e ↔ e = label i)
    (i j:I) (hij:i ≠ j) (hlabels:label i ≠ label j) (bi bj:Prop)
    (hbi:G.Adj (label i) (label i) ↔ bi) (hbj:G.Adj (label j) (label j) ↔ bj):
    zkn (classOn (z12 N color i j))
      (classOn (z0g (N+1) (color i).succ bi)) (classOn (z0g (N+1) (color j).succ bj))
      (classOn (z0V (N+1) (color i).succ bi bj)) (classOn (z06 N color G attach)) ↔ 
        G.Adj (label i) (label j) ∧ ¬G.Adj (label j) (label i):=by
  classical
  constructor
  · rintro ⟨y,hy,htail,hyX⟩
    obtain ⟨K,hK⟩:=z0u y
    have hcy:classOn K.2 = y:=(z0q K).trans hK
    have hsub:SubLE (classOn K.2) (classOn (z06 N color G attach)):=by rwa [hcy]
    obtain ⟨q,hq,hqe⟩:=(z0r _ _).mp hsub
    have ha:z3H (classOn (z12 N color i j)) (classOn (z0g (N+1) (color i).succ bi))
        (classOn (z0g (N+1) (color j).succ bj)) 2 (classOn K.2):=
      (congrArg (z3H _ _ _ 2) hcy).mpr hy
    have hrange:=z3x N color hcolor G attach hsize label hlabel i j hij hlabels bi bj K.2 q hq hqe ha
    have htail':SubLE (classOn (z0V (N+1) (color i).succ bi bj)) (classOn K.2):=by rwa [hcy]
    obtain ⟨t,hti,hte⟩:=(z0r _ _).mp htail'
    obtain ⟨e,he,hne,hfwd,hback,hbit,hfirst,hmarker⟩:=z85 N color hcolor G attach hsize label hlabel i bi bj
      (q ∘ t) (hq.comp hti) (fun u v=>(hte u v).trans (hqe (t u) (t v)))
    obtain ⟨p,hp⟩:=hrange (t none)
    rcases z2g N i j (label i) (label j) e p (hp.symm.trans he) with hei | hej
    · exact (hne hei).elim
    · simpa only [hej] using And.intro hfwd hback
  · rintro ⟨harc,hback⟩
    let K:=z19 N color G attach i j (label i) (label j)
    have hsub:SubLE (classOn K) (classOn (z06 N color G attach)):=
      z0x K _ (z1z N i j (label i) (label j)) (z21 N i j hij (label i) (label j) hlabels) (fun _ _=>Iff.rfl)
    refine ⟨classOn K,⟨⟨?_,z5M N color G attach i j hij (label i) (label j)⟩,?_,?_⟩,
      zgF N color G attach label hlabel i j hlabels bi bj hbi hbj harc hback,hsub⟩
    · simp only [z0E,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin]
    · have hh:=z3B N color G attach i j (label i) (label j) 0 bi ((hlabel i (label i)).mpr rfl) hbi
      simpa only [z14,ite_true] using hh
    · have hh:=z3B N color G attach i j (label i) (label j) 1 bj ((hlabel j (label j)).mpr rfl) hbj
      simpa [z14] using hh
end OneWayEquivalence
end OMA.S_arxiv_1806_09209.z03
namespace OMA.S_arxiv_1806_09209.z03
section BidiReadout
variable {I E:Type} [Fintype I] [Nonempty I] [Fintype E]
def z6H (N:ℕ) (color:I → Fin (N+1)) (G:Digraph E) (attach:I → E → Prop)
    (u v:(I × Fin (N+2)) ⊕ E) (hne:u ≠ v)
    (huv:(z06 N color G attach).Adj u v) (hvu:(z06 N color G attach).Adj v u):
    ∃ e e':E,u = Sum.inr e ∧ v = Sum.inr e' ∧ e ≠ e' ∧ G.Adj e e' ∧ G.Adj e' e:=by
  cases u with
  | inl u=>
    rcases u with ⟨i,a⟩
    cases v with
    | inr e=>exact hvu.elim
    | inl v=>
      rcases v with ⟨j,b⟩
      have hij:i = j:=huv.1
      subst j
      have hab:a ≠ b:=fun h=>hne (congrArg Sum.inl (Prod.ext rfl h))
      have ha:a.val < b.val:=huv.2.resolve_right (fun h=>hab h.1)
      have hb:b.val < a.val:=hvu.2.resolve_right (fun h=>hab h.1.symm)
      omega
  | inr e=>
    cases v with
    | inl v=>exact huv.elim
    | inr e'=>exact ⟨e,e',rfl,rfl,(fun h=>hne (congrArg Sum.inr h)),huv,hvu⟩
def bidiAt_iff (N:ℕ) (color:I → Fin (N+1)) (hcolor:Function.Injective color)
    (G:Digraph E) (attach:I → E → Prop) (hsize:Fintype.card I+Fintype.card E < N+2)
    (label:I → E) (hlabel:∀ i e,attach i e ↔ e = label i)
    (i j:I) (hij:i ≠ j) (hlabels:label i ≠ label j) (bi bj:Prop)
    (hbi:G.Adj (label i) (label i) ↔ bi) (hbj:G.Adj (label j) (label j) ↔ bj):
    BidiAt (classOn (z12 N color i j))
      (classOn (z0g (N+1) (color i).succ bi)) (classOn (z0g (N+1) (color j).succ bj))
      (classOn (z06 N color G attach)) ↔ 
        G.Adj (label i) (label j) ∧ G.Adj (label j) (label i):=by
  classical
  constructor
  · rintro ⟨y,hy,hnr,hyX⟩
    obtain ⟨K,hK⟩:=z0u y
    have hcy:classOn K.2 = y:=(z0q K).trans hK
    have hsub:SubLE (classOn K.2) (classOn (z06 N color G attach)):=by rwa [hcy]
    obtain ⟨q,hq,hqe⟩:=(z0r _ _).mp hsub
    have ha:z3H (classOn (z12 N color i j)) (classOn (z0g (N+1) (color i).succ bi))
        (classOn (z0g (N+1) (color j).succ bj)) 2 (classOn K.2):=
      (congrArg (z3H _ _ _ 2) hcy).mpr hy
    have hrange:=z3x N color hcolor G attach hsize label hlabel i j hij hlabels bi bj K.2 q hq hqe ha
    have hnr':¬NoRecip K.2:=by
      intro h
      exact hnr ((congrArg z3e hcy).mp ((z2D K.2).mpr h))
    have hex:∃ u v,u ≠ v ∧ K.2.Adj u v ∧ K.2.Adj v u:=by
      by_contra hn
      apply hnr'
      intro u v huv he
      exact hn ⟨u,v,huv,he⟩
    obtain ⟨u,v,huv,hfor,hback⟩:=hex
    obtain ⟨e,e',hue,hve',hee',hArc,hRev⟩:=z6H N color G attach (q u) (q v) (hq.ne huv)
      ((hqe u v).mp hfor) ((hqe v u).mp hback)
    obtain ⟨p,hp⟩:=hrange u
    obtain ⟨p',hp'⟩:=hrange v
    have he:=z2g N i j (label i) (label j) e p (hp.symm.trans hue)
    have he':=z2g N i j (label i) (label j) e' p' (hp'.symm.trans hve')
    rcases he with he | he <;> rcases he' with he' | he'
    · exact (hee' (he.trans he'.symm)).elim
    · simpa only [he,he'] using And.intro hArc hRev
    · simpa only [he,he'] using And.intro hRev hArc
    · exact (hee' (he.trans he'.symm)).elim
  · rintro ⟨harc,hback⟩
    let K:=z19 N color G attach i j (label i) (label j)
    have hsub:SubLE (classOn K) (classOn (z06 N color G attach)):=
      z0x K _ (z1z N i j (label i) (label j)) (z21 N i j hij (label i) (label j) hlabels) (fun _ _=>Iff.rfl)
    have hNo:¬z3e (classOn K):=by
      intro h
      have hh:=(z2D K).mp h
      apply hh (Sum.inr 0) (Sum.inr 1)
      · intro he
        exact (by decide:(0:Fin 2) ≠ 1) (Sum.inr.inj he)
      · constructor
        · simpa only [K,z19,z1z,z14,ite_true,if_neg (by decide:(1:Fin 2) ≠ 0),z06] using harc
        · simpa only [K,z19,z1z,z14,ite_true,if_neg (by decide:(1:Fin 2) ≠ 0),z06] using hback
    refine ⟨classOn K,⟨⟨?_,z5M N color G attach i j hij (label i) (label j)⟩,?_,?_⟩,hNo,hsub⟩
    · simp only [z0E,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin]
    · have hh:=z3B N color G attach i j (label i) (label j) 0 bi ((hlabel i (label i)).mpr rfl) hbi
      simpa only [z14,ite_true] using hh
    · have hh:=z3B N color G attach i j (label i) (label j) 1 bj ((hlabel j (label j)).mpr rfl) hbj
      simpa [z14] using hh
end BidiReadout
end OMA.S_arxiv_1806_09209.z03
namespace OMA.S_arxiv_1806_09209.z03
section WeakImageArcs
variable {I E:Type} [Fintype I] [Nonempty I] [Fintype E]
def zaF (N:ℕ) (color:I → Fin (N+1)) (G:Digraph I):
    z0o N color G = z06 N color G (fun i e=>i = e):=by
  ext u v
  cases u <;> cases v <;> rfl
def zgA (φ:SubLE ≃r SubLE) (hf:∀ x,rank x ≤ 3 → φ x = x)
    (N:ℕ) (hN:1 ≤ N) (color:I → Fin (N+1)) (hcolor:Function.Injective color)
    (G:Digraph I) (hsize:2*Fintype.card I < N+2)
    (F:Digraph E) (attach:I → E → Prop) (hlarge:Fintype.card I+Fintype.card E < N+2)
    (label:I → E) (hlabel:∀ i e,attach i e ↔ e = label i)
    (hloop:∀ i,F.Adj (label i) (label i) ↔ G.Adj i i)
    (hclass:classOn (z06 N color F attach) = φ (classOn (z0o N color G))):
    ∀ i j,F.Adj (label i) (label j) ↔ G.Adj i j:=by
  have hInjective:=z2l φ hf N color hcolor G hsize F attach label hlabel hloop hclass
  intro i j
  by_cases hij:i = j
  · subst j
    exact hloop i
  · let M:=classOn (z12 N color i j)
    let Li:=classOn (z0g (N+1) (color i).succ (G.Adj i i))
    let Lj:=classOn (z0g (N+1) (color j).succ (G.Adj j j))
    let Ti:=classOn (z0V (N+1) (color i).succ (G.Adj i i) (G.Adj j j))
    have hm:φ M = M:=z5N φ hf N color hcolor i j hij
    have hi:φ Li = Li:=z51 φ hf (N+1) (by omega) (color i).succ (G.Adj i i)
    have hj:φ Lj = Lj:=z51 φ hf (N+1) (by omega) (color j).succ (G.Adj j j)
    have ht:φ Ti = Ti:=male_image φ hf (N+1) (by omega) (color i).succ (G.Adj i i) (G.Adj j j)
    have hFO:=zgs N color hcolor F attach hlarge label hlabel i j hij (hInjective.ne hij)
      (G.Adj i i) (G.Adj j j) (hloop i) (hloop j)
    rw [hclass] at hFO
    have hFB:=bidiAt_iff N color hcolor F attach hlarge label hlabel i j hij (hInjective.ne hij)
      (G.Adj i i) (G.Adj j j) (hloop i) (hloop j)
    rw [hclass] at hFB
    have hGO:zkn M Li Lj Ti (classOn (z0o N color G)) ↔ G.Adj i j ∧ ¬G.Adj j i:=by
      rw [zaF]
      exact zgs N color hcolor G (fun i e=>i = e) (by omega) id
        (fun _ _=>⟨Eq.symm,Eq.symm⟩) i j hij hij (G.Adj i i) (G.Adj j j) Iff.rfl Iff.rfl
    have hGB:BidiAt M Li Lj (classOn (z0o N color G)) ↔ G.Adj i j ∧ G.Adj j i:=by
      rw [zaF]
      exact bidiAt_iff N color hcolor G (fun i e=>i = e) (by omega) id
        (fun _ _=>⟨Eq.symm,Eq.symm⟩) i j hij hij (G.Adj i i) (G.Adj j j) Iff.rfl Iff.rfl
    have hO:(F.Adj (label i) (label j) ∧ ¬F.Adj (label j) (label i)) ↔ (G.Adj i j ∧ ¬G.Adj j i):=
      hFO.symm.trans ((zhU φ M Li Lj Ti hm hi hj ht _).trans hGO)
    have hB:(F.Adj (label i) (label j) ∧ F.Adj (label j) (label i)) ↔ (G.Adj i j ∧ G.Adj j i):=
      hFB.symm.trans ((bidiAt_image φ hf M Li Lj hm hi hj _).trans hGB)
    constructor
    · intro h
      by_cases hb:F.Adj (label j) (label i)
      · exact ((hB.mp ⟨h,hb⟩)).1
      · exact ((hO.mp ⟨h,hb⟩)).1
    · intro h
      by_cases hb:G.Adj j i
      · exact ((hB.mpr ⟨h,hb⟩)).1
      · exact ((hO.mpr ⟨h,hb⟩)).1
def z6I [Nonempty E] (φ:SubLE ≃r SubLE) (hf:∀ x,rank x ≤ 3 → φ x = x)
    (N:ℕ) (hN:1 ≤ N) (color:I → Fin (N+1)) (hcolor:Function.Injective color)
    (G:Digraph I) (hsize:2*Fintype.card I < N+2)
    (F:Digraph E) (attach:I → E → Prop) (hcard:Fintype.card E = Fintype.card I)
    (label:I → E) (hlabel:∀ i e,attach i e ↔ e = label i)
    (hloop:∀ i,F.Adj (label i) (label i) ↔ G.Adj i i)
    (hclass:classOn (z06 N color F attach) = φ (classOn (z0o N color G))):
    classOn F = classOn G:=by
  classical
  have hlarge:Fintype.card I+Fintype.card E < N+2:=by rw [hcard]; omega
  have hinj:=z2l φ hf N color hcolor G hsize F attach label hlabel hloop hclass
  let e:I ≃ E:=Equiv.ofBijective label ((Fintype.bijective_iff_injective_and_card label).mpr ⟨hinj,hcard.symm⟩)
  have harcs:=zgA φ hf N hN color hcolor G hsize F attach hlarge label hlabel hloop hclass
  exact (z11 G F e (fun i j=>(harcs i j).symm)).symm
end WeakImageArcs
end OMA.S_arxiv_1806_09209.z03
namespace OMA.S_arxiv_1806_09209.z03
section IsolatedStats
variable {V:Type} [Fintype V] [Nonempty V]
def z3l (G:Digraph V) (b:Prop)
    (hn:∀ v,∃ w,(support G).Adj v w):z1y 0 (classOn (z0i G b)) = 1:=by
  classical
  rw [z7E]
  change Fintype.card {v:Option V // (support (z0i G b)).degree v = 0} = 1
  have hnone:(support (z0i G b)).IsIsolated none:=by
    rintro (_|v) h
    · exact h.1 rfl
    · exact h.2.elim id id
  let z:{v:Option V // (support (z0i G b)).degree v = 0}:=⟨none,hnone.degree_eq_zero⟩
  letI:Unique {v:Option V // (support (z0i G b)).degree v = 0}:={
    default:=z
    uniq:=by
      intro v
      apply Subtype.ext
      cases hv:v.val with
      | none=>rfl
      | some a=>
        obtain ⟨w,hw⟩:=hn a
        have ha:(support (z0i G b)).Adj (some a) (some w):=by
          refine ⟨fun h=>hw.1 (Option.some.inj h),hw.2⟩
        have hh:0 < (support (z0i G b)).degree v.val:=by
          rw [hv]
          exact ha.degree_pos_left
        omega }
  exact Fintype.card_unique
end IsolatedStats
section MarkerStats
variable {I:Type} [Fintype I] [Nonempty I]
def z4n (N:ℕ) (color:I → Fin (N+1)) (hN:1 ≤ N):
    ∀ v,∃ w,(support (z0e N color)).Adj v w:=by
  rintro ⟨i,a⟩
  let c:Fin (N+1):=if a.val = 0 then ⟨1,by omega⟩ else ⟨0,by omega⟩
  have hac:a ≠ c:=by
    intro h
    have hc:c.val = (if a.val = 0 then (1:ℕ) else 0):=by
      by_cases ha:a.val = 0 <;> simp [c,ha]
    have hh:=congrArg Fin.val h
    rw [hc] at hh
    split_ifs at hh <;> omega
  refine ⟨(i,c),⟨fun h=>hac (congrArg Prod.snd h),?_⟩⟩
  have hne:a.val ≠ c.val:=fun h=>hac (Fin.ext h)
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · exact Or.inl ⟨rfl,Or.inl h⟩
  · exact Or.inr ⟨rfl,Or.inl h⟩
def z0N (N:ℕ) (color:I → Fin (N+1)) (x:D):Prop:=
  x = classOn (z0i (z0e N color) False) ∨ 
  x = classOn (z0i (z0e N color) True)
def z3Q (φ:SubLE ≃r SubLE) (hf:∀ x,rank x ≤ 3 → φ x = x)
    (N:ℕ) (color:I → Fin (N+1)) (hcolor:Function.Injective color) (x:D):
    z0N N color (φ x) ↔ z0N N color x:=by
  have h0:=z3p φ hf N color hcolor False
  have h1:=z3p φ hf N color hcolor True
  unfold z0N
  constructor
  · intro h
    rcases h with h | h
    · exact Or.inl (φ.injective (h.trans h0.symm))
    · exact Or.inr (φ.injective (h.trans h1.symm))
  · intro h
    rcases h with rfl | rfl
    · exact Or.inl h0
    · exact Or.inr h1
def z3i (N:ℕ) (color:I → Fin (N+1)) (hN:1 ≤ N)
    (x:D) (hx:z0N N color x):z1y 0 x = 1:=by
  rcases hx with rfl | rfl
  · exact z3l _ False (z4n N color hN)
  · exact z3l _ True (z4n N color hN)
end MarkerStats
end OMA.S_arxiv_1806_09209.z03
namespace OMA.S_arxiv_1806_09209.z03
section SmallSource
variable {I V:Type} [Fintype I] [Nonempty I] [Fintype V]
def z4E (N:ℕ) (color:I → Fin (N+1))
    (hcolor:Function.Injective color) (G:Digraph V) (hsize:Fintype.card V < N+1)
    (i:I) (f:Fin (N+1) → (I × Fin (N+1)) ⊕ V) (hf:Function.Injective f)
    (he:∀ a b,(a.val < b.val ∨ a = b ∧ a = color i) ↔ 
      (z0d.z1D (z0e N color) G).Adj (f a) (f b)):
    ∀ a,f a = Sum.inl (i,a):=by
  classical
  let z:Fin (N+1):=⟨0,Nat.succ_pos N⟩
  have hzero:∀ a,a ≠ z → (z0d.z1D (z0e N color) G).Adj (f z) (f a):=by
    intro a ha
    apply (he z a).mp
    left
    change 0 < a.val
    have hh:a.val ≠ 0:=fun h=>ha (Fin.ext h)
    omega
  cases hz:f z with
  | inl p=>
    rcases p with ⟨j,v⟩
    have hleft:∀ a,∃ w:Fin (N+1),f a = Sum.inl (j,w):=by
      intro a
      by_cases ha:a = z
      · exact ⟨v,by rwa [ha]⟩
      have hadj:=hzero a ha
      cases hfa:f a with
      | inl p=>
        rcases p with ⟨k,w⟩
        have hjk:j = k:=by
          change (z0d.z1D (z0e N color) G).Adj (f z) (f a) at hadj
          rw [hz,hfa] at hadj
          exact hadj.1
        exact ⟨w,by simpa only [hjk] using hfa⟩
      | inr w=>
        rw [hz,hfa] at hadj
        exact hadj.elim
    choose g hg using hleft
    have hgi:Function.Injective g:=by
      intro a b h
      apply hf
      rw [hg a,hg b,h]
    have hge:∀ a b,(a.val < b.val ∨ a = b ∧ a = color i) ↔ 
        ((g a).val < (g b).val ∨ g a = g b ∧ g a = color j):=by
      intro a b
      have hh:=he a b
      rw [hg a,hg b] at hh
      simpa only [z0d.z1D,z0e,true_and] using hh
    have hc:color i = color j:=(z31 _ _).mp
      (z38 (G:=z0t N (color i)) (H:=z0t N (color j)) ⟨g,hgi,hge⟩ rfl)
    have hij:i = j:=hcolor hc
    have hm:=z18 (m:=N) (n:=N)
      (p:=fun a=>a = color i) (q:=fun a=>a = color j) g hgi hge
    intro a
    have hlo:=z1l g hm a
    have hhi:=z1U g hm a
    have ha:=a.isLt
    have hga:=(g a).isLt
    have hga':g a = a:=Fin.ext (by omega)
    rw [hg a,hga',← hij]
  | inr v=>
    have hright:∀ a,∃ w:V,f a = Sum.inr w:=by
      intro a
      by_cases ha:a = z
      · exact ⟨v,by rwa [ha]⟩
      have hadj:=hzero a ha
      cases hfa:f a with
      | inr w=>exact ⟨w,rfl⟩
      | inl w=>
        rw [hz,hfa] at hadj
        exact hadj.elim
    choose g hg using hright
    have hgi:Function.Injective g:=by
      intro a b h
      apply hf
      rw [hg a,hg b,h]
    have hb:=Fintype.card_le_of_injective g hgi
    simp only [Fintype.card_fin] at hb
    omega
def z5y (N:ℕ) (color:I → Fin (N+1))
    (hcolor:Function.Injective color) (G:Digraph V) (hsize:Fintype.card V < N+1)
    (f:I × Fin (N+1) → (I × Fin (N+1)) ⊕ V) (hf:Function.Injective f)
    (he:∀ a b,(z0e N color).Adj a b ↔ 
      (z0d.z1D (z0e N color) G).Adj (f a) (f b)):
    ∀ a,f a = Sum.inl a:=by
  rintro ⟨i,a⟩
  apply z4E N color hcolor G hsize i (fun b=>f (i,b))
  · intro u v h
    exact congrArg Prod.snd (hf h)
  · intro u v
    simpa only [z0e,true_and] using he (i,u) (i,v)
end SmallSource
end OMA.S_arxiv_1806_09209.z03
namespace OMA.S_arxiv_1806_09209.z03
section SourceExt
variable {I V:Type} [Fintype I] [Nonempty I] [Fintype V]
def z6g (N:ℕ) (color:I → Fin (N+1))
    (hcolor:Function.Injective color) (G:Digraph V) (hsize:Fintype.card V < N+1)
    (y:D) (hyr:rank y = rank (classOn (z0e N color))+1)
    (hm:SubLE (classOn (z0e N color)) y)
    (hy:SubLE y (classOn (z0d.z1D (z0e N color) G))):
    z0N N color y:=by
  classical
  let M:=z0e N color
  let H:=z0d.z1D M G
  obtain ⟨Y,hY⟩:=z0u y
  have hm':SubLE (classOn M) (classOn Y.2):=by rw [z0q,hY]; exact hm
  have hy':SubLE (classOn Y.2) (classOn H):=by rw [z0q,hY]; exact hy
  obtain ⟨a,hai,hae⟩:=(z0r M Y.2).mp hm'
  obtain ⟨b,hbi,hbe⟩:=(z0r Y.2 H).mp hy'
  have hba:∀ v,b (a v) = Sum.inl v:=
    z5y N color hcolor G hsize (b ∘ a) (hbi.comp hai)
      (fun u v=>(hae u v).trans (hbe (a u) (a v)))
  have hx:∀ w,(∀ v,w ≠ a v) → ∀ v,¬Y.2.Adj w (a v) ∧ ¬Y.2.Adj (a v) w:=by
    intro w hw v
    obtain ⟨z,hz⟩:∃ z:V,b w = Sum.inr z:=by
      cases hbw:b w with
      | inl u=>
        have heq:w = a u:=hbi (hbw.trans (hba u).symm)
        exact (hw u heq).elim
      | inr z=>exact ⟨z,rfl⟩
    constructor
    · intro hh
      have h:=(hbe w (a v)).mp hh
      rw [hz,hba v] at h
      exact h
    · intro hh
      have h:=(hbe (a v) w).mp hh
      rw [hba v,hz] at h
      exact h
  have hcard:Fintype.card (Fin (Y.1+1)) = Fintype.card (I × Fin (N+1))+1:=by
    rw [Fintype.card_fin]
    rw [← hY,z2z,z0E] at hyr
    exact hyr
  obtain ⟨c,hc⟩:=z1F M Y.2 a hai hae hcard hx
  have hc':y = classOn (z0i M c):=
    (hY.symm.trans (z0q Y).symm).trans hc.symm
  by_cases hcc:c
  · right
    have hp:c = True:=propext ⟨fun _=>trivial,fun _=>hcc⟩
    simpa only [hp] using hc'
  · left
    have hp:c = False:=propext ⟨hcc,False.elim⟩
    simpa only [hp] using hc'
end SourceExt
end OMA.S_arxiv_1806_09209.z03
namespace OMA.S_arxiv_1806_09209.z03
section CliqueFamilies
variable {I:Type} [Fintype I] [Nonempty I]
def z4G (N:ℕ) (color:I → Fin (N+1)) (hN:1 ≤ N):
    z1y 0 (classOn (z0e N color)) = 0:=by
  classical
  rw [z7E]
  change Fintype.card {v:I × Fin (N+1) // (support (z0e N color)).degree v = 0} = 0
  apply Fintype.card_eq_zero_iff.mpr
  refine ⟨?_⟩
  rintro ⟨v,hv⟩
  obtain ⟨w,hw⟩:=z4n N color hN v
  have hp:=hw.degree_pos_left
  omega
def z7M {V:Type} [Fintype V] (N:ℕ) (color:I → Fin (N+1))
    (hcolor:Function.Injective color) (G:Digraph V) (hsize:Fintype.card V < N+1):
    zaO (z0N N color) (classOn (z0e N color))
      (classOn (z0d.z1D (z0e N color) G)) (Fintype.card V):=by
  refine ⟨?_,?_,?_⟩
  · simp only [z0E,Fintype.card_sum]
  · exact z0x (z0e N color) _ Sum.inl (fun a b h=>Sum.inl.inj h) (fun _ _=>Iff.rfl)
  · exact z6g N color hcolor G hsize
def z4s (N:ℕ) (color:I → Fin (N+1)) (hN:1 ≤ N) (x:D):
    z5e (z0N N color) (classOn (z0e N color)) (z1h x):=
  ziH (z0N N color) (z3i N color hN) _ x
    ((z2D _).mpr (zi2 N color)) (z4G N color hN)
def z4F {V:Type} [Fintype V]
    (φ:SubLE ≃r SubLE) (hf:∀ x,rank x ≤ 3 → φ x = x)
    (N:ℕ) (color:I → Fin (N+1)) (hcolor:Function.Injective color)
    (G:Digraph V) (hsize:Fintype.card V < N+1):
    zaO (z0N N color) (classOn (z0e N color))
      (φ (classOn (z0d.z1D (z0e N color) G))) (Fintype.card V):=by
  have hh:=(z5X φ (z0N N color) (z3Q φ hf N color hcolor)
    (classOn (z0e N color)) (classOn (z0d.z1D (z0e N color) G))
    (Fintype.card V)).mpr (z7M N color hcolor G hsize)
  rwa [z6a φ hf N color hcolor] at hh
def z2Z (φ:SubLE ≃r SubLE) (hf:∀ x,rank x ≤ 3 → φ x = x)
    (N:ℕ) (color:I → Fin (N+1)) (hcolor:Function.Injective color) (hN:1 ≤ N) (x:D):
    z5e (z0N N color) (classOn (z0e N color)) (φ (z1h x)):=by
  have hh:=(zgD φ (z0N N color) (z3Q φ hf N color hcolor)
    (classOn (z0e N color)) (z1h x)).mpr (z4s N color hN x)
  rwa [z6a φ hf N color hcolor] at hh
end CliqueFamilies
end OMA.S_arxiv_1806_09209.z03
namespace OMA.S_arxiv_1806_09209.z03
def z4A (P:D → Prop) (R T G:FinDigraph)
    (hr:z5e P (classOf R) (classOf T)) (hext:ExtBy P (classOf R) (classOf G))
    (f:Fin (R.1+1) → Fin (G.1+1)) (hf:Function.Injective f)
    (he:∀ a b,R.2.Adj a b ↔ G.2.Adj (f a) (f b))
    (g:Fin (T.1+1) → Fin (G.1+1)) (hg:Function.Injective g)
    (he':∀ a b,T.2.Adj a b ↔ G.2.Adj (g a) (g b)):
    Disjoint (Finset.univ.image f) (Finset.univ.image g):=by
  classical
  let s:=Finset.univ.image f
  let t:=Finset.univ.image g
  let u:=s ∪ t
  have hfmem:∀ a,f a ∈ u:=fun a=>Finset.mem_union_left _ (Finset.mem_image.mpr ⟨a,Finset.mem_univ _,rfl⟩)
  have hgmem:∀ a,g a ∈ u:=fun a=>Finset.mem_union_right _ (Finset.mem_image.mpr ⟨a,Finset.mem_univ _,rfl⟩)
  letI:Nonempty u:=⟨⟨f 0,hfmem 0⟩⟩
  let Z:Digraph u:=⟨fun a b=>G.2.Adj a.val b.val⟩
  have hz:SubLE (classOn Z) (classOf G):=by
    rw [← z0q G]
    exact z0x Z G.2 Subtype.val Subtype.val_injective (fun _ _=>Iff.rfl)
  have hfZ:SubLE (classOf R) (classOn Z):=by
    rw [← z0q R]
    exact z0x R.2 Z (fun a=>⟨f a,hfmem a⟩)
      (fun a b h=>hf (congrArg Subtype.val h)) he
  have hgZ:SubLE (classOf T) (classOn Z):=by
    rw [← z0q T]
    exact z0x T.2 Z (fun a=>⟨g a,hgmem a⟩)
      (fun a b h=>hg (congrArg Subtype.val h)) he'
  have hb:=z7D hr (ziB hext hz) hfZ hgZ
  have hb':(R.1+1)+(T.1+1) ≤ u.card:=by
    simpa only [z2z,z0E,Fintype.card_coe] using hb
  have hs:s.card = R.1+1:=by simpa [s] using Finset.card_image_of_injective Finset.univ hf
  have ht:t.card = T.1+1:=by simpa [t] using Finset.card_image_of_injective Finset.univ hg
  have hh:=Finset.card_union_add_card_inter s t
  have hi:(s ∩ t).card = 0:=by dsimp [u] at hb'; omega
  exact Finset.disjoint_iff_inter_eq_empty.mpr (Finset.card_eq_zero.mp hi)
end OMA.S_arxiv_1806_09209.z03
namespace OMA.S_arxiv_1806_09209.z03
def zdv {R G:FinDigraph}
    (f:Fin (R.1+1) → Fin (G.1+1)) (hf:Function.Injective f)
    (he:∀ a b,R.2.Adj a b ↔ G.2.Adj (f a) (f b))
    (hs:(Finset.univ.image f).card = R.1+1):
    IsIsoRel R (induced G (Finset.univ.image f) R.1 hs):=by
  classical
  let s:=Finset.univ.image f
  let f':Fin (R.1+1) → s:=fun a=>⟨f a,by simp [s]⟩
  have hfb:Function.Bijective f':=by
    refine ⟨fun a b h=>hf (congrArg Subtype.val h),?_⟩
    rintro ⟨v,hv⟩
    obtain ⟨a,_,ha⟩:=Finset.mem_image.mp hv
    exact ⟨a,Subtype.ext ha⟩
  let e:=(Equiv.ofBijective f' hfb).trans (s.equivFinOfCardEq hs)
  refine ⟨e,?_⟩
  intro a b
  change R.2.Adj a b ↔ G.2.Adj
    ((s.equivFinOfCardEq hs).symm (e a)).val ((s.equivFinOfCardEq hs).symm (e b)).val
  simpa [e,f'] using he a b
def zkH (P:D → Prop) (hP:∀ x,P x → z1y 0 x = 1)
    (R T G:FinDigraph) (hn:G.1+1 = (R.1+1)+(T.1+1))
    (hni:z1y 0 (classOf R) = 0)
    (hr:z5e P (classOf R) (classOf T)) (hext:ExtBy P (classOf R) (classOf G))
    (f:Fin (R.1+1) → Fin (G.1+1)) (hf:Function.Injective f)
    (he:∀ a b,R.2.Adj a b ↔ G.2.Adj (f a) (f b))
    (g:Fin (T.1+1) → Fin (G.1+1)) (hg:Function.Injective g)
    (he':∀ a b,T.2.Adj a b ↔ G.2.Adj (g a) (g b)):
    classOf G = classOn (z0d.z1D R.2 T.2):=by
  classical
  have hd:=z4A P R T G hr hext f hf he g hg he'
  let s:=Finset.univ.image f
  have hs:s.card = R.1+1:=by simpa [s] using Finset.card_image_of_injective Finset.univ hf
  have hcopy:classOf R = classOf (induced G s R.1 hs):=
    (z0w _ _).mpr (zdv f hf he hs)
  have hn':z1y 0 (classOf (induced G s R.1 hs)) = 0:=by rwa [← hcopy]
  have hext':ExtBy P (classOf (induced G s R.1 hs)) (classOf G):=by rwa [← hcopy]
  have hno:=z5Q P hP G s R.1 hs (z48 G s R.1 hs hn') hext'
  have hfmem:∀ a,f a ∈ s:=fun a=>Finset.mem_image.mpr ⟨a,Finset.mem_univ _,rfl⟩
  have hgout:∀ b,g b ∉ s:=by
    intro b hb
    exact Finset.disjoint_left.mp hd hb (Finset.mem_image.mpr ⟨b,Finset.mem_univ _,rfl⟩)
  have hneq:∀ a b,f a ≠ g b:=by
    intro a b h
    exact hgout b (h ▸ hfmem a)
  let k:Fin (R.1+1) ⊕ Fin (T.1+1) → Fin (G.1+1):=Sum.elim f g
  have hki:Function.Injective k:=by
    intro a b h
    cases a with
    | inl a=>
      cases b with
      | inl b=>exact congrArg Sum.inl (hf h)
      | inr b=>exact (hneq a b h).elim
    | inr a=>
      cases b with
      | inl b=>exact (hneq b a h.symm).elim
      | inr b=>exact congrArg Sum.inr (hg h)
  have hc:Fintype.card (Fin (R.1+1) ⊕ Fin (T.1+1)) = Fintype.card (Fin (G.1+1)):=by
    simp only [Fintype.card_sum,Fintype.card_fin]
    exact hn.symm
  let e:=Equiv.ofBijective k ((Fintype.bijective_iff_injective_and_card k).mpr ⟨hki,hc⟩)
  have heq:∀ a b,(z0d.z1D R.2 T.2).Adj a b ↔ G.2.Adj (e a) (e b):=by
    intro a b
    cases a with
    | inl a=>
      cases b with
      | inl b=>exact he a b
      | inr b=>exact ⟨False.elim,fun h=>(hno (g b) (hgout b) (f a) (hfmem a)).2 h⟩
    | inr a=>
      cases b with
      | inl b=>exact ⟨False.elim,fun h=>(hno (g a) (hgout a) (f b) (hfmem b)).1 h⟩
      | inr b=>exact he' a b
  exact ((z11 (z0d.z1D R.2 T.2) G.2 e heq).trans (z0q G)).symm
end OMA.S_arxiv_1806_09209.z03
namespace OMA.S_arxiv_1806_09209.z03
section Projection
variable {I:Type} [Fintype I] [Nonempty I]
def z3o (φ:SubLE ≃r SubLE) (hf:∀ x,rank x ≤ 3 → φ x = x)
    (N:ℕ) (color:I → Fin (N+1)) (hcolor:Function.Injective color) (hN:1 ≤ N)
    (G:FinDigraph) (hsize:G.1+2 < N+1):
    ∃ T:FinDigraph,classOf T = φ (z1h (classOf G)) ∧ 
      φ (classOn (z0d.z1D (z0e N color) (coneFin G).2)) = 
      classOn (z0d.z1D (z4D (z0e N color)).2 T.2):=by
  classical
  let M:=z0e N color
  let S:=classOn (z0d.z1D M (coneFin G).2)
  let P:=z0N N color
  let R:=z4D M
  have hsz:Fintype.card (Fin ((coneFin G).1+1)) < N+1:=
    (Fintype.card_fin ((coneFin G).1+1)).trans_lt hsize
  have hfamily:=z4F φ hf N color hcolor (coneFin G).2 hsz
  obtain ⟨T,hT⟩:=z0u (φ (z1h (classOf G)))
  obtain ⟨B,hB⟩:=z0u (φ S)
  have htcard:rank (classOf T) = Fintype.card (Fin ((coneFin G).1+1)):=by
    rw [hT,z0k]
    change (coneFin G).1+1 = Fintype.card (Fin ((coneFin G).1+1))
    simp only [Fintype.card_fin]
  have hn:B.1+1 = (R.1+1)+(T.1+1):=by
    have hh:=hfamily.1
    rw [← hB,← htcard] at hh
    exact hh
  have hni:z1y 0 (classOf R) = 0:=z4G N color hN
  have hr:z5e P (classOf R) (classOf T):=by
    rw [hT]
    exact z2Z φ hf N color hcolor hN (classOf G)
  have hext:ExtBy P (classOf R) (classOf B):=by
    rw [hB]
    exact hfamily.2.2
  have hm:SubLE (classOf R) (classOf B):=by
    rw [hB]
    exact hfamily.2.1
  have hcsub:SubLE (z1h (classOf G)) S:=by
    change SubLE (classOf (coneFin G)) S
    rw [← z0q (coneFin G)]
    exact z0x (coneFin G).2 (z0d.z1D M (coneFin G).2)
      Sum.inr (fun a b h=>Sum.inr.inj h) (fun _ _=>Iff.rfl)
  have ht:SubLE (classOf T) (classOf B):=by
    rw [hT,hB]
    exact φ.map_rel_iff.mpr hcsub
  obtain ⟨f,hfi,hfe⟩:=(z0v R B).mp hm
  obtain ⟨g,hgi,hge⟩:=(z0v T B).mp ht
  have heq:=zkH P (z3i N color hN) R T B hn hni hr hext f hfi hfe g hgi hge
  exact ⟨T,hT,hB.symm.trans heq⟩
end Projection
end OMA.S_arxiv_1806_09209.z03
namespace OMA.S_arxiv_1806_09209.z03
section WeakCoreProjection
variable {I E V:Type} [Fintype I] [Nonempty I] [Fintype E]
def z4T (N d:ℕ) (color:I → Fin (N+1))
    (G:Digraph E) (attach:I → E → Prop) (hsize:Fintype.card I+Fintype.card E < d)
    (f:Fin d → (I × Fin (N+2)) ⊕ E) (hf:Function.Injective f)
    (hc:∀ a b,a ≠ b → (z06 N color G attach).Adj (f a) (f b) ∨ 
      (z06 N color G attach).Adj (f b) (f a)):
    ∃ j:I,∃ g:Fin d → Fin (N+2),Function.Injective g ∧ ∀ a,f a = Sum.inl (j,g a):=by
  classical
  have hnonroot:∃ u j a,f u = Sum.inl (j,a) ∧ a.val ≠ 0:=by
    by_contra h
    have hzero:∀ u j a,f u = Sum.inl (j,a) → a.val = 0:=by
      intro u j a ha
      by_contra hn
      exact h ⟨u,j,a,ha,hn⟩
    let code:Fin d → I ⊕ E:=fun u=>match f u with
      | Sum.inl (j,_)=>Sum.inl j
      | Sum.inr j=>Sum.inr j
    have hci:Function.Injective code:=by
      intro u v hcode
      cases hu:f u with
      | inl x=>
        rcases x with ⟨j,a⟩
        cases hv:f v with
        | inl y=>
          rcases y with ⟨k,b⟩
          simp only [code,hu,hv] at hcode
          have hjk:j = k:=Sum.inl.inj hcode
          have hab:a = b:=Fin.ext ((hzero u j a hu).trans (hzero v k b hv).symm)
          apply hf
          rw [hu,hv,hjk,hab]
        | inr k=>
          simp only [code,hu,hv] at hcode
          cases hcode
      | inr j=>
        cases hv:f v with
        | inl y=>
          rcases y with ⟨k,b⟩
          simp only [code,hu,hv] at hcode
          cases hcode
        | inr k=>
          simp only [code,hu,hv] at hcode
          have hjk:j = k:=Sum.inr.inj hcode
          apply hf
          rw [hu,hv,hjk]
    have hh:=Fintype.card_le_of_injective code hci
    simp only [Fintype.card_fin,Fintype.card_sum] at hh
    omega
  obtain ⟨u0,j,a0,hu0,ha0⟩:=hnonroot
  have hpair:∀ a,a ≠ u0 → (z06 N color G attach).Adj (f u0) (f a) ∨ 
      (z06 N color G attach).Adj (f a) (f u0):=fun a ha=>hc u0 a (Ne.symm ha)
  have hleft:∀ a,∃ v:Fin (N+2),f a = Sum.inl (j,v):=by
    intro a
    by_cases ha:a = u0
    · exact ⟨a0,by rwa [ha]⟩
    have hadj:=hpair a ha
    cases hfa:f a with
    | inl p=>
      rcases p with ⟨k,v⟩
      rw [hu0,hfa] at hadj
      rcases hadj with h | h
      · exact ⟨v,by simpa only [h.1] using hfa⟩
      · exact ⟨v,by simpa only [h.1] using hfa⟩
    | inr k=>
      rw [hu0,hfa] at hadj
      rcases hadj with h | h
      · exact (ha0 h.2).elim
      · exact h.elim
  choose g hg using hleft
  have hgi:Function.Injective g:=by
    intro a b h
    apply hf
    rw [hg a,hg b,h]
  exact ⟨j,g,hgi,hg⟩
def z6j (N:ℕ) (color:I → Fin (N+1))
    (G:Digraph V) (F:Digraph E) (attach:I → E → Prop)
    (hsize:Fintype.card I+Fintype.card E < N+1)
    (f:(I × Fin (N+1)) ⊕ V → (I × Fin (N+2)) ⊕ E) (hf:Function.Injective f)
    (he:∀ u v,(z0d.z1D (z0e N color) G).Adj u v ↔ 
      (z06 N color F attach).Adj (f u) (f v)):
    ∃ g:V → E,Function.Injective g ∧ ∀ u v,G.Adj u v ↔ F.Adj (g u) (g v):=by
  classical
  have hparts:∀ i:I,∃ j:I,∃ g:Fin (N+1) → Fin (N+2),Function.Injective g ∧ 
      ∀ a,f (Sum.inl (i,a)) = Sum.inl (j,g a):=by
    intro i
    apply z4T N (N+1) color F attach hsize (fun a=>f (Sum.inl (i,a)))
    · intro a b h
      exact congrArg Prod.snd (Sum.inl.inj (hf h))
    · intro a b hab
      have hne:a.val ≠ b.val:=fun h=>hab (Fin.ext h)
      rcases Nat.lt_or_gt_of_ne hne with h | h
      · exact Or.inl ((he _ _).mp ⟨rfl,Or.inl h⟩)
      · exact Or.inr ((he _ _).mp ⟨rfl,Or.inl h⟩)
  choose comp coords hcoords hpoint using hparts
  have hcomp:Function.Injective comp:=by
    intro i j hc
    by_contra hij
    have hne:coords i 0 ≠ coords j 0:=by
      intro h
      have hEq:f (Sum.inl (i,0)) = f (Sum.inl (j,0)):=by rw [hpoint i 0,hpoint j 0,hc,h]
      have hh:=hf hEq
      exact hij (congrArg Prod.fst (Sum.inl.inj hh))
    have hval:(coords i 0).val ≠ (coords j 0).val:=fun h=>hne (Fin.ext h)
    have hno:¬(z06 N color F attach).Adj (f (Sum.inl (i,0))) (f (Sum.inl (j,0))):=by
      intro h
      exact hij ((he _ _).mpr h).1
    have hno':¬(z06 N color F attach).Adj (f (Sum.inl (j,0))) (f (Sum.inl (i,0))):=by
      intro h
      exact hij ((he _ _).mpr h).1.symm
    rcases Nat.lt_or_gt_of_ne hval with h | h
    · apply hno
      rw [hpoint i 0,hpoint j 0,hc]
      exact ⟨rfl,Or.inl h⟩
    · apply hno'
      rw [hpoint i 0,hpoint j 0,hc]
      exact ⟨rfl,Or.inl h⟩
  have hcompS:=((Fintype.bijective_iff_injective_and_card comp).mpr ⟨hcomp,rfl⟩).2
  have hright:∀ v:V,∃ e:E,f (Sum.inr v) = Sum.inr e:=by
    intro v
    cases hv:f (Sum.inr v) with
    | inr e=>exact ⟨e,rfl⟩
    | inl p=>
      rcases p with ⟨j,a⟩
      obtain ⟨i,hi⟩:=hcompS j
      let b:=coords i 0
      have hb:f (Sum.inl (i,0)) = Sum.inl (j,b):=by rw [hpoint i 0,hi]
      have hne:a ≠ b:=by
        intro h
        have hh:(Sum.inr v:(I × Fin (N+1)) ⊕ V) = Sum.inl (i,0):=hf (by rw [hv,hb,h])
        cases hh
      have hval:a.val ≠ b.val:=fun h=>hne (Fin.ext h)
      have hno:¬(z06 N color F attach).Adj (f (Sum.inr v)) (f (Sum.inl (i,0))):=by
        intro h
        exact (he _ _).mpr h
      have hno':¬(z06 N color F attach).Adj (f (Sum.inl (i,0))) (f (Sum.inr v)):=by
        intro h
        exact (he _ _).mpr h
      rcases Nat.lt_or_gt_of_ne hval with h | h
      · apply (hno ?_).elim
        rw [hv,hb]
        exact ⟨rfl,Or.inl h⟩
      · apply (hno' ?_).elim
        rw [hv,hb]
        exact ⟨rfl,Or.inl h⟩
  choose g hg using hright
  refine ⟨g,?_,?_⟩
  · intro u v h
    have hEq:f (Sum.inr u) = f (Sum.inr v):=by rw [hg u,hg v,h]
    exact Sum.inr.inj (hf hEq)
  · intro u v
    have hh:=he (Sum.inr u) (Sum.inr v)
    rw [hg u,hg v] at hh
    exact hh
end WeakCoreProjection
end OMA.S_arxiv_1806_09209.z03
namespace OMA.S_arxiv_1806_09209.z03
section NormalizedKernel
def z5z {A B:Type} [Fintype A] [Fintype B] [Nonempty A] [Nonempty B]
    (G:Digraph A) (H:Digraph B):
    classOn (z0d.z1D G H) = classOn (z0d.z1D (z4D G).2 H):=by
  classical
  apply z11 _ _ (Equiv.sumCongr (z0j A) (Equiv.refl B))
  intro u v
  cases u with
  | inl u=>
    cases v with
    | inl v=>
      change G.Adj u v ↔ G.Adj ((z0j A).symm ((z0j A) u)) ((z0j A).symm ((z0j A) v))
      simp only [Equiv.symm_apply_apply]
    | inr v=>rfl
  | inr u=>cases v <;> rfl
def z4Z (φ:SubLE ≃r SubLE) (hf:∀ x,rank x ≤ 3 → φ x = x)
    (G0:FinDigraph):φ (z1h (classOf G0)) = z1h (classOf G0):=by
  classical
  let I:=Fin (G0.1+2)
  let N:=4*(G0.1+2)+10
  let color:I → Fin (N+1):=fun i=>⟨i.val,by have:=i.isLt; dsimp [N]; omega⟩
  have hcolor:Function.Injective color:=by
    intro i j hij
    exact Fin.ext (congrArg (fun x:Fin (N+1)=>x.val) hij)
  let G:Digraph I:=(coneFin G0).2
  have hN:1 ≤ N:=by dsimp [N]; omega
  have hsize:2*Fintype.card I < N+2:=by simp only [I,Fintype.card_fin]; dsimp [N]; omega
  obtain ⟨H,hH⟩:=z0u (φ (classOn (z0o N color G)))
  obtain ⟨f,hfi,hfe,hcard,hclass⟩:=zfB φ hf N hN color hcolor G hsize H hH
  let E:=Outside f
  let F:Digraph E:=zcP H.2 f
  let attach:I → E → Prop:=z4y N H.2 f
  obtain ⟨label,hlabel,hloop⟩:=zcV φ hf N hN color hcolor G hsize F attach hcard hclass
  letI:Nonempty E:=⟨label 0⟩
  have hbase:classOn F = classOn G:=
    z6I φ hf N hN color hcolor G hsize F attach hcard label hlabel hloop hclass
  have hsz:G0.1+2 < N+1:=by dsimp [N]; omega
  obtain ⟨T,hT,hSplit⟩:=z3o φ hf N color hcolor hN G0 hsz
  have hpun:SubLE (classOn (z0d.z1D (z0e N color) G))
      (classOn (z0o N color G)):=z4g N color G
  have hsub:SubLE (classOn (z0d.z1D (z0e N color) T.2))
      (classOn (z06 N color F attach)):=by
    have hh:=φ.map_rel_iff.mpr hpun
    have hSplit':φ (classOn (z0d.z1D (z0e N color) G)) = 
        classOn (z0d.z1D (z4D (z0e N color)).2 T.2):=hSplit
    rw [hSplit'] at hh
    rw [z5z (z0e N color) T.2,hclass]
    exact hh
  obtain ⟨e,hei,hee⟩:=(z0r _ _).mp hsub
  have hlarge:Fintype.card I+Fintype.card E < N+1:=by
    change Fintype.card I+Fintype.card (Outside f) < N+1
    rw [hcard]
    simp only [I,Fintype.card_fin]
    dsimp [N]
    omega
  obtain ⟨g,hgi,hge⟩:=z6j N color T.2 F attach hlarge e hei hee
  have hTF:SubLE (classOf T) (classOn F):=by
    rw [← z0q T]
    exact z0x T.2 F g hgi hge
  have hFG:classOn G = z1h (classOf G0):=z0q (coneFin G0)
  have hle:SubLE (φ (z1h (classOf G0))) (z1h (classOf G0)):=by
    rw [← hT,← hFG,← hbase]
    exact hTF
  exact z78 hle (z0k φ _)
def zfw (φ:SubLE ≃r SubLE) (hf:∀ x,rank x ≤ 3 → φ x = x):φ = 1:=by
  have hcone:∀ x,φ (z1h x) = z1h x:=by
    intro x
    induction x using Quot.inductionOn with
    | h G=>exact z4Z φ hf G
  apply RelIso.ext
  intro x
  exact zdA φ hcone x
end NormalizedKernel
end OMA.S_arxiv_1806_09209.z03
namespace z0c
open scoped BigOperators
def z0B (b:ℕ):(m:ℕ) → (Fin m → Fin b) → ℕ
  | 0,_=>0
  | m + 1,v=>(v 0).val + b * z0B b m (Fin.tail v)
def z2U (b m:ℕ) (hb:0 < b) (v:Fin m → Fin b):
    z0B b m v < b ^ m:=by
  induction m with
  | zero=>simp [z0B]
  | succ m ih=>
    have h:=ih (Fin.tail v)
    have h0:=(v 0).isLt
    simp only [z0B,pow_succ]
    nlinarith
def z1c (b m:ℕ) (hb:0 < b) (v:Fin m → Fin b) (i:Fin m):
    z0B b m v / b ^ i.val % b = (v i).val:=by
  induction m with
  | zero=>exact Fin.elim0 i
  | succ m ih=>
    refine Fin.cases ?_ (fun j=>?_) i
    · simp [z0B,Nat.mod_eq_of_lt (v 0).isLt,Nat.add_mod]
    · have hdiv:z0B b (m+1) v / b = z0B b m (Fin.tail v):=by
        simp [z0B,Nat.add_mul_div_left,Nat.div_eq_of_lt (v 0).isLt,hb]
      calc
        _ = (z0B b (m+1) v / b) / b ^ j.val % b:=by
          change z0B b (m+1) v / b ^ (j.val+1) % b = _
          rw [Nat.div_div_eq_div_mul,pow_succ']
        _ = _:=by rw [hdiv]; exact ih (Fin.tail v) j
def zcW (b m:ℕ) (v:Fin m → Fin b):
    z0B b m v = ∑ i:Fin m,(v i).val*b^i.val:=by
  induction m with
  | zero=>simp [z0B]
  | succ m ih=>
    rw [Fin.sum_univ_succ]
    simp only [z0B,Fin.val_zero,pow_zero,mul_one,Fin.val_succ]
    rw [ih,Finset.mul_sum]
    apply congrArg (fun x=>(v 0).val+x)
    apply Finset.sum_congr rfl
    intro i hi
    simp only [Fin.tail,pow_succ]
    ring
noncomputable def z0T {n:ℕ} (G:Digraph (Fin n)) (u v:Fin n):Fin 2:=by
  classical
  exact if G.Adj u v then 1 else 0
noncomputable def zgS {n:ℕ} (G:Digraph (Fin n)):Fin (n*n) → Fin 2:=
  fun i=>z0T G (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2
noncomputable def z1T {n:ℕ} (G:Digraph (Fin n)):ℕ:=z0B 2 (n*n) (zgS G)
def z0h (n m:ℕ):Digraph (Fin n) where
  Adj u v:=bit m (u.val*n+v.val) = 1
instance codeGraphDecidable (n m:ℕ):DecidableRel (z0h n m).Adj:=by
  intro u v
  change Decidable (bit m (u.val*n+v.val) = 1)
  infer_instance
def z3I {n:ℕ} (G:Digraph (Fin n)):z1T G < 2^(n*n):=z2U 2 _ (by decide) _
def z53 {n:ℕ} (G:Digraph (Fin n)) (u v:Fin n):
    bit (z1T G) (u.val*n+v.val) = (z0T G u v).val:=by
  classical
  have hi:(finProdFinEquiv (u,v)).val = u.val*n+v.val:=by
    change v.val+n*u.val = u.val*n+v.val
    ac_rfl
  have hh:=z1c 2 (n*n) (by decide) (zgS G) (finProdFinEquiv (u,v))
  rw [hi] at hh
  simpa only [bit,z1T,zgS,Equiv.symm_apply_apply] using hh
def z1f {n:ℕ} (G:Digraph (Fin n)):z0h n (z1T G) = G:=by
  classical
  ext u v
  change bit (z1T G) (u.val*n+v.val) = 1 ↔ G.Adj u v
  rw [z53]
  by_cases h:G.Adj u v <;> simp [z0T,h]
def zgk (m a b:ℕ) (ha:a < 2^m) (hb:b < 2^m)
    (h:∀ i:Fin m,bit a i.val = bit b i.val):a = b:=by
  induction m generalizing a b with
  | zero=>simp only [pow_zero] at ha hb; omega
  | succ m ih=>
    have ha':a/2 < 2^m:=(Nat.div_lt_iff_lt_mul (by decide)).mpr (by simpa only [pow_succ] using ha)
    have hb':b/2 < 2^m:=(Nat.div_lt_iff_lt_mul (by decide)).mpr (by simpa only [pow_succ] using hb)
    have hh:a/2 = b/2:=ih _ _ ha' hb' (by
      intro i
      have hi:=h i.succ
      simpa only [bit,Fin.val_succ,pow_succ',Nat.div_div_eq_div_mul] using hi)
    have hz:=h 0
    simp only [bit,Fin.val_zero,pow_zero,Nat.div_one] at hz
    have haM:=Nat.mod_add_div a 2
    have hbM:=Nat.mod_add_div b 2
    omega
def z30 (n m:ℕ) (hm:m < 2^(n*n)):z1T (z0h n m) = m:=by
  apply zgk (n*n) _ _ (z3I _) hm
  intro i
  obtain ⟨⟨u,v⟩,hi⟩:=finProdFinEquiv.surjective i
  have hiv:i.val = u.val*n+v.val:=by rw [← hi]; change v.val+n*u.val = _; ac_rfl
  rw [hiv,z53]
  have hlt:bit m (u.val*n+v.val) < 2:=Nat.mod_lt _ (by decide)
  by_cases he:bit m (u.val*n+v.val) = 1
  · simp [z0T,z0h,he]
  · have hz:bit m (u.val*n+v.val) = 0:=by omega
    simp [z0T,z0h,hz]
end z0c
namespace z0c
open scoped BigOperators
def z49 (n m:ℕ) (u v:Fin n):
    (z0T (z0h n m) u v).val = bit m (u.val*n+v.val):=by
  classical
  have hlt:bit m (u.val*n+v.val) < 2:=Nat.mod_lt _ (by decide)
  by_cases he:bit m (u.val*n+v.val) = 1
  · simp [z0T,z0h,he]
  · have hz:bit m (u.val*n+v.val) = 0:=by omega
    simp [z0T,z0h,hz]
def z6Y {n:ℕ} (G:Digraph (Fin n)):
    z1T G = ∑ u:Fin n,∑ v:Fin n,(z0T G u v).val*2^(u.val*n+v.val):=by
  rw [z1T,zcW,← Fintype.sum_prod_type']
  symm
  apply Fintype.sum_equiv finProdFinEquiv
  rintro ⟨u,v⟩
  simp only [zgS,Equiv.symm_apply_apply]
  congr 2
  change u.val*n+v.val = v.val+n*u.val
  ac_rfl
def z3t {n:ℕ} (e:Equiv.Perm (Fin n)):List ℕ:=List.ofFn (fun i=>(e i).val)
@[simp] theorem permList_get {n:ℕ} (e:Equiv.Perm (Fin n)) (i:Fin n):
    (z3t e)[i.val]! = (e i).val:=by simp [z3t]
def z1C (n:ℕ) (f:ℕ → ℕ):((List.range n).map f).sum = ∑ i:Fin n,f i.val:=by
  induction n with
  | zero=>simp
  | succ n ih=>
    rw [List.range_succ,List.map_append,List.sum_append]
    simp only [List.map_singleton,List.sum_singleton]
    rw [ih,Fin.sum_univ_castSucc]
    rfl
def z4o (L:List ℕ) (f:ℕ → List ℕ):
    (L.flatMap f).sum = (L.map (fun i=>(f i).sum)).sum:=by
  induction L with
  | nil=>rfl
  | cons a L ih=>simp only [List.flatMap_cons,List.sum_append,List.map_cons,List.sum_cons,ih]
def reindex_sum (m n:ℕ) (e:Equiv.Perm (Fin n)):
    reindex m n (z3t e) = ∑ u:Fin n,∑ v:Fin n,
      bit m (u.val*n+v.val)*2^((e u).val*n+(e v).val):=by
  unfold reindex
  rw [z4o,z1C]
  apply Finset.sum_congr rfl
  intro u hu
  rw [z1C]
  simp only [permList_get]
def za7 {n:ℕ} (G:Digraph (Fin n)) (e:Equiv.Perm (Fin n)):Digraph (Fin n):=
  ⟨fun u v=>G.Adj (e.symm u) (e.symm v)⟩
def zgR {n:ℕ} (G:Digraph (Fin n)) (e:Equiv.Perm (Fin n)) (u v:Fin n):
    z0T (za7 G e) (e u) (e v) = z0T G u v:=by
  classical
  simp only [z0T,za7,Equiv.symm_apply_apply]
def z5J (m n:ℕ) (e:Equiv.Perm (Fin n)):
    reindex m n (z3t e) = z1T (za7 (z0h n m) e):=by
  rw [reindex_sum,z6Y]
  apply Fintype.sum_equiv e
  intro u
  apply Fintype.sum_equiv e
  intro v
  rw [zgR,z49]
def zf7 (m n:ℕ) (e:Equiv.Perm (Fin n)):
    z0h n (reindex m n (z3t e)) = za7 (z0h n m) e:=by
  rw [z5J,z1f]
end z0c
namespace z0c
def zhV (n:ℕ):List.ofFn (fun i:Fin n=>i.val) = List.range n:=by
  apply List.ext_getElem <;> simp
def za6 {n:ℕ} (e:Equiv.Perm (Fin n)):(z3t e).Perm (List.range n):=by
  simpa only [z3t,Function.comp_def,zhV] using e.ofFn_comp_perm (fun i:Fin n=>i.val)
def perm_of_list {n:ℕ} (p:List ℕ) (hp:p.Perm (List.range n)):
    ∃ e:Equiv.Perm (Fin n),z3t e = p:=by
  classical
  have hlen:p.length = n:=by simpa only [List.length_range] using hp.length_eq
  subst n
  have hnodup:p.Nodup:=hp.nodup_iff.mpr (List.nodup_range)
  let f:Fin p.length → Fin p.length:=fun i=>⟨p.get i,List.mem_range.mp (hp.mem_iff.mp (List.get_mem p i))⟩
  have hfi:Function.Injective f:=by
    intro i j h
    exact hnodup.injective_get (congrArg Fin.val h)
  let e:=Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hfi,rfl⟩)
  refine ⟨e,?_⟩
  change List.ofFn p.get = p
  exact List.ofFn_get p
def z0l (n:ℕ) (P:List (List ℕ)):Prop:=
  P.toFinset = (List.range n).permutations'.toFinset
def z87 {n:ℕ} {P:List (List ℕ)} (hP:z0l n P)
    (e:Equiv.Perm (Fin n)):z3t e ∈ P:=by
  have hh:z3t e ∈ (List.range n).permutations':=List.mem_permutations'.mpr (za6 e)
  have ht:z3t e ∈ P.toFinset:=by rw [hP]; exact List.mem_toFinset.mpr hh
  exact List.mem_toFinset.mp ht
def zcZ {n:ℕ} {P:List (List ℕ)} (hP:z0l n P)
    {p:List ℕ} (hp:p ∈ P):∃ e:Equiv.Perm (Fin n),z3t e = p:=by
  have ht:p ∈ (List.range n).permutations'.toFinset:=by rw [← hP]; exact List.mem_toFinset.mpr hp
  exact perm_of_list p (List.mem_permutations'.mp (List.mem_toFinset.mp ht))
def zfb (a b:Bool) (h:(a && b) = true):a = true ∧ b = true:=by
  cases a <;> cases b <;> simp_all
def zdo:List ℕ → List ℕ → Bool
  | [],[]=>true
  | a::L,b::R=>decide (a = b) && zdo L R
  | _,_=>false
def zgM (L R:List ℕ) (h:zdo L R = true):L = R:=by
  induction L generalizing R with
  | nil=>cases R <;> simp_all [zdo]
  | cons a L ih=>
    cases R with
    | nil=>simp [zdo] at h
    | cons b R=>
      obtain ⟨hab,ht⟩:=zfb _ _ h
      exact congrArg₂ List.cons (of_decide_eq_true hab) (ih R ht)
def zdg (Q:List (List ℕ)) (p:List ℕ):Bool:=Q.any (zdo p)
def z5K (Q:List (List ℕ)) (p:List ℕ) (h:zdg Q p = true):p ∈ Q:=by
  obtain ⟨q,hq,he⟩:=List.any_eq_true.mp h
  rw [zgM p q he]
  exact hq
def samePermSet (P Q:List (List ℕ)):Bool:=
  P.all (zdg Q) && Q.all (zdg P)
def z1G (n:ℕ) (P:List (List ℕ))
    (h:samePermSet P (List.range n).permutations' = true):z0l n P:=by
  obtain ⟨hL,hR⟩:=zfb _ _ h
  apply Finset.ext
  intro p
  simp only [List.mem_toFinset]
  constructor
  · intro hp
    exact z5K _ p (List.all_eq_true.mp hL p hp)
  · intro hp
    exact z5K _ p (List.all_eq_true.mp hR p hp)
def z1b:z0l 2 perms2:=z1G 2 perms2 (by decide +kernel)
def z0Q:z0l 3 perms3:=z1G 3 perms3 (by decide +kernel)
def zgE:z0l 4 perms4:=z1G 4 perms4 (by decide +kernel)
end z0c
namespace z0c
def z5u {n:ℕ} (G H:Digraph (Fin n)):Prop:=
  ∃ e:Equiv.Perm (Fin n),∀ u v,G.Adj u v ↔ H.Adj (e u) (e v)
def zkE {n:ℕ} (G:Digraph (Fin n)):z5u G G:=⟨Equiv.refl _,fun _ _=>Iff.rfl⟩
def zdx {n:ℕ} {G H:Digraph (Fin n)} (h:z5u G H):z5u H G:=by
  obtain ⟨e,he⟩:=h
  refine ⟨e.symm,?_⟩
  intro u v
  simpa only [Equiv.apply_symm_apply] using (he (e.symm u) (e.symm v)).symm
def z5U {n:ℕ} {G H K:Digraph (Fin n)} (h:z5u G H) (h':z5u H K):
    z5u G K:=by
  obtain ⟨e,he⟩:=h
  obtain ⟨f,hf⟩:=h'
  exact ⟨e.trans f,fun u v=>(he u v).trans (hf (e u) (e v))⟩
def zgg (m n:ℕ) (e:Equiv.Perm (Fin n)):
    z5u (z0h n m) (z0h n (reindex m n (z3t e))):=by
  refine ⟨e,?_⟩
  intro u v
  rw [zf7]
  simp only [za7,Equiv.symm_apply_apply]
def zak (n m k:ℕ) (hk:k < 2^(n*n))
    (e:Equiv.Perm (Fin n)) (he:∀ u v,(z0h n m).Adj u v ↔ (z0h n k).Adj (e u) (e v)):
    reindex m n (z3t e) = k:=by
  have heq:za7 (z0h n m) e = z0h n k:=by
    ext u v
    change (z0h n m).Adj (e.symm u) (e.symm v) ↔ (z0h n k).Adj u v
    simpa only [Equiv.apply_symm_apply] using he (e.symm u) (e.symm v)
  rw [z5J,heq,z30 n k hk]
def z0y (n:ℕ) (P:List (List ℕ)) (m:ℕ):ℕ:=(P.map (reindex m n)).foldl min m
def z5W (L:List ℕ) (a:ℕ):L.foldl min a ≤ a:=by
  induction L generalizing a with
  | nil=>exact le_rfl
  | cons b L ih=>exact (ih (min a b)).trans (min_le_left _ _)
def zgU (L:List ℕ) (a x:ℕ) (hx:x ∈ L):L.foldl min a ≤ x:=by
  induction L generalizing a with
  | nil=>cases hx
  | cons b L ih=>
    rcases List.mem_cons.mp hx with h | h
    · subst x
      exact (z5W L (min a b)).trans (min_le_right _ _)
    · exact ih (min a b) h
def zgT (L:List ℕ) (a:ℕ):L.foldl min a = a ∨ L.foldl min a ∈ L:=by
  induction L generalizing a with
  | nil=>exact Or.inl rfl
  | cons b L ih=>
    rcases ih (min a b) with h | h
    · rcases le_total a b with hab | hba
      · exact Or.inl (h.trans (min_eq_left hab))
      · exact Or.inr (List.mem_cons.mpr (Or.inl (h.trans (min_eq_right hba))))
    · exact Or.inr (List.mem_cons.mpr (Or.inr h))
def z16 (n:ℕ) (P:List (List ℕ)) (m:ℕ) (hm:m < 2^(n*n)):
    z0y n P m < 2^(n*n):=(z5W _ _).trans_lt hm
def z1M {n:ℕ} {P:List (List ℕ)} (hP:z0l n P) (m:ℕ):
    z5u (z0h n m) (z0h n (z0y n P m)):=by
  rcases zgT (P.map (reindex m n)) m with hm | hp
  · rw [show z0y n P m = m from hm]
    exact zkE _
  · obtain ⟨p,hp,hval⟩:=List.mem_map.mp hp
    obtain ⟨e,he⟩:=zcZ hP hp
    have hc:z0y n P m = reindex m n (z3t e):=by rw [he]; exact hval.symm
    rw [hc]
    exact zgg m n e
def z2N {n:ℕ} {P:List (List ℕ)} (hP:z0l n P)
    (m k:ℕ) (hk:k < 2^(n*n)) (h:z5u (z0h n m) (z0h n k)):
    z0y n P m ≤ k:=by
  obtain ⟨e,he⟩:=h
  exact zgU _ m k (List.mem_map.mpr ⟨z3t e,z87 hP e,
    zak n m k hk e he⟩)
def z28 {n:ℕ} {P:List (List ℕ)} (hP:z0l n P)
    (m k:ℕ) (hm:m < 2^(n*n)) (hk:k < 2^(n*n)) (h:z5u (z0h n m) (z0h n k)):
    z0y n P m = z0y n P k:=by
  apply Nat.le_antisymm
  · exact z2N hP _ _ (z16 n P k hk)
      (z5U h (z1M hP k))
  · exact z2N hP _ _ (z16 n P m hm)
      (z5U (zdx h) (z1M hP m))
def z5F {n:ℕ} {P:List (List ℕ)} (hP:z0l n P)
    (m k:ℕ) (hm:m < 2^(n*n)) (hk:k < 2^(n*n)):
    z5u (z0h n m) (z0h n k) ↔ z0y n P m = z0y n P k:=by
  constructor
  · exact z28 hP m k hm hk
  · intro h
    have hi:=z1M hP m
    rw [h] at hi
    exact z5U hi (zdx (z1M hP k))
end z0c
namespace OMA.S_arxiv_1806_09209.z03
open z0c
def z08 (n m:ℕ):D:=classOf ⟨n,z0h (n+1) m⟩
def z3z (n m:ℕ):rank (z08 n m) = n+1:=rfl
def z2w {n:ℕ} {P:List (List ℕ)} (hP:z0l (n+1) P)
    (m k:ℕ) (hm:m < 2^((n+1)*(n+1))) (hk:k < 2^((n+1)*(n+1))):
    z08 n m = z08 n k ↔ z0y (n+1) P m = z0y (n+1) P k:=by
  exact (z0w (⟨n,z0h (n+1) m⟩:FinDigraph)
    (⟨n,z0h (n+1) k⟩:FinDigraph)).trans (z5F hP m k hm hk)
def z0A {n:ℕ} {P:List (List ℕ)} (hP:z0l (n+1) P) (m:ℕ):
    z08 n m = z08 n (z0y (n+1) P m):=
  (z0w _ _).mpr (z1M hP m)
def z1B (n:ℕ) (x:D) (hr:rank x = n+1):
    ∃ m:ℕ,m < 2^((n+1)*(n+1)) ∧ x = z08 n m:=by
  induction x using Quot.inductionOn with
  | h G=>
    rcases G with ⟨k,G⟩
    have hk:k = n:=by change k+1 = n+1 at hr; omega
    subst k
    refine ⟨z1T G,z3I G,?_⟩
    exact congrArg classOf (congrArg (fun H:Digraph (Fin (n+1))=>(⟨n,H⟩:FinDigraph))
      (z1f G).symm)
noncomputable def codeRaw (n:ℕ) (P:List (List ℕ)) (G:FinDigraph):ℕ:=
  if G.1 = n then z0y (G.1+1) P (z1T G.2) else 0
def codeRaw_iso {n:ℕ} {P:List (List ℕ)} (hP:z0l (n+1) P)
    (G H:FinDigraph) (h:IsIsoRel G H):codeRaw n P G = codeRaw n P H:=by
  obtain ⟨k,G⟩:=G
  obtain ⟨l,H⟩:=H
  have hkl:k = l:=by
    have hh:=iso_size h
    change k+1 = l+1 at hh
    omega
  subst l
  by_cases hkn:k = n
  · subst k
    have hi:z5u (z0h (n+1) (z1T G)) (z0h (n+1) (z1T H)):=by
      rw [z1f,z1f]
      exact h
    simpa only [codeRaw,ite_true] using z28 hP _ _ (z3I G) (z3I H) hi
  · simp only [codeRaw,if_neg hkn]
noncomputable def codeD (n:ℕ) (P:List (List ℕ)) (hP:z0l (n+1) P):D → ℕ:=
  Quot.lift (codeRaw n P) (fun G H h=>codeRaw_iso hP G H h)
def z1R {n:ℕ} {P:List (List ℕ)} (hP:z0l (n+1) P)
    (m:ℕ) (hm:m < 2^((n+1)*(n+1))):codeD n P hP (z08 n m) = z0y (n+1) P m:=by
  change (if n = n then z0y (n+1) P (z1T (z0h (n+1) m)) else 0) = _
  rw [if_pos rfl,z30 (n+1) m hm]
end OMA.S_arxiv_1806_09209.z03
namespace z0c
open scoped BigOperators
def z25 (n:ℕ) (v:Fin (n+1)) (i:Fin n):Fin (n+1):=
  ⟨if i.val < v.val then i.val else i.val+1,by have:=i.isLt; split_ifs <;> norm_num at * <;> omega⟩
def z4c (n:ℕ) (v:Fin (n+1)):Function.Injective (z25 n v):=by
  intro i j hij
  have hh:=congrArg Fin.val hij
  change (if i.val < v.val then i.val else i.val+1) = (if j.val < v.val then j.val else j.val+1) at hh
  apply Fin.ext
  split_ifs at hh <;> omega
def zdB (n m:ℕ) (v:Fin (n+1)):Digraph (Fin n):=
  ⟨fun u w=>(z0h (n+1) m).Adj (z25 n v u) (z25 n v w)⟩
def z7S (n m:ℕ) (v:Fin (n+1)):
    erase m (n+1) v.val = z1T (zdB n m v):=by
  unfold erase
  simp only [Nat.add_sub_cancel]
  rw [z4o,z1C,z6Y]
  apply Finset.sum_congr rfl
  intro u hu
  rw [z1C]
  apply Finset.sum_congr rfl
  intro w hw
  have hh:z0T (zdB n m v) u w = z0T (z0h (n+1) m) (z25 n v u) (z25 n v w):=rfl
  rw [hh,z49]
  rfl
def z5a (n m:ℕ) (v:Fin (n+1)):
    z0h n (erase m (n+1) v.val) = zdB n m v:=by
  rw [z7S,z1f]
def z1d (n m b:ℕ):Digraph (Fin (n+1)) where
  Adj u v:=if u.val < n then
      (if v.val < n then bit m (u.val*n+v.val) = 1 else bit b u.val = 1)
    else (if v.val < n then bit b (n+v.val) = 1 else bit b (2*n) = 1)
def z7O (n m b:ℕ) (u v:Fin (n+1)):
    (z0T (z1d n m b) u v).val = 
      if u.val < n then (if v.val < n then bit m (u.val*n+v.val) else bit b u.val)
      else (if v.val < n then bit b (n+v.val) else bit b (2*n)):=by
  classical
  have key (k:ℕ):(if k%2 = 1 then (1:Fin 2) else 0).val = k%2:=by
    have:=Nat.mod_lt k (by decide:0 < 2)
    split_ifs <;> norm_num at * <;> omega
  by_cases hu:u.val < n <;> by_cases hv:v.val < n <;>
    simp only [z0T,z1d,hu,hv,ite_true,ite_false,bit] <;> apply key
def z6B (n m b:ℕ):extend m n b = z1T (z1d n m b):=by
  unfold extend
  rw [z4o,z1C,z1C,z1C,z6Y]
  simp_rw [z1C,Fin.sum_univ_castSucc,z7O,Fin.val_castSucc,Fin.val_last]
  simp only [Fin.isLt,ite_true,lt_self_iff_false,ite_false]
  rw [Finset.sum_add_distrib]
  have he:n*(n+1)+n = (n+1)^2-1:=by
    have hh:(n+1)^2 = n*(n+1)+n+1:=by ring
    omega
  rw [he]
  omega
def z6C (n m b:ℕ):z0h (n+1) (extend m n b) = z1d n m b:=by
  rw [z6B,z1f]
def zkI (n m b:ℕ):extend m n b < 2^((n+1)*(n+1)):=by
  rw [z6B]
  exact z3I _
end z0c
namespace z0c
@[simp] theorem z2I {n:ℕ} (G:Digraph (Fin n)) (u v:Fin n):
    (z0T G u v).val = 1 ↔ G.Adj u v:=by
  classical
  by_cases h:G.Adj u v <;> simp [z0T,h]
def z4L {n:ℕ} (H:Digraph (Fin (n+1))):Digraph (Fin n):=
  ⟨fun u v=>H.Adj u.castSucc v.castSucc⟩
noncomputable def z5b {n:ℕ} (H:Digraph (Fin (n+1))):Fin (2*n+1) → Fin 2:=
  fun k=>if hk:k.val < n then z0T H (⟨k.val,by omega⟩:Fin (n+1)) (Fin.last n)
    else if hl:k.val < 2*n then z0T H (Fin.last n) (⟨k.val-n,by omega⟩:Fin (n+1))
    else z0T H (Fin.last n) (Fin.last n)
noncomputable def z36 {n:ℕ} (H:Digraph (Fin (n+1))):ℕ:=
  z0B 2 (2*n+1) (z5b H)
def zkZ {n:ℕ} (H:Digraph (Fin (n+1))):z36 H < 2^(2*n+1):=
  z2U 2 _ (by decide) _
def zkc {n:ℕ} (H:Digraph (Fin (n+1))) (u:Fin n):
    bit (z36 H) u.val = (z0T H u.castSucc (Fin.last n)).val:=by
  have hh:=z1c 2 (2*n+1) (by decide) (z5b H) ⟨u.val,by have:=u.isLt; omega⟩
  simpa only [bit,z36,z5b,u.isLt,dite_true,Fin.castSucc,Fin.castAdd,Fin.castLE] using hh
def zl0 {n:ℕ} (H:Digraph (Fin (n+1))) (u:Fin n):
    bit (z36 H) (n+u.val) = (z0T H (Fin.last n) u.castSucc).val:=by
  have hl:n+u.val < 2*n:=by have:=u.isLt; omega
  have hn:¬n+u.val < n:=by omega
  have hh:=z1c 2 (2*n+1) (by decide) (z5b H) ⟨n+u.val,by omega⟩
  simpa only [bit,z36,z5b,hn,hl,dite_false,dite_true,Nat.add_sub_cancel_left,Fin.castSucc,Fin.castAdd,Fin.castLE] using hh
def zhA {n:ℕ} (H:Digraph (Fin (n+1))):
    bit (z36 H) (2*n) = (z0T H (Fin.last n) (Fin.last n)).val:=by
  have hn:¬2*n < n:=by omega
  have hh:=z1c 2 (2*n+1) (by decide) (z5b H) ⟨2*n,by omega⟩
  simpa only [bit,z36,z5b,hn,lt_self_iff_false,dite_false] using hh
def z6i {n:ℕ} (H:Digraph (Fin (n+1))):
    z1d n (z1T (z4L H)) (z36 H) = H:=by
  classical
  ext u v
  refine Fin.lastCases ?_ (fun u=>?_) u
  · refine Fin.lastCases ?_ (fun v=>?_) v
    · simpa only [z1d,Fin.val_last,lt_self_iff_false,ite_false,zhA] using
        z2I H (Fin.last n) (Fin.last n)
    · simpa only [z1d,Fin.val_last,Fin.val_castSucc,lt_self_iff_false,Fin.isLt,ite_false,ite_true,zl0] using
        z2I H (Fin.last n) v.castSucc
  · refine Fin.lastCases ?_ (fun v=>?_) v
    · simpa only [z1d,Fin.val_last,Fin.val_castSucc,lt_self_iff_false,Fin.isLt,ite_false,ite_true,zkc] using
        z2I H u.castSucc (Fin.last n)
    · simpa only [z1d,Fin.val_castSucc,Fin.isLt,ite_true,z53,z4L] using
        z2I (z4L H) u v
def zcB {n:ℕ} (H:Digraph (Fin (n+1))):
    H = z0h (n+1) (extend (z1T (z4L H)) n (z36 H)):=by
  rw [z6C,z6i]
end z0c
namespace z0c
def z7X (n:ℕ) (f:Fin n → Fin (n+1)) (hf:Function.Injective f):
    ∃ e:Equiv.Perm (Fin (n+1)),∀ i,e i.castSucc = f i:=by
  classical
  obtain ⟨z,hz0,hzu⟩:=Fintype.existsUnique_notMem_image_of_injective_of_card_eq_add_one f hf (by simp)
  have hz:∀ i,z ≠ f i:=by
    intro i h
    exact hz0 (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,h.symm⟩)
  let k:Fin (n+1) → Fin (n+1):=Fin.lastCases z f
  have hki:Function.Injective k:=by
    intro a b hab
    revert hab
    refine Fin.lastCases ?_ (fun a=>?_) a
    · refine Fin.lastCases ?_ (fun b=>?_) b
      · exact fun _=>rfl
      · intro h
        exact (hz b (by simpa [k] using h)).elim
    · refine Fin.lastCases ?_ (fun b=>?_) b
      · intro h
        exact (hz a (by simpa [k] using h.symm)).elim
      · intro h
        exact congrArg Fin.castSucc (hf (by simpa [k] using h))
  let e:=Equiv.ofBijective k ((Fintype.bijective_iff_injective_and_card k).mpr ⟨hki,rfl⟩)
  exact ⟨e,fun i=>by simp [e,k]⟩
def z3w (n m:ℕ) (hm:m < 2^(n*n))
    (H:Digraph (Fin (n+1))) (f:Fin n → Fin (n+1)) (hf:Function.Injective f)
    (he:∀ u v,(z0h n m).Adj u v ↔ H.Adj (f u) (f v)):
    ∃ b < 2^(2*n+1),∃ e:Equiv.Perm (Fin (n+1)),
      ∀ u v,(z0h (n+1) (extend m n b)).Adj u v ↔ H.Adj (e u) (e v):=by
  classical
  obtain ⟨e,hec⟩:=z7X n f hf
  let K:Digraph (Fin (n+1)):=⟨fun u v=>H.Adj (e u) (e v)⟩
  have hold:z4L K = z0h n m:=by
    ext u v
    change H.Adj (e u.castSucc) (e v.castSucc) ↔ (z0h n m).Adj u v
    rw [hec u,hec v]
    exact (he u v).symm
  have hk:=zcB K
  rw [hold,z30 n m hm] at hk
  refine ⟨z36 K,zkZ K,e,?_⟩
  intro u v
  rw [← hk]
def z7T (n:ℕ) (v:Fin (n+1)) (i:Fin n):z25 n v i = v.succAbove i:=by
  apply Fin.ext
  by_cases hi:i.val < v.val
  · rw [Fin.succAbove_of_castSucc_lt v i hi]
    simp only [z25,hi,ite_true,Fin.val_castSucc]
  · rw [Fin.succAbove_of_le_castSucc v i (by exact Nat.le_of_not_gt hi)]
    simp only [z25,hi,ite_false,Fin.val_succ]
def z4Q (n m:ℕ) (G:Digraph (Fin n))
    (f:Fin n → Fin (n+1)) (hf:Function.Injective f)
    (he:∀ u v,G.Adj u v ↔ (z0h (n+1) m).Adj (f u) (f v)):
    ∃ z:Fin (n+1),∃ e:Equiv.Perm (Fin n),
      ∀ u v,G.Adj u v ↔ (z0h n (erase m (n+1) z.val)).Adj (e u) (e v):=by
  classical
  obtain ⟨z,hz0,hzu⟩:=Fintype.existsUnique_notMem_image_of_injective_of_card_eq_add_one f hf (by simp)
  have hz:∀ i,f i ≠ z:=by
    intro i h
    exact hz0 (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,h⟩)
  let e':Fin n → Fin n:=fun i=>(finSuccAboveEquiv z).symm ⟨f i,hz i⟩
  have her:∀ i,z25 n z (e' i) = f i:=by
    intro i
    rw [z7T]
    have hh:=(finSuccAboveEquiv z).apply_symm_apply ⟨f i,hz i⟩
    exact congrArg Subtype.val hh
  have hei:Function.Injective e':=by
    intro i j h
    apply hf
    rw [← her i,← her j,h]
  let e:=Equiv.ofBijective e' ((Fintype.bijective_iff_injective_and_card e').mpr ⟨hei,rfl⟩)
  refine ⟨z,e,?_⟩
  intro u v
  rw [z5a]
  change G.Adj u v ↔ (z0h (n+1) m).Adj (z25 n z (e' u)) (z25 n z (e' v))
  rw [her u,her v]
  exact he u v
end z0c
namespace OMA.S_arxiv_1806_09209.z03
open z0c
def Upper (r:ℕ) (x:D):={y:D // rank y = r ∧ SubLE x y}
noncomputable def zgB (φ:SubLE ≃r SubLE) (r:ℕ) (x:D):Upper r x ≃ Upper r (φ x) where
  toFun y:=⟨φ y.val,by rw [z0k]; exact y.property.1,φ.map_rel_iff.mpr y.property.2⟩
  invFun y:=⟨φ.symm y.val,by rw [z0k]; exact y.property.1,by
    apply φ.map_rel_iff.mp
    simpa only [RelIso.apply_symm_apply] using y.property.2⟩
  left_inv y:=Subtype.ext (φ.symm_apply_apply y.val)
  right_inv y:=Subtype.ext (φ.apply_symm_apply y.val)
def z1q (φ:SubLE ≃r SubLE) (r:ℕ) (x:D):
    Nat.card (Upper r (φ x)) = Nat.card (Upper r x):=
  (Nat.card_congr (zgB φ r x)).symm
noncomputable def z2t (n:ℕ) (P:List (List ℕ)) (m:ℕ):Finset ℕ:=
  ((List.range (2^(2*(n+1)+1))).map (fun b=>z0y (n+2) P (extend m (n+1) b))).toFinset
def z4b (n:ℕ) (P:List (List ℕ)) (m c:ℕ) (hc:c ∈ z2t n P m):
    c < 2^((n+2)*(n+2)):=by
  classical
  obtain ⟨b,hb,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp hc)
  exact z16 _ _ _ (zkI _ _ _)
def z6Z (n m b:ℕ):SubLE (z08 n m) (z08 (n+1) (extend m (n+1) b)):=by
  apply (z0v (⟨n,z0h (n+1) m⟩:FinDigraph)
    (⟨n+1,z0h (n+2) (extend m (n+1) b)⟩:FinDigraph)).mpr
  refine ⟨Fin.castSucc,Fin.castSucc_injective (n+1),?_⟩
  intro u v
  rw [z6C]
  simp only [z0h,z1d,Fin.val_castSucc,Fin.isLt,ite_true]
def z4w {n:ℕ} {P:List (List ℕ)} (hP:z0l (n+2) P)
    (m:ℕ) (hm:m < 2^((n+1)*(n+1))) (y:D):
    (rank y = n+2 ∧ SubLE (z08 n m) y) ↔ 
      ∃ c ∈ z2t n P m,y = z08 (n+1) c:=by
  classical
  constructor
  · rintro ⟨hyr,hsub⟩
    obtain ⟨k,hk,rfl⟩:=z1B (n+1) y hyr
    obtain ⟨f,hfi,hfe⟩:=(z0v (⟨n,z0h (n+1) m⟩:FinDigraph)
      (⟨n+1,z0h (n+2) k⟩:FinDigraph)).mp hsub
    obtain ⟨b,hb,e,he⟩:=z3w (n+1) m hm (z0h (n+2) k) f hfi hfe
    let c:=z0y (n+2) P (extend m (n+1) b)
    refine ⟨c,?_,?_⟩
    · exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨b,List.mem_range.mpr hb,rfl⟩)
    · have hh:z08 (n+1) (extend m (n+1) b) = z08 (n+1) k:=
        (z0w (⟨n+1,z0h (n+2) (extend m (n+1) b)⟩:FinDigraph)
          (⟨n+1,z0h (n+2) k⟩:FinDigraph)).mpr ⟨e,he⟩
      exact hh.symm.trans (z0A hP _)
  · rintro ⟨c,hc,rfl⟩
    obtain ⟨b,hb,hbc⟩:=List.mem_map.mp (List.mem_toFinset.mp hc)
    refine ⟨z3z _ _,?_⟩
    have hh:=z6Z n m b
    have heq:z08 (n+1) (extend m (n+1) b) = z08 (n+1) c:=
      (z0A hP _).trans (congrArg (z08 (n+1)) hbc)
    exact (congrArg (SubLE (z08 n m)) heq).mp hh
def z2S {n:ℕ} {P:List (List ℕ)} (hP:z0l (n+2) P)
    (m c:ℕ) (hc:c ∈ z2t n P m):z0y (n+2) P c = c:=by
  classical
  obtain ⟨b,hb,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp hc)
  have hh:=congrArg (codeD (n+1) P hP) (z0A hP (extend m (n+1) b))
  rw [z1R hP _ (zkI _ _ _),z1R hP _ (z16 _ _ _ (zkI _ _ _))] at hh
  exact hh.symm
noncomputable def zag {n:ℕ} {P:List (List ℕ)} (hP:z0l (n+2) P)
    (m:ℕ) (hm:m < 2^((n+1)*(n+1))):
    z2t n P m ≃ Upper (n+2) (z08 n m):=by
  classical
  let f:z2t n P m → Upper (n+2) (z08 n m):=fun c=>
    ⟨z08 (n+1) c.val,(z4w hP m hm _).mpr ⟨c.val,c.property,rfl⟩⟩
  apply Equiv.ofBijective f
  constructor
  · intro c d h
    have hh:=congrArg (fun y:Upper (n+2) (z08 n m)=>codeD (n+1) P hP y.val) h
    change codeD (n+1) P hP (z08 (n+1) c.val) = codeD (n+1) P hP (z08 (n+1) d.val) at hh
    rw [z1R hP _ (z4b _ _ _ _ c.property),
      z1R hP _ (z4b _ _ _ _ d.property),
      z2S hP _ _ c.property,z2S hP _ _ d.property] at hh
    exact Subtype.ext hh
  · intro y
    obtain ⟨c,hc,he⟩:=(z4w hP m hm y.val).mp y.property
    exact ⟨⟨c,hc⟩,Subtype.ext he.symm⟩
def z2v {n:ℕ} {P:List (List ℕ)} (hP:z0l (n+2) P)
    (m:ℕ) (hm:m < 2^((n+1)*(n+1))):
    Nat.card (Upper (n+2) (z08 n m)) = (z2t n P m).card:=by
  rw [← Nat.card_congr (zag hP m hm),Nat.card_eq_fintype_card,Fintype.card_coe]
end OMA.S_arxiv_1806_09209.z03
namespace z0c
def z55 (L:List ℕ):L.eraseDups.Nodup:=by
  cases L with
  | nil=>simp
  | cons a L=>
    rw [List.eraseDups_cons,List.nodup_cons]
    refine ⟨?_,z55 _⟩
    simp
termination_by L.length
decreasing_by simp_wf; exact List.length_filter_le _ _
def z3k (L:List ℕ):L.toFinset.card = L.eraseDups.length:=by
  have ht:L.toFinset = L.eraseDups.toFinset:=by ext c; simp
  rw [ht,List.toFinset_card_of_nodup (z55 L)]
end z0c
namespace OMA.S_arxiv_1806_09209.z03
open z0c
def zff (m:ℕ) (hm:m < 16):
    Nat.card (Upper 3 (z08 1 m)) = zcX m:=by
  rw [z2v z0Q m hm]
  exact z3k _
end OMA.S_arxiv_1806_09209.z03
namespace z0c
def erase_lt (n m:ℕ) (v:Fin (n+1)):erase m (n+1) v.val < 2^(n*n):=by
  rw [z7S]
  exact z3I _
end z0c
namespace OMA.S_arxiv_1806_09209.z03
open z0c
noncomputable def deletedCodes (n:ℕ) (P:List (List ℕ)) (m:ℕ):Finset ℕ:=
  ((List.range (n+2)).map (fun v=>z0y (n+1) P (erase m (n+2) v))).toFinset
def z3T {n:ℕ} {P:List (List ℕ)} (hP:z0l (n+1) P)
    (m:ℕ):deck n (codeD n P hP) (z08 (n+1) m) = deletedCodes n P m:=by
  classical
  ext t
  rw [zgu]
  constructor
  · rintro ⟨y,hyr,hsub,hstat⟩
    obtain ⟨k,hk,rfl⟩:=z1B n y hyr
    obtain ⟨f,hfi,hfe⟩:=(z0v (⟨n,z0h (n+1) k⟩:FinDigraph)
      (⟨n+1,z0h (n+2) m⟩:FinDigraph)).mp hsub
    obtain ⟨v,e,he⟩:=z4Q (n+1) m (z0h (n+1) k) f hfi hfe
    have hy:z08 n k = z08 n (erase m (n+2) v.val):=
      (z0w (⟨n,z0h (n+1) k⟩:FinDigraph)
        (⟨n,z0h (n+1) (erase m (n+2) v.val)⟩:FinDigraph)).mpr ⟨e,he⟩
    have hs:z0y (n+1) P (erase m (n+2) v.val) = t:=by
      rw [hy,z1R hP _ (erase_lt (n+1) m v)] at hstat
      exact hstat
    exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨v.val,List.mem_range.mpr v.isLt,hs⟩)
  · intro ht
    obtain ⟨v,hv,hvt⟩:=List.mem_map.mp (List.mem_toFinset.mp ht)
    let z:Fin (n+2):=⟨v,List.mem_range.mp hv⟩
    refine ⟨z08 n (erase m (n+2) v),z3z _ _,?_,?_⟩
    · apply (z0v (⟨n,z0h (n+1) (erase m (n+2) v)⟩:FinDigraph)
        (⟨n+1,z0h (n+2) m⟩:FinDigraph)).mpr
      refine ⟨z25 (n+1) z,z4c (n+1) z,?_⟩
      intro u w
      have hh:=z5a (n+1) m z
      have hAdj:=congrArg (fun G:Digraph (Fin (n+1))=>G.Adj u w) hh
      exact Iff.of_eq hAdj
    · exact (z1R hP _ (erase_lt (n+1) m z)).trans hvt
end OMA.S_arxiv_1806_09209.z03
namespace OMA.S_arxiv_1806_09209.z1a
abbrev C2:=Multiplicative (ZMod 2)
def z1s:Equiv.Perm (Fin 4):=Equiv.swap 1 2
def bitSwap (a b:Fin 4):C2 →* Equiv.Perm (Fin 4) where
  toFun g:=if Multiplicative.toAdd g = 0 then 1 else Equiv.swap a b
  map_one':=by simp
  map_mul' g h:=by
    have key:∀ x y:ZMod 2,
        (if x+y = 0 then (1:Equiv.Perm (Fin 4)) else Equiv.swap a b) = 
        (if x = 0 then 1 else Equiv.swap a b)*(if y = 0 then 1 else Equiv.swap a b):=by
      intro x y
      fin_cases x <;> fin_cases y <;> simp <;> rfl
    exact key (Multiplicative.toAdd g) (Multiplicative.toAdd h)
def homPair (x y:C2):Equiv.Perm (Fin 4):=bitSwap 0 3 x * bitSwap 1 2 y
def zi9 (x y z w:C2):homPair (x*z) (y*w) = homPair x y*homPair z w:=by
  have key:∀ a b c d:ZMod 2,∀ t:Fin 4,
      homPair (Multiplicative.ofAdd (a+c)) (Multiplicative.ofAdd (b+d)) t = 
        homPair (Multiplicative.ofAdd a) (Multiplicative.ofAdd b)
          (homPair (Multiplicative.ofAdd c) (Multiplicative.ofAdd d) t):=by
    decide +kernel
  exact Equiv.ext (fun t=>key (Multiplicative.toAdd x) (Multiplicative.toAdd y)
    (Multiplicative.toAdd z) (Multiplicative.toAdd w) t)
def zgy (x y:C2):homPair x y*z1s = z1s*homPair x y:=by
  have key:∀ a b:ZMod 2,∀ t:Fin 4,
      homPair (Multiplicative.ofAdd a) (Multiplicative.ofAdd b) (z1s t) = 
        z1s (homPair (Multiplicative.ofAdd a) (Multiplicative.ofAdd b) t):=by
    decide +kernel
  exact Equiv.ext (fun t=>key (Multiplicative.toAdd x) (Multiplicative.toAdd y) t)
def z10 (n:N) (a b:Bool):Equiv.Perm (Fin 4):=
  if a = b then if a then homPair (n.1 1) (n.1 3) else homPair (n.1 0) (n.1 2)
  else if a then z1s*n.2*z1s else n.2
def zkA (a b:Bool):z10 1 a b = 1:=by
  have hh:homPair (1:C2) 1 = 1:=by decide +kernel
  cases a <;> cases b <;> simp [z10,hh,z1s]
def zkB (n m:N) (a b:Bool):z10 (n*m) a b = z10 n a b*z10 m a b:=by
  cases a <;> cases b
  · exact zi9 _ _ _ _
  · rfl
  · simp [z10,mul_assoc,z1s,Equiv.swap_mul_self]
  · exact zi9 _ _ _ _
def zac (n:N) (a b:Bool) (t:Fin 4):
    z10 n b a (z1s t) = z1s (z10 n a b t):=by
  cases a <;> cases b
  · exact congrArg (fun e:Equiv.Perm (Fin 4)=>e t) (zgy _ _)
  · simp [z10,z1s,Equiv.Perm.mul_apply]
  · simp [z10,z1s,Equiv.Perm.mul_apply]
  · exact congrArg (fun e:Equiv.Perm (Fin 4)=>e t) (zgy _ _)
def zcz (n:N) (a b:Bool):
    z10 (alphaOne n) (!a) (!b) = z10 n a b:=by
  have hc0:coordSwap 0 = 1:=rfl
  have hc1:coordSwap 1 = 0:=rfl
  have hc2:coordSwap 2 = 3:=rfl
  have hc3:coordSwap 3 = 2:=rfl
  cases a <;> cases b <;> simp [z10,alphaOne,hc0,hc1,hc2,hc3,z1s,Equiv.Perm.mul_apply,mul_assoc]
end OMA.S_arxiv_1806_09209.z1a
namespace OMA.S_arxiv_1806_09209.z1a
section ActionGraphs
variable {V:Type}
def Fwd (t:Fin 4):Prop:=t = 1 ∨ t = 3
def Bwd (t:Fin 4):Prop:=t = 2 ∨ t = 3
def fwd_flip (t:Fin 4):Fwd (z1s t) ↔ Bwd t:=by
  unfold Fwd Bwd
  fin_cases t <;> decide
noncomputable def z17 (G:Digraph V) (u:V):Bool:=by
  classical
  exact decide (G.Adj u u)
noncomputable def z2q (G:Digraph V) (u v:V):Fin 4:=by
  classical
  exact if G.Adj u v then if G.Adj v u then 3 else 1 else if G.Adj v u then 2 else 0
def z2A (G:Digraph V) (u v:V) (t:Fin 4):
    z2q G u v = t ↔ (G.Adj u v ↔ Fwd t) ∧ (G.Adj v u ↔ Bwd t):=by
  classical
  by_cases h:G.Adj u v <;> by_cases h':G.Adj v u <;> fin_cases t <;>
    simp [z2q,h,h',Fwd,Bwd]
def zgr (G:Digraph V) (u v:V):Fwd (z2q G u v) ↔ G.Adj u v:=
  ((z2A G u v _).mp rfl).1.symm
def zcu (G:Digraph V) (u v:V):z2q G v u = z1s (z2q G u v):=by
  classical
  by_cases h:G.Adj u v <;> by_cases h':G.Adj v u <;>
    simp [z2q,h,h',z1s] <;> rfl
noncomputable def z2u (n:N) (G:Digraph V):Digraph V:=by
  classical
  exact ⟨fun u v=>if u = v then G.Adj u u else
    Fwd (z10 n (z17 G u) (z17 G v) (z2q G u v))⟩
def z1i (n:N) (G:Digraph V) (u:V):(z2u n G).Adj u u ↔ G.Adj u u:=by
  classical
  simp [z2u]
def z2F (n:N) (G:Digraph V) (u:V):z17 (z2u n G) u = z17 G u:=by
  classical
  simp only [z17,z2u,ite_true]
def z1A (n:N) (G:Digraph V) {u v:V} (h:u ≠ v):
    (z2u n G).Adj u v ↔ Fwd (z10 n (z17 G u) (z17 G v) (z2q G u v)):=by
  classical
  simp only [z2u,if_neg h]
def z5O (n:N) (G:Digraph V) {u v:V} (h:u ≠ v):
    z2q (z2u n G) u v = z10 n (z17 G u) (z17 G v) (z2q G u v):=by
  apply (z2A _ _ _ _).mpr
  constructor
  · exact z1A n G h
  · rw [z1A n G h.symm,zcu G u v,zac,fwd_flip]
def actGraph_one (G:Digraph V):z2u 1 G = G:=by
  classical
  ext u v
  by_cases h:u = v
  · subst v
    exact z1i 1 G u
  · rw [z1A 1 G h,zkA]
    exact zgr G u v
def actGraph_mul (n m:N) (G:Digraph V):z2u (n*m) G = z2u n (z2u m G):=by
  classical
  ext u v
  by_cases h:u = v
  · subst v
    rw [z1i,z1i,z1i]
  · rw [z1A _ _ h,z1A _ _ h,z2F,z2F,
      z5O _ _ h,zkB]
    rfl
end ActionGraphs
end OMA.S_arxiv_1806_09209.z1a
namespace OMA.S_arxiv_1806_09209.z1a
open z03
section ActionStrong
variable {V W:Type}
def z50 (G:Digraph V) (H:Digraph W) (f:V → W)
    (he:∀ u v,G.Adj u v ↔ H.Adj (f u) (f v)) (u:V):z17 G u = z17 H (f u):=by
  classical
  unfold z17
  rw [propext (he u u)]
def zgG (G:Digraph V) (H:Digraph W) (f:V → W)
    (he:∀ u v,G.Adj u v ↔ H.Adj (f u) (f v)) (u v:V):z2q G u v = z2q H (f u) (f v):=by
  classical
  simp only [z2q,propext (he u v),propext (he v u)]
def z83 (n:N) (G:Digraph V) (H:Digraph W) (f:V → W)
    (hf:Function.Injective f) (he:∀ u v,G.Adj u v ↔ H.Adj (f u) (f v)):
    ∀ u v,(z2u n G).Adj u v ↔ (z2u n H).Adj (f u) (f v):=by
  intro u v
  by_cases h:u = v
  · subst v
    rw [z1i,z1i]
    exact he u u
  · rw [z1A _ _ h,z1A _ _ (hf.ne h),
      z50 G H f he u,z50 G H f he v,zgG G H f he u v]
end ActionStrong
noncomputable def actFin (n:N) (G:FinDigraph):FinDigraph:=⟨G.1,z2u n G.2⟩
def actFin_iso (n:N) (G H:FinDigraph) (h:IsIsoRel G H):IsIsoRel (actFin n G) (actFin n H):=by
  obtain ⟨e,he⟩:=h
  exact ⟨e,z83 n G.2 H.2 e e.injective he⟩
def actFin_sub (n:N) (G H:FinDigraph) (h:IsSubstructure G H):IsSubstructure (actFin n G) (actFin n H):=by
  obtain ⟨f,hf,he⟩:=h
  exact ⟨f,hf,z83 n G.2 H.2 f hf he⟩
def actFin_one (G:FinDigraph):actFin 1 G = G:=by
  rcases G with ⟨m,G⟩
  exact congrArg (fun K:Digraph (Fin (m+1))=>(⟨m,K⟩:FinDigraph)) (actGraph_one G)
def actFin_mul (n m:N) (G:FinDigraph):actFin (n*m) G = actFin n (actFin m G):=by
  rcases G with ⟨s,G⟩
  exact congrArg (fun K:Digraph (Fin (s+1))=>(⟨s,K⟩:FinDigraph)) (actGraph_mul n m G)
noncomputable def actD (n:N):D → D:=Quot.lift (fun G=>classOf (actFin n G))
  (fun G H h=>Quot.sound (actFin_iso n G H h))
def z3G (n:N) (G:FinDigraph):actD n (classOf G) = classOf (actFin n G):=rfl
def zkm (x:D):actD 1 x = x:=by
  induction x using Quot.inductionOn with
  | h G=>rw [z3G,actFin_one]
def actD_mul (n m:N) (x:D):actD (n*m) x = actD n (actD m x):=by
  induction x using Quot.inductionOn with
  | h G=>simp only [z3G,actFin_mul]
def actD_sub (n:N) {x y:D} (h:SubLE x y):SubLE (actD n x) (actD n y):=by
  obtain ⟨G,H,hG,hH,he⟩:=h
  exact ⟨actFin n G,actFin n H,congrArg (actD n) hG,congrArg (actD n) hH,actFin_sub n G H he⟩
noncomputable def z0F (n:N):SubLE ≃r SubLE where
  toFun:=actD n
  invFun:=actD n⁻¹
  left_inv x:=by rw [← actD_mul,inv_mul_cancel,zkm]
  right_inv x:=by rw [← actD_mul,mul_inv_cancel,zkm]
  map_rel_iff':=by
    intro x y
    change SubLE (actD n x) (actD n y) ↔ SubLE x y
    constructor
    · intro h
      have hh:=actD_sub n⁻¹ h
      simpa only [← actD_mul,inv_mul_cancel,zkm] using hh
    · exact actD_sub n
noncomputable def actHom:N →* (SubLE ≃r SubLE) where
  toFun:=z0F
  map_one':=RelIso.ext zkm
  map_mul' n m:=RelIso.ext (actD_mul n m)
end OMA.S_arxiv_1806_09209.z1a
namespace OMA.S_arxiv_1806_09209.z1a
open z03
section FlipGraphs
variable {V W:Type}
noncomputable def z2a (G:Digraph V):Digraph V:=by
  classical
  exact ⟨fun u v=>if u = v then ¬G.Adj u u else G.Adj u v⟩
def z2s (G:Digraph V) (u:V):(z2a G).Adj u u ↔ ¬G.Adj u u:=by
  classical
  simp only [z2a,ite_true]
def z3R (G:Digraph V) {u v:V} (h:u ≠ v):(z2a G).Adj u v ↔ G.Adj u v:=by
  classical
  simp only [z2a,if_neg h]
def flipGraph_sq (G:Digraph V):z2a (z2a G) = G:=by
  classical
  ext u v
  by_cases h:u = v
  · subst v
    simp only [z2s,not_not]
  · rw [z3R _ h,z3R _ h]
def z5o (G:Digraph V) (u:V):z17 (z2a G) u = !(z17 G u):=by
  classical
  by_cases h:G.Adj u u <;> simp [z17,z2a,h]
def zcv (G:Digraph V) {u v:V} (h:u ≠ v):z2q (z2a G) u v = z2q G u v:=by
  classical
  simp only [z2q,z2a,if_neg h,if_neg h.symm]
def zcD (n:N) (G:Digraph V):z2a (z2u n G) = z2u (alphaOne n) (z2a G):=by
  classical
  ext u v
  by_cases h:u = v
  · subst v
    rw [z2s,z1i,z1i,z2s]
  · rw [z3R _ h,z1A _ _ h,z1A _ _ h,
      z5o,z5o,zcv _ h,zcz]
def z6A (G:Digraph V) (H:Digraph W) (f:V → W)
    (hf:Function.Injective f) (he:∀ u v,G.Adj u v ↔ H.Adj (f u) (f v)):
    ∀ u v,(z2a G).Adj u v ↔ (z2a H).Adj (f u) (f v):=by
  intro u v
  by_cases h:u = v
  · subst v
    rw [z2s,z2s]
    exact not_congr (he u u)
  · rw [z3R _ h,z3R _ (hf.ne h)]
    exact he u v
end FlipGraphs
noncomputable def flipFin (G:FinDigraph):FinDigraph:=⟨G.1,z2a G.2⟩
def flipFin_iso (G H:FinDigraph) (h:IsIsoRel G H):IsIsoRel (flipFin G) (flipFin H):=by
  obtain ⟨e,he⟩:=h
  exact ⟨e,z6A G.2 H.2 e e.injective he⟩
def flipFin_sub (G H:FinDigraph) (h:IsSubstructure G H):IsSubstructure (flipFin G) (flipFin H):=by
  obtain ⟨f,hf,he⟩:=h
  exact ⟨f,hf,z6A G.2 H.2 f hf he⟩
def flipFin_sq (G:FinDigraph):flipFin (flipFin G) = G:=by
  rcases G with ⟨s,G⟩
  exact congrArg (fun K:Digraph (Fin (s+1))=>(⟨s,K⟩:FinDigraph)) (flipGraph_sq G)
def zie (n:N) (G:FinDigraph):flipFin (actFin n G) = actFin (alphaOne n) (flipFin G):=by
  rcases G with ⟨s,G⟩
  exact congrArg (fun K:Digraph (Fin (s+1))=>(⟨s,K⟩:FinDigraph)) (zcD n G)
noncomputable def flipD:D → D:=Quot.lift (fun G=>classOf (flipFin G))
  (fun G H h=>Quot.sound (flipFin_iso G H h))
def z7R (G:FinDigraph):flipD (classOf G) = classOf (flipFin G):=rfl
def flipD_sq (x:D):flipD (flipD x) = x:=by
  induction x using Quot.inductionOn with
  | h G=>rw [z7R,z7R,flipFin_sq]
def flipD_actD (n:N) (x:D):flipD (actD n x) = actD (alphaOne n) (flipD x):=by
  induction x using Quot.inductionOn with
  | h G=>simp only [z7R,z3G,zie]
def flipD_sub {x y:D} (h:SubLE x y):SubLE (flipD x) (flipD y):=by
  obtain ⟨G,H,hG,hH,he⟩:=h
  exact ⟨flipFin G,flipFin H,congrArg flipD hG,congrArg flipD hH,flipFin_sub G H he⟩
noncomputable def z1V:SubLE ≃r SubLE where
  toFun:=flipD
  invFun:=flipD
  left_inv:=flipD_sq
  right_inv:=flipD_sq
  map_rel_iff':=by
    intro x y
    change SubLE (flipD x) (flipD y) ↔ SubLE x y
    constructor
    · intro h
      simpa only [flipD_sq] using flipD_sub h
    · exact flipD_sub
def zkF:z1V*z1V = 1:=RelIso.ext flipD_sq
def zcC (n:N):z1V*z0F n = z0F (alphaOne n)*z1V:=
  RelIso.ext (flipD_actD n)
noncomputable def flipHom:C2 →* (SubLE ≃r SubLE) where
  toFun g:=if Multiplicative.toAdd g = 0 then 1 else z1V
  map_one':=by simp
  map_mul' g h:=by
    have key:∀ a b:ZMod 2,
        (if a+b = 0 then (1:SubLE ≃r SubLE) else z1V) = 
        (if a = 0 then 1 else z1V)*(if b = 0 then 1 else z1V):=by
      intro a b
      fin_cases a <;> fin_cases b <;> simp [zkF] <;> rfl
    exact key (Multiplicative.toAdd g) (Multiplicative.toAdd h)
def action_conj (g:C2):actHom.comp (alpha g).toMonoidHom = 
    (MulAut.conj (flipHom g)).toMonoidHom.comp actHom:=by
  apply MonoidHom.ext
  intro n
  change z0F ((alpha g) n) = (flipHom g)*z0F n*(flipHom g)⁻¹
  by_cases hg:Multiplicative.toAdd g = 0
  · have ha:alpha g = 1:=by
      change (if Multiplicative.toAdd g = 0 then (1:MulAut N) else alphaOne) = 1
      exact if_pos hg
    have hf:flipHom g = 1:=by
      change (if Multiplicative.toAdd g = 0 then (1:SubLE ≃r SubLE) else z1V) = 1
      exact if_pos hg
    rw [ha,hf]
    simp
  · have ha:alpha g = alphaOne:=by
      change (if Multiplicative.toAdd g = 0 then (1:MulAut N) else alphaOne) = alphaOne
      exact if_neg hg
    have hf:flipHom g = z1V:=by
      change (if Multiplicative.toAdd g = 0 then (1:SubLE ≃r SubLE) else z1V) = z1V
      exact if_neg hg
    rw [ha,hf]
    have hh:=congrArg (fun e:SubLE ≃r SubLE=>e*z1V⁻¹) (zcC n).symm
    simpa only [mul_assoc,mul_inv_cancel,mul_one] using hh
noncomputable def z0U:N ⋊[alpha] C2 →* (SubLE ≃r SubLE):=
  SemidirectProduct.lift actHom flipHom action_conj
end OMA.S_arxiv_1806_09209.z1a
namespace OMA.S_arxiv_1806_09209.z1a
open z03
def z0p (a b:Bool) (t:Fin 4):Digraph (Fin 2) where
  Adj u v:=if u = v then (if u = 0 then a = true else b = true) else if u = 0 then Fwd t else Bwd t
def z0n (a b:Bool) (t:Fin 4):FinDigraph:=⟨1,z0p a b t⟩
def z1m (a b:Bool) (t:Fin 4):z17 (z0p a b t) 0 = a:=by
  classical
  cases a <;> cases b <;> simp [z17,z0p]
def z1v (a b:Bool) (t:Fin 4):z17 (z0p a b t) 1 = b:=by
  classical
  cases a <;> cases b <;> simp [z17,z0p]
def zcw (a b:Bool) (t:Fin 4):z2q (z0p a b t) 0 1 = t:=by
  apply (z2A _ _ _ _).mpr
  simp [z0p]
def z6r (G:Digraph (Fin 2)) (a b:Bool) (t:Fin 4)
    (h0:z17 G 0 = a) (h1:z17 G 1 = b) (ht:z2q G 0 1 = t):G = z0p a b t:=by
  classical
  have hh0:G.Adj 0 0 ↔ a = true:=by
    calc
      G.Adj 0 0 ↔ z17 G 0 = true:=by simp [z17]
      _ ↔ a = true:=by rw [h0]
  have hh1:G.Adj 1 1 ↔ b = true:=by
    calc
      G.Adj 1 1 ↔ z17 G 1 = true:=by simp [z17]
      _ ↔ b = true:=by rw [h1]
  have hpair:=(z2A G 0 1 t).mp ht
  ext u v
  fin_cases u <;> fin_cases v
  · simpa [z0p] using hh0
  · simpa [z0p] using hpair.1
  · simpa [z0p] using hpair.2
  · simpa [z0p] using hh1
def zcM (n:N) (a b:Bool) (t:Fin 4):
    z2u n (z0p a b t) = z0p a b (z10 n a b t):=by
  apply z6r
  · rw [z2F,z1m]
  · rw [z2F,z1v]
  · rw [z5O _ _ (by decide),z1m,z1v,zcw]
def z4u (n:N) (a b:Bool) (t:Fin 4):
    actFin n (z0n a b t) = z0n a b (z10 n a b t):=
  congrArg (fun K:Digraph (Fin 2)=>(⟨1,K⟩:FinDigraph)) (zcM n a b t)
def z4C (s t:Fin 4) (hF:Fwd s ↔ Fwd t) (hB:Bwd s ↔ Bwd t):s = t:=by
  have key:∀ s t:Fin 4,(Fwd s ↔ Fwd t) → (Bwd s ↔ Bwd t) → s = t:=by
    unfold Fwd Bwd
    decide +kernel
  exact key s t hF hB
def zaD (s t:Fin 4) (h:IsIsoRel (z0n false true s) (z0n false true t)):s = t:=by
  change (∃ e:Fin 2 ≃ Fin 2,∀ u v:Fin 2,
    (z0p false true s).Adj u v ↔ (z0p false true t).Adj (e u) (e v)) at h
  obtain ⟨e,he⟩:=h
  have hloop:∀ v:Fin 2,(z0p false true t).Adj v v → v = 1:=by
    intro v
    fin_cases v <;> simp [z0p]
  have h1:e 1 = 1:=hloop (e 1) ((he 1 1).mp (by simp [z0n,z0p]))
  have h0:e 0 = 0:=by
    have hn:e 0 ≠ 1:=fun h=>(by decide:(0:Fin 2) ≠ 1) (e.injective (h.trans h1.symm))
    have hn':(e 0).val ≠ 1:=fun h=>hn (Fin.ext h)
    apply Fin.ext
    have hlt:=(e 0).isLt
    change (e 0).val = 0
    omega
  apply z4C s t
  · simpa [z0n,z0p,h0,h1] using he 0 1
  · simpa [z0n,z0p,h0,h1] using he 1 0
def z6q (b:Bool) (u v:Fin 2) (huv:u ≠ v):
    ¬(z0p b b 0).Adj u v:=by
  fin_cases u <;> fin_cases v <;> simp_all [z0p,Fwd,Bwd]
def z2i (b:Bool) (s:Fin 4)
    (h:IsIsoRel (z0n b b s) (z0n b b 0)):s = 0:=by
  change (∃ e:Fin 2 ≃ Fin 2,∀ u v:Fin 2,
    (z0p b b s).Adj u v ↔ (z0p b b 0).Adj (e u) (e v)) at h
  obtain ⟨e,he⟩:=h
  have hn01:=z6q b (e 0) (e 1) (e.injective.ne (by decide))
  have hn10:=z6q b (e 1) (e 0) (e.injective.ne (by decide))
  have hF:¬Fwd s:=by intro hF; exact hn01 ((he 0 1).mp (by simpa [z0n,z0p] using hF))
  have hB:¬Bwd s:=by intro hB; exact hn10 ((he 1 0).mp (by simpa [z0n,z0p] using hB))
  apply z4C s 0 <;> simp_all [Fwd,Bwd]
end OMA.S_arxiv_1806_09209.z1a
namespace OMA.S_arxiv_1806_09209.z1a
open z03
def c2_nonone (x:C2) (hx:x ≠ 1):x = Multiplicative.ofAdd (1:ZMod 2):=by
  have key:∀ a:ZMod 2,Multiplicative.ofAdd a ≠ (1:C2) → 
      Multiplicative.ofAdd a = Multiplicative.ofAdd (1:ZMod 2):=by decide +kernel
  exact key (Multiplicative.toAdd x) hx
def zgx (x y:C2) (h:homPair x y 0 = 0):x = 1:=by
  have key:∀ a b:ZMod 2,homPair (Multiplicative.ofAdd a) (Multiplicative.ofAdd b) 0 = 0 → 
      Multiplicative.ofAdd a = (1:C2):=by decide +kernel
  exact key (Multiplicative.toAdd x) (Multiplicative.toAdd y) h
def sameP (n:N) (b:Bool):C2:=n.1 (if b then 1 else 0)
def sameQ (n:N) (b:Bool):C2:=n.1 (if b then 3 else 2)
def z0J (b rev:Bool):Digraph (Fin 3) where
  Adj u v:=if u = v then b = true else if rev then u ≠ 0 ∧ v = 0 else u = 0 ∧ v ≠ 0
def z2j (b rev:Bool):FinDigraph:=⟨2,z0J b rev⟩
def z54 (b rev:Bool) (u:Fin 3):z17 (z0J b rev) u = b:=by
  classical
  cases b <;> simp [z17,z0J]
def pairType_bwd {V:Type} (G:Digraph V) (u v:V):Bwd (z2q G u v) ↔ G.Adj v u:=
  ((z2A G u v _).mp rfl).2.symm
def zic (b:Bool) (u v:Fin 3):
    (z0J b false).Adj v u ↔ (z0J b true).Adj u v:=by
  classical
  by_cases h:u = v
  · subst v
    simp [z0J]
  · have hvu:v ≠ u:=fun hh=>h hh.symm
    simp [z0J,h,hvu,and_comm]
def z3y (n:N) (b:Bool) (hp:sameP n b = 1)
    (hq:sameQ n b = Multiplicative.ofAdd (1:ZMod 2)):
    z2u n (z0J b false) = z0J b true:=by
  classical
  have hlocal:z10 n b b = z1s:=by
    have hh:z10 n b b = homPair (sameP n b) (sameQ n b):=by cases b <;> rfl
    rw [hh,hp,hq]
    decide +kernel
  ext u v
  by_cases h:u = v
  · subst v
    rw [z1i]
    simp [z0J]
  · rw [z1A _ _ h,z54,z54,hlocal,fwd_flip]
    exact (pairType_bwd _ u v).trans (zic b u v)
def zid (b:Bool):¬IsIsoRel (z2j b false) (z2j b true):=by
  intro h
  change (∃ e:Fin 3 ≃ Fin 3,∀ u v:Fin 3,
    (z0J b false).Adj u v ↔ (z0J b true).Adj (e u) (e v)) at h
  obtain ⟨e,he⟩:=h
  have htarget (u v:Fin 3) (hne:u ≠ v) (h:(z0J b true).Adj u v):v = 0:=by
    have hh:u ≠ 0 ∧ v = 0:=by simpa only [z0J,if_neg hne,ite_true] using h
    exact hh.2
  have h1:e 1 = 0:=htarget _ _ (e.injective.ne (by decide)) ((he 0 1).mp (by simp [z2j,z0J]))
  have h2:e 2 = 0:=htarget _ _ (e.injective.ne (by decide)) ((he 0 2).mp (by simp [z2j,z0J]))
  exact (by decide:(1:Fin 3) ≠ 2) (e.injective (h1.trans h2.symm))
def zcL (n:N) (hfix:∀ x:D,rank x ≤ 3 → actD n x = x):n = 1:=by
  have hpair (a b:Bool) (t:Fin 4):
      IsIsoRel (z0n a b (z10 n a b t)) (z0n a b t):=by
    apply (z0w _ _).mp
    have hh:=hfix (classOf (z0n a b t)) (by change 2 ≤ 3; omega)
    rw [z3G,z4u] at hh
    exact hh
  have hperm:n.2 = 1:=Equiv.ext (fun t=>zaD _ _ (hpair false true t))
  have hp0:n.1 0 = 1:=zgx _ _ (z2i false _ (hpair false false 0))
  have hp1:n.1 1 = 1:=zgx _ _ (z2i true _ (hpair true true 0))
  have hq (b:Bool):sameQ n b = 1:=by
    by_contra hn
    have hp:sameP n b = 1:=by cases b <;> assumption
    have hrev:=z3y n b hp (c2_nonone _ hn)
    have hfin:actFin n (z2j b false) = z2j b true:=
      congrArg (fun K:Digraph (Fin 3)=>(⟨2,K⟩:FinDigraph)) hrev
    have hh:=hfix (classOf (z2j b false)) (by change 3 ≤ 3; omega)
    rw [z3G,hfin] at hh
    exact zid b ((z0w _ _).mp hh.symm)
  apply Prod.ext
  · funext i
    fin_cases i
    · exact hp0
    · exact hp1
    · exact hq false
    · exact hq true
  · exact hperm
end OMA.S_arxiv_1806_09209.z1a
namespace OMA.S_arxiv_1806_09209.z1a
open z03
def z0X (b:Bool):Digraph (Fin 1):=⟨fun _ _=>b = true⟩
def z0z (b:Bool):FinDigraph:=⟨0,z0X b⟩
def actFin_point (n:N) (b:Bool):actFin n (z0z b) = z0z b:=by
  have hh:z2u n (z0X b) = z0X b:=by
    ext u v
    have huv:u = v:=Subsingleton.elim _ _
    subst v
    exact z1i n _ u
  exact congrArg (fun K:Digraph (Fin 1)=>(⟨0,K⟩:FinDigraph)) hh
def zkG (b:Bool):flipFin (z0z b) = z0z (!b):=by
  have hh:z2a (z0X b) = z0X (!b):=by
    ext u v
    have huv:u = v:=Subsingleton.elim _ _
    subst v
    rw [z2s]
    cases b <;> simp [z0X]
  exact congrArg (fun K:Digraph (Fin 1)=>(⟨0,K⟩:FinDigraph)) hh
def zhD (n:N) (b:Bool):actD n (classOf (z0z b)) = classOf (z0z b):=by
  rw [z3G,actFin_point]
def zif (b:Bool):flipD (classOf (z0z b)) = classOf (z0z (!b)):=by
  rw [z7R,zkG]
def z4B:classOf (z0z false) ≠ classOf (z0z true):=by
  intro h
  have hi:=(z0w _ _).mp h
  change (∃ e:Fin 1 ≃ Fin 1,∀ u v:Fin 1,(false = true ↔ true = true)) at hi
  obtain ⟨e,he⟩:=hi
  have hh:=(he 0 0).mpr rfl
  cases hh
def z32 (n:N) (g:C2) (x:D):
    z0U ⟨n,g⟩ x = actD n (if Multiplicative.toAdd g = 0 then x else flipD x):=by
  change actD n ((if Multiplicative.toAdd g = 0 then (1:SubLE ≃r SubLE) else z1V) x) = _
  by_cases h:Multiplicative.toAdd g = 0
  · rw [if_pos h,if_pos h]
    rfl
  · rw [if_neg h,if_neg h]
    rfl
def zdy (z:N ⋊[alpha] C2) (hz:z0U z = 1):z = 1:=by
  rcases z with ⟨n,g⟩
  by_cases hg:Multiplicative.toAdd g = 0
  · have hg1:g = 1:=hg
    subst g
    have hn:n = 1:=zcL n (by
      intro x hx
      have hh:=congrArg (fun f:SubLE ≃r SubLE=>f x) hz
      change z0U ⟨n,1⟩ x = x at hh
      rw [z32] at hh
      simpa only [show Multiplicative.toAdd (1:C2) = 0 from rfl,ite_true] using hh)
    subst n
    rfl
  · have hh:=congrArg (fun f:SubLE ≃r SubLE=>f (classOf (z0z false))) hz
    change z0U ⟨n,g⟩ (classOf (z0z false)) = classOf (z0z false) at hh
    rw [z32,if_neg hg,zif,zhD] at hh
    exact (z4B hh.symm).elim
def z7P:Function.Injective z0U:=by
  intro x y hxy
  have hh:z0U (x*y⁻¹) = 1:=by rw [map_mul,map_inv,hxy,mul_inv_cancel]
  exact mul_inv_eq_one.mp (zdy _ hh)
end OMA.S_arxiv_1806_09209.z1a
namespace OMA.S_arxiv_1806_09209.z1a
open z03
def z2o (x:D) (hx:rank x = 1):∃ b:Bool,x = classOf (z0z b):=by
  obtain ⟨G,hG⟩:=Quot.exists_rep x
  rcases G with ⟨n,G⟩
  have hn:n = 0:=by rw [← hG] at hx; change n+1 = 1 at hx; omega
  subst n
  classical
  by_cases h:G.Adj 0 0
  · have hg:G = z0X true:=by
      ext u v
      have hu:u = 0:=by apply Fin.ext; have hh:=u.isLt; change u.val < 1 at hh; change u.val = 0; omega
      have hv:v = 0:=by apply Fin.ext; have hh:=v.isLt; change v.val < 1 at hh; change v.val = 0; omega
      simp [hu,hv,z0X,h]
    exact ⟨true,hG.symm.trans (congrArg classOf (congrArg (fun K:Digraph (Fin 1)=>(⟨0,K⟩:FinDigraph)) hg))⟩
  · have hg:G = z0X false:=by
      ext u v
      have hu:u = 0:=by apply Fin.ext; have hh:=u.isLt; change u.val < 1 at hh; change u.val = 0; omega
      have hv:v = 0:=by apply Fin.ext; have hh:=v.isLt; change v.val < 1 at hh; change v.val = 0; omega
      simp [hu,hv,z0X,h]
    exact ⟨false,hG.symm.trans (congrArg classOf (congrArg (fun K:Digraph (Fin 1)=>(⟨0,K⟩:FinDigraph)) hg))⟩
def zdi (φ:SubLE ≃r SubLE):
    (∀ b,φ (classOf (z0z b)) = classOf (z0z b)) ∨ 
    (∀ b,φ (classOf (z0z b)) = classOf (z0z (!b))):=by
  obtain ⟨b,hb⟩:=z2o (φ (classOf (z0z false))) (z0k φ _)
  obtain ⟨c,hc⟩:=z2o (φ (classOf (z0z true))) (z0k φ _)
  have hbc:b ≠ c:=by
    intro h
    exact z4B (φ.injective (hb.trans ((congrArg (fun b=>classOf (z0z b)) h).trans hc.symm)))
  cases b <;> cases c
  · exact (hbc rfl).elim
  · exact Or.inl (fun b=>by cases b <;> assumption)
  · exact Or.inr (fun b=>by cases b <;> assumption)
  · exact (hbc rfl).elim
def zfx (φ:SubLE ≃r SubLE):
    ∃ s:N ⋊[alpha] C2,∀ x,rank x = 1 → ((z0U s)⁻¹*φ) x = x:=by
  rcases zdi φ with hf | hf
  · refine ⟨1,?_⟩
    intro x hx
    obtain ⟨b,rfl⟩:=z2o x hx
    simpa only [map_one,inv_one,one_mul] using hf b
  · let τ:C2:=Multiplicative.ofAdd (1:ZMod 2)
    let s:N ⋊[alpha] C2:=⟨1,τ⟩
    refine ⟨s,?_⟩
    intro x hx
    obtain ⟨b,rfl⟩:=z2o x hx
    have hs:z0U s (classOf (z0z b)) = classOf (z0z (!b)):=by
      rw [z32]
      change actD 1 (if (1:ZMod 2) = 0 then _ else _) = _
      rw [if_neg (by decide),zif]
      exact zkm _
    change (z0U s)⁻¹ (φ (classOf (z0z b))) = classOf (z0z b)
    rw [hf b,← hs]
    exact RelIso.inv_apply_self _ _
end OMA.S_arxiv_1806_09209.z1a
namespace OMA.S_arxiv_1806_09209.z1a
open z03
def zkr (b:Bool) (G:FinDigraph):
    SubLE (classOf (z0z b)) (classOf G) ↔ ∃ v,z17 G.2 v = b:=by
  classical
  constructor
  · intro h
    have hhsub:=(z0v (z0z b) G).mp h
    change (∃ f:Fin 1 → Fin (G.1+1),Function.Injective f ∧ 
      ∀ u v:Fin 1,(z0X b).Adj u v ↔ G.2.Adj (f u) (f v)) at hhsub
    obtain ⟨f,hfi,hfe⟩:=hhsub
    refine ⟨f 0,?_⟩
    have hh:=z50 (z0X b) G.2 f hfe 0
    cases b <;> simpa [z17,z0X] using hh.symm
  · rintro ⟨v,hv⟩
    apply (z0v (z0z b) G).mpr
    change ∃ f:Fin 1 → Fin (G.1+1),Function.Injective f ∧ 
      ∀ u v:Fin 1,(z0X b).Adj u v ↔ G.2.Adj (f u) (f v)
    refine ⟨fun _=>v,(by
      intro u w _
      apply Fin.ext
      have hu:=u.isLt
      have hw:=w.isLt
      change u.val < 1 at hu
      change w.val < 1 at hw
      omega),?_⟩
    intro u w
    change (b = true ↔ G.2.Adj v v)
    by_cases h:G.2.Adj v v
    · have hb:b = true:=hv.symm.trans (by simp [z17,h])
      simp [hb,h]
    · have hb:b = false:=hv.symm.trans (by simp [z17,h])
      simp [hb,h]
def zaz (c a b:Bool) (t:Fin 4):
    SubLE (classOf (z0z c)) (classOf (z0n a b t)) ↔ c = a ∨ c = b:=by
  rw [zkr]
  constructor
  · rintro ⟨v,hv⟩
    change z17 (z0p a b t) v = c at hv
    fin_cases v
    · left; exact hv.symm.trans (z1m a b t)
    · right; exact hv.symm.trans (z1v a b t)
  · rintro (h|h)
    · exact ⟨0,(z1m a b t).trans h.symm⟩
    · exact ⟨1,(z1v a b t).trans h.symm⟩
def z6O (x:D) (hx:rank x = 2):
    ∃ a b:Bool,∃ t:Fin 4,x = classOf (z0n a b t):=by
  obtain ⟨G,hG⟩:=Quot.exists_rep x
  rcases G with ⟨n,G⟩
  have hn:n = 1:=by rw [← hG] at hx; change n+1 = 2 at hx; omega
  subst n
  let a:=z17 G 0
  let b:=z17 G 1
  let t:=z2q G 0 1
  have hraw:=z6r G a b t rfl rfl rfl
  refine ⟨a,b,t,hG.symm.trans ?_⟩
  exact congrArg classOf (congrArg (fun K:Digraph (Fin 2)=>(⟨1,K⟩:FinDigraph)) hraw)
def z23 (a b:Bool) (t:Fin 4):
    classOf (z0n a b t) = classOf (z0n b a (z1s t)):=by
  apply (z0w _ _).mpr
  refine ⟨Equiv.swap 0 1,?_⟩
  have key:∀ a b:Bool,∀ t:Fin 4,∀ u v:Fin 2,
      (z0p a b t).Adj u v ↔ 
        (z0p b a (z1s t)).Adj ((Equiv.swap 0 1) u) ((Equiv.swap 0 1) v):=by
    unfold z0p Fwd Bwd z1s
    decide +kernel
  exact key a b t
def z5m (φ:SubLE ≃r SubLE) (hf:∀ x,rank x = 1 → φ x = x)
    (a b:Bool) (t:Fin 4):
    ∃ c d:Bool,∃ s:Fin 4,φ (classOf (z0n a b t)) = classOf (z0n c d s) ∧ 
      ∀ e:Bool,(e = c ∨ e = d) ↔ (e = a ∨ e = b):=by
  obtain ⟨c,d,s,hs⟩:=z6O (φ (classOf (z0n a b t))) (z0k φ _)
  refine ⟨c,d,s,hs,?_⟩
  intro e
  rw [← zaz e c d s,← hs,← hf (classOf (z0z e)) rfl,φ.map_rel_iff,zaz]
def z29 (φ:SubLE ≃r SubLE) (hf:∀ x,rank x = 1 → φ x = x)
    (a:Bool) (t:Fin 4):∃ s:Fin 4,
    φ (classOf (z0n a a t)) = classOf (z0n a a s):=by
  obtain ⟨c,d,s,hs,hpat⟩:=z5m φ hf a a t
  have hc:c = a:=((hpat c).mp (Or.inl rfl)).elim id id
  have hd:d = a:=((hpat d).mp (Or.inr rfl)).elim id id
  exact ⟨s,by simpa only [hc,hd] using hs⟩
def z6u (φ:SubLE ≃r SubLE) (hf:∀ x,rank x = 1 → φ x = x)
    (t:Fin 4):∃ s:Fin 4,
    φ (classOf (z0n false true t)) = classOf (z0n false true s):=by
  obtain ⟨c,d,s,hs,hpat⟩:=z5m φ hf false true t
  cases c <;> cases d
  · have hh:=(hpat true).mpr (Or.inr rfl); cases hh <;> contradiction
  · exact ⟨s,hs⟩
  · exact ⟨z1s s,hs.trans (z23 true false s)⟩
  · have hh:=(hpat false).mpr (Or.inl rfl); cases hh <;> contradiction
end OMA.S_arxiv_1806_09209.z1a
namespace OMA.S_arxiv_1806_09209.z1a
open z03 z0c
def zhR (a b:Bool) (t:Fin 4):classOf (z0n a b t) = z08 1 (zdk a b t):=by
  have key:∀ a b:Bool,∀ t:Fin 4,∀ u v:Fin 2,
      (z0p a b t).Adj u v ↔ (z0h 2 (zdk a b t)).Adj u v:=by
    unfold z0p zdk z0h bit Fwd Bwd
    decide +kernel
  apply (z0w _ _).mpr
  exact ⟨Equiv.refl _,key a b t⟩
def zhS (a b:Bool) (t:Fin 4):zdk a b t < 16:=by
  unfold zdk
  cases a <;> cases b <;> split_ifs <;> omega
def z22 (a b:Bool) (t:Fin 4):
    Nat.card (Upper 3 (classOf (z0n a b t))) = 
      (if a = b then if t = 1 ∨ t = 2 then 28 else 19 else 30):=by
  rw [zhR,zff _ (zhS _ _ _),z7G]
def z2H (b:Bool):
    classOf (z0n b b 2) = classOf (z0n b b 1):=z23 b b 2
def z3P (φ:SubLE ≃r SubLE) (hf:∀ x,rank x = 1 → φ x = x) (b:Bool):
    φ (classOf (z0n b b 1)) = classOf (z0n b b 1):=by
  obtain ⟨s,hs⟩:=z29 φ hf b 1
  have hh:=z1q φ 3 (classOf (z0n b b 1))
  rw [hs,z22,z22] at hh
  simp only [ite_true,true_or] at hh
  fin_cases s
  · norm_num [Fin.ext_iff] at hh
  · exact hs
  · exact hs.trans (z2H b)
  · norm_num [Fin.ext_iff] at hh
def z3h (φ:SubLE ≃r SubLE) (hf:∀ x,rank x = 1 → φ x = x) (b:Bool):
    ∃ swap:Bool,φ (classOf (z0n b b 0)) = classOf (z0n b b (if swap then 3 else 0)):=by
  obtain ⟨s,hs⟩:=z29 φ hf b 0
  have hh:=z1q φ 3 (classOf (z0n b b 0))
  rw [hs,z22,z22] at hh
  simp only [ite_true] at hh
  fin_cases s
  · exact ⟨false,hs⟩
  · norm_num [Fin.ext_iff] at hh
  · norm_num [Fin.ext_iff] at hh
  · exact ⟨true,hs⟩
end OMA.S_arxiv_1806_09209.z1a
namespace OMA.S_arxiv_1806_09209.z1a
open z03
def boolC2 (b:Bool):C2:=if b then Multiplicative.ofAdd (1:ZMod 2) else 1
def z5w (b:Bool):
    classOf (z0n b b 0) ≠ classOf (z0n b b 3):=by
  intro h
  have hh:=z2i b 3 ((z0w _ _).mp h.symm)
  norm_num [Fin.ext_iff] at hh
def z40 (φ:SubLE ≃r SubLE) (hf:∀ x,rank x = 1 → φ x = x)
    (b swap:Bool) (hEmpty:φ (classOf (z0n b b 0)) = classOf (z0n b b (if swap then 3 else 0))):
    φ (classOf (z0n b b 3)) = classOf (z0n b b (if swap then 0 else 3)):=by
  obtain ⟨s,hs⟩:=z29 φ hf b 3
  have hh:=z1q φ 3 (classOf (z0n b b 3))
  rw [hs,z22,z22] at hh
  simp only [ite_true] at hh
  have hne:φ (classOf (z0n b b 0)) ≠ φ (classOf (z0n b b 3)):=
    fun h=>z5w b (φ.injective h)
  cases swap
  · simp only [Bool.false_eq_true,ite_false] at hEmpty ⊢
    fin_cases s
    · exact (hne (hEmpty.trans hs.symm)).elim
    · norm_num [Fin.ext_iff] at hh
    · norm_num [Fin.ext_iff] at hh
    · exact hs
  · simp only [ite_true] at hEmpty ⊢
    fin_cases s
    · exact hs
    · norm_num [Fin.ext_iff] at hh
    · norm_num [Fin.ext_iff] at hh
    · exact (hne (hEmpty.trans hs.symm)).elim
def zia (b:Bool) (t:Fin 4):
    homPair (boolC2 b) 1 t = (if t = 0 then (if b then 3 else 0) else if t = 3 then (if b then 0 else 3) else t):=by
  have key:∀ b:Bool,∀ t:Fin 4,
      homPair (boolC2 b) 1 t = (if t = 0 then (if b then 3 else 0) else if t = 3 then (if b then 0 else 3) else t):=by
    unfold homPair boolC2 bitSwap
    decide +kernel
  exact key b t
def z3v (φ:SubLE ≃r SubLE) (hf:∀ x,rank x = 1 → φ x = x)
    (b swap:Bool) (hEmpty:φ (classOf (z0n b b 0)) = classOf (z0n b b (if swap then 3 else 0))):
    ∀ t,φ (classOf (z0n b b t)) = classOf (z0n b b (homPair (boolC2 swap) 1 t)):=by
  intro t
  rw [zia]
  have key:∀ t:Fin 4,t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3:=by decide +kernel
  rcases key t with rfl | rfl | rfl | rfl
  · simpa only [ite_true] using hEmpty
  · simpa only [show (1:Fin 4) ≠ 0 from by decide,show (1:Fin 4) ≠ 3 from by decide,ite_false] using z3P φ hf b
  · simp only [show (2:Fin 4) ≠ 0 from by decide,show (2:Fin 4) ≠ 3 from by decide,ite_false]
    rw [z2H b,z3P φ hf b]
  · simpa only [show (3:Fin 4) ≠ 0 from by decide,ite_false,ite_true] using z40 φ hf b swap hEmpty
noncomputable def z7L (φ:SubLE ≃r SubLE) (hf:∀ x,rank x = 1 → φ x = x) (t:Fin 4):Fin 4:=
  Classical.choose (z6u φ hf t)
def z3D (φ:SubLE ≃r SubLE) (hf:∀ x,rank x = 1 → φ x = x) (t:Fin 4):
    φ (classOf (z0n false true t)) = classOf (z0n false true (z7L φ hf t)):=
  Classical.choose_spec (z6u φ hf t)
def z7K (φ:SubLE ≃r SubLE) (hf:∀ x,rank x = 1 → φ x = x):Function.Injective (z7L φ hf):=by
  intro t u htu
  have h:φ (classOf (z0n false true t)) = φ (classOf (z0n false true u)):=by
    rw [z3D φ hf t,z3D φ hf u,htu]
  exact zaD t u ((z0w _ _).mp (φ.injective h))
noncomputable def mixedPerm (φ:SubLE ≃r SubLE) (hf:∀ x,rank x = 1 → φ x = x):Equiv.Perm (Fin 4):=
  Equiv.ofBijective (z7L φ hf) ((Fintype.bijective_iff_injective_and_card _).mpr ⟨z7K φ hf,rfl⟩)
def z6f (φ:SubLE ≃r SubLE) (hf:∀ x,rank x = 1 → φ x = x):
    ∃ n:N,∀ a b:Bool,∀ t:Fin 4,
      φ (classOf (z0n a b t)) = actD n (classOf (z0n a b t)):=by
  classical
  obtain ⟨swap0,h0⟩:=z3h φ hf false
  obtain ⟨swap1,h1⟩:=z3h φ hf true
  let bits:Fin 4 → C2:=![boolC2 swap0,boolC2 swap1,1,1]
  let n:N:=(bits,mixedPerm φ hf)
  refine ⟨n,?_⟩
  intro a b t
  rw [z3G,z4u]
  cases a <;> cases b
  · exact z3v φ hf false swap0 h0 t
  · exact z3D φ hf t
  · have heq:=z23 true false t
    have hh:=z3D φ hf (z1s t)
    have hs:=z23 false true (z7L φ hf (z1s t))
    have hloc:z10 n true false t = z1s (z7L φ hf (z1s t)):=rfl
    rw [hloc]
    exact (congrArg φ heq).trans (hh.trans hs)
  · exact z3v φ hf true swap1 h1 t
def zkt (φ:SubLE ≃r SubLE) (hf:∀ x,rank x = 1 → φ x = x):
    ∃ n:N,∀ x,rank x ≤ 2 → ((z0F n)⁻¹*φ) x = x:=by
  obtain ⟨n,hn⟩:=z6f φ hf
  refine ⟨n,?_⟩
  intro x hx
  have hpos:=zhO x
  by_cases h1:rank x = 1
  · obtain ⟨b,rfl⟩:=z2o x h1
    have hact:=zhD n b
    change (z0F n)⁻¹ (φ (classOf (z0z b))) = classOf (z0z b)
    have hh:φ (classOf (z0z b)) = actD n (classOf (z0z b)):=(hf _ rfl).trans hact.symm
    rw [hh]
    change (z0F n)⁻¹ ((z0F n) (classOf (z0z b))) = classOf (z0z b)
    exact RelIso.inv_apply_self (z0F n) _
  · have h2:rank x = 2:=by omega
    obtain ⟨a,b,t,rfl⟩:=z6O x h2
    change (z0F n)⁻¹ (φ (classOf (z0n a b t))) = classOf (z0n a b t)
    rw [hn a b t]
    change (z0F n)⁻¹ ((z0F n) (classOf (z0n a b t))) = classOf (z0n a b t)
    exact RelIso.inv_apply_self (z0F n) _
end OMA.S_arxiv_1806_09209.z1a
namespace z0c
open scoped BigOperators
def z3s (L:List ℕ) (f:ℕ → ℕ):
    (∑ c ∈ L.toFinset,f c) = (L.eraseDups.map f).sum:=by
  have ht:L.toFinset = L.eraseDups.toFinset:=by ext c; simp
  rw [ht]
  exact List.sum_toFinset f (z55 L)
end z0c
namespace OMA.S_arxiv_1806_09209.z03
open z0c
noncomputable def baseD (x:D):ℕ:=by
  classical
  exact deckKey 1 (codeD 1 perms2 z1b) x +
    (if x = z08 2 6 then 65536 else 0)+(if x = z08 2 279 then 131072 else 0)
def z6E (m:ℕ) (hm:m < 512):baseD (z08 2 m) = zau m:=by
  classical
  have h6:(z08 2 m = z08 2 6) ↔ z0m m = 6:=by
    have hh:=z2w z0Q m 6 hm (by decide)
    exact hh.trans (by change (z0m m = z0m 6 ↔ z0m m = 6); rw [show z0m 6 = 6 from by decide +kernel])
  have h279:(z08 2 m = z08 2 279) ↔ z0m m = 279:=by
    have hh:=z2w z0Q m 279 hm (by decide)
    exact hh.trans (by change (z0m m = z0m 279 ↔ z0m m = 279); rw [show z0m 279 = 279 from by decide +kernel])
  let L:=(List.range 3).map (fun v=>zh5 (erase m 3 v))
  have hdeck:deck 1 (codeD 1 perms2 z1b) (z08 2 m) = L.toFinset:=
    z3T z1b m
  have hsum:deckKey 1 (codeD 1 perms2 z1b) (z08 2 m) = 
      (L.eraseDups.map (fun c=>2^c)).sum:=by
    unfold deckKey
    rw [hdeck]
    exact z3s _ _
  have hf6:(if z08 2 m = z08 2 6 then (65536:ℕ) else 0) = 
      (if z0m m = 6 then 65536 else 0):=by
    by_cases h:z0m m = 6
    · rw [if_pos (h6.mpr h),if_pos h]
    · rw [if_neg (fun hh=>h (h6.mp hh)),if_neg h]
  have hf279:(if z08 2 m = z08 2 279 then (131072:ℕ) else 0) = 
      (if z0m m = 279 then 131072 else 0):=by
    by_cases h:z0m m = 279
    · rw [if_pos (h279.mpr h),if_pos h]
    · rw [if_neg (fun hh=>h (h279.mp hh)),if_neg h]
  exact congrArg₂ Nat.add (congrArg₂ Nat.add hsum hf6) hf279
def zkl (φ:SubLE ≃r SubLE) (hf:∀ x,rank x = 2 → φ x = x)
    (h6:φ (z08 2 6) = z08 2 6) (h279:φ (z08 2 279) = z08 2 279) (x:D):
    baseD (φ x) = baseD x:=by
  classical
  have hflag (a:D) (ha:φ a = a):(φ x = a) ↔ x = a:=by
    constructor
    · intro h
      exact φ.injective (h.trans ha.symm)
    · rintro rfl
      exact ha
  unfold baseD
  rw [z3U φ 1 (codeD 1 perms2 z1b) (fun y hy=>by rw [hf y hy]) x,
    hflag _ h6,hflag _ h279]
def z7W (n:ℕ) (stat:D → ℕ) (m:ℕ):
    deck n stat (z08 (n+1) m) = 
      ((List.range (n+2)).map (fun v=>stat (z08 n (erase m (n+2) v)))).toFinset:=by
  classical
  ext t
  rw [zgu]
  constructor
  · rintro ⟨y,hyr,hsub,hstat⟩
    obtain ⟨k,hk,rfl⟩:=z1B n y hyr
    obtain ⟨f,hfi,hfe⟩:=(z0v (⟨n,z0h (n+1) k⟩:FinDigraph)
      (⟨n+1,z0h (n+2) m⟩:FinDigraph)).mp hsub
    obtain ⟨v,e,he⟩:=z4Q (n+1) m (z0h (n+1) k) f hfi hfe
    have hy:z08 n k = z08 n (erase m (n+2) v.val):=
      (z0w (⟨n,z0h (n+1) k⟩:FinDigraph)
        (⟨n,z0h (n+1) (erase m (n+2) v.val)⟩:FinDigraph)).mpr ⟨e,he⟩
    exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨v.val,List.mem_range.mpr v.isLt,(congrArg stat hy).symm.trans hstat⟩)
  · intro ht
    obtain ⟨v,hv,hvt⟩:=List.mem_map.mp (List.mem_toFinset.mp ht)
    let z:Fin (n+2):=⟨v,List.mem_range.mp hv⟩
    refine ⟨z08 n (erase m (n+2) v),z3z _ _,?_,hvt⟩
    apply (z0v (⟨n,z0h (n+1) (erase m (n+2) v)⟩:FinDigraph)
        (⟨n+1,z0h (n+2) m⟩:FinDigraph)).mpr
    refine ⟨z25 (n+1) z,z4c (n+1) z,?_⟩
    intro u w
    exact Iff.of_eq (congrArg (fun G:Digraph (Fin (n+1))=>G.Adj u w) (z5a (n+1) m z))
end OMA.S_arxiv_1806_09209.z03
namespace z0c
def zhL (xs ys:List ℕ):sameSet xs ys = true ↔ xs.toFinset = ys.toFinset:=by
  unfold sameSet
  rw [Bool.and_eq_true]
  constructor
  · rintro ⟨hxy,hyx⟩
    ext a
    constructor
    · intro h
      exact List.mem_toFinset.mpr (List.contains_iff_mem.mp (List.all_eq_true.mp hxy a (List.mem_toFinset.mp h)))
    · intro h
      exact List.mem_toFinset.mpr (List.contains_iff_mem.mp (List.all_eq_true.mp hyx a (List.mem_toFinset.mp h)))
  · intro h
    constructor
    · apply List.all_eq_true.mpr
      intro a ha
      exact List.contains_iff_mem.mpr (List.mem_toFinset.mp (h ▸ List.mem_toFinset.mpr ha))
    · apply List.all_eq_true.mpr
      intro a ha
      exact List.contains_iff_mem.mpr (List.mem_toFinset.mp (h.symm ▸ List.mem_toFinset.mpr ha))
end z0c
namespace OMA.S_arxiv_1806_09209.z03
open z0c
noncomputable def zih (x:D) (f:List ℕ):Prop:=
  ∃ y:D,rank y = 4 ∧ SubLE x y ∧ deck 2 baseD y = f.toFinset
def zig (φ:SubLE ≃r SubLE) (hf:∀ x,rank x = 2 → φ x = x)
    (h6:φ (z08 2 6) = z08 2 6) (h279:φ (z08 2 279) = z08 2 279)
    (x:D) (f:List ℕ):zih (φ x) f ↔ zih x f:=by
  have hd (y:D):deck 2 baseD (φ y) = deck 2 baseD y:=
    deck_image φ 2 baseD (fun z _=>zkl φ hf h6 h279 z) y
  constructor
  · rintro ⟨y,hyr,hsub,hdeck⟩
    refine ⟨φ.symm y,(z0k φ.symm y).trans hyr,?_,?_⟩
    · apply φ.map_rel_iff.mp
      simpa only [RelIso.apply_symm_apply] using hsub
    · have hh:=hd (φ.symm y)
      simpa only [RelIso.apply_symm_apply,hdeck] using hh.symm
  · rintro ⟨y,hyr,hsub,hdeck⟩
    exact ⟨φ y,(z0k φ y).trans hyr,φ.map_rel_iff.mpr hsub,(hd y).trans hdeck⟩
def z7F (k:ℕ):deck 2 baseD (z08 3 k) = (parentBase k).toFinset:=by
  rw [z7W]
  apply congrArg List.toFinset
  apply List.map_congr_left
  intro v hv
  have hl:erase k 4 v < 512:=erase_lt 3 k ⟨v,List.mem_range.mp hv⟩
  exact (z6E _ hl).trans (base_all _ hl).symm
def z5C (n m:ℕ) (hm:m < 2^((n+1)*(n+1))) (y:D):
    (rank y = n+2 ∧ SubLE (z08 n m) y) ↔ 
      ∃ b < 2^(2*(n+1)+1),y = z08 (n+1) (extend m (n+1) b):=by
  constructor
  · rintro ⟨hyr,hsub⟩
    obtain ⟨k,hk,rfl⟩:=z1B (n+1) y hyr
    obtain ⟨f,hfi,hfe⟩:=(z0v (⟨n,z0h (n+1) m⟩:FinDigraph)
      (⟨n+1,z0h (n+2) k⟩:FinDigraph)).mp hsub
    obtain ⟨b,hb,e,he⟩:=z3w (n+1) m hm (z0h (n+2) k) f hfi hfe
    refine ⟨b,hb,?_⟩
    exact ((z0w (⟨n+1,z0h (n+2) (extend m (n+1) b)⟩:FinDigraph)
      (⟨n+1,z0h (n+2) k⟩:FinDigraph)).mpr ⟨e,he⟩).symm
  · rintro ⟨b,hb,rfl⟩
    exact ⟨z3z _ _,z6Z n m b⟩
def zib (m:ℕ) (hm:m < 512) (f:List ℕ):
    zcR m f = true ↔ zih (z08 2 m) f:=by
  unfold zcR
  rw [List.any_eq_true]
  constructor
  · rintro ⟨b,hb,hset⟩
    refine ⟨z08 3 (extend m 3 b),rfl,z6Z 2 m b,?_⟩
    exact (z7F _).trans ((zhL _ _).mp hset)
  · rintro ⟨y,hyr,hsub,hdeck⟩
    obtain ⟨b,hb,rfl⟩:=(z5C 2 m hm y).mp ⟨hyr,hsub⟩
    exact ⟨b,List.mem_range.mpr hb,(zhL _ _).mpr ((z7F _).symm.trans hdeck)⟩
noncomputable def z3O (x:D):ℕ:=by
  classical
  exact z60 (baseD x) (fun f=>decide (zih x f))
def zad (φ:SubLE ≃r SubLE) (hf:∀ x,rank x = 2 → φ x = x)
    (h6:φ (z08 2 6) = z08 2 6) (h279:φ (z08 2 279) = z08 2 279) (x:D):
    z3O (φ x) = z3O x:=by
  classical
  unfold z3O
  rw [zkl φ hf h6 h279 x]
  apply congrArg (z60 (baseD x))
  funext f
  exact Bool.eq_iff_iff.mpr (by
    simp only [decide_eq_true_eq]
    exact zig φ hf h6 h279 x f)
def z3f (m:ℕ) (hm:m < 512) (hc:z0m m = m):
    z3O (z08 2 m) = m:=by
  classical
  have hb:baseD (z08 2 m) = z80 m:=(z6E m hm).trans (base_all m hm).symm
  have hf:(fun f=>decide (zih (z08 2 m) f)) = zcR m:=by
    funext f
    exact Bool.eq_iff_iff.mpr (by simp only [decide_eq_true_eq]; exact (zib m hm f).symm)
  unfold z3O
  rw [hb,hf]
  have hd:=decode_all m hm
  simpa only [decoded3,z35,hc] using hd
def z6e (φ:SubLE ≃r SubLE) (hf:∀ x,rank x = 2 → φ x = x)
    (h6:φ (z08 2 6) = z08 2 6) (h279:φ (z08 2 279) = z08 2 279)
    (x:D) (hx:rank x = 3):φ x = x:=by
  obtain ⟨m,hm,hxm⟩:=z1B 2 x hx
  obtain ⟨k,hk,hy⟩:=z1B 2 (φ x) ((z0k φ x).trans hx)
  let a:=z0m m
  let b:=z0m k
  have ha:a < 512:=z16 3 perms3 m hm
  have hb:b < 512:=z16 3 perms3 k hk
  have hxa:x = z08 2 a:=hxm.trans (z0A z0Q m)
  have hyb:φ x = z08 2 b:=hy.trans (z0A z0Q k)
  have hca:z0m a = a:=by
    have hh:=(z2w z0Q m a hm ha).mp (z0A z0Q m)
    exact hh.symm
  have hcb:z0m b = b:=by
    have hh:=(z2w z0Q k b hk hb).mp (z0A z0Q k)
    exact hh.symm
  have hd:=zad φ hf h6 h279 x
  rw [hyb,hxa,z3f a ha hca,z3f b hb hcb] at hd
  exact hyb.trans ((congrArg (z08 2) hd).trans hxa.symm)
end OMA.S_arxiv_1806_09209.z03
namespace OMA.S_arxiv_1806_09209.z03
open z0c
def z1k (m:ℕ) (hm:m < 512):
    Nat.card (Upper 4 (z08 2 m)) = z1x m:=by
  rw [z2v zgE m hm]
  exact z3k _
def z1n (m:ℕ):
    deckKey 1 (codeD 1 perms2 z1b) (z08 2 m) = z2W m:=by
  unfold deckKey
  rw [z3T z1b m]
  exact z3s _ _
def z7I (φ:SubLE ≃r SubLE) (hf:∀ x,rank x = 2 → φ x = x):
    φ (z08 2 6) = z08 2 6 ∨ φ (z08 2 6) = z08 2 36:=by
  obtain ⟨m,hm,hY⟩:=z1B 2 (φ (z08 2 6)) (z0k φ _)
  have hd:=z3U φ 1 (codeD 1 perms2 z1b) (fun x hx=>by rw [hf x hx]) (z08 2 6)
  rw [hY,z1n,z1n,(z7Q.property).1] at hd
  have hcan:=(z4O m hm).1 hd
  have hYcan:φ (z08 2 6) = z08 2 (z0m m):=hY.trans (z0A z0Q m)
  rcases hcan with h | h | h | h
  · have hh:=z1q φ 4 (z08 2 6)
    rw [hYcan,h,z1k 2 (by decide),z1k 6 (by decide),upperCount_2,zgm] at hh
    omega
  · exact Or.inl (by rwa [h] at hYcan)
  · have hh:=z1q φ 4 (z08 2 6)
    rw [hYcan,h,z1k 12 (by decide),z1k 6 (by decide),zko,zgm] at hh
    omega
  · exact Or.inr (by rwa [h] at hYcan)
def za9 (φ:SubLE ≃r SubLE) (hf:∀ x,rank x = 2 → φ x = x):
    φ (z08 2 279) = z08 2 279 ∨ φ (z08 2 279) = z08 2 309:=by
  obtain ⟨m,hm,hY⟩:=z1B 2 (φ (z08 2 279)) (z0k φ _)
  have hd:=z3U φ 1 (codeD 1 perms2 z1b) (fun x hx=>by rw [hf x hx]) (z08 2 279)
  rw [hY,z1n,z1n,(z7Q.property).2] at hd
  have hcan:=(z4O m hm).2 hd
  have hYcan:φ (z08 2 279) = z08 2 (z0m m):=hY.trans (z0A z0Q m)
  rcases hcan with h | h | h | h
  · have hh:=z1q φ 4 (z08 2 279)
    rw [hYcan,h,z1k 275 (by decide),z1k 279 (by decide),zhG,zaw] at hh
    omega
  · exact Or.inl (by rwa [h] at hYcan)
  · have hh:=z1q φ 4 (z08 2 279)
    rw [hYcan,h,z1k 285 (by decide),z1k 279 (by decide),zhF,zaw] at hh
    omega
  · exact Or.inr (by rwa [h] at hYcan)
end OMA.S_arxiv_1806_09209.z03
namespace OMA.S_arxiv_1806_09209.z1a
open z03
def z5I (r0 r1:Bool):N:=(![1,1,boolC2 r0,boolC2 r1],1)
def zcN (n:N) (b rev:Bool) (hp:sameP n b = 1) (hq:sameQ n b = boolC2 rev):
    z2u n (z0J b false) = z0J b rev:=by
  cases rev
  · have hlocal:z10 n b b = 1:=by
      have hh:z10 n b b = homPair (sameP n b) (sameQ n b):=by cases b <;> rfl
      rw [hh,hp,hq]
      decide +kernel
    ext u v
    by_cases h:u = v
    · subst v
      exact z1i n _ u
    · rw [z1A n _ h,z54,z54,hlocal]
      exact zgr _ u v
  · exact z3y n b hp hq
def zgC (r0 r1 a b:Bool) (t:Fin 4):
    z10 (z5I r0 r1) a b t = (if a = b then if (if a then r1 else r0) then z1s t else t else t):=by
  have key:∀ r0 r1 a b:Bool,∀ t:Fin 4,
      z10 (z5I r0 r1) a b t = (if a = b then if (if a then r1 else r0) then z1s t else t else t):=by
    unfold z10 z5I homPair bitSwap boolC2 z1s
    decide +kernel
  exact key r0 r1 a b t
def zhN (r0 r1 a b:Bool) (t:Fin 4):
    actD (z5I r0 r1) (classOf (z0n a b t)) = classOf (z0n a b t):=by
  rw [z3G,z4u,zgC]
  cases a <;> cases b
  · cases r0
    · rfl
    · exact (z23 false false t).symm
  · rfl
  · rfl
  · cases r1
    · rfl
    · exact (z23 true true t).symm
def za4 (r0 r1:Bool) (x:D) (hx:rank x ≤ 2):
    actD (z5I r0 r1) x = x:=by
  by_cases h1:rank x = 1
  · obtain ⟨b,rfl⟩:=z2o x h1
    exact zhD _ _
  · have hp:=zhO x
    obtain ⟨a,b,t,rfl⟩:=z6O x (by omega)
    exact zhN r0 r1 a b t
def zax (r0 r1 b:Bool):
    actD (z5I r0 r1) (classOf (z2j b false)) = 
      classOf (z2j b (if b then r1 else r0)):=by
  rw [z3G]
  have hh:=zcN (z5I r0 r1) b (if b then r1 else r0)
    (by cases b <;> rfl) (by cases b <;> rfl)
  exact congrArg classOf (congrArg (fun K:Digraph (Fin 3)=>(⟨2,K⟩:FinDigraph)) hh)
open z0c
def zdz (b rev:Bool):ℕ:=if b then if rev then 309 else 279 else if rev then 36 else 6
def z5V (b rev:Bool):ℕ:=if b then if rev then 345 else 279 else if rev then 72 else 6
def z4a (b rev:Bool):classOf (z2j b rev) = z08 2 (zdz b rev):=by
  have key:∀ b rev:Bool,∀ u v:Fin 3,
      (z0J b rev).Adj u v ↔ (z0h 3 (z5V b rev)).Adj u v:=by
    unfold z0J z5V z0h bit
    decide +kernel
  have hraw:classOf (z2j b rev) = z08 2 (z5V b rev):=
    (z0w _ _).mpr ⟨Equiv.refl _,key b rev⟩
  have hcanon:∀ b rev:Bool,z0m (z5V b rev) = zdz b rev:=by
    unfold z0m reindex bit z5V zdz perms3
    decide +kernel
  exact hraw.trans ((z0A z0Q _).trans
    (congrArg (z08 2) (hcanon b rev)))
end OMA.S_arxiv_1806_09209.z1a
namespace OMA.S_arxiv_1806_09209.z1a
open z03
def zgJ (φ:SubLE ≃r SubLE) (hf:∀ x,rank x ≤ 2 → φ x = x):
    ∃ n:N,(∀ x,rank x ≤ 2 → ((z0F n)⁻¹*φ) x = x) ∧ 
      ((z0F n)⁻¹*φ) (z08 2 6) = z08 2 6 ∧ 
      ((z0F n)⁻¹*φ) (z08 2 279) = z08 2 279:=by
  have hf2:∀ x,rank x = 2 → φ x = x:=fun x hx=>hf x (by omega)
  obtain ⟨r0,h0⟩:∃ r:Bool,φ (z08 2 6) = z08 2 (zdz false r):=by
    rcases z7I φ hf2 with h | h
    · exact ⟨false,h⟩
    · exact ⟨true,h⟩
  obtain ⟨r1,h1⟩:∃ r:Bool,φ (z08 2 279) = z08 2 (zdz true r):=by
    rcases za9 φ hf2 with h | h
    · exact ⟨false,h⟩
    · exact ⟨true,h⟩
  let n:=z5I r0 r1
  have ha0:actD n (z08 2 6) = φ (z08 2 6):=by
    calc
      _ = actD n (classOf (z2j false false)):=congrArg (actD n) (z4a false false).symm
      _ = classOf (z2j false r0):=zax r0 r1 false
      _ = z08 2 (zdz false r0):=z4a false r0
      _ = _:=h0.symm
  have ha1:actD n (z08 2 279) = φ (z08 2 279):=by
    calc
      _ = actD n (classOf (z2j true false)):=congrArg (actD n) (z4a true false).symm
      _ = classOf (z2j true r1):=zax r0 r1 true
      _ = z08 2 (zdz true r1):=z4a true r1
      _ = _:=h1.symm
  refine ⟨n,?_,?_,?_⟩
  · intro x hx
    have hh:φ x = actD n x:=(hf x hx).trans (za4 r0 r1 x hx).symm
    change (z0F n)⁻¹ (φ x) = x
    rw [hh]
    change (z0F n)⁻¹ ((z0F n) x) = x
    exact RelIso.inv_apply_self _ _
  · change (z0F n)⁻¹ (φ (z08 2 6)) = z08 2 6
    rw [← ha0]
    change (z0F n)⁻¹ ((z0F n) (z08 2 6)) = z08 2 6
    exact RelIso.inv_apply_self _ _
  · change (z0F n)⁻¹ (φ (z08 2 279)) = z08 2 279
    rw [← ha1]
    change (z0F n)⁻¹ ((z0F n) (z08 2 279)) = z08 2 279
    exact RelIso.inv_apply_self _ _
def zaJ (n:N):z0U (⟨n,1⟩:N ⋊[alpha] C2) = z0F n:=by
  apply RelIso.ext
  intro x
  rw [z32]
  change actD n (if (0:ZMod 2) = 0 then x else flipD x) = actD n x
  rw [if_pos rfl]
def zfl:∀ φ:SubLE ≃r SubLE,
    ∃ g:N ⋊[alpha] C2,∀ x:D,rank x ≤ 3 → φ x = z0U g x:=by
  intro φ
  obtain ⟨s,hs⟩:=zfx φ
  let ψ0:SubLE ≃r SubLE:=(z0U s)⁻¹*φ
  obtain ⟨n0,hn0⟩:=zkt ψ0 hs
  let ψ1:SubLE ≃r SubLE:=(z0F n0)⁻¹*ψ0
  obtain ⟨n1,hn1,h6,h279⟩:=zgJ ψ1 hn0
  let ψ2:SubLE ≃r SubLE:=(z0F n1)⁻¹*ψ1
  have hsmall:∀ x:D,rank x ≤ 3 → ψ2 x = x:=by
    intro x hx
    by_cases htwo:rank x ≤ 2
    · exact hn1 x htwo
    · exact z6e ψ2 (fun y hy=>hn1 y (by omega)) h6 h279 x (by omega)
  let g:N ⋊[alpha] C2:=s*(⟨n0,1⟩:N ⋊[alpha] C2)*(⟨n1,1⟩:N ⋊[alpha] C2)
  refine ⟨g,?_⟩
  intro x hx
  have hh:=hsmall x hx
  change (z0F n1)⁻¹ ((z0F n0)⁻¹ ((z0U s)⁻¹ (φ x))) = x at hh
  have hh':=congrArg (fun y=>z0U s ((z0F n0) ((z0F n1) y))) hh
  have hφ:φ x = z0U s ((z0F n0) ((z0F n1) x)):=by
    simpa only [RelIso.apply_inv_self] using hh'
  have hg:z0U g = z0U s*z0F n0*z0F n1:=by
    rw [show g = s*(⟨n0,1⟩:N ⋊[alpha] C2)*(⟨n1,1⟩:N ⋊[alpha] C2) from rfl,map_mul,map_mul,zaJ,zaJ]
  rw [hg]
  exact hφ
end OMA.S_arxiv_1806_09209.z1a
namespace OMA.S_arxiv_1806_09209.z1a
open z03
def z84:Prop:=∀ φ:SubLE ≃r SubLE,
  ∃ g:N ⋊[alpha] C2,∀ x:D,rank x ≤ 3 → φ x = z0U g x
def zaN:Prop:=∀ φ:SubLE ≃r SubLE,
  (∀ x:D,rank x ≤ 3 → φ x = x) → φ = 1
def z2b (hsmall:z84) (hkernel:zaN):
    Function.Surjective z0U:=by
  intro φ
  obtain ⟨g,hg⟩:=hsmall φ
  let ψ:SubLE ≃r SubLE:=(z0U g)⁻¹*φ
  have hfix:∀ x:D,rank x ≤ 3 → ψ x = x:=by
    intro x hx
    change (z0U g)⁻¹ (φ x) = x
    rw [hg x hx]
    exact RelIso.inv_apply_self _ _
  have hψ:ψ = 1:=hkernel ψ hfix
  have hh:=congrArg (fun e:SubLE ≃r SubLE=>z0U g*e) hψ
  have hφ:φ = z0U g:=by simpa only [ψ,mul_assoc,mul_inv_cancel_left,mul_one] using hh
  exact ⟨g,hφ.symm⟩
def z39 (hsmall:z84) (hkernel:zaN):
    Nonempty ((SubLE ≃r SubLE) ≃* (N ⋊[alpha] C2)):=
  ⟨(MulEquiv.ofBijective z0U ⟨z7P,
    z2b hsmall hkernel⟩).symm⟩
end OMA.S_arxiv_1806_09209.z1a
open OMA.S_arxiv_1806_09209
theorem OMA.solution:type_of% @OMA.S_arxiv_1806_09209.main:=by
  exact z1a.z39 z1a.zfl z03.zfw

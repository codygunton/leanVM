module

public import ProverX64V3Clmul.Shim.ProveJoin.LateClaims.ColCuts
public import ProverAsm.Contract.KeccakGkr.FromCommitted
import ProverAsm.Heavy

/-!
# The public input's claims, the slots and the call: the templates of the walks

5976 to 6326. The three claims on the memory's limbs at the point `(r, 0, …, 0)`: its buffer and two copies, and the three values (`paV`, `pbV`, `pcV`, one definition for each instruction that computes a value, from `r` in the variables 30 to 32 and the two limbs in 33 and 34); their copy to the end of the claims; the loop that puts
each claim's offset in the stack in the place of its column; the arguments of `Witness::from_committed`.
-/

namespace ProverX64V3Clmul.Shim.ProveJoin.LateClaims

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Shim.ProveJoin.BusTables

@[expose] public section

def pubJ : List (Nat × Nat) := [(5979, 7935), (5982, 7447), (5989, 5995), (5997, 6008), (6004, 6011), (6007, 5991), (6014, 6022), (6021, 6026), (6025, 7992), (6038, 7971), (6091, 7975), (6141, 7979), (7974, 7982), (7978, 7982), (6200, 6204), (6229, 7496), (6253, 6289), (6257, 6367), (6373, 6383), (6376, 7624), (6379, 6843),
  (6382, 6359), (6385, 6351), (6388, 6354), (6389, 6374), (6356, 6843), (6366, 6286), (6299, 7986), (6302, 7507), (6307, 7514), (6312, 7453)]
def pubCuts : List Nat := [5990, 6011, 6026, 6030, 6039, 6092, 6142, 6204, 6230, 6286, 6297, 6351, 6354, 6367, 6374, 6843, 7447, 7453, 7507, 7514, 7624, 7935, 7986, 7992]

/-! ## The values -/

def pa01 : List Sym := mkLanes 2 (vlaneAt ([.var 30, .var 31]))
def pa02 : Sym := mkBin .xor .W64 (.var 34) (.var 33)
def pa03 : List Sym := mkLanes 2 (vlaneAt ([pa02]))
def pa04 : List Sym := mkLanes 2 (vlaneAt ([.var 32]))
def pa05 : List Sym := mkLanes 2 (vlaneAt (mkLanes 2 (clmulLane pa01 pa03 0#8)))
def pa06 : List Sym := mkLanes 2 (vlaneAt (mkLanes 2 (clmulLane pa01 pa03 1#8)))
def pa07 : List Sym := mkLanes 2 (vlaneAt (mkLanes 2 (clmulLane pa04 pa03 0#8)))
def pa08 : List Sym := mkLanes 2 (vlaneAt (mkLanes 2 (unpackLane false pa05 pa06)))
def pa09 : List Sym := mkLanes 2 (vlaneAt (mkLanes 2 (unpackLane true pa05 pa06)))
def pa10 : List Sym := mkLanes 2 (vlaneAt (mapL 2 (shrLane 60) pa09))
def pa11 : List Sym := mkLanes 2 (vlaneAt (mkLanes 2 (shufLaneSym nibS pa10)))
def pa12 : List Sym := mkLanes 2 (vlaneAt (zipL 2 (mkBin .xor .W64) pa08 pa11))
def pa13 : List Sym := mkLanes 2 (vlaneAt (zipL 2 (mkBin .add .W64) pa09 pa09))
def pa14 : List Sym := mkLanes 2 (vlaneAt (zipL 2 (mkBin .xor .W64) pa13 pa09))
def pa15 : List Sym := mkLanes 2 (vlaneAt (mapL 2 (shlLane 3) pa14))
def pa16 : List Sym := mkLanes 2 (vlaneAt (zipL 2 (mkBin .xor .W64) pa12 pa15))
def pa17 : List Sym := mkLanes 2 (vlaneAt (zipL 2 (mkBin .xor .W64) pa16 pa14))
def pa18 : List Sym := mkLanes 2 (vlaneAt (mapL 2 (shrLane 60) pa07))
def pa19 : List Sym := mkLanes 2 (vlaneAt (ofDwords 2 fun i ↦ dword pa18 (4 * (i / 4) + (238 >>> (2 * (i % 4))) % 4)))
def pa20 : List Sym := mkLanes 2 (vlaneAt (mkLanes 2 (shufLaneSym nibS pa19)))
def pa21 : Sym := vlaneAt pa07 (1 % 2)
def pa22 : Sym := mkAdd64 (mkAdd64 pa21 (mkBin .mul .W64 pa21 (.lit 1))) (.lit 0)
def pa23 : Sym := mkBin .xor .W64 pa22 pa21
def pa24 : Sym := mkAdd64 (mkAdd64 (Sym.lit 0) (mkBin .mul .W64 pa23 (.lit 8))) (.lit 0)
def pa25 : Sym := vlaneAt pa20 0
def pa26 : Sym := vlaneAt pa07 0
def pa27 : Sym := vlaneAt pa17 0
def pa28 : Sym := mkBin .xor .W64 pa27 (.var 33)
def pa29 : Sym := vlaneAt pa17 (1 % 2)
def pa30 : Sym := mkBin .xor .W64 pa26 pa25
def pa31 : Sym := mkBin .xor .W64 pa30 pa24
def pa32 : Sym := mkBin .xor .W64 pa31 pa23
abbrev paV : List Sym := [pa28, pa29, pa32]
def pb01 : List Sym := mkLanes 2 (vlaneAt ([.var 30, .var 31]))
def pb02 : Sym := mkBin .xor .W64 (.var 34) (.var 33)
def pb03 : List Sym := mkLanes 2 (vlaneAt ([pb02]))
def pb04 : List Sym := mkLanes 2 (vlaneAt ([.var 32, .lit 0]))
def pb05 : List Sym := mkLanes 2 (vlaneAt (mkLanes 2 (clmulLane pb01 pb03 0#8)))
def pb06 : List Sym := mkLanes 2 (vlaneAt (mkLanes 2 (clmulLane pb01 pb03 1#8)))
def pb07 : List Sym := mkLanes 2 (vlaneAt (mkLanes 2 (clmulLane pb03 pb04 0#8)))
def pb08 : List Sym := mkLanes 2 (vlaneAt (mkLanes 2 (unpackLane false pb05 pb06)))
def pb09 : List Sym := mkLanes 2 (vlaneAt (mkLanes 2 (unpackLane true pb05 pb06)))
def pb10 : List Sym := mkLanes 2 (vlaneAt (mapL 2 (shrLane 60) pb09))
def pb11 : List Sym := mkLanes 2 (vlaneAt (mkLanes 2 (shufLaneSym nibS pb10)))
def pb12 : List Sym := mkLanes 2 (vlaneAt (zipL 2 (mkBin .xor .W64) pb08 pb11))
def pb13 : List Sym := mkLanes 2 (vlaneAt (zipL 2 (mkBin .add .W64) pb09 pb09))
def pb14 : List Sym := mkLanes 2 (vlaneAt (zipL 2 (mkBin .xor .W64) pb13 pb09))
def pb15 : List Sym := mkLanes 2 (vlaneAt (mapL 2 (shlLane 3) pb14))
def pb16 : List Sym := mkLanes 2 (vlaneAt (zipL 2 (mkBin .xor .W64) pb12 pb15))
def pb17 : List Sym := mkLanes 2 (vlaneAt (zipL 2 (mkBin .xor .W64) pb16 pb14))
def pb18 : List Sym := mkLanes 2 (vlaneAt (mapL 2 (shrLane 60) pb07))
def pb19 : List Sym := mkLanes 2 (vlaneAt (ofDwords 2 fun i ↦ dword pb18 (4 * (i / 4) + (238 >>> (2 * (i % 4))) % 4)))
def pb20 : List Sym := mkLanes 2 (vlaneAt (mkLanes 2 (shufLaneSym nibS pb19)))
def pb21 : Sym := vlaneAt pb07 (1 % 2)
def pb22 : Sym := mkAdd64 (mkAdd64 pb21 (mkBin .mul .W64 pb21 (.lit 1))) (.lit 0)
def pb23 : Sym := mkBin .xor .W64 pb22 pb21
def pb24 : Sym := mkAdd64 (mkAdd64 (Sym.lit 0) (mkBin .mul .W64 pb23 (.lit 8))) (.lit 0)
def pb25 : Sym := vlaneAt pb20 0
def pb26 : Sym := vlaneAt pb07 0
def pb27 : Sym := vlaneAt pb17 0
def pb28 : Sym := mkBin .xor .W64 pb27 (.var 33)
def pb29 : Sym := vlaneAt pb17 (1 % 2)
def pb30 : Sym := mkBin .xor .W64 pb26 pb25
def pb31 : Sym := mkBin .xor .W64 pb30 pb24
def pb32 : Sym := mkBin .xor .W64 pb31 pb23
abbrev pbV : List Sym := [pb28, pb29, pb32]
def pc01 : List Sym := mkLanes 2 (vlaneAt ([.var 30, .var 31]))
def pc02 : List Sym := mkLanes 2 (vlaneAt ([.lit 0, .lit 0]))
def pc03 : List Sym := mkLanes 2 (vlaneAt ([.var 32, .lit 0]))
def pc04 : List Sym := mkLanes 2 (vlaneAt (mkLanes 2 (clmulLane pc01 pc02 0#8)))
def pc05 : List Sym := mkLanes 2 (vlaneAt (mkLanes 2 (clmulLane pc01 pc02 1#8)))
def pc06 : List Sym := mkLanes 2 (vlaneAt (mkLanes 2 (clmulLane pc02 pc03 0#8)))
def pc07 : List Sym := mkLanes 2 (vlaneAt (mkLanes 2 (unpackLane false pc04 pc05)))
def pc08 : List Sym := mkLanes 2 (vlaneAt (mkLanes 2 (unpackLane true pc04 pc05)))
def pc09 : List Sym := mkLanes 2 (vlaneAt (mapL 2 (shrLane 60) pc08))
def pc10 : List Sym := mkLanes 2 (vlaneAt (mkLanes 2 (shufLaneSym nibS pc09)))
def pc11 : List Sym := mkLanes 2 (vlaneAt (zipL 2 (mkBin .xor .W64) pc07 pc10))
def pc12 : List Sym := mkLanes 2 (vlaneAt (zipL 2 (mkBin .add .W64) pc08 pc08))
def pc13 : List Sym := mkLanes 2 (vlaneAt (zipL 2 (mkBin .xor .W64) pc12 pc08))
def pc14 : List Sym := mkLanes 2 (vlaneAt (mapL 2 (shlLane 3) pc13))
def pc15 : List Sym := mkLanes 2 (vlaneAt (zipL 2 (mkBin .xor .W64) pc11 pc14))
def pc16 : List Sym := mkLanes 2 (vlaneAt (zipL 2 (mkBin .xor .W64) pc15 pc13))
def pc17 : List Sym := mkLanes 2 (vlaneAt (mapL 2 (shrLane 60) pc06))
def pc18 : List Sym := mkLanes 2 (vlaneAt (ofDwords 2 fun i ↦ dword pc17 (4 * (i / 4) + (238 >>> (2 * (i % 4))) % 4)))
def pc19 : List Sym := mkLanes 2 (vlaneAt (mkLanes 2 (shufLaneSym nibS pc18)))
def pc20 : Sym := vlaneAt pc06 (1 % 2)
def pc21 : Sym := mkAdd64 (mkAdd64 pc20 (mkBin .mul .W64 pc20 (.lit 1))) (.lit 0)
def pc22 : Sym := mkBin .xor .W64 pc21 pc20
def pc23 : Sym := mkAdd64 (mkAdd64 (Sym.lit 0) (mkBin .mul .W64 pc22 (.lit 8))) (.lit 0)
def pc24 : Sym := vlaneAt pc19 0
def pc25 : Sym := vlaneAt pc06 0
def pc26 : Sym := vlaneAt pc16 0
def pc27 : Sym := vlaneAt pc16 1
def pc28 : Sym := mkBin .xor .W64 pc25 pc24
def pc29 : Sym := mkBin .xor .W64 pc28 pc23
def pc30 : Sym := mkBin .xor .W64 pc29 pc22
abbrev pcV : List Sym := [pc26, pc27, pc30]


/-! ## The point -/

/-- The number of columns in the layout. -/
abbrev ncol : Nat := 210
abbrev pR : List (Reg64 × Sym) := [(.rbp, .var 20), (.r12, .var 21), (.r14, .var 22), (.r15, .lit ncol)]
/-- The first placement in region 1. -/
abbrev cKap : Cut2 := tm 5976 6001 [] [fw 1984 (.lit ncol), fw 1976 (.ptr 1 0), ⟨1, 0, 8, .lit 1⟩, ⟨1, 8, 8, .var 20⟩] [(18, 24)] [1]
abbrev smallK : SBool := .or (.cmp .ult .W64 (.var 20) (.lit 384307168202282325)) (isE (.var 20) (.lit 384307168202282325))
abbrev eKap : List Exp := [here 6011 [(isZ (by24 (.var 20)), true)] [] [] [], into rustAllocL 6001 [(isZ (by24 (.var 20)), false)] [(.rbp, .var 20), (.r12, by24 (.var 20)), (.r14, .ptr 1 0), (.r15, .lit ncol), (.rdi, by24 (.var 20)), (.rsi, .lit 8)] [] [], here 5990 [(smallK, false)] [] [] []]
abbrev cKapN : Cut2 := tm 6001 5994 (pR ++ [(.rax, .var 18)]) []
abbrev eKapN : List Exp := [here 6011 [(.not (isZ (.var 18)), true)] (pR ++ [(.rax, .var 20), (.r13, .var 18)]) [] [], into handleL 5994 [(.not (isZ (.var 18)), false)] [(.rdi, .lit 8)] [] []]
/-- All but the last element are `0`. -/
abbrev cZeros : Cut2 := tm 6011 6019 (pR ++ [(.rax, .var 20), (.r13, .var 18)]) [⟨1, 0, 8, .label "memset"⟩] [(19, 8)] [1] [(gotLabel "memset", 1)]
abbrev oneV : SBool := .cmp .ult .W64 (.var 20) (.lit 2)
abbrev eZeros : List Exp := [here 7992 [(isZ (.var 20), true)] [] [] [(112, 120)], here 6026 [(oneV, true)] (pR ++ [(.rax, .var 18), (.r13, .var 18)]) [fw 112 (.var 20)] [(112, 120)], into "memset" 6019 [(oneV, false)] (pR ++ [(.r13, .var 18), (.rdi, .var 18), (.rsi, .lit 0), (.rdx, ad (.var 21) (.lit 18446744073709551592))]) [fw 112 (.var 20)] [(112, 120)]]
abbrev cZeroed : Cut2 := tm 6019 0 (pR ++ [(.r13, .var 18)]) []
abbrev eZeroed : List Exp := [here 6026 [] (pR ++ [(.rax, ad (.lit 18446744073709551592) (ad (.var 21) (.var 18))), (.r13, .var 18)]) [] []]
/-- The last element is `0`, then the first is `r`. -/
abbrev cLast : Cut2 := tm 6026 0 (pR ++ [(.rax, .ptr 1 0), (.r13, .var 19)]) [] [(18, 24)]
abbrev eLast : List Exp := [here 6030 [] (pR ++ [(.r13, .var 19)]) [⟨1, 0, 8, .lit 0⟩, ⟨1, 8, 8, .lit 0⟩, ⟨1, 16, 8, .lit 0⟩] [] [] [(1, 0, 24)]]
abbrev cFst : Cut2 := tm 6030 6037 (pR ++ [(.r13, .ptr 1 0)]) (fws 928 30 3) [(18, 24)] [] [] [] [928]
abbrev eFst : List Exp := [⟨.call rustAllocL 6037, 0, [], pR ++ [(.r13, .ptr 1 0), (.rdi, .var 21), (.rsi, .lit 8)], rws 1 0 30 3, [(0, 0, 8), (1, 0, 24)], []⟩]

/-! ## The copies -/

/-- After the call for copy `j`. -/
abbrev at3 (j a b c : Nat) : Nat := if j = 0 then a else if j = 1 then b else c
abbrev cBuf (j : Nat) : Cut2 := tm (at3 j 6037 6090 6140) 7985 (pR ++ [(.rax, .var 18), (.r13, .var 19)]) []
abbrev eBuf (j : Nat) : List Exp := [into handleL 7985 [(isZ (.var 18), true)] [(.rdi, .lit 8)] [] [], here (at3 j 6039 6092 6142) [(isZ (.var 18), false)] (pR ++ [(.rax, .var 18), (.r13, .var 19)]) [] []]
abbrev cCpy (j : Nat) : Cut2 := tm (at3 j 6039 6092 6142) (at3 j 6044 6097 6147) (pR ++ [(.rax, .var 18), (.r13, .var 19)]) [⟨1, 0, 8, .label "memcpy"⟩] [(23, 8)] [1] [(gotLabel "memcpy", 1)]
abbrev eCpy (j : Nat) : List Exp := [into "memcpy" (at3 j 6044 6097 6147) [] (pR ++ [(.rbx, .var 18), (.r13, .var 19), (.rdi, .var 18), (.rsi, .var 19), (.rdx, .var 21)]) [] []]
/-- A claim's words in the frame: the point, the column and the value. -/
abbrev clW (o c : Nat) (V : List Sym) : List Write := [fw o (.var 20), fw (o + 8) (.var 18), fw (o + 16) (.var 20), fw (o + 24) (.lit c), fw (o + 32) (V.getD 0 (.lit 0)), fw (o + 40) (V.getD 1 (.lit 0)), fw (o + 48) (V.getD 2 (.lit 0))]
abbrev nibW : List Write := [⟨1, 0, 8, .lit nib0⟩, ⟨1, 8, 8, .lit nib1⟩]
/-- `r` again, as the code keeps it. -/
abbrev rW : List Write := [fw 192 (.var 30), fw 200 (.var 31), fw 144 (.var 32), fw 152 (.lit 0)]
abbrev aligned (os : List Nat) : List (Sym × Nat) := alignFact 1 16 :: os.map fun o ↦ alignFactAt 0 (o + 8) 16
abbrev cClA : Cut2 := tmb 6044 6090 (pR ++ [(.rbx, .var 18), (.r13, .var 19)]) (fws 928 30 3 ++ [fw 912 (.var 33), fw 128 (.var 34)] ++ nibW) [(23, 16)] [1] [(nibL, 1)] [] (aligned [928, 192, 144]) []
abbrev eClA : List Exp := [into rustAllocL 6090 [] (pR ++ [(.r13, .var 19), (.rdi, .var 21), (.rsi, .lit 8)]) (clW 480 0 paV ++ rW) [(144, 160), (192, 208), (480, 536)]]
abbrev cClB : Cut2 := tmb 6097 6140 (pR ++ [(.rbx, .var 18), (.r13, .var 19)]) (rW ++ [fw 1336 (.var 33), fw 904 (.var 34)] ++ nibW) [(23, 16)] [1] [(nibL, 1)] [] (aligned [192, 144]) []
abbrev eClB : List Exp := [into rustAllocL 6140 [] (pR ++ [(.r13, .var 19), (.rdi, .var 21), (.rsi, .lit 8)]) (clW 536 1 pbV) [(536, 592)]]
/-- The third claim, and the copy of the three to 1344. -/
abbrev cClC : Cut2 := tmb 6147 6204 (pR ++ [(.rbx, .var 18), (.r13, .var 19)]) (rW ++ fws 480 40 14 ++ [fw 112 (.var 20)] ++ nibW ++ [⟨2, 0, 8, .label "free"⟩]) [(23, 16), (24, 8)] [1, 2] [(nibL, 1), (gotLabel "free", 2)] [] (aligned [192, 144]) []
abbrev sixW : List Write := fws 1344 40 14 ++ clW 1456 2 pcV
abbrev eClC : List Exp := [here 6204 [(isE (.var 20) (.lit 0), true)] [] [] [(592, 640), (1344, 1512)], into "free" 6204 [(isE (.var 20) (.lit 0), false)] [(.r14, .var 22), (.r15, .lit ncol), (.rdi, .var 19)] sixW [(592, 640), (1344, 1512)]]

/-! ## The three claims after the others -/

abbrev cMv : Cut2 := tm 6204 7503 [(.r14, .var 22), (.r15, .lit ncol)] (fws 1344 40 21 ++ [fw 240 (.var 20), fw 256 (.var 21)])
abbrev few2 : SBool := .or (.cmp .ult .W64 (.bin .sub .W64 (.var 20) (.var 21)) (.lit 2)) (isE (.bin .sub .W64 (.var 20) (.var 21)) (.lit 2))
abbrev eMv : List Exp := [into reserveL 7503 [(few2, true)] [] [] [(480, 664)], here 6230 [(few2, false)] [(.r14, .var 22), (.r15, .lit ncol), (.rax, .var 20), (.rsi, .var 21)] [] [(480, 664)]]
abbrev cApp : Cut2 := tm 6230 0 [(.r14, .var 22), (.r15, .lit ncol), (.rax, .var 20), (.rsi, .var 21)] (fws 1344 40 21 ++ [fw 248 (.var 23)]) [(18, 168)] [] [] [] [] [(ad (.var 23) (ml (.var 21) 56), 1, 0)]
abbrev wrapL : SBool := isE (.var 21) (.lit 18446744073709551613)
abbrev eApp : List Exp := [here 6297 [(wrapL, true)] [] [] [(296, 320), (480, 520)] [] [(1, 0, 168)], here 6367 [(wrapL, false)] [(.r14, .var 22), (.r15, .lit ncol), (.rax, .var 20), (.rbx, .var 23), (.r12, .var 23), (.rdx, ad (ad (.var 23) (ml (.var 21) 56)) (.lit 168)), (.rcx, ad (.lit 168) (ml (.var 21) 56))] (rws 1 0 40 21) [(480, 520)] [] [(1, 0, 168)]]

/-! ## The offsets -/

abbrev sR : List (Reg64 × Sym) := [(.rax, .var 20), (.r12, .var 21), (.rdx, .var 22), (.r15, .lit ncol), (.rcx, .var 23)]
abbrev hR : List (Reg64 × Sym) := [(.rbp, .var 30), (.r13, .var 31), (.rsi, .var 32)]
/-- A claim in region 1. -/
abbrev cSlot : Cut2 := tm 6367 0 (sR ++ [(.r14, .var 24), (.rbx, .ptr 1 0)]) (rws 1 0 30 4) [(18, 56)] [1]
abbrev in86 : SBool := .or (.cmp .ult .W64 (.var 33) (.lit 86)) (isE (.var 33) (.lit 86))
abbrev lo73 : SBool := .cmp .ult .W64 (.var 33) (.lit 73)
abbrev laneC : SBool := .cmp .ult .W64 (ad (.var 33) (.lit 18446744073709551525)) (.lit 25)
abbrev slR : List (Reg64 × Sym) := sR ++ hR ++ [(.r14, .var 24), (.rbx, .ptr 1 0)]
abbrev eSlot : List Exp := [here 6351 [(in86, true), (.not lo73, true)] (slR ++ [(.rdi, .var 33)]) [] [], here 6354 [(laneC, true), (in86, false), (.not lo73, true)] (slR ++ [(.r8, ad (.var 33) (.lit 18446744073709551525))]) [] [],
  here 6374 [(laneC, false), (in86, false), (.not lo73, true)] (slR ++ [(.rdi, .var 33)]) [] [], here 6374 [(.not lo73, false)] (slR ++ [(.rdi, .var 33)]) [] []]
/-- A column with a block of its own, its placement in region 2. -/
abbrev cOwn : Cut2 := tm 6374 0 (sR ++ hR ++ [(.r14, .var 24), (.rbx, .ptr 1 0), (.rdi, .var 33)]) [⟨2, 0, 8, .lit 1⟩, ⟨2, 16, 8, .var 25⟩] [(18, 56), (19, 24)] [2] [] [] [] [(ad (.var 24) (ml (ad (.var 33) (ml (.var 33) 2)) 8), 2, 0)]
/-- The claim with the offset `v`, and the loop's registers after it. -/
abbrev lastS : SBool := isE (ad (.lit 18446744073709551560) (.var 23)) (.lit 0)
abbrev doneS (v : Sym) : List Write := [⟨1, 0, 8, .var 30⟩, ⟨1, 8, 8, .var 31⟩, ⟨1, 16, 8, .var 32⟩, ⟨1, 24, 8, v⟩]
abbrev lastE (v : Sym) : Exp := here 6286 [(lastS, true)] [(.rax, .var 20), (.r12, .var 21), (.rdx, .var 22)] (doneS v) [] [] [(1, 0, 32)]
abbrev nextE (r14 v : Sym) : Exp := here 6367 [(lastS, false)] [(.rax, .var 20), (.r12, .var 21), (.rdx, .var 22), (.r15, .lit ncol), (.rcx, ad (.lit 18446744073709551560) (.var 23)), (.r14, r14), (.rbx, .ptr 1 56)] (doneS v) [] [] [(1, 0, 32)]
abbrev eOwn : List Exp := [here 7624 [(.not (.cmp .ult .W64 (.var 33) (.lit ncol)), true)] [] [] [], lastE (.var 25), nextE (.var 24) (.var 25)]
abbrev cSlotB : Cut2 := tm 6351 0 (sR ++ hR ++ [(.r14, .var 24), (.rbx, .var 18), (.rdi, .var 33)]) []
abbrev eSlotB : List Exp := [here 6354 [] (sR ++ hR ++ [(.r14, .var 24), (.rbx, .var 18), (.r8, ad (.lit 18446744073709551593) (.var 33))]) [] []]
/-- A column in a slot of `q_keccak`, whose placement is in region 2. -/
abbrev cSlotC : Cut2 := tm 6354 0 (sR ++ hR ++ [(.r14, .ptr 2 (-120)), (.rbx, .ptr 1 0), (.r8, .var 33)]) [⟨2, 0, 8, .lit 1⟩, ⟨2, 16, 8, .var 25⟩] [(18, 56), (19, 24)] [2]
abbrev offS : Sym := ad (.var 25) (.bin .shl .W64 (.var 33) (.var 32))
abbrev eSlotC : List Exp := [lastE offS, nextE (.ptr 2 (-120)) offS]
/-- The number of the claims. -/
abbrev cCount : Cut2 := tm 6286 0 [(.rax, .var 20), (.r12, .var 21), (.rdx, .var 22)] [fw 72 (.var 23)]
abbrev numC : Sym := .bin .mul .W64 (.lit 7905747460161236407) (.bin .shr .W64 (.bin .sub .W64 (.var 22) (.var 21)) (.lit 3))
abbrev eCount : List Exp := [here 6297 [] [(.rbp, .var 23)] [fw 296 (.var 20), fw 304 (.var 21), fw 312 numC] [(296, 320)]]

/-! ## The call -/

abbrev cArgs : Cut2 := tm 6297 6327 [(.rbp, .var 27)] [fw 1984 (.lit ncol), fw 1976 (.ptr 1 (-120)), ⟨1, 0, 8, .lit 1⟩, ⟨1, 8, 8, .var 20⟩, ⟨1, 16, 8, .var 21⟩, fw 1840 (.var 22), fw 1832 (.var 23), fw 2112 (.var 24), fw 2120 (.var 25), fw 2128 (.var 26)] [(18, 24)] [1]
abbrev lenQ : Sym := .bin .shl .W64 (.lit 1) (.un (.zext .W8) .W32 (.un (.bytes 0 1) .W64 (.var 20)))
abbrev restQ : Sym := .bin .sub .W64 (.var 22) (.var 21)
abbrev longQ : SBool := .and (.not (.cmp .ult .W64 lenQ restQ)) (.not (isE lenQ restQ))
abbrev argL : List (Nat × Nat) := [(240, 248), (272, 280), (1344, 1352), (1376, 1384)]
abbrev eArgs : List Exp := [here 7514 [(.cmp .ult .W64 (.var 22) (.var 21), true)] [] [] [], here 7453 [(longQ, true)] [] [] [],
  into ProverAsm.Contract.KeccakGkr.fromCommittedLabel 6327 [(longQ, false)] [(.rdi, fp 480), (.rsi, .var 24), (.rdx, .var 25), (.rcx, .var 26), (.r8, ad (.var 23) (ml (.var 21) 8)), (.r9, lenQ), (.rbx, .var 21), (.rbp, .var 27), (.r12, ad (.var 23) (ml (.var 21) 8)), (.r14, lenQ)] [] argL]

end

end ProverX64V3Clmul.Shim.ProveJoin.LateClaims

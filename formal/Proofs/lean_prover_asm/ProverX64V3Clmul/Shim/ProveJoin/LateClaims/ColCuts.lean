module

public import ProverX64V3Clmul.Shim.ProveJoin.LateClaims.OutSumCuts
public import Bridge.ProverAsm.Statement.Build.X64
public import Bridge.ProverAsm.Statement.RawVec
public import ProverAsm.Contract.Bus.BalanceCallees
import ProverAsm.Heavy

/-!
# The tables' columns become claims: the templates of the walks

5841 to 5976: the bus's claims move to the word 240 of the frame, with room for 204 more; for each of the six tables its vtable gives the number of its columns, and each column that is not one of the Keccak table's 63 virtual ones becomes a claim: a copy of the table's point, the global column and the value.
In the loop over the columns R12 is their number, RBX the table's first global column, RBP the local column, R14 24 times it, and R15 the table's claim.
-/

namespace ProverX64V3Clmul.Shim.ProveJoin.LateClaims

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Shim.ProveJoin.BusTables

@[expose] public section

/-- The jumps of this part. -/
def colJ : List (Nat × Nat) := [(5853, 7440), (5876, 5884), (5883, 5976), (5892, 5877), (5895, 7591), (5904, 5927), (5926, 5877), (5931, 5922), (5935, 5958), (5945, 6005), (5956, 5964), (5957, 7457), (5963, 7457), (5972, 5906), (5975, 5906), (6007, 5991), (7446, 5854)]
/-- Where its walks stop. -/
def colCuts : List Nat := [5854, 5877, 5884, 5906, 5922, 5927, 5946, 5964, 5966, 5976, 7457, 7591]

abbrev reserveL : Label := ProverAsm.Statement.RawVec.coreReserveSym
abbrev growL : Label := ProverAsm.Contract.Bus.BalanceCallees.columnClaimGrowOneLabel
abbrev basesL : Label := ".Lanon.fa7bb112913a791c48da4d7d7df50f96.222"

/-- Table `t`'s data and its vtable, with the function that gives its number of columns. -/
def tabData : Nat → Sym
  | 0 => .label ".Lanon.fa7bb112913a791c48da4d7d7df50f96.255"
  | 1 => .label ".Lanon.d74135bdccc798679365a46b1d65ca28.126"
  | _ => .lit 1
def tabVt : Nat → ProverAsm.Statement.Build.X64.TableVtable
  | 0 => ProverAsm.Statement.Build.X64.arithVtable
  | 1 => ProverAsm.Statement.Build.X64.arithVtable
  | 2 => ProverAsm.Statement.Build.X64.setVtable
  | 3 => ProverAsm.Statement.Build.X64.derefVtable
  | 4 => ProverAsm.Statement.Build.X64.jumpVtable
  | _ => ProverAsm.Statement.Build.X64.keccakVtable

/-! ## Room for the claims -/

abbrev roomW : List Write := [fw 240 (.var 20), fw 248 (.var 21), fw 256 (.var 22), fw 80 (.var 23), fw 120 (.lit 6)]
abbrev roomL : List (Nat × Nat) := [(80, 88), (120, 128), (240, 264)]
/-- At most 203 places are free. -/
abbrev few203 : SBool := .or (.cmp .ult .W64 (.bin .sub .W64 (.var 20) (.var 22)) (.lit 203)) (isE (.bin .sub .W64 (.var 20) (.var 22)) (.lit 203))
abbrev cRoom204 : Cut2 := tm 5841 7446 [] [fw 320 (.var 20), fw 328 (.var 21), fw 336 (.var 22), fw 824 (.var 23), fw 832 (.lit 6)] (al := [240, 320])
abbrev eRoom204 : List Exp := [into reserveL 7446 [(few203, true)] [(.rdi, fp 240), (.rsi, .var 22), (.rdx, .lit 204), (.rcx, .lit 8), (.r8, .lit 56)] roomW roomL, here 5854 [(few203, false)] [] roomW roomL]
abbrev cRoomR : Cut2 := tm 7446 0 [] []
abbrev eRoomR : List Exp := [here 5854 [] [] [] []]

/-! ## The six tables -/

/-- The six tables' pointers. -/
abbrev tabsW (i : Nat) : List Write := match i with
  | 0 => []
  | i + 1 => tabsW i ++ [fw (480 + 16 * i) (tabData i), fw (488 + 16 * i) (.label (tabVt i).vtable)]
abbrev cTabs : Cut2 := tm 5854 0 [] []
abbrev eTabs : List Exp := [here 5884 [] [(.rax, .lit 0), (.rcx, .lit 0)] (tabsW 6) [(480, 576)]]
/-- Table `t`'s number of columns. -/
abbrev cNum (t : Nat) : Cut2 := tm 5884 5890 [(.rax, .lit t), (.rcx, .lit (16 * t))] [fw (480 + 16 * t) (tabData t), fw (488 + 16 * t) (.label (tabVt t).vtable), ⟨1, 24, 8, .label (tabVt t).nCommitted⟩] [(18, 32)] [1] [((tabVt t).vtable, 1)]
abbrev eNum (t : Nat) : List Exp := [into (tabVt t).nCommitted 5890 [] [] [fw 104 (.lit (16 * t)), fw 160 (.lit t)] [(104, 112), (160, 168)]]
/-- Table `t`'s claim. -/
abbrev tabAt (t : Nat) : Sym := if t = 0 then .var 21 else ad (.var 21) (.lit (48 * t))
/-- The first column. -/
abbrev cFirstCol (t : Nat) : Cut2 := tm 5890 0 [(.rax, .var 20)] [fw 160 (.lit t), fw 120 (.lit 6), fw 80 (.var 21), ⟨1, 8 * t, 8, .var 22⟩] [(18, 48)] [1] [(basesL, 1)]
abbrev eFirstCol (t : Nat) : List Exp := [here 5877 [(isZ (.var 20), true)] [] [] [(112, 120)],
  here 5927 [(isZ (.var 20), false)] [(.r12, .var 20), (.r15, tabAt t), (.rbx, .var 22), (.r14, .lit 0), (.rbp, .lit 0)] [fw 112 (.var 22)] [(112, 120)]]
/-- The next table. -/
abbrev cNextTab (t : Nat) : Cut2 := tm 5877 0 [] [fw 104 (.lit (16 * t)), fw 160 (.lit t)]
abbrev eNextTab (t : Nat) : List Exp := [here (if t = 5 then 5976 else 5884) [] [(.rax, .lit (t + 1)), (.rcx, .lit (16 * (t + 1)))] [] []]

/-! ## A column -/

/-- The loop's registers, but for the table's claim. -/
abbrev cR : List (Reg64 × Sym) := [(.r12, .var 20), (.rbx, .var 21), (.rbp, .var 22), (.r14, .var 23)]
/-- The column's claim is one of the Keccak reduction's. -/
abbrev virtC : SBool := .cmp .ult .W64 (ad (.lit 18446744073709551500) (ad (.var 21) (.var 22))) (.lit 63)
/-- The column has a value. -/
abbrev valC : SBool := .cmp .ult .W64 (.var 22) (.var 26)
/-- At the head: the table's claim in region 1. -/
abbrev cColHead : Cut2 := tm 5927 5944 (cR ++ [(.r15, .ptr 1 0)]) [⟨1, 8, 8, .var 24⟩, ⟨1, 16, 8, .var 25⟩, ⟨1, 40, 8, .var 26⟩, ⟨2, 0, 8, .label "malloc"⟩] [(18, 48), (19, 8)] [1, 2] [(gotLabel "malloc", 2)]
abbrev eColHead : List Exp := [here 5922 [(virtC, true)] (cR ++ [(.r15, .ptr 1 0)]) [] [], here 7457 [(.not valC, true)] [] [] [(144, 152), (192, 200)], here 5964 [(isZ (.var 25), true), (.not valC, false), (virtC, false)] (cR ++ [(.r15, .ptr 1 0)]) [fw 192 (.var 25), fw 144 (.lit 8)] [(144, 152), (192, 200)],
  into "malloc" 5944 [(isZ (.var 25), false), (virtC, false)] [(.r15, .var 20), (.rbx, .ptr 1 0), (.rbp, .var 22), (.r14, .var 23), (.r13, .var 24), (.r12, by24 (.var 25)), (.rdi, by24 (.var 25))] [fw 192 (.var 25)] [(192, 200)]]
/-- In the copy of the point: R15 is the number of columns, RBX the table's claim. -/
abbrev kR : List (Reg64 × Sym) := [(.r15, .var 20), (.rbx, .var 21), (.rbp, .var 22), (.r14, .var 23)]
abbrev cPtBuf : Cut2 := tm 5944 5994 (kR ++ [(.rax, .var 18), (.r13, .var 24), (.r12, .var 25)]) []
abbrev ePtBuf : List Exp := [into handleL 5994 [(isZ (.var 18), true)] [(.rdi, .lit 8)] [] [], here 5946 [(isZ (.var 18), false)] (kR ++ [(.rax, .var 18), (.r13, .var 24), (.r12, .var 25)]) [] []]
abbrev cPtCopy : Cut2 := tm 5946 5951 (kR ++ [(.rax, .var 18), (.r13, .var 24), (.r12, .var 25)]) [⟨1, 0, 8, .label "memcpy"⟩] [(19, 8)] [1] [(gotLabel "memcpy", 1)]
abbrev ePtCopy : List Exp := [into "memcpy" 5951 [] (kR ++ [(.rdi, .var 18), (.rsi, .var 24), (.rdx, .var 25)]) [fw 144 (.var 18)] [(144, 152)]]
abbrev cCopied : Cut2 := tm 5951 0 [(.r15, .var 20), (.rbx, .ptr 1 0), (.rbp, .var 22), (.r14, .var 23)] [fw 112 (.var 21), ⟨1, 40, 8, .var 26⟩] [(18, 48)] [1]
abbrev eCopied : List Exp := [here 5964 [(valC, true)] (cR ++ [(.r15, .ptr 1 0)]) [] [], here 7457 [(valC, false)] [] [] []]
/-- The values' address. -/
abbrev cVals : Cut2 := tm 5964 0 (cR ++ [(.r15, .ptr 1 0)]) [⟨1, 32, 8, .var 26⟩] [(18, 48)] [1]
abbrev eVals : List Exp := [here 5966 [] (cR ++ [(.rax, .var 26), (.r15, .ptr 1 0)]) [] []]
/-- The value, in region 1. -/
abbrev cValue : Cut2 := tm 5966 5975 (cR ++ [(.rax, .var 26), (.r15, .var 27)]) ([fw 256 (.var 24), fw 240 (.var 25)] ++ rws 1 0 30 3) [(18, 24)] [1] [] [] [1344] [(ad (.var 26) (.var 23), 1, 0)]
abbrev eValue : List Exp := [here 5906 [(.not (isE (.var 24) (.var 25)), true)] (cR ++ [(.r15, .var 27), (.r13, .var 24)]) (fws 1344 30 3) [(1344, 1368)], into growL 5975 [(.not (isE (.var 24) (.var 25)), false)] [] [] [(1344, 1368)]]
/-- The claim is written in region 1. -/
abbrev cWrite : Cut2 := tm 5906 0 (cR ++ [(.r15, .var 24), (.r13, .var 25)]) ([fw 248 (.var 26), fw 192 (.var 27), fw 144 (.var 28)] ++ fws 1344 30 3) [(18, 56)] [] [] [] [1344] [(ad (.var 26) (ml (.var 25) 56), 1, 0)]
abbrev eWrite : List Exp := [here 5922 [] (cR ++ [(.r15, .var 24)]) ([fw 256 (ad (.var 25) (.lit 1)), ⟨1, 0, 8, .var 27⟩, ⟨1, 8, 8, .var 28⟩, ⟨1, 16, 8, .var 27⟩, ⟨1, 24, 8, ad (.var 21) (.var 22)⟩] ++ rws 1 32 30 3) [(256, 264)] [] [(1, 0, 56)]]
/-- The next column. -/
abbrev cNextCol : Cut2 := tm 5922 0 (cR ++ [(.r15, .var 24)]) []
abbrev lastC : SBool := isE (.var 20) (ad (.var 22) (.lit 1))
abbrev eNextCol : List Exp := [here 5877 [(lastC, true)] [] [] [], here 5927 [(lastC, false)] [(.r12, .var 20), (.rbx, .var 21), (.rbp, ad (.var 22) (.lit 1)), (.r14, ad (.lit 24) (.var 23)), (.r15, .var 24)] [] []]

end

end ProverX64V3Clmul.Shim.ProveJoin.LateClaims

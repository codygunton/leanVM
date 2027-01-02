module

public import ProverX64V3Clmul.KeccakGkr.ProveLayer.Rows.EndDef
public import ProverX64V3Clmul.KeccakGkr.ProveLayer.GroupOrder
public import ProverX64V3Clmul.KeccakGkr.ProveLayer.ToRound.Cev
public meta import ProverX64V3Clmul.KeccakGkr.ProveLayer.Rows.EndDef
public meta import ProverX64V3Clmul.KeccakGkr.ProveLayer.GroupOrder
public meta import ProverX64V3Clmul.KeccakGkr.ProveLayer.ToRound.Cev
public meta import ProverX64V3Clmul.KeccakGkr.ProveLayer.ToRound.NewDef
public meta import Bridge.ProverX64V3Clmul.Code.KeccakGkr.ProverProveLayer
import ProverAsm.Heavy

/-!
# The next claim's weights and the return, their walks (x86-64)

- `9592`: a position of `chi_weights` in three walks, as it adds to three entries of one block: the entry `j` (to `9626`), `along j 1` (to `9685`), `along j 2` (to `9592` or `9728`). The indices are the code's terms of RDI;
- `9736`: a lane of the linear layer's first part, `64` entries copied to the frame; `9776`: a position of the column sums; `9802`: a position of the next claim's weights. In these the counters are numbers, so each turn is a walk of its own;
- `9845`: the result, the releases, the saved registers.
-/

namespace ProverX64V3Clmul.KeccakGkr.ProveLayer.Rows.Finish

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.KeccakGkr.ProverProveLayer
open ProverX64V3Clmul.KeccakGkr.RowsSums
open ProverX64V3Clmul.Runtime (wroteAt)
open LeanVM.Parameters (keccakPi keccakRho)
open _root_.ProverX64V3Clmul.KeccakGkr.ProveLayer.Round
open ToRound

set_option Elab.async false

@[expose] public section

abbrev xw (a b : Sym) : Sym := .bin .xor .W64 a b

/-! ## The batch weights -/

/-- The registers of the value, of `β` and of `β²`. -/
def chR : List RegMm := [.mm0, .mm1, .mm2, .mm13, .mm14, .mm15]

/-- The register's two low words are its own. -/
def ownV (S : SState) (r : RegMm) : Bool := laneIs S r 0 (· = .vreg r 0) && laneIs S r 1 (· = .vreg r 1)

def rgS (S : SState) (r : Reg64) : Sym := (S.reg r).getD (.lit 0)

/-- The element at the start of region `r` passes the check. -/
def elIs (S : SState) (r : Nat) (at_ : List (Sym × List Nat)) (its : List It) : Bool := (List.range 3).all fun t ↦ match findWrite r (8 * t) S.mem with
  | some (v, _) => wroteAt r (8 * t) 8 v S.mem && isLimb at_ its t v
  | none => false

/-- The entry `j`: region `1` the weights' entry, `2` the equality weight. -/
def chS : SState := sS [] [24] [24] [] [(sA (.reg .rbx) (.reg .rax), 1, 16), (sA (fL 32) (.reg .rax), 2, 16)] chR [] [] []

/-- The entry `along j 1`: region `2`; the number of the entry is in R12. -/
def cbS : SState := sS [.red] [24] [] [] [(sA (.reg .rbx) (s8 (s3 (.reg .r12))), 2, 0)] (.mm3 :: chR) [] [] []

/-- The entry `along j 2`: region `1`; its number is in R10. -/
def ccS : SState := sS [] [24] [] [] [(sA (.reg .rbx) (s8 (s3 (.reg .r10))), 1, 0)] (.mm3 :: .mm4 :: .mm5 :: chR) [litR .mm10] [] []

/-- `β`, the equality weight, the entry: the elements `0`, `1`, `2`. -/
def atB : List (Sym × List Nat) := [(.vreg .mm14 0, [0]), (.vreg .mm14 1, [1]), (.vreg .mm15 0, [2]), (.vreg .mm15 1, [0, 1]), (fL 160, [0, 2]), (fL 168, [1, 2]), (.vreg .mm3 0, [3]), (.vreg .mm3 1, [4]), (.reg .r14, [5])] ++ regL 2 2

/-- `β²`, the equality weight, the entry. -/
def atC : List (Sym × List Nat) := [(.vreg .mm0 0, [0]), (.vreg .mm0 1, [1]), (.vreg .mm1 0, [2]), (.vreg .mm1 1, [0, 1]), (.vreg .mm2 0, [0, 2]), (.vreg .mm2 1, [1, 2]), (.vreg .mm3 0, [3]), (.vreg .mm3 1, [4]), (.vreg .mm4 0, [5]),
  (.vreg .mm4 1, [3, 4]), (.vreg .mm5 0, [3, 5]), (.vreg .mm5 1, [4, 5])] ++ regL 2 1

end

public section

sym_walk kCa := run code jumpTargets [9626, 10643, 10646] 9592 chS
sym_walk kCb := run code jumpTargets [9685, 10650] 9626 cbS

end

@[expose] public section

/-- The place in the lane, the lane modulo `5`, five times the lane by `5`, `along j 1` and its lane, from `j` in RDI. -/
def ca9 : Sym := rgS kCa.S1 .r9
def ca10 : Sym := rgS kCa.S1 .r10
def ca11 : Sym := rgS kCa.S1 .r11
def ca12 : Sym := rgS kCa.S1 .r12
def cacx : Sym := rgS kCa.S1 .rcx
/-- `along j 2` and its lane, from those. -/
def cb10 : Sym := rgS kCb.S0 .r10
def cbcx : Sym := rgS kCb.S0 .rcx

def toCa1 : To where
  stop := .at 9626
  regs := same [.rax, .rbx, .rdi, .r13] ++ [(.r9, ca9), (.r10, ca10), (.r11, ca11), (.r12, ca12), (.r14, .load 2 16 8)]
  words := [(1, 0, xw (.load 2 0 8) (.load 1 0 8)), (1, 8, xw (.load 2 8 8) (.load 1 8 8)), (1, 16, xw (.load 1 16 8) (.load 2 16 8))]
  hp := [(1, [(0, 24)])]
  more S := chR.all (ownV S) && laneIs S .mm3 0 (· = .load 2 0 8) && laneIs S .mm3 1 (· = .load 2 8 8)
/-- The cold blocks of the two bounds' checks. -/
def toCaP : Bool → To
  | false => { stop := .at 10643, conds := [(.cmp .eq .W64 (fL 64) (.reg .rdi), true)] }
  | true => { stop := .at 10646, hp := [(1, [(0, 24)])], conds := [(.not (.cmp .ult .W64 cacx (.lit 25)), true)] }

def toCb1 : To where
  stop := .at 9685
  regs := same [.rax, .rbx, .rdi, .r13] ++ [(.r10, cb10)]
  hp := [(2, [(0, 24)])]
  more S := chR.all (ownV S) && elIs S 2 atB [.m [0] [1], .s [2]] && ownV S .mm3 && laneIs S .mm4 0 (· = .reg .r14) && laneIs S .mm4 1 (· = xw (.vreg .mm3 1) (.vreg .mm3 0)) && laneIs S .mm5 0 (· = xw (.reg .r14) (.vreg .mm3 0)) &&
    laneIs S .mm5 1 (· = xw (.reg .r14) (.vreg .mm3 1)) && laneIs S .mm10 0 (· = .lit ProverX64V3Clmul.Field.Powers.gSpillLo) && laneIs S .mm10 1 (· = .lit ProverX64V3Clmul.Field.Powers.gSpillHi)
def toCbP : To := { stop := .at 10650, hp := [(2, [(0, 24)])], conds := [(.and (.not (.cmp .ult .W64 cbcx (.lit 24))) (.not (.cmp .eq .W64 cbcx (.lit 24))), true)] }

def toCc (b : Bool) : To where
  stop := .at (if b then 9728 else 9592)
  regs := same [.rbx, .r13] ++ [(.rax, sA (.lit 24) (.reg .rax)), (.rdi, sA (.reg .rdi) (.lit 1))]
  hp := [(1, [(0, 24)])]
  conds := [(.not (.cmp .eq .W64 (sA (.reg .rdi) (.lit 1)) (.lit 1600)), !b)]
  more S := chR.all (ownV S) && elIs S 1 atC [.m [0] [1], .s [2]]

/-- The values of the loop's counter `j` in RDI. -/
def diOf (j : Nat) (r : Reg64) : Option (BitVec 64) := if r = .rdi then some (BitVec.ofNat 64 j) else none

/-- The values of the three numbers that the second walk takes from the first. -/
def xyOf (j : Nat) (r : Reg64) : Option (BitVec 64) := if r = .r9 then some (BitVec.ofNat 64 (j % 64)) else if r = .r10 then some (BitVec.ofNat 64 (j / 64 % 5)) else if r = .r11 then some (BitVec.ofNat 64 (5 * (j / 320))) else none

/-- The lane of `along j i`. -/
def laneA (j i : Nat) : Nat := (j / 64 % 5 + i) % 5 + 5 * (j / 320)

def idxOk (j : Nat) : Bool :=
  decide (cev (diOf j) (fun _ ↦ none) ca9 = some (BitVec.ofNat 64 (j % 64))) && decide (cev (diOf j) (fun _ ↦ none) ca10 = some (BitVec.ofNat 64 (j / 64 % 5))) && decide (cev (diOf j) (fun _ ↦ none) ca11 = some (BitVec.ofNat 64 (5 * (j / 320)))) &&
    decide (cev (diOf j) (fun _ ↦ none) ca12 = some (BitVec.ofNat 64 (LeanVM.Protocol.Verifier.keccakAlong j 1))) && decide (cev (diOf j) (fun _ ↦ none) cacx = some (BitVec.ofNat 64 (laneA j 1))) &&
    decide (cev (xyOf j) (fun _ ↦ none) cb10 = some (BitVec.ofNat 64 (LeanVM.Protocol.Verifier.keccakAlong j 2))) && decide (cev (xyOf j) (fun _ ↦ none) cbcx = some (BitVec.ofNat 64 (laneA j 2)))

/-! ## The linear layer -/

abbrev piL : Label := ".Lanon.1c3fde9392cb6b7d548c96c127253740.37"
abbrev rhoL : Label := ".Lanon.1c3fde9392cb6b7d548c96c127253740.38"

/-- At `memset` of the frame's `1600` entries, the value's low words in the frame. -/
def toM1 : To where
  stop := .call "memset" 9734
  rsp := 8
  regs := same [.rbx, .r13] ++ [(.rdi, .reg .r13), (.rsi, .lit 0), (.rdx, .lit 38400), (.r14, .lit 0)]
  words := [(0, 80, .vreg .mm13 0), (0, 88, .vreg .mm13 1)]
  fr := [(80, 96)]

/-- At the lanes' loop. -/
def toLh : To where
  stop := .at 9736
  regs := same [.rbx, .r13, .r14] ++ [(.rax, .label piL), (.rcx, .label rhoL)]

/-- The entry of the batch weights that lane `L` of the linear layer's first part has at `z`. -/
def srcL (L z : Nat) : Nat := 64 * keccakPi L + (z + keccakRho.getD L 0) % 64

/-- **Lane `L`.** Regions: `1` π, `2` ρ, `3` the batch weights. -/
def lnS (L : Nat) : SState := sS [.tbl piL 200, .tbl rhoL 100] [] [38400] [(.rax, .ptr 1 0), (.rcx, .ptr 2 0), (.rbx, .ptr 3 0), (.r14, .lit L), (.r13, .ptr 0 (.ofNat (11472 + 1536 * L)))] [] [] []
  [⟨1, 8 * L, 8, .lit (keccakPi L)⟩, ⟨2, 4 * L, 4, .lit (keccakRho.getD L 0)⟩] []
def toLn (L : Nat) : To where
  stop := .at (if L = 24 then 9769 else 9736)
  regs := [(.rax, .ptr 1 0), (.rcx, .ptr 2 0), (.rbx, .ptr 3 0), (.r14, .lit (L + 1)), (.r13, .ptr 0 (.ofNat (11472 + 1536 * (L + 1))))]
  words := (List.range 64).flatMap fun z ↦ (List.range 3).map fun t ↦ (0, 11472 + 1536 * L + 24 * z + 8 * t, .load 3 (24 * srcL L z + 8 * t) 8)
  fr := [(11472 + 1536 * L, 11472 + 1536 * L + 1536)]

/-- At `memset` of the column sums. -/
def toM2 : To where
  stop := .call "memset" 9774
  rsp := 8
  regs := same [.rbx] ++ [(.rdi, .ptr 0 49872), (.rsi, .lit 0), (.rdx, .lit 7680), (.r12, .lit 0)]

def toSh : To where
  stop := .at 9776
  regs := same [.rbx, .r12] ++ [(.rax, .lit 16), (.rsi, .lit 14757395258967641293)]

/-- The column sum that position `n` is in. -/
def colN (n : Nat) : Nat := 64 * (n / 64 % 5) + n % 64

/-- **Position `n` of the column sums.** -/
def csS (n : Nat) : SState := sS [] [] [] [(.r12, .lit n), (.rax, .lit (16 + 24 * n)), (.rsi, .lit 14757395258967641293)] [] [] [] [] []
def toCs (n : Nat) : To where
  stop := .at (if n = 1599 then 9792 else 9776)
  regs := same [.rbx] ++ [(.r12, .lit (n + 1)), (.rax, .lit (16 + 24 * (n + 1))), (.rsi, .lit 14757395258967641293)]
  words := (List.range 3).map fun t ↦ (0, 49872 + 24 * colN n + 8 * t, xw (.load 0 (49872 + 24 * colN n + 8 * t) 8) (.load 0 (11472 + 24 * n + 8 * t) 8))
  fr := [(49872 + 24 * colN n, 49872 + 24 * colN n + 24)]

/-- At the last `malloc`. -/
def toMl : To where
  stop := .call "malloc" 9794
  rsp := 8
  regs := same [.rbx] ++ [(.rdi, .lit 38400)]

def toTh : To where
  stop := .at 9802
  regs := same [.rbx] ++ [(.r14, fL 8), (.r12, .reg .rax), (.rax, .lit 16), (.rcx, .lit 6144), (.rdi, .lit 0)]
  conds := [(raxZ, false)]
  more S := laneIs S .mm1 0 (· = fL 64) && laneIs S .mm1 1 (· = fL 72)

/-- The column sums that position `n` of the next claim's weights adds. -/
def c1N (n : Nat) : Nat := 64 * ((n / 64 % 5 + 1) % 5) + n % 64
def c2N (n : Nat) : Nat := 64 * ((n / 64 % 5 + 4) % 5) + (n % 64 + 1) % 64

/-- **Position `n` of the next claim's weights**, region `1`. -/
def ltS (n : Nat) : SState := sS [] [38400] [] [(.r12, .ptr 1 0), (.rax, .lit (16 + 24 * n)), (.rdi, .lit n), (.rcx, .lit 6144)] [] [.mm1] [] [] []
def toLt (n : Nat) : To where
  stop := .at (if n = 1599 then 9845 else 9802)
  regs := same [.rbx, .r14] ++ [(.r12, .ptr 1 0), (.rax, .lit (16 + 24 * (n + 1))), (.rdi, .lit (n + 1)), (.rcx, .lit 6144)]
  words := (List.range 3).map fun t ↦ (1, 24 * n + 8 * t, xw (xw (.load 0 (49872 + 24 * c1N n + 8 * t) 8) (.load 0 (11472 + 24 * n + 8 * t) 8)) (.load 0 (49872 + 24 * c2N n + 8 * t) 8))
  hp := [(1, [(24 * n, 24 * n + 24)])]
  more S := ownV S .mm1

/-! ## The return -/

/-- At `memcpy` of the instance weights to the result, region `2`; the value is there. -/
def toCpy : To where
  stop := .call "memcpy" 9853
  rsp := 8
  regs := same [.rbx, .r12, .r14] ++ [(.rdi, sA (fL 1968) (.lit 72)), (.rsi, .ptr 0 5328), (.rdx, .lit 384), (.r15, fL 1968)]
  words := [(2, 48, .vreg .mm1 0), (2, 56, .vreg .mm1 1), (2, 64, fL 192)]
  hp := [(2, [(48, 72)])]

/-- At the first release, the result whole. -/
def toFa : To where
  stop := .call "free" 9864
  rsp := 8
  regs := same [.rbx, .r12, .r14] ++ [(.rdi, .reg .rbx)]
  words := [(2, 0, fL 96), (2, 8, fL 480), (2, 16, fL 704), (2, 24, .lit 1600), (2, 32, .reg .r12), (2, 40, .lit 1600)]
  hp := [(2, [(0, 48)])]

/-- **The releases after the first**: the directive, the one after the call, the address' word of the frame, and the capacity's word with its value, if the code tests it. -/
def frees : List (Nat × Nat × Nat × Option (Nat × Nat)) := [(9864, 9868, 32, some (2432, 2048)), (9868, 9874, 608, some (1312, 11)), (9874, 9879, 1256, some (1248, 1)), (9879, 9882, 464, none), (9882, 9886, 688, some (680, 2)),
  (9886, 9891, 1144, some (1136, 72)), (9891, 9896, 1168, some (1160, 14400)), (9896, 9901, 1192, some (1184, 4800)), (9901, 9906, 832, some (312, 1)), (9906, 9909, 344, none), (9909, 9913, 1560, some (1552, 24)),
  (9913, 9918, 1584, some (1576, 24)), (9918, 9921, 0, none), (9921, 9923, 600, none), (9923, 9927, 1096, some (1088, 2))]

/-- Before a release: `free`'s address in RBX from the third on. -/
def frS (i : Nat) (o : Option (Nat × Nat)) : SState := sS [.got "free"] [] [] (if 9868 < i then [(.rbx, .label "free")] else []) [] [] [] (match o with | some (g, n) => [⟨0, g + 16, 8, .lit n⟩] | none => []) []
/-- At a release. The one before `9921` takes its address from R14. -/
def toFr (i j o : Nat) : To where
  stop := .call "free" j
  rsp := 8
  regs := same [.r14] ++ [(.rdi, if o = 0 then .reg .r14 else fL o)] ++ if 9864 < i then [(.rbx, .label "free")] else []

end

public section

theorem caRun1 : ∃ lv, run code jumpTargets [9626, 10643, 10646] 9592 chS = some lv ∧ lv.all (fun lf ↦ [toCa1, toCaP false, toCaP true].any (·.ok lf)) = true := ranOk_get (by heavy_decide)
theorem cbRun1 : ∃ lv, run code jumpTargets [9685, 10650] 9626 cbS = some lv ∧ lv.all (fun lf ↦ [toCb1, toCbP].any (·.ok lf)) = true := ranOk_get (by heavy_decide)
theorem ccRun1 : ∃ lv, run code jumpTargets [9592, 9728] 9685 ccS = some lv ∧ lv.all (fun lf ↦ [toCc false, toCc true].any (·.ok lf)) = true := ranOk_get (by heavy_decide)
theorem idx_ok : ((List.range 1600).all idxOk) = true := by heavy_decide
theorem m1Run : ∃ lv, run code jumpTargets [] 9728 (sS [.got "memset"] [] [] [] [] [.mm13] [] [] []) = some lv ∧ lv.all (fun lf ↦ [toM1].any (·.ok lf)) = true := ranOk_get (by heavy_decide)
theorem lhRun : ∃ lv, run code jumpTargets [9736] 9734 (sS [] [] [] [] [] [] [] [] []) = some lv ∧ lv.all (fun lf ↦ [toLh].any (·.ok lf)) = true := ranOk_get (by heavy_decide)
theorem lnRun : ((List.range 25).all fun L ↦ ranOk code jumpTargets [9736, 9769, 10657] 9736 (lnS L) fun lf ↦ [toLn L].any (·.ok lf)) = true := by heavy_decide
theorem m2Run : ∃ lv, run code jumpTargets [] 9769 (sS [.got "memset"] [] [] [] [] [] [] [] []) = some lv ∧ lv.all (fun lf ↦ [toM2].any (·.ok lf)) = true := ranOk_get (by heavy_decide)
theorem shRun : ∃ lv, run code jumpTargets [9776] 9774 (sS [] [] [] [] [] [] [] [] []) = some lv ∧ lv.all (fun lf ↦ [toSh].any (·.ok lf)) = true := ranOk_get (by heavy_decide)
theorem csRun : ((List.range 1600).all fun n ↦ ranOk code jumpTargets [9776, 9792] 9776 (csS n) fun lf ↦ [toCs n].any (·.ok lf)) = true := by heavy_decide
theorem mlRun : ∃ lv, run code jumpTargets [] 9792 (sS [.got "malloc"] [] [] [] [] [] [] [] []) = some lv ∧ lv.all (fun lf ↦ [toMl].any (·.ok lf)) = true := ranOk_get (by heavy_decide)
theorem thRun : ∃ lv, run code jumpTargets [9802, 10738] 9794 (sS [] [] [] [] [] [] [] [] []) = some lv ∧ lv.all (fun lf ↦ [toTh, toNull 10738].any (·.ok lf)) = true := ranOk_get (by heavy_decide)
theorem th0Run : ∃ lv, run code jumpTargets [] 10738 (sS [] [] [] [] [] [] [] [] []) = some lv ∧ lv.all (fun lf ↦ [toRef 10742 []].any (·.ok lf)) = true := ranOk_get (by heavy_decide)
theorem ltRun : ((List.range 1600).all fun n ↦ ranOk code jumpTargets [9802, 9845] 9802 (ltS n) fun lf ↦ [toLt n].any (·.ok lf)) = true := by heavy_decide
theorem cpyRun : ∃ lv, run code jumpTargets [] 9845 (sS [.got "memcpy"] [456] [] [] [(fL 1968, 2, 0)] [.mm1] [] [] []) = some lv ∧ lv.all (fun lf ↦ [toCpy].any (·.ok lf)) = true := ranOk_get (by heavy_decide)
theorem faRun : ∃ lv, run code jumpTargets [] 9853 (sS [.got "free"] [456] [] [(.r15, .ptr 2 0)] [] [] [] [] []) = some lv ∧ lv.all (fun lf ↦ [toFa].any (·.ok lf)) = true := ranOk_get (by heavy_decide)
theorem frRun : (frees.all fun f ↦ ranOk code jumpTargets [] f.1 (frS f.1 f.2.2.2) fun lf ↦ [toFr f.1 f.2.1 f.2.2.1].any (·.ok lf)) = true := by heavy_decide

theorem call_9793 : (9793, some "malloc@GOTPCREL") ∈ ProverAsm.Runtime.callsIn Rows.layerCode 0 Rows.layerCode.length := by heavy_decide

end

end ProverX64V3Clmul.KeccakGkr.ProveLayer.Rows.Finish

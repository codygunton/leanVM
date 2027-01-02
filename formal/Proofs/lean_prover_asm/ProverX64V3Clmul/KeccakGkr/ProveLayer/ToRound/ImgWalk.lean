module

public import ProverX64V3Clmul.KeccakGkr.ProveLayer.ToRound.PacksWalk
public import ProverX64V3Clmul.KeccakGkr.ProveLayer.ToRound.Const
public import ProverX64V3Clmul.KeccakGkr.Layer.MuAt.Contract
public meta import ProverX64V3Clmul.KeccakGkr.ProveLayer.ToRound.PacksWalk
public meta import ProverX64V3Clmul.KeccakGkr.ProveLayer.ToRound.Const
public meta import ProverX64V3Clmul.KeccakGkr.Layer.MuAt.Contract
import ProverAsm.Heavy

/-!
# The images of `RowMaps` in `prove_layer`, the walks (x86-64)

From the return of `calloc` for the wide images (`3957`) to the reduced ones (`4054`). Image `16 q + i` is the embedding of bit `i` times pack `q`'s weight, four words, `256` images for each word; then `64` turns
reduce four of them at a time.

- `toPA`: the head of the packs' loop (`3976`); `sPB`, `toPB`: pack `q`'s `16` images; `toPC`: the call of `calloc` for the reduced images; `toPD`: the head of the reduction; `sPE`, `toPE`: all `64` turns.
-/

namespace ProverX64V3Clmul.KeccakGkr.ProveLayer.ToRound

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.KeccakGkr.ProverProveLayer
open ProverX64V3Clmul.KeccakGkr.Layer.FoldPass (reduceS)
open ProverX64V3Clmul.KeccakGkr.Layer.MuAt (rmfeLabel)
open LeanVM.Protocol.Verifier (rmfeEmbed)
open Round

set_option Elab.async false

@[expose] public section

open ProverAsm.Contract.Prove.EntryImage (proveAllLong0Part0 proveAllLong0Part1 proveAllLong0Part2 proveAllLong0Part3 proveAllLong0Part4) in
/-- `RMFE`'s bytes. -/
def rmBs : List UInt8 := proveAllLong0Part0 ++ proveAllLong0Part1 ++ proveAllLong0Part2 ++ proveAllLong0Part3 ++ proveAllLong0Part4

/-- At the head of the packs' loop, or at `.L978`. -/
def toPA : To where
  stop := .at 3976
  regs := [(.r15, .reg .rax), (.rax, sA (.lit 6144) (.reg .rax)), (.rcx, .lit 0), (.r9, .lit 2), (.rdx, .label rmfeLabel), (.r14, fL 8)]
  words := [(0, 304, sA (fL 640) (fL 640)), (0, 864, sA (fL 1040) (s8 (fL 816)))]
  fr := [(304, 312), (864, 872)]
  conds := [(raxZ, false)]

/-- At `.L978`, the answer known. -/
def toPn : To := { stop := .at 10592 }

/-- The first byte of word `k` of image `n`. -/
abbrev imO (k n : Nat) : Nat := 2048 * k + 8 * n

/-- Word `k` of image `16 q + i` as a term. -/
def imS (q i k : Nat) : Sym :=
  let e : Sym := .lit (rmfeEmbed.getD i 0)
  let f (k : Nat) : Sym := fL (1984 + 8 * (16 * k + q))
  .bin .xor .W64 (if k < 3 then .bin .clmul .W64 e (f k) else .lit 0) (if 0 < k then .bin .clmulhi .W64 e (f (k - 1)) else .lit 0)

/-- **Pack `q`.** Region `1` is `RMFE`, region `2` the images, zero so far in this pack's. -/
def sPB (q : Nat) : SState := sS [.tbl rmfeLabel 2116] [8192] [] [(.rcx, .lit q), (.rax, .ptr 2 (6144 + 128 * q)), (.rdx, .ptr 1 0), (.r15, .ptr 2 0), (.r9, .lit 2)] [] [] []
  (ctW1 1 4 rmBs 2048 16 ++ (List.range 64).map fun n ↦ ⟨2, imO (n / 16) (16 * q + n % 16), 8, .lit 0⟩) []

/-- Whether word `o` of region `r` is the sum `v`. -/
def sumAt (S : SState) (r o : Nat) (v : Sym) : Bool := match findWrite r o S.mem with
  | some (u, _) => ProverX64V3Clmul.Runtime.wroteAt r o 8 u S.mem && Layer.RoundAdd.XorForm.check v u
  | none => false

def toPB (q : Nat) : To where
  stop := .at (if q = 15 then 4008 else 3976)
  regs := [(.rcx, .lit (q + 1)), (.rax, .ptr 2 (6144 + 128 * (q + 1))), (.rdx, .ptr 1 0), (.r15, .ptr 2 0), (.r9, .lit 2), (.r14, .reg .r14)]
  hp := [(2, (List.range 4).map fun k ↦ (imO k (16 * q), imO k (16 * q + 16)))]
  more S := (List.range 64).all fun n ↦ sumAt S 2 (imO (n / 16) (16 * q + n % 16)) (imS q (n % 16) (n / 16))

/-- At the call of `calloc` for the reduced images. -/
def toPC : To where
  stop := .call "calloc" 4012
  rsp := 8
  regs := [(.rdi, .lit 6144), (.rsi, .lit 1)] ++ same [.r14, .r15]
  words := [(0, 472, .reg .r9)]
  fr := [(472, 480)]

/-- The constants of the reduction, in four lanes each. -/
def rdV : List (RegMm × List Sym) := [lnR .mm0 (List.replicate 4 (fL 1640)), lnR .mm1 (List.replicate 4 (fL 1616)), lnR .mm2 (List.replicate 4 (fL 1608)), lnR .mm3 (List.replicate 4 (fL 1600))]

def rdM (S : SState) : Bool := (List.range 4).all fun j ↦ laneIs S .mm0 j (· = fL 1640) && laneIs S .mm1 j (· = fL 1616) && laneIs S .mm2 j (· = fL 1608) && laneIs S .mm3 j (· = fL 1600)

/-- At the head of the reduction, or at `.L979`. -/
def toPD : To where
  stop := .at 4021
  regs := [(.rcx, .lit 4096), (.r8, .ptr 0 11472)] ++ same [.rax, .r14, .r15]
  conds := [(raxZ, false)]
  more := rdM

/-- **All turns of the reduction.** Region `1` is the reduced images, `2` the wide ones. -/
def sPE : SState := sS [] [6144] [8192] [(.rcx, .lit 4096), (.rax, .ptr 1 0), (.r15, .ptr 2 0)] [] [] rdV [] []

/-- Word `k` of the reduced image `n`. -/
def rdS (n k : Nat) : Sym := reduceS (fL 1640) (fun t ↦ fL (1600 + 8 * t)) (fun t ↦ .load 2 (imO t n) 8) k

def toPE : To where
  stop := .at 4054
  regs := [(.rax, .ptr 1 0), (.r15, .ptr 2 0)] ++ same [.r8, .r14]
  hp := [(1, [(0, 6144)])]
  more S := (List.range 256).all fun n ↦ (List.range 3).all fun k ↦ sumAt S 1 (imO k n) (rdS n k)

end

public section

theorem paRun : ∃ lv, run code jumpTargets [3976, 10592] 3957 (sS [] [] [] [] [] [] [] [⟨0, 800, 8, .lit 1⟩] []) = some lv ∧ lv.all (fun lf ↦ [toPA, toNull 10592].any (·.ok lf)) = true := ranOk_get (by heavy_decide)
theorem panRun : ∃ lv, run code jumpTargets [3976, 10592] 3957 (sS [] [] [] [(.rax, .lit 0)] [] [] [] [] []) = some lv ∧ lv.all (fun lf ↦ [toPn].any (·.ok lf)) = true := ranOk_get (by heavy_decide)
theorem pa0Run : ∃ lv, run code jumpTargets [] 10592 (sS [] [] [] [] [] [] [] [] []) = some lv ∧ lv.all (fun lf ↦ [toRef 10598 []].any (·.ok lf)) = true := ranOk_get (by heavy_decide)
/-- The walk of each pack. -/
theorem pbAll : ((List.range 16).all fun q ↦ ranOk code jumpTargets [3976, 4008] 3976 (sPB q) fun lf ↦ [toPB q].any (·.ok lf)) = true := by heavy_decide

theorem pbRun {q : Nat} (hq : q < 16) : ∃ lv, run code jumpTargets [3976, 4008] 3976 (sPB q) = some lv ∧ lv.all (fun lf ↦ [toPB q].any (·.ok lf)) = true :=
  ranOk_get (List.all_eq_true.mp pbAll q (List.mem_range.mpr hq))

theorem rm_mem : (rmfeLabel, rmBs) ∈ ProverAsm.Contract.Prove.EntryImage.proveImageAll.tables := by heavy_decide

theorem rm_len : rmBs.length = 2116 := by decide +kernel

theorem pcRun : ∃ lv, run code jumpTargets [] 4008 (sS [.got "calloc"] [] [] [] [] [] [] [] []) = some lv ∧ lv.all (fun lf ↦ [toPC].any (·.ok lf)) = true := ranOk_get (by heavy_decide)
theorem pdRun : ∃ lv, run code jumpTargets [4021, 10599] 4012 (sS [] [] [] [] [] [] [] [] []) = some lv ∧ lv.all (fun lf ↦ [toPD, toNull 10599].any (·.ok lf)) = true := ranOk_get (by heavy_decide)
theorem pd0Run : ∃ lv, run code jumpTargets [] 10599 (sS [] [] [] [] [] [] [] [] []) = some lv ∧ lv.all (fun lf ↦ [toRef 10603 []].any (·.ok lf)) = true := ranOk_get (by heavy_decide)
theorem peRun : ∃ lv, run code jumpTargets [4054] 4021 sPE = some lv ∧ lv.all (fun lf ↦ [toPE].any (·.ok lf)) = true := ranOk_get (by heavy_decide)

theorem call_4011 : (4011, some "calloc@GOTPCREL") ∈ ProverAsm.Runtime.callsIn ProverX64V3Clmul.KeccakGkr.Rows.layerCode 0 ProverX64V3Clmul.KeccakGkr.Rows.layerCode.length := by heavy_decide

end

end ProverX64V3Clmul.KeccakGkr.ProveLayer.ToRound

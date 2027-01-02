module

public import ProverX64V3Clmul.KeccakGkr.ProveLayer.ToSkip.TurnWalks
public import ProverAsm.Bus.X64.LeafFill.Red
public meta import ProverX64V3Clmul.KeccakGkr.ProveLayer.ToSkip.TurnWalks
public meta import ProverAsm.Bus.X64.LeafFill.Red
public meta import ProverX64V3Clmul.KeccakGkr.ProveLayer.ToSkip.FieldWalks
public meta import ProverX64V3Clmul.KeccakGkr.ProveLayer.ToSkip.Basis
public meta import ProverX64V3Clmul.KeccakGkr.ProveLayer.ToSkip.Powers
public meta import Bridge.ProverX64V3Clmul.Code.KeccakGkr.ProverProveLayer
import ProverAsm.Heavy

/-!
# The walks of a skip round's fold (x86-64)

From `bind`'s return (`3195`) to the next round's head (`2975`) or the rounds' end (`3418`), in round `i < 4`:

- the allocation of the next sums (`okfa`), the challenge `c` and `c ^ 2 + c` in registers (`okfc`);
- a turn of the loop at `3307` with `n` turns to go (`okfu`): one sum of the next ones, whose words are `fuW`;
- the old sums and the table of `eq` go back (`okfg`, `okfe`), and the round's end (`okff`).
-/

namespace ProverX64V3Clmul.KeccakGkr.ProveLayer.ToSkip

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime hiding Disp eq_add_of_inRange line_pos
open ProverAsm.FieldE (F192)
open ProverAsm.Statement.TranscriptTier (Region VecHdr InRegions psSize)
open ProverX64V3Clmul.KeccakGkr.ProverProveLayer
open ProverX64V3Clmul.KeccakGkr.RowsSums
open ProverAsm.Bus.X64
open ProverAsm.Bus.X64.LeafFill (maskN)
open Round (It)

set_option Elab.async false

@[expose] public section

/-- `libS` with the words `ws` and the registers `rs`. -/
def libW (f : Label) (rs : List (Reg64 × Sym)) (ws : List Write) : SState := vS [8] [1] ((.rsp, .ptr 0 16) :: rs) (⟨1, 0, 8, .label f⟩ :: ws) [] [(.label (f ++ "@GOTPCREL"), 1, 0)]

/-- To the allocation of round `i`'s next sums. -/
def toFa (i : Nat) : To where
  stop := .call "malloc" 3218
  rsp := 8
  regs := same [.rbx] ++ [(.rdi, .lit (24 * 3 ^ (3 - i))), (.r13, .lit (3 ^ (3 - i)))]
  words := [(0, 80, .reg .r15)]
  fr := [(80, 88)]

/-- The square of the sum of two words, as the code makes it. -/
def sqP (b c : Sym) : List Sym :=
  let hi := fun b : Sym ↦ Sym.bin .pdep .W64 (.bin .shr .W64 b (.lit 32)) (.lit maskN)
  let h := xS (hi b) (hi c)
  let v := xS (.bin .or .W64 (.bin .shr .W64 h (.lit 60)) (.bin .shr .W64 h (.lit 61))) h
  [.bin .shl .W64 v (.lit 4), .bin .mul .W64 v (.lit 8), .bin .add .W64 v v, .bin .pdep .W64 b (.lit maskN), .bin .pdep .W64 c (.lit maskN), v]
/-- Two words of each register are the sums of the given words. -/
def xors (vs : List (RegMm × List Sym × List Sym)) (S : SState) : Bool := vs.all fun p ↦ match S.vreg p.1 with
  | some [a, b] => (LeafFill.xl a).isPerm (p.2.1.flatMap LeafFill.xl) && (LeafFill.xl b).isPerm (p.2.2.flatMap LeafFill.xl)
  | _ => false
/-- The limbs of `c ^ 2 + c`. -/
def q0L : List Sym := [.var 100, LeafFill.sqS (.var 100)]
def q1L : List Sym := [.var 101, LeafFill.sqS (.var 102)]
def q2L : List Sym := .var 102 :: sqP (.var 101) (.var 102)
/-- The challenge has the variables `100`, `101`, `102`. -/
def fcS : SState := withB [frAl, alignFact 1 16] (withV [] (vS [16] [1] [(.rsp, .ptr 0 16)] [⟨1, 0, 8, .lit ProverAsm.Field.Lanes.tab0⟩, ⟨1, 8, 8, .lit ProverAsm.Field.Lanes.tab1⟩, ⟨0, 49872, 8, .var 100⟩, ⟨0, 49880, 8, .var 101⟩, ⟨0, 49888, 8, .var 102⟩] []
  [(.label ".LCPI228_3", 1, 0)]))
def toFc : To where
  stop := .at 3307
  regs := same [.rbx, .r13] ++ [(.rcx, .bin .add .W64 (.reg .rbx) (.lit 64)), (.rdx, .reg .r13), (.r15, .bin .add .W64 (.lit 16) (.reg .rax))]
  words := [(0, 848, .reg .rax)]
  fr := [(848, 856)]
  more := xors [(.mm0, [.var 100], [.var 101]), (.mm1, [.var 102], [.var 100, .var 101]), (.mm2, [.var 100, .var 102], [.var 101, .var 102]), (.mm3, q0L, q1L), (.mm4, q2L, q0L ++ q1L), (.mm5, q0L ++ q2L, q1L ++ q2L),
    (.mm15, [.lit ProverAsm.Field.Lanes.tab0], [.lit ProverAsm.Field.Lanes.tab1])]

/-- The registers of `c`, in the variables from `100`, of `c ^ 2 + c`, in those from `103`, and the reduction's table. -/
def fuV : List (RegMm × List Sym) := [(.mm0, [.var 100, .var 101]), (.mm1, [.var 102, xV 100 101]), (.mm2, [xV 100 102, xV 101 102]), (.mm3, [.var 103, .var 104]), (.mm4, [.var 105, xV 103 104]), (.mm5, [xV 103 105, xV 104 105]), (.mm15, tabS)]
/-- A turn with `n + 1` to go: three sums at region `1`, the next sum at region `2`. -/
def fuS (n : Nat) : SState := withB [] (withV fuV (vS [72, 24] [1] [(.rsp, .ptr 0 16), (.rcx, .ptr 1 64), (.r15, .ptr 2 16), (.rdx, .lit (n + 1))] ((List.range 9).map fun j ↦ ⟨1, 8 * j, 8, .var (106 + j)⟩)))

/-- To the release of the old sums. -/
def toFg : To where
  stop := .call "free" 3411
  rsp := 8
  regs := same [.r13] ++ [(.rdi, .reg .rbx), (.r12, .label "free"), (.r14, lS 848), (.r15, lS 80)]
/-- To the release of round `i`'s table of `eq`. -/
def feS (i : Nat) : SState := vS [] [] [(.rsp, .ptr 0 16), (.r12, .label "free")] [⟨0, 5328, 8, .lit (2 ^ (3 - i))⟩]
def toFe : To where
  stop := .call "free" 3417
  rsp := 8
  regs := same [.r14, .r15] ++ [(.rdi, lS 5336)]
  words := [(0, 328, .reg .r13)]
  fr := [(328, 336)]
/-- The end of round `i`. -/
def ffS (i : Nat) : SState := vS [] [] [(.rsp, .ptr 0 16), (.r15, .lit (i + 1))] []
def toFf (i : Nat) : To where
  stop := .at (if i = 3 then 3418 else 2975)
  regs := same [.r14] ++ [(.r15, .lit (i + 1)), (.rbx, .reg .r14), (.r13, lS 336), (.rdi, .ptr 0 5328)]

end

public section
sym_walk kfc := run Rows.layerCode jumpTargets [3307, 10479] 3218 fcS
sym_walk kfr := run Rows.layerCode jumpTargets [] 3218 rf51
sym_walk kfu := run Rows.layerCode jumpTargets [3307, 3405] 3307 (fuS 0)
sym_walk kfg := run Rows.layerCode jumpTargets [] 3405 (libS "free")

/-- Word `t` of the next sum, as the code makes it. -/
@[expose] def fuW (t : Nat) : Sym := ((kfu.S0.mem.find? fun w ↦ w.r = 2 ∧ w.off = 8 * t).map (·.v)).getD (.lit 0)
@[expose] def toFu (n : Nat) : To where
  stop := .at (if n = 0 then 3405 else 3307)
  regs := same [.rbx, .r13] ++ [(.rcx, .ptr 1 136), (.r15, .ptr 2 40), (.rdx, .lit n)]
  words := (List.range 3).map fun t ↦ (2, 8 * t, fuW t)
  hp := [(2, [(0, 24)])]
  more := nrm [] fuV

theorem okfa : ((List.range 4).all fun i ↦ walkOk [] 3195 (libW "malloc" [] [⟨0, 328, 8, .lit (3 ^ (4 - i))⟩]) [] [toFa i]) = true := by heavy_decide
theorem okfr : ∃ lv, run Rows.layerCode jumpTargets [] 3218 rf51 = some lv ∧ lv.all (fun lf ↦ deadLf [] lf || [toErr 10483 8].any (·.ok lf)) = true := ⟨_, kfr, by heavy_decide⟩
theorem okfc : ∃ lv, run Rows.layerCode jumpTargets [3307, 10479] 3218 fcS = some lv ∧ lv.all (fun lf ↦ deadLf nullD lf || [toFc].any (·.ok lf)) = true := ⟨_, kfc, by heavy_decide⟩
theorem fuW_ok : ((List.range 3).all fun t ↦ Round.isLimb (atV 5) [.s [2], .m [0] [2, 3], .m [1] [4]] t (fuW t)) = true := by heavy_decide
theorem okfu : ((List.range 27).all fun n ↦ walkOk [3307, 3405] 3307 (fuS n) [] [toFu n]) = true := by heavy_decide
theorem okfg : ∃ lv, run Rows.layerCode jumpTargets [] 3405 (libS "free") = some lv ∧ lv.all (fun lf ↦ deadLf [] lf || [toFg].any (·.ok lf)) = true := ⟨_, kfg, by heavy_decide⟩
theorem okfe : ((List.range 4).all fun i ↦ walkOk [] 3411 (feS i) [] [toFe]) = true := by heavy_decide
theorem okff : ((List.range 4).all fun i ↦ walkOk [2975, 3418] 3417 (ffS i) [] [toFf i]) = true := by heavy_decide
theorem call3217 : (3217, some "malloc@GOTPCREL") ∈ callsIn Rows.layerCode 0 Rows.layerCode.length := by decide +kernel

end

end ProverX64V3Clmul.KeccakGkr.ProveLayer.ToSkip

#guard_axioms ProverX64V3Clmul.KeccakGkr.ProveLayer.ToSkip.okfu

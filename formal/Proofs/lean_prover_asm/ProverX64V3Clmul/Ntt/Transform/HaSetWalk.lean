module

public import ProverX64V3Clmul.Ntt.Transform.HaPost
public import ProverX64V3Clmul.Ntt.Transform.TransposeArith
public import Elf.X64.Sym.WalkCmd
public import Elf.X64.Sym.Cfg.Div
public meta import ProverX64V3Clmul.Ntt.Transform.Cuts
public meta import ProverX64V3Clmul.Ntt.Transform.HaJoin
public meta import Elf.X64.Sym.Cfg.Div
public meta import Elf.X64.Sym.WalkCmd
public meta import Bridge.ProverAsm.Statement.Runtime
public meta import Bridge.ProverX64V3Clmul.Code.Ntt.AdditiveNttF64Transform
import ProverAsm.Heavy

/-!
# `transform`: the walks of `hand_over`'s setup, from directive 1160 to its dispatch

- `hand_setup`: from 1160 to the call of `__tls_get_addr@PLT` (1230), before it runs. No layer is left
  (`N ≤ deep_start`). The code computes the block's log from the thread count, puts the closure's words and the job's
  view in the frame (`hoWords`), and the task count in R14 by a division (1213 with 64 bits, 1218 with 32). The stops
  are refuted: `TOPOLOGY`'s `Once` word is `0` (1564), `4 T` has a next power of two (1567), a block has words (1555).
- `hand_flag`: from the return of that call (1231) to 1246 with two tasks and two threads or more, else to the inline
  loop (1356). `IN_TASK` was `0` (1497), it is `1` after, and its address is at `(%rsp)`.
-/

namespace ProverX64V3Clmul.Ntt.Transform

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverX64V3Clmul.Runtime (wroteAt keepsOff)
open ProverAsm.Commit.X64.Keep (topoT')

set_option Elab.async false

@[expose] public section

/-! ## From 1160 to the call -/

/-- At directive 1160: region `0` the frame (RSP its offset `8`), `1` `TOPOLOGY`'s 20 bytes, `2` the window's four words
(both read-only), whose address is the frame's word at `24`. -/
def hsS : SState :=
  initRo [1, 2] [632, 20, 32] [(.rsp, .ptr 0 8)] [(topologyLabel, 1)] [] [(.load 0 24 8, 2, 0)]

/-- The walk's cuts: the return (1418), the stops, and the two divisions. -/
def hsCuts : List Nat := [1418, 1564, 1567, 1555, 1213, 1218]

/-- `4 T`, `T` `TOPOLOGY`'s thread count. -/
def topo4S : Sym := .bin .shl .W64 topoT' (.lit 2)

/-- `(4 T).next_power_of_two()`, as the code computes it. -/
def npo4S : Sym :=
  .ite (.not (.cmp .ult .W64 topo4S (.lit 1)))
    (.bin .add .W64 (.bin .shr .W64 (.lit 18446744073709551615)
      (.un .clz .W64 (.bin .add .W64 topo4S (.lit 18446744073709551615)))) (.lit 1))
    (.bin .add .W64 (.lit 0) (.lit 1))

/-- Its log (`bsr`). -/
def bsr4S : Sym := .ite (.cmp .eq .W64 npo4S (.lit 0)) npo4S (.un .bsr .W64 npo4S)

/-- The block's log, `N` less it, or `0`. -/
def lrS : Sym := .ite (.not (.cmp .ult .W64 (.load 0 32 8) bsr4S)) (.bin .sub .W64 (.load 0 32 8) bsr4S) (.lit 0)

/-- A block's words. -/
def chunkS : Sym := .bin .shl .W64 (.load 0 72 8) lrS

/-- `TOPOLOGY`'s `Once` word is not `0`. -/
def onceB : SBool := .not (.cmp .eq .W32 (.bin .and .W32 (.load 1 16 4) (.load 1 16 4)) (.lit 0))

/-- The window's words and a block's are below `2^32`. -/
def smallB : SBool := .cmp .eq .W64 (.bin .shr .W64 (.bin .or .W64 (.load 2 8 8) chunkS) (.lit 32)) (.lit 0)

/-- The conditions that do not hold: `deep_start = 0`, a layer is left, and the three stops'. -/
def hsBad : List (SBool × Bool) :=
  [(.cmp .eq .W64 (.bin .and .W64 (.reg .rdx) (.reg .rdx)) (.lit 0), true),
    (.and (.not (.cmp .ult .W64 (.load 0 32 8) (.reg .rdx))) (.not (.cmp .eq .W64 (.load 0 32 8) (.reg .rdx))), true),
    (onceB, true), (.cmp .eq .W64 npo4S (.lit 0), true),
    (.cmp .eq .W64 (.bin .and .W64 chunkS chunkS) (.lit 0), true)]

sym_walk wSetH := run AdditiveNttF64Transform.code jt hsCuts 1160 hsS

/-- **The walk's leaves**: the two divisions, the 32-bit one for small numbers. -/
def hsGood (lf : Leaf) : Bool :=
  decide (lf.S = wSetH.S3) &&
    (decide (lf.stop = .at 1213) || decide (lf.stop = .at 1218) && decide ((smallB, true) ∈ lf.conds))

sym_walk wDivQ := run AdditiveNttF64Transform.code jt [] 1214 (afterDiv 56 57 wSetH.S3)
sym_walk wDivL := run AdditiveNttF64Transform.code jt [] 1219 (afterDiv 56 57 wSetH.S3)

/-- The words that the setup leaves in the frame, by their offsets. -/
def hsWords : List (Nat × Sym) :=
  [(152, lrS), (128, .load 2 24 8), (328, .load 0 312 8), (336, .reg .r13), (344, .ptr 0 128), (352, .ptr 0 152),
    (296, .ptr 0 328), (216, .load 2 0 8), (224, chunkS), (232, .load 2 8 8), (88, .ptr 0 296), (96, .ptr 0 216),
    (176, .ptr 0 88)]

/-- The frame's ranges that the setup writes, the return address of the call with them. -/
def hsRanges : List (Nat × Nat) :=
  [(0, 8), (88, 104), (128, 136), (152, 160), (176, 184), (216, 240), (296, 304), (328, 360)]

/-- **The state at the call**, `q` the division's quotient. -/
def hsCall (q : Sym) (S : SState) : Bool :=
  decide (S.reg .rsp = some (.ptr 0 0)) && decide (S.reg .rdi = some (.label inTaskTlsIndexLabel)) &&
    decide (S.reg .rbp = some (.reg .rbp)) && decide (S.reg .r14 = some (r14S q (.var 57))) &&
    ProverX64V3Clmul.Trace.writesIn [0] S && keepsOff 0 632 hsRanges S.mem &&
    hsWords.all fun y => wroteAt 0 y.1 8 y.2 S.mem

/-- The walk's memory at 1160, `q` and `r` the division's results. -/
def hsEnv [Host] (k : Nat) (B win q r : BitVec 64) (d : MachineData) : Env :=
  { Env.ofMachine d [(B, 632), (addrOf topologyLabel, 20), (win, 32)] (fun j => if j = 56 then q else r)
      (Host.addrOf (k + 1231)).toBitVec with roRegions := [1, 2] }

/-- **`log_handover_rows`**: the block's log when the deep pass hands no rows over. -/
def handLog (T N : Nat) : Nat := N - min (Nat.log2 (4 * T).nextPowerOfTwo) N

/-- **The frame's words of the job**: the closure's captures, the view of the window, and the environment. `sd` and `sv`
are the sink's two words. -/
def hoWords (B w sd sv : BitVec 64) (lr n len first : Nat) : List (Nat × Nat) :=
  [(152, lr), (128, first), (328, sd.toNat), (336, sv.toNat), (344, (B + BitVec.ofNat 64 128).toNat),
    (352, (B + BitVec.ofNat 64 152).toNat), (296, (B + BitVec.ofNat 64 328).toNat), (216, w.toNat),
    (224, n * 2 ^ lr), (232, len), (88, (B + BitVec.ofNat 64 296).toNat), (96, (B + BitVec.ofNat 64 216).toNat),
    (176, (B + BitVec.ofNat 64 88).toNat)]

/-! ## From the return of the call -/

/-- At directive 1231, after `__tls_get_addr`: region `0` the frame, `1` `TOPOLOGY`'s 20 bytes
(read-only), `2` the `IN_TASK` byte. RAX is the thread's block. -/
def hfS : SState :=
  initRo [1] [632, 20, 1] [(.rsp, .ptr 0 8), (.rax, .var 47)] [(topologyLabel, 1)] []
    [(.bin .add .W64 (.var 47) (.label inTaskDtpoffLabel), 2, 0)]

sym_walk wFlagH := run AdditiveNttF64Transform.code jt [1246, 1356, 1497, 1570] 1231 hfS

/-- `IN_TASK`'s address. -/
def itaS : Sym := .bin .add .W64 (.var 47) (.label inTaskDtpoffLabel)

/-- At most one task. -/
def oneB : SBool := .cmp .ult .W64 (.reg .r14) (.lit 2)

/-- At most one thread. -/
def soloB : SBool := .or (.cmp .ult .W64 topoT' (.lit 1)) (.cmp .eq .W64 topoT' (.lit 1))

/-- The two stops' conditions: `IN_TASK` was set, `TOPOLOGY` is not in place. -/
def hfBad : List (SBool × Bool) := [(.not (.cmp .eq .W8 (.load 2 0 1) (.lit 0)), true), (onceB, true)]

/-- **The walk's leaves**: to the pool with two tasks and two threads or more, else to the inline loop; `IN_TASK` set
and its address stored. -/
def hfGood (lf : Leaf) : Bool :=
  ((decide (lf.stop = .at 1246) && decide ((oneB, false) ∈ lf.conds) && decide ((soloB, false) ∈ lf.conds)) ||
      (decide (lf.stop = .at 1356) && (decide ((oneB, true) ∈ lf.conds) || decide ((soloB, true) ∈ lf.conds)))) &&
    decide (lf.S.reg .rsp = some (.ptr 0 8)) && decide (lf.S.reg .rbp = some (.reg .rbp)) &&
    decide (lf.S.reg .r14 = some (.reg .r14)) && ProverX64V3Clmul.Trace.writesIn [0, 2] lf.S &&
    keepsOff 0 632 [(8, 16)] lf.S.mem && wroteAt 0 8 8 itaS lf.S.mem && wroteAt 2 0 1 (.lit 1) lf.S.mem

/-- The walk's memory at 1231, `tb` the thread's block, `it` `IN_TASK`'s byte. -/
def hfEnv [Kraken.Labels] (B it tb : BitVec 64) (d : MachineData) : Env :=
  { Env.ofMachine d [(B, 632), (addrOf topologyLabel, 20), (it, 1)] (fun _ => tb) with roRegions := [1] }

end

public section

/-! ## The arithmetic -/

section
variable [Kraken.Labels] {E : Env} {perf eff : Nat}

/-- `4 T`. -/
theorem topo4_eval (h0 : E.load 1 0 8 = BitVec.ofNat 64 perf) (h8 : E.load 1 8 8 = BitVec.ofNat 64 eff)
    (hT : perf + eff < 2 ^ 60) : topo4S.eval E = BitVec.ofNat 64 (4 * (perf + eff)) := by
  simp only [topo4S, topoT', Sym.eval, h0, h8, ProverAsm.Commit.X64.Keep.add_nat, Nat.add_comm eff perf]
  rw [shl_nat (by decide) (by omega), Nat.mul_comm]

/-- **`(4 T).next_power_of_two()`** and its log. -/
theorem npo4_eval (h0 : E.load 1 0 8 = BitVec.ofNat 64 perf) (h8 : E.load 1 8 8 = BitVec.ofNat 64 eff)
    (h1 : 1 ≤ perf + eff) (hT : perf + eff < 2 ^ 60) :
    npo4S.eval E = BitVec.ofNat 64 (4 * (perf + eff)).nextPowerOfTwo ∧ 0 < (4 * (perf + eff)).nextPowerOfTwo ∧
      (4 * (perf + eff)).nextPowerOfTwo < 2 ^ 64 := by
  have h4 := topo4_eval h0 h8 hT
  generalize hn : 4 * (perf + eff) = n at h4 ⊢
  have hn4 : 4 ≤ n := by omega
  have hn62 : n < 2 ^ 62 := by omega
  have hl : Nat.log2 (n - 1) < 62 := (Nat.log2_lt (by omega)).mpr (by omega)
  have hp : 2 ^ (Nat.log2 (n - 1) + 1) < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) (by omega)
  have e : n.nextPowerOfTwo = 2 ^ (Nat.log2 (n - 1) + 1) := ProverAsm.Commit.X64.Keep.npo_log (by omega)
  have m1 : BitVec.ofNat 64 (n + 18446744073709551615) = BitVec.ofNat 64 (n - 1) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega
  refine ⟨?_, by rw [e]; exact Nat.two_pow_pos _, by rw [e]; exact hp⟩
  have hne : BitVec.ofNat 64 (n - 1) ≠ 0#64 := fun h => by
    have := congrArg BitVec.toNat h
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
    simp at this
    omega
  have hc := ProverAsm.Commit.X64.Keep.clz_toNat hne
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at hc
  have hcl : UnOp.apply .clz .W64 (BitVec.ofNat 64 (n - 1)) = BitVec.ofNat 64 (63 - Nat.log2 (n - 1)) := by
    simp only [UnOp.apply, low_W64, ext_W64]
    apply BitVec.eq_of_toNat_eq
    rw [hc, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show 63 - Nat.log2 (n - 1) < 2 ^ 64 by omega)]
  have hs := ProverAsm.Commit.X64.Absorb.shr_apply_toNat (BitVec.ofNat 64 18446744073709551615)
    (c := 63 - Nat.log2 (n - 1)) (by omega)
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by decide : (18446744073709551615 : Nat) < 2 ^ 64),
    ProverAsm.Commit.X64.Keep.ones_shr (by omega)] at hs
  have hs' : BinOp.apply .shr .W64 (BitVec.ofNat 64 18446744073709551615)
      (BitVec.ofNat 64 (63 - Nat.log2 (n - 1))) = BitVec.ofNat 64 (2 ^ (Nat.log2 (n - 1) + 1) - 1) :=
    BitVec.eq_of_toNat_eq (by rw [hs, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)])
  simp only [npo4S, Sym.eval, SBool.eval, h4]
  rw [ProverAsm.Commit.X64.Keep.ult_nat (by omega) (by decide), decide_eq_false (show ¬ n < 1 by omega)]
  simp only [Bool.not_false, ite_true]
  rw [ProverAsm.Commit.X64.Keep.add_nat, m1, hcl, hs', ProverAsm.Commit.X64.Keep.add_nat,
    Nat.sub_add_cancel (Nat.two_pow_pos _), e]

/-- **The block's log.** -/
theorem lr_eval (h0 : E.load 1 0 8 = BitVec.ofNat 64 perf) (h8 : E.load 1 8 8 = BitVec.ofNat 64 eff)
    (h1 : 1 ≤ perf + eff) (hT : perf + eff < 2 ^ 60) {N : Nat} (hN : N ≤ 63)
    (h32 : E.load 0 32 8 = BitVec.ofNat 64 N) : lrS.eval E = BitVec.ofNat 64 (handLog (perf + eff) N) := by
  obtain ⟨e, p0, p1⟩ := npo4_eval h0 h8 h1 hT
  have hq : Nat.log2 (4 * (perf + eff)).nextPowerOfTwo < 64 := (Nat.log2_lt (by omega)).mpr p1
  have hb : bsr4S.eval E = BitVec.ofNat 64 (Nat.log2 (4 * (perf + eff)).nextPowerOfTwo) := by
    simp only [bsr4S, Sym.eval, SBool.eval, e]
    rw [ProverAsm.Commit.X64.Keep.eq_nat p1 (by decide), decide_eq_false (by omega)]
    simp only [Bool.false_eq_true, ite_false]
    exact ProverAsm.Commit.X64.Keep.bsr_nat p0 p1
  simp only [lrS, Sym.eval, SBool.eval, h32, hb, handLog]
  generalize Nat.log2 (4 * (perf + eff)).nextPowerOfTwo = q at hq ⊢
  rw [ProverAsm.Commit.X64.Keep.ult_nat (by omega) (by omega)]
  by_cases hlt : N < q
  · rw [decide_eq_true hlt]
    simp only [Bool.not_true, Bool.false_eq_true, ite_false]
    rw [show N - min q N = 0 by omega]
  · rw [decide_eq_false hlt]
    simp only [Bool.not_false, ite_true]
    rw [ProverAsm.Commit.X64.Keep.sub_nat (by omega) (by omega), show N - min q N = N - q by omega]

end

end

end ProverX64V3Clmul.Ntt.Transform

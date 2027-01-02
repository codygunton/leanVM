module

public import ProverX64V3Clmul.KeccakGkr.ProveLayer.Groups
public import ProverX64V3Clmul.KeccakGkr.ProveLayer.Round.SlotKit
public meta import ProverX64V3Clmul.KeccakGkr.ProveLayer.Groups
public meta import Bridge.ProverX64V3Clmul.Code.KeccakGkr.ProverProveLayer
import ProverAsm.Heavy

/-!
# The slots of the dispatch of `pack_products_buckets`: the walks (x86-64)

`map_reduce_with_state` gives each of the `T` threads that `TOPOLOGY` counts a slot of 128 bytes, whose first word is `-1` while the slot is empty.

- `okslA`, `okslB`: the job's words, the allocation (`471` to `532`), and its refusal;
- `okslC`, `okslD`: the loops that write `-1`, four slots a turn (`567`) and then the last ones one by one (`584`);
- `okslE`: the slots' `Vec`, the job's view of it, and the call of `__tls_get_addr` (`590` to `603`).
-/

namespace ProverX64V3Clmul.KeccakGkr.ProveLayer

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime hiding Disp eq_add_of_inRange line_pos
open ProverX64V3Clmul.KeccakGkr.ProverProveLayer

set_option Elab.async false

@[expose] public section

def slA : SState := vS [8, 88, 20] [1, 2, 3] [(.rsp, .ptr 0 16)]
  [⟨1, 0, 8, .label "posix_memalign"⟩, ⟨0, 48, 8, .var 0⟩, ⟨0, 80, 8, .var 1⟩, ⟨0, 112, 8, .ptr 2 0⟩, ⟨2, 64, 8, .var 2⟩, ⟨2, 80, 8, .var 3⟩, ⟨3, 0, 8, .var 4⟩, ⟨3, 8, 8, .var 5⟩, ⟨3, 16, 4, .lit 0⟩] []
  [(.label "posix_memalign@GOTPCREL", 1, 0), (.label topologyLabel, 3, 0)]
def slB : SState := vS [] [] [(.rsp, .ptr 0 16), (.r12, .lit 128)] [⟨0, 11472, 8, .var 0⟩]
def slC : SState := withB [] (withV [] (vS [512] [] [(.rsp, .ptr 0 16), (.rsi, .ptr 1 384)] [] [] []))
def slD : SState := withB [] (withV [] (vS [8] [] [(.rsp, .ptr 0 16)] [] [] [(.bin .add .W64 (.reg .rcx) (.reg .rdx), 1, 0)]))
def slE : SState := vS [] [] [(.rsp, .ptr 0 16)] [⟨0, 208, 8, .var 0⟩]

/-- The threads that `TOPOLOGY` counts, and the slots' bytes. -/
abbrev slT : Sym := .bin .add .W64 (.var 4) (.var 5)
abbrev slN : Sym := .bin .shl .W64 slT (.lit 7)
/-- There are no slots. -/
abbrev sl0 : SBool := .cmp .eq .W64 (.bin .and .W64 slN slN) (.lit 0)
/-- The code's two tests together that the slots' bytes are not too many: two bytes that `setne` and `seta` write. -/
abbrev slBig : SBool := .cmp .eq .W8 (.bin .or .W8
  (.bin .merge .W8 (.lit 9223372036854775808) (.ite (.and (.not (.cmp .ult .W64 slN (.lit 9223372036854775680))) (.not (.cmp .eq .W64 slN (.lit 9223372036854775680)))) (.lit 1) (.lit 0)))
  (.bin .merge .W8 (.bin .shr .W64 slT (.lit 57)) (.ite (.not (.cmp .eq .W64 (.bin .shr .W64 slT (.lit 57)) (.lit 0))) (.lit 1) (.lit 0)))) (.lit 0)
def slDead : List (SBool × Bool) := [(sl0, true), (slBig, false)]

/-- At the call of `posix_memalign`. -/
def toSlA : To where
  stop := .call "posix_memalign" 532
  rsp := 8
  regs := [(.rdi, .ptr 0 11472), (.rsi, .lit 128), (.rdx, slN), (.r12, .lit 128), (.rbx, .var 4), (.r13, heldS (.var 3) (blkS 2)), (.r14, slT), (.r15, .var 5)]
  words := [(0, 5328, .lit 24), (0, 5336, .var 1), (0, 5344, .lit 24), (0, 5352, .lit 24), (0, 5360, .var 0), (0, 5368, .lit 24), (0, 3024, .ptr 0 1104), (0, 3032, .ptr 0 5328), (0, 3040, .ptr 0 2448),
    (0, 3816, .ptr 0 39), (0, 3824, .ptr 0 39), (0, 3832, .ptr 0 3024), (0, 48, slN), (0, 656, .lit 9223372036854775680)]
  fr := [(48, 56), (656, 664), (3024, 3048), (3816, 3840), (5328, 5376), (11472, 11480)]

/-- `posix_memalign` gave a code that is not `0`; its answer is null. -/
abbrev slR : SBool := .not (.cmp .eq .W32 (.bin .and .W32 (.reg .rax) (.reg .rax)) (.lit 0))
def toSlR (cs : List (SBool × Bool)) : To := { toErr 522 128 with conds := cs }
abbrev slQ : SBool := .cmp .eq .W64 (.bin .and .W64 (.var 0) (.var 0)) (.lit 0)
abbrev slZ : SBool := .cmp .eq .W64 (.bin .and .W64 (.reg .r14) (.reg .r14)) (.lit 0)
/-- Fewer than four slots. -/
abbrev slF : SBool := .cmp .ult .W64 (.bin .sub .W64 (.bin .add .W64 (.reg .r15) (.reg .rbx)) (.lit 1)) (.lit 3)
abbrev sl4 : Sym := .bin .and .W32 (.un .trunc .W32 (.reg .r14)) (.lit 3)
def toSlB : To where
  stop := .at 567
  regs := same [.r13, .r14] ++ [(.rax, sl4), (.rcx, .lit 0), (.rdx, .bin .and .W64 (.lit 144115188075855868) (.reg .r14)), (.rsi, .bin .add .W64 (.var 0) (.lit 384)), (.r12, .var 0)]
  words := [(0, 208, .reg .r14), (0, 272, .var 0)]
  fr := [(208, 216), (272, 280)]
  conds := [(.not slF, true)]
def toSlB' : To where
  stop := .at 584
  regs := same [.r13, .r14] ++ [(.rax, .bin .shl .W32 sl4 (.lit 7)), (.rcx, .var 0), (.rdx, .lit 0), (.r12, .var 0)]
  words := [(0, 208, .reg .r14), (0, 272, .var 0)]
  fr := [(208, 216), (272, 280)]
  conds := [(.not slF, false)]

abbrev emS : Sym := .lit 18446744073709551615
/-- Four more slots are empty: another turn, or the end of the loop. -/
abbrev slC4 : SBool := .not (.cmp .eq .W64 (.reg .rdx) (.bin .add .W64 (.lit 4) (.reg .rcx)))
abbrev slR4 : SBool := .cmp .eq .W64 (.bin .and .W64 (.reg .rax) (.reg .rax)) (.lit 0)
def toSlC (j : Nat) (rs : List (Reg64 × Sym)) (cs : List (SBool × Bool)) : To where
  stop := .at j
  regs := same [.r12, .r13, .r14] ++ rs
  words := [(1, 0, emS), (1, 128, emS), (1, 256, emS), (1, 384, emS)]
  hp := [(1, [(0, 512)])]
  conds := cs
def toSlCs : List To := [toSlC 567 (same [.rax, .rdx] ++ [(.rcx, .bin .add .W64 (.lit 4) (.reg .rcx)), (.rsi, .ptr 1 896)]) [(slC4, true)], toSlC 590 [] [(slC4, false), (slR4, true)],
  toSlC 584 [(.rax, .bin .shl .W32 (.reg .rax) (.lit 7)), (.rdx, .lit 0), (.rcx, .bin .add .W64 (.reg .r12) (.bin .shl .W64 (.bin .add .W64 (.lit 4) (.reg .rcx)) (.lit 7)))] [(slC4, false), (slR4, false)]]

/-- One more slot is empty. -/
abbrev slX : Sym := .bin .sub .W64 (.reg .rdx) (.lit 18446744073709551488)
def toSlD (j : Nat) (b : Bool) : To where
  stop := .at j
  regs := same [.r12, .r13, .r14, .rax, .rcx] ++ [(.rdx, slX)]
  words := [(1, 0, emS)]
  hp := [(1, [(0, 8)])]
  conds := [(.not (.cmp .eq .W64 (.reg .rax) slX), b)]

/-- At the call of `__tls_get_addr`. -/
def toSlE : To where
  stop := .call "__tls_get_addr@PLT" 603
  rsp := 8
  regs := same [.r12, .r13, .r14] ++ [(.rdi, .label inTaskTlsIndexLabel)]
  words := [(0, 49872, .var 0), (0, 49880, .reg .r12), (0, 49888, .reg .r14), (0, 11472, .reg .r12), (0, 11480, .lit 1), (0, 11488, .reg .r14), (0, 4944, .ptr 0 11472), (0, 4952, .ptr 0 3816)]
  fr := [(4944, 4960), (11472, 11496), (49872, 49896)]

end

public section

sym_walk kslA := run Rows.layerCode jumpTargets [517, 536] 471 slA
sym_walk kslR := run Rows.layerCode jumpTargets [567, 584, 590] 532 (vS [] [] [(.rsp, .ptr 0 16), (.r12, .lit 128)] [])
sym_walk kslB := run Rows.layerCode jumpTargets [567, 584, 590] 532 slB
sym_walk kslC := run Rows.layerCode jumpTargets [567, 584, 590] 567 slC
sym_walk kslD := run Rows.layerCode jumpTargets [584, 590] 584 slD
sym_walk kslE := run Rows.layerCode jumpTargets [] 590 slE

theorem okslA : ∃ lv, run Rows.layerCode jumpTargets [517, 536] 471 slA = some lv ∧ lv.all (fun lf ↦ deadLf slDead lf || [toSlA].any (·.ok lf)) = true := ⟨_, kslA, by heavy_decide⟩
theorem okslR : ∃ lv, run Rows.layerCode jumpTargets [567, 584, 590] 532 (vS [] [] [(.rsp, .ptr 0 16), (.r12, .lit 128)] []) = some lv ∧
    lv.all (fun lf ↦ deadLf [(slR, false)] lf || [toSlR [(slR, true)], toSlR [(slR, false)]].any (·.ok lf)) = true := ⟨_, kslR, by heavy_decide⟩
theorem okslB : ∃ lv, run Rows.layerCode jumpTargets [567, 584, 590] 532 slB = some lv ∧
    lv.all (fun lf ↦ deadLf [(slZ, true)] lf || [toSlR [(slR, true)], toSlR [(slQ, true)], toSlB, toSlB'].any (·.ok lf)) = true := ⟨_, kslB, by heavy_decide⟩
theorem okslC : ∃ lv, run Rows.layerCode jumpTargets [567, 584, 590] 567 slC = some lv ∧ lv.all (fun lf ↦ deadLf [] lf || toSlCs.any (·.ok lf)) = true := ⟨_, kslC, by heavy_decide⟩
theorem okslD : ∃ lv, run Rows.layerCode jumpTargets [584, 590] 584 slD = some lv ∧ lv.all (fun lf ↦ deadLf [] lf || [toSlD 584 true, toSlD 590 false].any (·.ok lf)) = true := ⟨_, kslD, by heavy_decide⟩
theorem okslE : ∃ lv, run Rows.layerCode jumpTargets [] 590 slE = some lv ∧ lv.all (fun lf ↦ deadLf [] lf || [toSlE].any (·.ok lf)) = true := ⟨_, kslE, by heavy_decide⟩

theorem call531 : (531, some "posix_memalign@GOTPCREL") ∈ callsIn Rows.layerCode 0 Rows.layerCode.length := by decide +kernel

end

end ProverX64V3Clmul.KeccakGkr.ProveLayer

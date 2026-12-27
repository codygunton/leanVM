module

public import Elf.X64.Sym.Cfg.Cut2
public import Bridge.ProverX64V3Clmul.Code.Prove.CpuProveExecution

/-!
# `ProverState::new` inlined into `cpu::prove_execution`: the fragment's cuts

The fragment of `ProverAsm.Contract.Transcript.InitSpec`, from directive 2950 of
`ProverX64V3Clmul.Prove.CpuProveExecution.code` (`.LBB325_466`, pinned assembly line 103269) to directive 3004
(`cmpq $0, 960(%rsp)`, line 103323). Its one call is `duplex(1344(%rsp), 480(%rsp))` at 2981, back at 2982. A public
input whose third limbs are not zero jumps to `.LBB325_1280` (7829), whose call of `panic_fmt` (7834) is a stop entry;
the contract's public input has zeros there.

Region 0 is the enclosing frame from the callees' return slot 8 bytes below RSP to 2888 above it, so frame slot
`o(%rsp)` is offset `o + 8` (ghost 17 is RSP - 8). Regions 1 (ghost 18) and 2 (ghost 19), read only, are the IV's 32
bytes and the public input's 48. Ghosts 20 to 23 are the IV's lanes, 24 to 27 the public input's.
-/

namespace ProverAsm.Transcript.X64Tier.Init

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

@[expose] public section

/-- The fragment's jump (`jumpTable code` restricted). -/
def jt : List (Nat × Nat) := [(2954, 7829)]

/-- The cuts' directives: `duplex`'s return, the stop, the call of `panic_fmt`. -/
def cuts : List Nat := [2982, 3004, 7834]

/-- The callee-saved registers, each as at the cut's start. -/
def savedR : List (Reg64 × Sym) :=
  [(.rbx, .var Reg64.rbx.idx), (.r12, .var Reg64.r12.idx), (.r13, .var Reg64.r13.idx), (.r14, .var Reg64.r14.idx),
    (.r15, .var Reg64.r15.idx)]

/-- **The start.** -/
def c0 : Cut2 where
  i := 2950
  rs := [(17, 2896), (18, 32), (19, 48)]
  regs := [(.rsp, .ptr 0 8), (.rbp, .ptr 1 (-184)), (.r9, .ptr 2 0), (.r8, .var Reg64.r8.idx)] ++ savedR
  words := [⟨1, 0, 8, .var 20⟩, ⟨1, 8, 8, .var 21⟩, ⟨1, 16, 8, .var 22⟩, ⟨1, 24, 8, .var 23⟩,
    ⟨2, 0, 8, .var 24⟩, ⟨2, 8, 8, .var 25⟩, ⟨2, 16, 8, .lit 0⟩, ⟨2, 24, 8, .var 26⟩, ⟨2, 32, 8, .var 27⟩,
    ⟨2, 40, 8, .lit 0⟩]
  ro := [1, 2]
  ret := 2982

/-- **After `duplex`**: `1216(%rsp)`, offset 1224 of the frame region, is 16-byte aligned. -/
def cD : Cut2 where
  i := 2982
  rs := [(17, 2896)]
  regs := [(.rsp, .ptr 0 8), (.rbp, .var Reg64.rbp.idx)] ++ savedR
  words := []
  bounds := [alignFactAt 0 1224 16]

end

end ProverAsm.Transcript.X64Tier.Init

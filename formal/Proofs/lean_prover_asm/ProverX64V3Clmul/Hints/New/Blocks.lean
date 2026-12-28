module

public import ProverX64V3Clmul.Hints.Extend
public import Bridge.ProverX64V3Clmul.Code.Execute.GPowNew
public meta import Bridge.ProverX64V3Clmul.Code.Execute.GPowNew

/-!
# `GPow::new`'s blocks, run symbolically

`GPow::new(out, upto)`, ingested as `ProverX64V3Clmul.Execute.GPowNew`. Its frame: three pushes and
1280 bytes of locals; region 0 of the states is the 1320 bytes from 1312 below the entry's RSP (the
return slot of the calls, the locals, the pushes, the return address). From RSP (region 0's `8`):
the `Index` temporaries at `8` and `64`, the `GPow` at `120` (strides' header at `120`, `index` at
`144`, `coarse` at `200`, `first` at `256`), and the powers `g^0` to `g^63` at `768`.

- `b0`: the pushes, `malloc(8)`; `b1`: its test (`b32`, `handle_alloc_error`, on `0`);
- `b2`: `1` in the stride's block and at `768`, the products' constants in XMM0 to XMM8, `i = 1`;
- the powers' loop: `b5` (the head, bit `0`; `b6` its product), for bit `b` of `1` to `5` the
  blocks `K` (`i < 2^b`: on to the store), `T` (bit clear: on), `M` (the product by `g^(2^b)`),
  `b22` (`i < 64`: on to the store); `b4` the store of `g^i` at `768 + 8 i`, `i + 1`, the head
  again until `64`;
- `b25`, `b26`: `Index::new` at `8` and `64`; `b27`: the strides' header, `memcpy` of the powers;
- `b28`: the two `Index`es copied into the `GPow`, `Index::insert(coarse, 1, 0)`;
- `b29`: `extend` (`b33`, then `b34`) when `upto / 64 ≥ 1`; `b30`: `memcpy(out, GPow, 648)`;
  `b31`: the pops, `ret`.
-/

namespace ProverX64V3Clmul.Hints.NewProof

open NativeRustcX64 NativeRustcX64.Sym ProverX64V3Clmul.Execute.GPowNew ProverX64V3Clmul.Field.Inv

@[expose] public section

/-- The inlined product's lookup. -/
def lookupLabel : Label := ".LCPI480_0"

/-- At entry: the frame, `malloc`'s GOT slot. -/
def entS : SState :=
  (init [1320, 8] [(.rsp, .ptr 0 1312)] [] [] [(.label "malloc@GOTPCREL", 1, 0)]).withKnownBytes 1 0
    8 (.label "malloc")

/-- At `malloc`'s test, and for the calls of the tail: the frame. -/
def frS : SState := init [1320] [(.rsp, .ptr 0 8)]

/-- Before the loop: the lookup, the frame, the stride's block (RAX). -/
def setS : SState :=
  init [16, 1320, 8] [(.rsp, .ptr 1 8), (.rax, .ptr 2 0)] [(lookupLabel, 0)] [alignFact 0 16]

/-- The lookup's lanes in the loop (region 0). -/
def lkLanes : List Sym := [.load 0 0 8, .load 0 8 8]

/-- The vector registers in the powers' loop: the precomputed `1 · g` (XMM7, XMM8), the powers
`g^(2^b)` (XMM2 to XMM6), the lookup (XMM1), `27` (XMM0). -/
def vL : List (RegMm × List Sym) :=
  [(.mm8, [.bin .clmul .W64 (.bin .clmulhi .W64 (.lit 1) (.lit 2)) (.lit 27),
      .bin .clmulhi .W64 (.bin .clmulhi .W64 (.lit 1) (.lit 2)) (.lit 27)]),
    (.mm7, [.bin .clmul .W64 (.lit 1) (.lit 2), .bin .clmulhi .W64 (.lit 1) (.lit 2)]),
    (.mm6, [.lit 4]), (.mm5, [.lit 16]), (.mm4, [.lit 256]), (.mm3, [.lit 65536]),
    (.mm2, [.lit 4294967296]), (.mm1, lkLanes), (.mm0, [.lit 27])]

/-- The store's address: `768(%rsp, %rax, 8)`. -/
def eltS : Sym :=
  .bin .add .W64 (.bin .add .W64 (.reg .rsp) (.bin .mul .W64 (.reg .rax) (.lit 8))) (.lit 768)

/-- In the powers' loop: the lookup (region 0), the store's word (region 1). -/
def loopS : SState :=
  { init [16, 8] [] [(lookupLabel, 0)] [alignFact 0 16] [(eltS, 1, 0)] with vregs := vL }

/-- At the tail's `memcpy`s: the frame, `memcpy`'s GOT slot; R15 the stride's block (ghost 20). -/
def cpyS : SState :=
  (init [1320, 8] [(.rsp, .ptr 0 8), (.r15, .var 20)] [] [] [(.label "memcpy@GOTPCREL", 1, 0)]).withKnownBytes
    1 0 8 (.label "memcpy")

/-- **The inlined product** as the loop's blocks write it (`a · b`, the reduction's `c`). -/
def mulTS (a b c : Sym) : Sym :=
  .bin .xor .W64 (.bin .xor .W64 (.bin .clmul .W64 (.bin .clmulhi .W64 a b) c) (.bin .clmul .W64 a b))
    (shufLaneSym lkLanes [maskT (.bin .clmulhi .W64 (.bin .clmulhi .W64 a b) c),
      maskT (.bin .clmulhi .W64 (.bin .clmulhi .W64 a b) c)] 0)

def allocErr : Label := "_RNvNtCsgFX3jaOk65H_5alloc5alloc18handle_alloc_error"

/-- The pushed registers, by their offsets in region 0. -/
def saved : List (Nat × Reg64) := [(1304, .r15), (1296, .r14), (1288, .rbx)]

end

set_option Elab.async false

sym_part q0 := exec b0 entS
sym_part q1 := exec b1 (init [])
sym_part q2 := exec b2 setS
sym_part q4 := exec b4 loopS
sym_part q5 := exec b5 loopS
sym_part q6 := exec b6 q5.out
sym_part k1 := exec b7 loopS
sym_part t1 := exec b8 loopS
sym_part m1 := exec b9 loopS
sym_part k2 := exec b10 loopS
sym_part t2 := exec b11 loopS
sym_part m2 := exec b12 loopS
sym_part k3 := exec b13 loopS
sym_part t3 := exec b14 loopS
sym_part m3 := exec b15 loopS
sym_part k4 := exec b16 loopS
sym_part t4 := exec b17 loopS
sym_part m4 := exec b18 loopS
sym_part k5 := exec b19 loopS
sym_part t5 := exec b20 loopS
sym_part m5 := exec b21 loopS
sym_part k6 := exec b22 loopS
sym_part q25 := exec b25 frS
sym_part q26 := exec b26 frS
sym_part q27 := exec b27 cpyS
sym_part q28 := exec b28 frS
sym_part q29 := exec b29 frS
sym_part q30 := exec b30 cpyS
sym_part q31 := exec b31 frS
sym_part q32 := exec b32 frS
sym_part q33 := exec b33 frS
sym_part q34 := exec b34 frS

public section

/-! ### The blocks with a lookup or a GOT slot store nothing in it -/

theorem q0_ro : exec b0 { entS with roRegions := [1] } = some ({ q0.out with roRegions := [1] }, q0.exit) ∧
    q0.out.roRegions = [] := by
  decide +kernel
theorem q2_ro : exec b2 { setS with roRegions := [0] } = some ({ q2.out with roRegions := [0] }, q2.exit) ∧
    q2.out.roRegions = [] := by
  decide +kernel
theorem q4_ro : exec b4 { loopS with roRegions := [0] } = some ({ q4.out with roRegions := [0] }, q4.exit) ∧
    q4.out.roRegions = [] := by
  decide +kernel
theorem q5_ro : exec b5 { loopS with roRegions := [0] } = some ({ q5.out with roRegions := [0] }, q5.exit) ∧
    q5.out.roRegions = [] := by
  decide +kernel
theorem q6_ro : exec b6 { q5.out with roRegions := [0] } = some ({ q6.out with roRegions := [0] }, q6.exit) ∧
    q6.out.roRegions = [] := by
  decide +kernel
theorem q27_ro : exec b27 { cpyS with roRegions := [1] } = some ({ q27.out with roRegions := [1] }, q27.exit) ∧
    q27.out.roRegions = [] := by
  decide +kernel
theorem q30_ro : exec b30 { cpyS with roRegions := [1] } = some ({ q30.out with roRegions := [1] }, q30.exit) ∧
    q30.out.roRegions = [] := by
  decide +kernel
theorem k6_ro : exec b22 { loopS with roRegions := [0] } = some ({ k6.out with roRegions := [0] }, k6.exit) ∧
    k6.out.roRegions = [] := by
  decide +kernel
theorem k1_ro : exec b7 { loopS with roRegions := [0] } = some ({ k1.out with roRegions := [0] }, k1.exit) ∧
    k1.out.roRegions = [] := by
  decide +kernel
theorem t1_ro : exec b8 { loopS with roRegions := [0] } = some ({ t1.out with roRegions := [0] }, t1.exit) ∧
    t1.out.roRegions = [] := by
  decide +kernel
theorem m1_ro : exec b9 { loopS with roRegions := [0] } = some ({ m1.out with roRegions := [0] }, m1.exit) ∧
    m1.out.roRegions = [] := by
  decide +kernel
theorem k2_ro : exec b10 { loopS with roRegions := [0] } = some ({ k2.out with roRegions := [0] }, k2.exit) ∧
    k2.out.roRegions = [] := by
  decide +kernel
theorem t2_ro : exec b11 { loopS with roRegions := [0] } = some ({ t2.out with roRegions := [0] }, t2.exit) ∧
    t2.out.roRegions = [] := by
  decide +kernel
theorem m2_ro : exec b12 { loopS with roRegions := [0] } = some ({ m2.out with roRegions := [0] }, m2.exit) ∧
    m2.out.roRegions = [] := by
  decide +kernel
theorem k3_ro : exec b13 { loopS with roRegions := [0] } = some ({ k3.out with roRegions := [0] }, k3.exit) ∧
    k3.out.roRegions = [] := by
  decide +kernel
theorem t3_ro : exec b14 { loopS with roRegions := [0] } = some ({ t3.out with roRegions := [0] }, t3.exit) ∧
    t3.out.roRegions = [] := by
  decide +kernel
theorem m3_ro : exec b15 { loopS with roRegions := [0] } = some ({ m3.out with roRegions := [0] }, m3.exit) ∧
    m3.out.roRegions = [] := by
  decide +kernel
theorem k4_ro : exec b16 { loopS with roRegions := [0] } = some ({ k4.out with roRegions := [0] }, k4.exit) ∧
    k4.out.roRegions = [] := by
  decide +kernel
theorem t4_ro : exec b17 { loopS with roRegions := [0] } = some ({ t4.out with roRegions := [0] }, t4.exit) ∧
    t4.out.roRegions = [] := by
  decide +kernel
theorem m4_ro : exec b18 { loopS with roRegions := [0] } = some ({ m4.out with roRegions := [0] }, m4.exit) ∧
    m4.out.roRegions = [] := by
  decide +kernel
theorem k5_ro : exec b19 { loopS with roRegions := [0] } = some ({ k5.out with roRegions := [0] }, k5.exit) ∧
    k5.out.roRegions = [] := by
  decide +kernel
theorem t5_ro : exec b20 { loopS with roRegions := [0] } = some ({ t5.out with roRegions := [0] }, t5.exit) ∧
    t5.out.roRegions = [] := by
  decide +kernel
theorem m5_ro : exec b21 { loopS with roRegions := [0] } = some ({ m5.out with roRegions := [0] }, m5.exit) ∧
    m5.out.roRegions = [] := by
  decide +kernel

theorem q0_exit : q0.exit = .call "malloc" := by decide +kernel
theorem q0_mem : q0.out.mem = [⟨0, 0, 8, .retAddr⟩, ⟨0, 1288, 8, .reg .rbx⟩, ⟨0, 1296, 8, .reg .r14⟩,
    ⟨0, 1304, 8, .reg .r15⟩] := by decide +kernel
theorem q0_regs : q0.out.reg .rsp = some (.ptr 0 0) ∧ q0.out.reg .rdi = some (.lit 8) ∧
    q0.out.reg .rbx = some (.reg .rdi) ∧ q0.out.reg .r14 = some (.reg .rsi) ∧
    ∀ r ∈ [Reg64.r15, .rbp, .r12, .r13], q0.out.reg r = some (.reg r) := by decide +kernel
theorem q0_saves : ∀ x ∈ saved, ∀ i < 8, findWrite 0 (x.1 + i) q0.out.mem = some (.reg x.2, i) := by
  decide +kernel

theorem q1_exit : q1.exit =
    .cond (.cmp .eq .W64 (.bin .and .W64 (.reg .rax) (.reg .rax)) (.lit 0)) label_34 := by decide +kernel
theorem q1_mem : q1.out.mem = [] := by decide +kernel
theorem q1_regs : ∀ r ∈ allRegs, q1.out.reg r = some (.reg r) := by decide +kernel

theorem q2_exit : q2.exit = .jump label_2 := by decide +kernel
theorem q2_mem : q2.out.mem = [⟨1, 776, 8, .lit 1⟩, ⟨2, 0, 8, .lit 1⟩] := by decide +kernel
theorem q2_w0 : ∀ i < 8, findWrite 1 (776 + i) q2.out.mem = some (.lit 1, i) := by decide +kernel
theorem q2_w1 : ∀ i < 8, findWrite 2 (0 + i) q2.out.mem = some (.lit 1, i) := by decide +kernel
theorem q2_regs : q2.out.reg .rsp = some (.ptr 1 8) ∧ q2.out.reg .rax = some (.lit 1) ∧
    q2.out.reg .r15 = some (.ptr 2 0) ∧
    ∀ r ∈ [Reg64.rbx, .r14, .rbp, .r12, .r13], q2.out.reg r = some (.reg r) := by decide +kernel
theorem q2_vregs : ∀ p ∈ vL, q2.out.vreg p.1 = some p.2 := by decide +kernel

/-! ### The powers' loop -/

/-- The registers the loop's blocks keep. -/
@[expose] def loopKept : List Reg64 := [.rax, .rbx, .rsp, .rbp, .r12, .r13, .r14, .r15]

theorem q4_exit : q4.exit =
    .cond (.cmp .eq .W64 (.bin .add .W64 (.reg .rax) (.lit 1)) (.lit 64)) label_23 := by decide +kernel
theorem q4_mem : q4.out.mem = [⟨1, 0, 8, .reg .rcx⟩] := by decide +kernel
theorem q4_word : ∀ i < 8, findWrite 1 (0 + i) q4.out.mem = some (.reg .rcx, i) := by decide +kernel
theorem q4_regs : q4.out.reg .rax = some (.bin .add .W64 (.reg .rax) (.lit 1)) ∧
    ∀ r ∈ [Reg64.rbx, .rsp, .rbp, .r12, .r13, .r14, .r15], q4.out.reg r = some (.reg r) := by
  decide +kernel
theorem q4_vregs : ∀ p ∈ vL, q4.out.vreg p.1 = some p.2 := by decide +kernel

theorem q5_exit : q5.exit = .cond (.cmp .eq .W8 (.bin .and .W8 (.reg .rax) (.lit 1)) (.lit 0)) label_4 := by
  decide +kernel
theorem q5_rcx : q5.out.reg .rcx = some (.lit 1) := by decide +kernel
theorem q6_exit : q6.exit = .fall := by decide +kernel
theorem q6_rcx : q6.out.reg .rcx = some (mulTS (.lit 1) (.lit 2) (.lit 27)) := by decide +kernel

/-- What a block of the loop keeps: the memory, the registers but RCX, the vector registers. -/
@[expose] def Keeps (S : SState) : Prop :=
  S.mem = [] ∧ (∀ r ∈ loopKept, S.reg r = some (.reg r)) ∧ ∀ p ∈ vL, S.vreg p.1 = some p.2

instance (S : SState) : Decidable (Keeps S) :=
  inferInstanceAs (Decidable (S.mem = [] ∧ (∀ r ∈ loopKept, S.reg r = some (.reg r)) ∧
    ∀ p ∈ vL, S.vreg p.1 = some p.2))

theorem q5_keeps : Keeps q5.out := by decide +kernel
theorem q6_keeps : Keeps q6.out := by decide +kernel

theorem k_exits : k1.exit = .cond (.cmp .ult .W64 (.reg .rax) (.lit 2)) label_22 ∧
    k2.exit = .cond (.cmp .ult .W64 (.reg .rax) (.lit 4)) label_22 ∧
    k3.exit = .cond (.cmp .ult .W64 (.reg .rax) (.lit 8)) label_22 ∧
    k4.exit = .cond (.cmp .ult .W64 (.reg .rax) (.lit 16)) label_22 ∧
    k5.exit = .cond (.cmp .ult .W64 (.reg .rax) (.lit 32)) label_22 ∧
    k6.exit = .cond (.cmp .ult .W64 (.reg .rax) (.lit 64)) label_22 := by decide +kernel
theorem t_exits : t1.exit = .cond (.cmp .eq .W8 (.bin .and .W8 (.reg .rax) (.lit 2)) (.lit 0)) label_7 ∧
    t2.exit = .cond (.cmp .eq .W8 (.bin .and .W8 (.reg .rax) (.lit 4)) (.lit 0)) label_10 ∧
    t3.exit = .cond (.cmp .eq .W8 (.bin .and .W8 (.reg .rax) (.lit 8)) (.lit 0)) label_13 ∧
    t4.exit = .cond (.cmp .eq .W8 (.bin .and .W8 (.reg .rax) (.lit 16)) (.lit 0)) label_16 ∧
    t5.exit = .cond (.cmp .eq .W8 (.bin .and .W8 (.reg .rax) (.lit 32)) (.lit 0)) label_19 := by
  decide +kernel
theorem m_exits : m1.exit = .fall ∧ m2.exit = .fall ∧ m3.exit = .fall ∧ m4.exit = .fall ∧
    m5.exit = .fall := by decide +kernel
theorem m_rcx : m1.out.reg .rcx = some (ExtendProof.mulTG lkLanes (.reg .rcx) (.lit 4) (.lit 27)) ∧
    m2.out.reg .rcx = some (ExtendProof.mulTG lkLanes (.reg .rcx) (.lit 16) (.lit 27)) ∧
    m3.out.reg .rcx = some (ExtendProof.mulTG lkLanes (.reg .rcx) (.lit 256) (.lit 27)) ∧
    m4.out.reg .rcx = some (ExtendProof.mulTG lkLanes (.reg .rcx) (.lit 65536) (.lit 27)) ∧
    m5.out.reg .rcx = some (ExtendProof.mulTG lkLanes (.reg .rcx) (.lit 4294967296) (.lit 27)) := by decide +kernel
theorem loop_keeps : Keeps k1.out ∧ Keeps t1.out ∧ Keeps m1.out ∧ Keeps k2.out ∧ Keeps t2.out ∧
    Keeps m2.out ∧ Keeps k3.out ∧ Keeps t3.out ∧ Keeps m3.out ∧ Keeps k4.out ∧ Keeps t4.out ∧
    Keeps m4.out ∧ Keeps k5.out ∧ Keeps t5.out ∧ Keeps m5.out ∧ Keeps k6.out := by decide +kernel
theorem kt_rcx : k1.out.reg .rcx = some (.reg .rcx) ∧ t1.out.reg .rcx = some (.reg .rcx) ∧
    k2.out.reg .rcx = some (.reg .rcx) ∧ t2.out.reg .rcx = some (.reg .rcx) ∧
    k3.out.reg .rcx = some (.reg .rcx) ∧ t3.out.reg .rcx = some (.reg .rcx) ∧
    k4.out.reg .rcx = some (.reg .rcx) ∧ t4.out.reg .rcx = some (.reg .rcx) ∧
    k5.out.reg .rcx = some (.reg .rcx) ∧ t5.out.reg .rcx = some (.reg .rcx) ∧
    k6.out.reg .rcx = some (.reg .rcx) := by decide +kernel

/-! ### The tail -/

theorem q25_exit : q25.exit = .call indexNewLabel := by decide +kernel
theorem q25_mem : q25.out.mem = [⟨0, 0, 8, .retAddr⟩] := by decide +kernel
theorem q25_regs : q25.out.reg .rsp = some (.ptr 0 0) ∧ q25.out.reg .rdi = some (.ptr 0 16) ∧
    ∀ r ∈ [Reg64.rbx, .r14, .r15, .rbp, .r12, .r13], q25.out.reg r = some (.reg r) := by
  decide +kernel
theorem q26_exit : q26.exit = .call indexNewLabel := by decide +kernel
theorem q26_mem : q26.out.mem = [⟨0, 0, 8, .retAddr⟩] := by decide +kernel
theorem q26_regs : q26.out.reg .rsp = some (.ptr 0 0) ∧ q26.out.reg .rdi = some (.ptr 0 72) ∧
    ∀ r ∈ [Reg64.rbx, .r14, .r15, .rbp, .r12, .r13], q26.out.reg r = some (.reg r) := by
  decide +kernel

theorem q27_exit : q27.exit = .call "memcpy" := by decide +kernel
theorem q27_mem : q27.out.mem = [⟨0, 0, 8, .retAddr⟩, ⟨0, 144, 8, .lit 1⟩, ⟨0, 136, 8, .var 20⟩,
    ⟨0, 128, 8, .lit 1⟩] := by decide +kernel
theorem q27_regs : q27.out.reg .rsp = some (.ptr 0 0) ∧ q27.out.reg .rdi = some (.ptr 0 264) ∧
    q27.out.reg .rsi = some (.ptr 0 776) ∧ q27.out.reg .rdx = some (.lit 512) ∧
    q27.out.reg .r15 = some (.var 20) ∧
    ∀ r ∈ [Reg64.rbx, .r14, .rbp, .r12, .r13], q27.out.reg r = some (.reg r) := by
  decide +kernel

theorem q27_w : (∀ i < 8, findWrite 0 (128 + i) q27.out.mem = some (.lit 1, i)) ∧
    (∀ i < 8, findWrite 0 (136 + i) q27.out.mem = some (.var 20, i)) ∧
    ∀ i < 8, findWrite 0 (144 + i) q27.out.mem = some (.lit 1, i) := by decide +kernel
theorem q28_exit : q28.exit = .call indexInsertLabel := by decide +kernel
/-- The two `Index`es copied: byte `j` of `144 + j` from `8 + j`, as RSP has them. -/
theorem q28_copy : ∀ j < 112,
    findWrite 0 (152 + j) q28.out.mem = some (.load 0 (16 + 8 * (j / 8)) 8, j % 8) := by
  decide +kernel
theorem q28_where : ∀ w ∈ q28.out.mem, w.r = 0 ∧ (w.off + w.n ≤ 8 ∨ (152 ≤ w.off ∧ w.off + w.n ≤ 264)) := by
  decide +kernel
theorem q28_ret : findWrite 0 0 q28.out.mem = some (.retAddr, 0) := by decide +kernel
theorem q28_regs : q28.out.reg .rsp = some (.ptr 0 0) ∧ q28.out.reg .rdi = some (.ptr 0 208) ∧
    q28.out.reg .rsi = some (.lit 1) ∧ q28.out.reg .rdx = some (.lit 0) ∧
    ∀ r ∈ [Reg64.rbx, .r14, .r15, .rbp, .r12, .r13], q28.out.reg r = some (.reg r) := by
  decide +kernel

theorem q29_exit : q29.exit = .cond (.not (.cmp .ult .W64 (.bin .shr .W64 (.reg .r14) (.lit 6))
    (.load 0 144 8))) label_27 := by decide +kernel
theorem q29_mem : q29.out.mem = [] := by decide +kernel
theorem q29_regs : q29.out.reg .rsp = some (.ptr 0 8) ∧
    ∀ r ∈ [Reg64.rbx, .r14, .r15, .rbp, .r12, .r13], q29.out.reg r = some (.reg r) := by
  decide +kernel

theorem q30_exit : q30.exit = .call "memcpy" := by decide +kernel
theorem q30_mem : q30.out.mem = [⟨0, 0, 8, .retAddr⟩] := by decide +kernel
theorem q30_regs : q30.out.reg .rsp = some (.ptr 0 0) ∧ q30.out.reg .rdi = some (.reg .rbx) ∧
    q30.out.reg .rsi = some (.ptr 0 128) ∧ q30.out.reg .rdx = some (.lit 648) ∧
    ∀ r ∈ [Reg64.rbx, .r14, .rbp, .r12, .r13], q30.out.reg r = some (.reg r) := by decide +kernel

theorem q31_exit : q31.exit = .ret (.load 0 1312 8) := by decide +kernel
theorem q31_mem : q31.out.mem = [] := by decide +kernel
theorem q31_regs : q31.out.reg .rsp = some (.ptr 0 1320) ∧
    (∀ x ∈ saved, q31.out.reg x.2 = some (.load 0 x.1 8)) ∧
    ∀ r ∈ [Reg64.rbp, .r12, .r13], q31.out.reg r = some (.reg r) := by decide +kernel

theorem q32_exit : q32.exit = .call allocErr := by decide +kernel
theorem q33_exit : q33.exit = .call gpowExtendLabel := by decide +kernel
theorem q33_mem : q33.out.mem = [⟨0, 0, 8, .retAddr⟩] := by decide +kernel
theorem q33_regs : q33.out.reg .rsp = some (.ptr 0 0) ∧ q33.out.reg .rdi = some (.ptr 0 128) ∧
    q33.out.reg .rsi = some (.reg .r14) ∧
    ∀ r ∈ [Reg64.rbx, .r14, .r15, .rbp, .r12, .r13], q33.out.reg r = some (.reg r) := by
  decide +kernel
theorem q34_exit : q34.exit = .jump label_28 := by decide +kernel
theorem q34_mem : q34.out.mem = [] := by decide +kernel
theorem q34_regs : q34.out.reg .rsp = some (.ptr 0 8) ∧
    ∀ r ∈ [Reg64.rbx, .r14, .r15, .rbp, .r12, .r13], q34.out.reg r = some (.reg r) := by decide +kernel

theorem entry_eq : entryOffset = b0Offset := by decide +kernel
theorem label_34_eq : label_34Offset = b32Offset := by decide +kernel
theorem label_2_eq : label_2Offset = b5Offset := by decide +kernel
theorem label_22_eq : label_22Offset = b4Offset := by decide +kernel
theorem label_23_eq : label_23Offset = b25Offset := by decide +kernel
theorem label_4_eq : label_4Offset = b7Offset := by decide +kernel
theorem label_7_eq : label_7Offset = b10Offset := by decide +kernel
theorem label_10_eq : label_10Offset = b13Offset := by decide +kernel
theorem label_13_eq : label_13Offset = b16Offset := by decide +kernel
theorem label_16_eq : label_16Offset = b19Offset := by decide +kernel
theorem label_19_eq : label_19Offset = b22Offset := by decide +kernel
theorem label_27_eq : label_27Offset = b33Offset := by decide +kernel
theorem label_28_eq : label_28Offset = b30Offset := by decide +kernel
theorem allocErr_stop : allocErr ∈ ProverAsm.Statement.allocFailureEntries := by
  simp [ProverAsm.Statement.allocFailureEntries, allocErr]

end

end ProverX64V3Clmul.Hints.NewProof

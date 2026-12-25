module

public import ProverAsm.Heavy
public import ProverX64V3Clmul.Hints.Words
public import ProverX64V3Clmul.Hints.Hole
public import ProverX64V3Clmul.KeccakGkr.DropSkipBlock
public meta import ProverX64V3Clmul.KeccakGkr.DropSkipBlock
public import Bridge.ProverX64V3Clmul.Code.Execute.HintsGPowGPow
public meta import Bridge.ProverX64V3Clmul.Code.Execute.HintsGPowGPow

/-!
# The drop of a `GPow` (x86-64)

`core::ptr::drop_glue::<cpu::hints::GPow>`, ingested as `ProverX64V3Clmul.Execute.HintsGPowGPow`.
Of the `GPow`'s fields (`Contract.lean`, "Layouts") five vectors own memory: the strides at byte `0`,
the index's slots and tags at `24` and `48`, the coarse index's at `80` and `104`, each its
capacity, pointer and length. The drop frees each buffer whose capacity is not zero, in order, the
last by a tail call:

- `b0`: `push %rbx`, `%rbx = p`, the test of the first capacity; `b1`: `free` of the first buffer;
- `b2`, `b3`; `b4`, `b5`; `b6`, `b7`: the next three; `b8`: the last test, then `b9` (`pop %rbx`,
  `jmp *free`) or `b10` (`pop %rbx`, `ret`).

A `GPow` of the model's has every capacity nonzero (`GPowAt`, `Index.WF`), so `drop_spec` takes
them so: the drop frees the five buffers `v 0` to `v 4` and returns with the runtime's `RtPost` for a
stack budget of `S + 16` bytes (`DropPost`). `gpow_drop_spec` is `GPowDropSpec` from it.

The proof is `KeccakGkr.DropSkipBlock`'s, for five vectors at the start of the structure: a `Mid`
invariant at each test (RSP 8 below the entry's, RBX the `GPow`, the run's effect since the push a
`Frame` with the first `i` buffers freed), `test_step` and `call_step` from it (`pair_step`, a test
and a call), in the environment `midEnv`: region 0 the 16 bytes below the entry's RSP and the
return address, region 1 the vectors' 128 bytes, region 2 `free`'s GOT slot.
-/

namespace ProverX64V3Clmul.Hints.Drop

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime
open ProverX64V3Clmul.Execute.HintsGPowGPow ProverX64V3Clmul.Calib ProverX64V3Clmul.KeccakGkr
open ProverX64V3Clmul.KeccakGkr.DropSkipBlock (calleeSaved_other inRange_of_add ptr8 slot_iff
  scratch_mp scratchRet_mp slot_scratchRet slot_scratch ret_scratchRet ret_not_slot
  ret_not_scratch_mp stackBelow_add_8)

@[expose] public section

/-- A vector the drop frees: its capacity (nonzero), its buffer, the buffer's byte count. -/
structure Buf where
  cap : BitVec 64
  buf : BitVec 64
  n : Nat

/-- The buffer as a block. -/
abbrev Buf.blk (b : Buf) : BitVec 64 × Nat := (b.buf, b.n)

/-- The bytes of the `GPow`'s vectors. -/
abbrev hdrSize : Nat := 128

/-- Vector `i`'s offset in the `GPow`. -/
def off (i : Nat) : Nat := [0, 24, 48, 80, 104].getD i 0

/-- The `GPow` at RDI. -/
def hdrOf (m : MachineData) : BitVec 64 := reg m .rdi

/-- The first `i` buffers. -/
def done (v : Nat → Buf) (i : Nat) : List (BitVec 64 × Nat) := (List.range i).map fun j ↦ (v j).blk

/-- The live blocks once the first `i` buffers are freed. -/
def liveAfter (v : Nat → Buf) (i : Nat) (l : List (BitVec 64 × Nat)) : List (BitVec 64 × Nat) :=
  (done v i).foldl List.erase l

/-- A byte of one of the first `i` buffers. -/
def Gdone (v : Nat → Buf) (i : Nat) (a : BitVec 64) : Prop := ∃ j < i, InRange (v j).buf (v j).n a

/-- Vector `b` at byte `o` of the `GPow` in `m`: its capacity (not zero) and pointer words, its
buffer a live block of `σ` apart from the vectors and from the stack the drop uses (the `S + 16`
bytes below RSP and the return address). -/
def VecOk (σ : RtState) (m : MachineData) (S : Nat) (b : Buf) (o : Nat) : Prop :=
  KeccakF.WordAt m.dmem (hdrOf m + BitVec.ofNat 64 o) b.cap ∧
    KeccakF.WordAt m.dmem (hdrOf m + BitVec.ofNat 64 (o + 8)) b.buf ∧ b.cap ≠ 0 ∧
    b.blk ∈ σ.live ∧ Apart b.buf b.n (hdrOf m) hdrSize ∧
    Apart b.buf b.n (rspOf m - BitVec.ofNat 64 (S + 16)) (S + 24)

/-- The drop's precondition, for the runtime `rt` with a stack budget `S` for `free`: the runtime's
precondition with `16` more bytes of stack, the direction flag clear, the vectors' bytes data
memory the runtime does not own, apart from the stack, and `free`'s GOT slot; the five vectors, their
buffers distinct. -/
structure DropPre [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (v : Nat → Buf)
    (m : MachineData) : Prop where
  pre : RtPre rt (S + 16) σ m
  df : m.df = false
  hm : Mapped m.dmem (hdrOf m) hdrSize
  hnw : NoWrap (hdrOf m) hdrSize
  hap : Apart (hdrOf m) hdrSize (rspOf m - BitVec.ofNat 64 (S + 16)) (S + 24)
  hown : ∀ i < hdrSize, ¬ σ.own (hdrOf m + BitVec.ofNat 64 i)
  got : GotAt m (S + 16) [(hdrOf m, hdrSize)] ["free"]
  vec : ∀ i < 5, VecOk σ m S (v i) (off i)
  ne : ∀ i < 5, ∀ j < 5, i ≠ j → (v i).buf ≠ (v j).buf

/-- The drop's postcondition: the runtime's `RtPost` with the five buffers given back, and the live
blocks without them. -/
def DropPost [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (v : Nat → Buf)
    (m m' : MachineData) : Prop :=
  ∃ σ', RtPost rt (S + 16) σ σ' (Gdone v 5) m m' ∧ σ'.live = liveAfter v 5 σ.live ∧ m'.df = false ∧
    HoleKept m m'

/-- The regions: the 16 bytes below the entry's RSP and the return address, the vectors, `free`'s
GOT slot. -/
def regsOf [Kraken.Labels] (m0 : MachineData) : List (BitVec 64 × Nat) :=
  [(stackBelow m0 16, 16 + 8), (hdrOf m0, hdrSize), (gotAddr "free", 8)]

/-- The environment of `m` with the entry `m0`'s regions. -/
abbrev midEnv [Kraken.Labels] (m0 m : MachineData) (ret : BitVec 64) : Env :=
  Env.ofMachine m (regsOf m0) (fun _ ↦ 0) ret

/-- The state at entry. -/
def entryS : SState :=
  (init [24, 128, 8] [(.rsp, .ptr 0 16), (.rdi, .ptr 1 0)] [] []
    [(.label "free@GOTPCREL", 2, 0)]).withKnownBytes 2 0 8 (.label "free")

/-- The state at a test (`b1` to `b10`): RSP below the saved RBX, RBX the `GPow`. -/
def midS : SState :=
  (init [24, 128, 8] [(.rsp, .ptr 0 8), (.rbx, .ptr 1 0)] [] []
    [(.label "free@GOTPCREL", 2, 0)]).withKnownBytes 2 0 8 (.label "free")

/-- The test of the capacity at byte `o`. -/
def capZero (o : Nat) : SBool := .cmp .eq .W64 (.load 1 o 8) (.lit 0)

/-- A byte none of the drop's runs gives back: off its stack, the vectors, and `free`'s GOT slot. -/
def Off [Kraken.Labels] (m0 : MachineData) (S : Nat) (a : BitVec 64) : Prop :=
  ¬ scratchRet m0 (S + 16) a ∧ ¬ InRange (hdrOf m0) hdrSize a ∧ ¬ InRange (gotAddr "free") 8 a

/-- After the push: RSP 8 lower, the entry's RBX in the 8 bytes there, nothing else written, and
the runtime's precondition with `S + 8` bytes. -/
structure Pushed [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (m0 mp : MachineData) :
    Prop where
  rsp : rspOf mp = rspOf m0 - 8#64
  kept : Kept m0.dmem mp.dmem
  same : SameOutside m0.dmem mp.dmem (InRange (rspOf m0 - 8#64) 8)
  slot : KeccakF.WordAt mp.dmem (rspOf m0 - 8#64) (reg m0 .rbx)
  pre : RtPre rt (S + 8) σ mp

/-- **At a test**: RSP 8 below the entry's, RBX the `GPow`, the direction flag clear, the other
callee-saved registers the entry's, and the run's effect since the push `mp` a `Frame` that gives
back `G`, the live blocks `live`, the hole left alone. -/
structure Mid [Kraken.Labels] (rt : Runtime) (S : Nat) (σ0 : RtState) (m0 mp : MachineData)
    (G : BitVec 64 → Prop) (live : List (BitVec 64 × Nat)) (st : MachineState) : Prop where
  rsp : rspOf st.data = rspOf m0 - 8#64
  rbx : reg st.data .rbx = reg m0 .rdi
  df : st.data.df = false
  regs : ∀ r, calleeSaved r = true → r ≠ .rbx → st.data.regs.get64 r = m0.regs.get64 r
  frame : ∃ σ', Frame rt σ0 σ' (scratch mp (S + 8)) G mp st.data ∧ σ'.live = live
  hole : HoleKept mp st.data

end

set_option Elab.async false

sym_part p0 := exec b0 entryS
sym_part p1 := exec b1 midS
sym_part p2 := exec b2 midS
sym_part p3 := exec b3 midS
sym_part p4 := exec b4 midS
sym_part p5 := exec b5 midS
sym_part p6 := exec b6 midS
sym_part p7 := exec b7 midS
sym_part p8 := exec b8 midS
sym_part p9 := exec b9 midS

public section

theorem p0_exit : p0.exit = .cond (capZero 0) label_2 := by decide +kernel
theorem p0_mem : p0.out.mem = [⟨0, 8, 8, .reg .rbx⟩] := by decide +kernel
theorem p0_regs : p0.out.reg .rsp = some (.ptr 0 8) ∧ p0.out.reg .rbx = some (.ptr 1 0) ∧
    ∀ r ∈ [Reg64.rbp, .r12, .r13, .r14, .r15], p0.out.reg r = some (.reg r) := by decide +kernel

theorem p1_exit : p1.exit = .call "free" := by decide +kernel
theorem p1_mem : p1.out.mem = [⟨0, 0, 8, .retAddr⟩] := by decide +kernel
theorem p1_regs : p1.out.reg .rsp = some (.ptr 0 0) ∧ p1.out.reg .rdi = some (.load 1 (0 + 8) 8) :=
  by decide +kernel
theorem p1_keeps : keeps midS p1.out = true := by decide +kernel

theorem p2_exit : p2.exit = .cond (capZero 24) label_4 := by decide +kernel
theorem p2_mem : p2.out.mem = [] := by decide +kernel
theorem p2_rsp : p2.out.reg .rsp = some (.ptr 0 8) := by decide +kernel
theorem p2_keeps : keeps midS p2.out = true := by decide +kernel

theorem p3_exit : p3.exit = .call "free" := by decide +kernel
theorem p3_mem : p3.out.mem = [⟨0, 0, 8, .retAddr⟩] := by decide +kernel
theorem p3_regs : p3.out.reg .rsp = some (.ptr 0 0) ∧ p3.out.reg .rdi = some (.load 1 (24 + 8) 8) :=
  by decide +kernel
theorem p3_keeps : keeps midS p3.out = true := by decide +kernel

theorem p4_exit : p4.exit = .cond (capZero 48) label_6 := by decide +kernel
theorem p4_mem : p4.out.mem = [] := by decide +kernel
theorem p4_rsp : p4.out.reg .rsp = some (.ptr 0 8) := by decide +kernel
theorem p4_keeps : keeps midS p4.out = true := by decide +kernel

theorem p5_exit : p5.exit = .call "free" := by decide +kernel
theorem p5_mem : p5.out.mem = [⟨0, 0, 8, .retAddr⟩] := by decide +kernel
theorem p5_regs : p5.out.reg .rsp = some (.ptr 0 0) ∧ p5.out.reg .rdi = some (.load 1 (48 + 8) 8) :=
  by decide +kernel
theorem p5_keeps : keeps midS p5.out = true := by decide +kernel

theorem p6_exit : p6.exit = .cond (capZero 80) label_8 := by decide +kernel
theorem p6_mem : p6.out.mem = [] := by decide +kernel
theorem p6_rsp : p6.out.reg .rsp = some (.ptr 0 8) := by decide +kernel
theorem p6_keeps : keeps midS p6.out = true := by decide +kernel

theorem p7_exit : p7.exit = .call "free" := by decide +kernel
theorem p7_mem : p7.out.mem = [⟨0, 0, 8, .retAddr⟩] := by decide +kernel
theorem p7_regs : p7.out.reg .rsp = some (.ptr 0 0) ∧ p7.out.reg .rdi = some (.load 1 (80 + 8) 8) :=
  by decide +kernel
theorem p7_keeps : keeps midS p7.out = true := by decide +kernel

theorem p8_exit : p8.exit = .cond (capZero 104) label_9 := by decide +kernel
theorem p8_mem : p8.out.mem = [] := by decide +kernel
theorem p8_rsp : p8.out.reg .rsp = some (.ptr 0 8) := by decide +kernel
theorem p8_keeps : keeps midS p8.out = true := by decide +kernel

theorem p9_exit : p9.exit = .jump "free" := by decide +kernel
theorem p9_mem : p9.out.mem = [] := by decide +kernel
theorem p9_regs : p9.out.reg .rsp = some (.ptr 0 ((16 + 0 : Nat) : Int)) ∧
    p9.out.reg .rdi = some (.load 1 (104 + 8) 8) ∧ p9.out.reg .rbx = some (.load 0 8 8) ∧
    ∀ r ∈ [Reg64.rbp, .r12, .r13, .r14, .r15], p9.out.reg r = some (.reg r) := by decide +kernel

theorem entry_eq : entryOffset = b0Offset := by decide +kernel

end

public section

variable [Kraken.Labels] {m0 mp : MachineData} {S : Nat}

omit [Kraken.Labels] in
theorem stackBelow_add_8 : stackBelow m0 16 + BitVec.ofNat 64 8 = rspOf m0 - 8#64 := by
  unfold stackBelow
  bv_omega

/-! ## The facts at entry -/

/-- What the steps need of the entry, besides `Pushed`. -/
structure Ctx (rt : Runtime) (S : Nat) (σ0 : RtState) (m0 : MachineData) : Prop where
  pre : RtPre rt (S + 16) σ0 m0
  hm : Mapped m0.dmem (hdrOf m0) 128
  hnw : NoWrap (hdrOf m0) 128
  hap : Apart (hdrOf m0) 128 (rspOf m0 - BitVec.ofNat 64 (S + 16)) (S + 24)
  hown : ∀ i < 128, ¬ σ0.own (hdrOf m0 + BitVec.ofNat 64 i)
  got : GotAt m0 (S + 16) [(hdrOf m0, 128)] ["free"]

variable {rt : Runtime} {σ0 : RtState}

theorem Ctx.T (C : Ctx rt S σ0 m0) : S + 16 ≤ (rspOf m0).toNat := C.pre.1.1
theorem Ctx.top (C : Ctx rt S σ0 m0) : (rspOf m0).toNat + 8 ≤ 2 ^ 64 := C.pre.1.2.1

theorem Ctx.stk (C : Ctx rt S σ0 m0) :
    (rspOf m0 - BitVec.ofNat 64 (S + 16)).toNat = (rspOf m0).toNat - (S + 16) :=
  KeccakGkr.toNat_sub_of_le C.T

theorem Ctx.hdr_off (C : Ctx rt S σ0 m0) {i : Nat} (hi : i < 128) :
    ¬ scratchRet m0 (S + 16) (hdrOf m0 + BitVec.ofNat 64 i) := by
  have hap := C.hap
  have hnw := C.hnw
  unfold Apart NoWrap at *
  rw [C.stk] at hap
  rw [scratchRet_iff C.T C.top, toNat_add_of_lt (by omega)]
  omega

theorem Ctx.got_free (C : Ctx rt S σ0 m0) :
    NoWrap (gotAddr "free") 8 ∧ (∀ i < 8, ¬ scratchRet m0 (S + 16) (gotAddr "free" + BitVec.ofNat 64 i)) ∧
      ∀ i < 8, ¬ InRange (hdrOf m0) 128 (gotAddr "free" + BitVec.ofNat 64 i) := by
  obtain ⟨-, hnw, hgs, hga⟩ := C.got.1 "free" (List.mem_singleton_self _)
  have hgo := hga _ (List.mem_singleton_self _)
  have hhnw := C.hnw
  dsimp only at hgo
  unfold Apart NoWrap at *
  rw [C.stk] at hgs
  refine ⟨hnw, fun i hi ↦ ?_, fun i hi ↦ ?_⟩
  · rw [scratchRet_iff C.T C.top, toNat_add_of_lt (by omega)]
    omega
  · rw [Runtime.inRange_iff hhnw, toNat_add_of_lt (by omega)]
    omega

theorem Ctx.got_own (C : Ctx rt S σ0 m0) {i : Nat} (hi : i < 8) :
    ¬ σ0.own (gotAddr "free" + BitVec.ofNat 64 i) :=
  (C.pre.2.2.2.2.1.1 "free" (by decide)).2.2 i hi

/-- A vector's buffer is off the drop's stack, the vectors and the GOT slot. -/
theorem vec_off (C : Ctx rt S σ0 m0) {v : Buf} {o : Nat} (hv : VecOk σ0 m0 S v o) {a : BitVec 64}
    (ha : InRange v.buf v.n a) : Off m0 S a := by
  obtain ⟨-, -, -, hl, hh, hs⟩ := hv
  obtain ⟨-, hbw, -⟩ := C.pre.2.2.1.2.2 _ hl
  change NoWrap v.buf v.n at hbw
  have hhnw := C.hnw
  have hgap := C.pre.2.2.2.2.1.2.1 _ hl "free" (by decide)
  dsimp only [hdrSize] at hh
  refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩
  · unfold Apart NoWrap at *
    rw [C.stk] at hs
    rw [Runtime.inRange_iff hbw] at ha
    rw [scratchRet_iff C.T C.top] at h
    omega
  · unfold Apart NoWrap at *
    rw [Runtime.inRange_iff hbw] at ha
    rw [Runtime.inRange_iff hhnw] at h
    omega
  · have e : gotAddr "free" + BitVec.ofNat 64 (a - gotAddr "free").toNat = a := by
      rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]
    refine hgap _ h ?_
    rw [e]
    exact ha

/-! ## Memory at a test -/

/-- A byte that the push did not write and that neither the runtime, nor the drop's stack below the
push, nor the buffers given back cover keeps its entry value. -/
theorem Mid.get_eq {G : BitVec 64 → Prop} {live : List (BitVec 64 × Nat)} {st : MachineState}
    (M : Mid rt S σ0 m0 mp G live st) {a : BitVec 64}
    (ho : ¬ σ0.own a) (hs : ¬ scratch mp (S + 8) a) (hg : ¬ G a)
    (hm : (mp.dmem.get? a).isSome = true) : st.data.dmem.get? a = mp.dmem.get? a := by
  obtain ⟨σ', hf, -⟩ := M.frame
  exact hf.get_eq ho hs hg hm

theorem Mid.kept {G : BitVec 64 → Prop} {live : List (BitVec 64 × Nat)} {st : MachineState}
    (P : Pushed rt S σ0 m0 mp) (M : Mid rt S σ0 m0 mp G live st) : Kept m0.dmem st.data.dmem := by
  obtain ⟨σ', hf, -⟩ := M.frame
  exact fun a h ↦ hf.1 a (P.kept a h)

section
variable {G : BitVec 64 → Prop} {live : List (BitVec 64 × Nat)} {st : MachineState}

/-- The vectors' bytes at a test are the entry's. -/
theorem Mid.hdr (C : Ctx rt S σ0 m0) (P : Pushed rt S σ0 m0 mp) (M : Mid rt S σ0 m0 mp G live st)
    (hG : ∀ a, G a → Off m0 S a) {i : Nat} (hi : i < 128) :
    st.data.dmem.get? (hdrOf m0 + BitVec.ofNat 64 i) = m0.dmem.get? (hdrOf m0 + BitVec.ofNat 64 i) := by
  have hoff := C.hdr_off hi
  have hT := C.T
  have htop := C.top
  have hns : ¬ InRange (rspOf m0 - 8#64) 8 (hdrOf m0 + BitVec.ofNat 64 i) :=
    fun h ↦ hoff (slot_scratchRet hT htop h)
  rw [M.get_eq (C.hown i hi) (fun h ↦ hoff (scratch_mp P.rsp hT htop h).1)
    (fun h ↦ (hG _ h).2.1 (inRange_of_add C.hnw hi)) (P.kept _ (C.hm i hi))]
  exact P.same _ hns

/-- `free`'s GOT slot at a test holds what it held at entry. -/
theorem Mid.got (C : Ctx rt S σ0 m0) (P : Pushed rt S σ0 m0 mp) (M : Mid rt S σ0 m0 mp G live st)
    (hG : ∀ a, G a → Off m0 S a) {i : Nat} (hi : i < 8) :
    st.data.dmem.get? (gotAddr "free" + BitVec.ofNat 64 i) =
      m0.dmem.get? (gotAddr "free" + BitVec.ofNat 64 i) := by
  obtain ⟨hnw, hsr, -⟩ := C.got_free
  have hT := C.T
  have htop := C.top
  rw [M.get_eq (C.got_own hi) (fun h ↦ hsr i hi (scratch_mp P.rsp hT htop h).1)
    (fun h ↦ (hG _ h).2.2 (inRange_of_add hnw hi))
    (P.kept _ (C.got.mapped (List.mem_singleton_self _) i hi))]
  exact P.same _ fun h ↦ hsr i hi (slot_scratchRet hT htop h)

/-- The bytes at and above the entry's RSP at a test are the entry's. -/
theorem Mid.ret (C : Ctx rt S σ0 m0) (P : Pushed rt S σ0 m0 mp) (M : Mid rt S σ0 m0 mp G live st)
    (hG : ∀ a, G a → Off m0 S a) {j : Nat} (hj : j < 8) :
    st.data.dmem.get? (rspOf m0 + BitVec.ofNat 64 j) = m0.dmem.get? (rspOf m0 + BitVec.ofNat 64 j) := by
  have hT := C.T
  have htop := C.top
  have hsr := ret_scratchRet hT htop hj
  have hmap : (m0.dmem.get? (rspOf m0 + BitVec.ofNat 64 j)).isSome = true := by
    have := C.pre.1.2.2 (S + 16 + j) (by omega)
    rwa [show rspOf m0 - BitVec.ofNat 64 (S + 16) + BitVec.ofNat 64 (S + 16 + j) =
      rspOf m0 + BitVec.ofNat 64 j from BitVec.eq_of_toNat_eq (by
        rw [toNat_add_of_lt (by rw [C.stk]; omega), C.stk, toNat_add_of_lt (by omega)]; omega)] at this
  rw [M.get_eq (C.pre.2.2.2.1 _ hsr) (ret_not_scratch_mp P.rsp hT htop hj)
    (fun h ↦ (hG _ h).1 hsr) (P.kept _ hmap)]
  exact P.same _ (ret_not_slot hT htop hj)

/-- The saved RBX at a test. -/
theorem Mid.slot (C : Ctx rt S σ0 m0) (P : Pushed rt S σ0 m0 mp) (M : Mid rt S σ0 m0 mp G live st)
    (hG : ∀ a, G a → Off m0 S a) :
    KeccakF.WordAt st.data.dmem (rspOf m0 - 8#64) (reg m0 .rbx) := by
  have hT := C.T
  have htop := C.top
  refine BytesAt.of_same P.slot fun i hi ↦ ?_
  simp only [List.length_map, List.length_range] at hi
  have hin : InRange (rspOf m0 - 8#64) 8 (rspOf m0 - 8#64 + BitVec.ofNat 64 i) := by
    rw [slot_iff (by omega), toNat_add_of_lt (by rw [KeccakGkr.toNat_sub_of_le (by omega)]; omega),
      KeccakGkr.toNat_sub_of_le (by omega)]
    omega
  have hsr := slot_scratchRet hT htop hin
  refine M.get_eq (C.pre.2.2.2.1 _ hsr) (fun h ↦ (scratch_mp P.rsp hT htop h).2.1 hin)
    (fun h ↦ (hG _ h).1 hsr) ?_
  rw [P.slot i (by simp [hi])]
  rfl

/-- The environment at a test is well formed. -/
theorem Mid.wf (C : Ctx rt S σ0 m0) (hk : Kept m0.dmem st.data.dmem) (ret : BitVec 64) :
    (midEnv m0 st.data ret).WF := by
  obtain ⟨hgnw, -, -⟩ := C.got_free
  obtain ⟨-, -, hgs, hga⟩ := C.got.1 "free" (List.mem_singleton_self _)
  have hgo := hga _ (List.mem_singleton_self _)
  have hT := C.T
  have htop := C.top
  have hap := C.hap
  have hhnw := C.hnw
  refine Env.wf_of ⟨⟨fun i hi ↦ hk _ ?_, ?_⟩, ⟨fun i hi ↦ hk _ (C.hm i hi), hhnw⟩,
    ⟨fun i hi ↦ hk _ (C.got.mapped (List.mem_singleton_self _) i hi), hgnw⟩, trivial⟩ ?_
  · have := C.pre.1.2.2 (S + i) (by omega)
    rwa [show rspOf m0 - BitVec.ofNat 64 (S + 16) + BitVec.ofNat 64 (S + i) =
      stackBelow m0 16 + BitVec.ofNat 64 i from BitVec.eq_of_toNat_eq (by
        rw [toNat_add_of_lt (by rw [C.stk]; omega), C.stk,
          toNat_add_of_lt (by rw [stackBelow_toNat (by omega)]; omega), stackBelow_toNat (by omega)]
        omega)] at this
  · unfold NoWrap; rw [stackBelow_toNat (by omega)]; omega
  · dsimp only at hgo
    unfold Apart NoWrap at *
    rw [C.stk] at hap hgs
    refine .cons (fun e he ↦ ?_) (.cons (fun e he ↦ ?_) (.cons (fun _ h ↦ absurd h List.not_mem_nil) .nil))
    · rcases List.mem_cons.mp he with rfl | he
      · show Apart (stackBelow m0 16) (16 + 8) (hdrOf m0) 128
        unfold Apart
        rw [stackBelow_toNat (by omega)]
        omega
      · rw [List.mem_singleton] at he
        subst he
        show Apart (stackBelow m0 16) (16 + 8) (gotAddr "free") 8
        unfold Apart
        rw [stackBelow_toNat (by omega)]
        omega
    · rw [List.mem_singleton] at he
      subst he
      show Apart (hdrOf m0) 128 (gotAddr "free") 8
      unfold Apart
      omega

/-- **At a test, `midS` describes the machine.** -/
theorem Mid.match (C : Ctx rt S σ0 m0) (P : Pushed rt S σ0 m0 mp) (M : Mid rt S σ0 m0 mp G live st)
    (hG : ∀ a, G a → Off m0 S a) (ret : BitVec 64) : Match (midEnv m0 st.data ret) midS st.data := by
  have hb := match_ofMachine (m := st.data) (regions := regsOf m0) (vars := fun _ ↦ 0) (ret := ret)
    (sregions := [24, 128, 8]) (known := [(.rsp, .ptr 0 8), (.rbx, .ptr 1 0)]) (labels := [])
    (bounds := []) (aliases := [(.label "free@GOTPCREL", 2, 0)]) ⟨rfl, rfl, rfl, trivial⟩
    ⟨?_, ?_, trivial⟩ trivial trivial ⟨(BitVec.add_zero _).symm, trivial⟩
  · apply hb.withKnownBytes (r := 2) (off := 0) (n := 8) (v := .label "free")
    intro i hi
    simp only [Env.ofMachine_mem0, Env.base_ofMachine_eq, regsOf, List.getElem?_cons_succ,
      List.getElem?_cons_zero, Option.map_some, Option.getD_some, Nat.zero_add, Sym.eval]
    rw [M.got C P hG hi]
    exact C.got.byte (List.mem_singleton_self _) hi
  · show rspOf st.data = stackBelow m0 16 + BitVec.ofInt 64 8
    rw [M.rsp, ptr8]
  · show reg st.data .rbx = hdrOf m0 + BitVec.ofInt 64 0
    rw [M.rbx]
    exact (BitVec.add_zero _).symm

theorem Mid.load (C : Ctx rt S σ0 m0) (P : Pushed rt S σ0 m0 mp) (M : Mid rt S σ0 m0 mp G live st)
    (hG : ∀ a, G a → Off m0 S a) (ret : BitVec 64) {o : Nat} (ho : o + 8 ≤ 128) {w : BitVec 64}
    (hw : KeccakF.WordAt m0.dmem (hdrOf m0 + BitVec.ofNat 64 o) w) :
    (midEnv m0 st.data ret).load 1 o 8 = w := by
  refine KeccakF.load_of_wordAt (BytesAt.of_same hw fun i hi ↦ ?_)
  simp only [List.length_map, List.length_range] at hi
  show st.data.dmem.get? (hdrOf m0 + BitVec.ofNat 64 o + BitVec.ofNat 64 i) =
    m0.dmem.get? (hdrOf m0 + BitVec.ofNat 64 o + BitVec.ofNat 64 i)
  rw [show hdrOf m0 + BitVec.ofNat 64 o + BitVec.ofNat 64 i = hdrOf m0 + BitVec.ofNat 64 (o + i) by
    rw [BitVec.ofNat_add, BitVec.add_assoc]]
  exact M.hdr C P hG (by omega)

theorem Mid.weaken (M : Mid rt S σ0 m0 mp G live st) {G' : BitVec 64 → Prop}
    {live' : List (BitVec 64 × Nat)} (hG : ∀ a, G a → G' a) (hl : live' = live) :
    Mid rt S σ0 m0 mp G' live' st := by
  obtain ⟨σ', hf, hl'⟩ := M.frame
  exact ⟨M.rsp, M.rbx, M.df, M.regs, ⟨σ', hf.mono (fun _ h ↦ h) hG, hl'.trans hl.symm⟩, M.hole⟩

end

end

/-! ## The steps -/

public section

variable {m0 mp : MachineData} {S : Nat} {rt : Runtime} {σ0 : RtState}

section
variable [Host] {k : Nat} {G : BitVec 64 → Prop} {live : List (BitVec 64 × Nat)} {st : MachineState}

/-- **A test of a capacity**: from a test with memory unchanged, the capacity zero takes the branch
to `l`, otherwise the run falls through; `Mid` holds either way. -/
theorem test_step (C : Ctx rt S σ0 m0) (P : Pushed rt S σ0 m0 mp) (hdk : DfKept)
    {bt : List Directive} {kt : Nat} {S' : SState} {o : Nat} {l : Label} {v : Buf}
    (hk : bt.IsInfixAt Host.prog kt) (hx : exec bt midS = some (S', .cond (capZero o) l))
    (hmem : S'.mem = []) (hrsp : S'.reg .rsp = some (.ptr 0 8)) (hkeep : keeps midS S' = true)
    (ho : o + 8 ≤ 128) (hw : KeccakF.WordAt m0.dmem (hdrOf m0 + BitVec.ofNat 64 o) v.cap)
    (hpc : st.pc = Host.addrOf kt) (M : Mid rt S σ0 m0 mp G live st)
    (hG : ∀ a, G a → Off m0 S a) :
    Eventually (step1 Host.exe) (fun st' ↦ ((v.cap = 0 ∧ st'.pc = Kraken.label! l) ∨
      (v.cap ≠ 0 ∧ st'.pc = Host.addrOf (kt + bt.length))) ∧ Mid rt S σ0 m0 mp G live st') st := by
  have hm := M.match C P hG 0
  have hwf := Mid.wf C (M.kept P) 0
  refine df_then hdk (exec_at (R := fun st' ↦ Match (midEnv m0 st.data 0) S' st'.data ∧
      PcOk (midEnv m0 st.data 0) (.cond (capZero o) l) (Host.addrOf (kt + bt.length)) st') hk hx hwf
    (fun _ h ↦ by cases h) hpc hm fun st' h1 h2 ↦ .done _ ⟨h1, h2⟩) fun st' ⟨hm', hpc'⟩ hdf ↦ .done _ ?_
  have hd : st'.data.dmem = st.data.dmem := hm'.dmem_eq hwf hmem
  have hsv := hm.saved hm' hwf rfl hkeep
  have hcap : (capZero o).eval (midEnv m0 st.data 0) = (v.cap == 0) := by
    simp only [capZero, SBool.eval, Sym.eval, CmpOp.apply, low_W64, M.load C P hG 0 ho hw]
    rfl
  simp only [PcOk, hcap] at hpc'
  refine ⟨?_, ⟨?_, ?_, ?_, fun r hr hne ↦ ?_, ?_, ?_⟩⟩
  · by_cases hc : v.cap = 0
    · simp only [hc, beq_self_eq_true, ↓reduceIte] at hpc'
      exact .inl ⟨hc, hpc'⟩
    · simp only [beq_iff_eq, hc, ↓reduceIte] at hpc'
      exact .inr ⟨hc, hpc'⟩
  · show st'.data.regs.get64 .rsp = _
    rw [hm'.regs .rsp _ hrsp]
    exact ptr8
  · show st'.data.regs.get64 .rbx = _
    rw [hsv.1 .rbx rfl]
    exact M.rbx
  · rw [hdf]; exact M.df
  · rw [hsv.1 r hr]; exact M.regs r hr hne
  · obtain ⟨σ', hf, hl⟩ := M.frame
    exact ⟨σ', hf.congr hd, hl⟩
  · exact fun p hp hn ↦ by rw [hd]; exact M.hole p hp hn

/-- **A call of `free` on a vector's buffer**: from a test's fall-through, `free` takes the buffer
back and returns past the call, `Mid` with the buffer given back and no longer live. -/
theorem call_step (C : Ctx rt S σ0 m0) (P : Pushed rt S σ0 m0 mp) (hdk : DfKept)
    (hfree : FreeSpec rt S) {bc : List Directive} {kc : Nat} {S' : SState} {o : Nat} {v : Buf}
    (hk : bc.IsInfixAt Host.prog kc) (hx : exec bc midS = some (S', .call "free"))
    (hmem : S'.mem = [⟨0, 0, 8, .retAddr⟩]) (hrsp : S'.reg .rsp = some (.ptr 0 0))
    (hrdi : S'.reg .rdi = some (.load 1 (o + 8) 8)) (hkeep : keeps midS S' = true)
    (ho : o + 16 ≤ 128) (hw : KeccakF.WordAt m0.dmem (hdrOf m0 + BitVec.ofNat 64 (o + 8)) v.buf)
    (hl : (v.buf, v.n) ∈ live)
    (hpc : st.pc = Host.addrOf kc) (M : Mid rt S σ0 m0 mp G live st)
    (hG : ∀ a, G a → Off m0 S a) :
    Eventually (step1 Host.exe) (fun st' ↦ st'.pc = Host.addrOf (kc + bc.length) ∧
      Mid rt S σ0 m0 mp (fun a ↦ G a ∨ InRange v.buf v.n a) (live.erase (v.buf, v.n)) st') st := by
  let ret := (Host.addrOf (kc + bc.length)).toBitVec
  have hm := M.match C P hG ret
  have hwf := Mid.wf C (M.kept P) ret
  have hT := C.T
  have htop := C.top
  obtain ⟨σ', hf, hlive⟩ := M.frame
  refine df_then hdk (exec_at (R := fun st' ↦ Match (midEnv m0 st.data ret) S' st'.data ∧
      PcOk (midEnv m0 st.data ret) (.call "free") (Host.addrOf (kc + bc.length)) st') hk hx hwf
    (fun _ _ ↦ rfl) hpc hm fun st' h1 h2 ↦ .done _ ⟨h1, h2⟩) fun st2 ⟨hm2, hpc2⟩ hdf2 ↦ ?_
  have hsv := hm.saved hm2 hwf rfl hkeep
  have hrsp2 : rspOf st2.data = rspOf st.data - 8#64 := by
    show st2.data.regs.get64 .rsp = _
    rw [hm2.regs .rsp _ hrsp, M.rsp]
    show stackBelow m0 16 + BitVec.ofInt 64 0 = _
    unfold stackBelow
    rw [show BitVec.ofInt 64 0 = 0#64 by decide]
    bv_omega
  have hrdi2 : reg st2.data .rdi = v.buf := by
    show st2.data.regs.get64 .rdi = _
    rw [hm2.regs .rdi _ hrdi]
    exact M.load C P hG ret (by omega) hw
  -- The call's return address, the only write.
  have hso : SameOutside st.data.dmem st2.data.dmem (InRange (rspOf st.data - 8#64) 8) := by
    intro q hq
    refine hm2.get?_mem0 hwf fun ⟨w, hw', b, sz, hbs, h1, h2⟩ ↦ hq ?_
    rw [hmem, List.mem_singleton] at hw'
    subst hw'
    have hb : b = stackBelow m0 16 := by
      simp only [midEnv, Env.ofMachine_regions, regsOf, List.getElem?_cons_zero,
        Option.some.injEq, Prod.mk.injEq] at hbs
      exact hbs.1.symm
    subst hb
    rw [M.rsp]
    unfold InRange stackBelow at *
    simp only at h1 h2
    generalize rspOf m0 = r at *
    bv_omega
  -- The runtime's precondition at the test, then at `free`'s entry.
  have hGmp : ∀ p, G p → ¬ scratchRet mp (S + 8) p := fun p h h' ↦
    (hG p h).1 (scratchRet_mp P.rsp hT htop h')
  have hpre1 : RtPre rt (S + 8) σ' st.data :=
    RtPre.of_frame P.pre hf (M.rsp.trans P.rsp.symm) le_rfl hGmp
  have hpre2 : RtPre rt S σ' st2.data := RtPre.of_push (j := 8) hpre1 hrsp2 hsv.2 hso
  have hf1 : Frame rt σ' σ' (InRange (rspOf st.data - 8#64) 8) (fun _ ↦ False) st.data st2.data :=
    Frame.of_writes hpre1 hsv.2 hso fun q hq ↦ by
      have h1 := hpre1.1.1
      have h2 := hpre1.1.2.1
      rw [inRange_num (KeccakGkr.toNat_sub_of_le (by omega)) (by omega)] at hq
      rw [scratchRet_iff h1 h2]
      omega
  have hh2 : HoleKept st.data st2.data :=
    holeKept_of_writes hpre1 hso fun q hq ↦ by
      have h1 := hpre1.1.1
      have h2 := hpre1.1.2.1
      rw [inRange_num (KeccakGkr.toNat_sub_of_le (by omega)) (by omega)] at hq
      rw [scratchRet_iff h1 h2]
      omega
  have hdf2' : st2.data.df = false := hdf2.trans M.df
  refine free_call (n := v.n) hfree hpc2.1 hpre2 hdf2' (by rw [hrdi2, hlive]; exact hl)
    fun st3 σ'' hpc3 hrsp3 hsv3 hdf3 hf3 hl3 hh3 ↦
      .done _ ⟨?_, ?_, ?_, hdf3, fun r hr hne ↦ ?_, ?_, (M.hole.trans hh2).trans hh3⟩
  · rw [hpc3, hpc2.2]
  · rw [hrsp3, hrsp2, M.rsp]
    bv_omega
  · show st3.data.regs.get64 .rbx = _
    rw [hsv3.1 .rbx rfl, hsv.1 .rbx rfl]
    exact M.rbx
  · rw [hsv3.1 r hr, hsv.1 r hr]
    exact M.regs r hr hne
  · refine ⟨σ'', ((hf.trans hf1).trans hf3).mono (fun q hq ↦ ?_) (fun q hq ↦ ?_), ?_⟩
    · rcases hq with (hq | hq) | hq
      · exact hq
      · have ep : (rspOf mp).toNat = (rspOf m0).toNat - 8 := by
          rw [P.rsp, KeccakGkr.toNat_sub_of_le (by omega)]
        rw [M.rsp, ← P.rsp, inRange_num (KeccakGkr.toNat_sub_of_le (by omega)) (by omega), ep] at hq
        rw [scratch_iff (by omega), ep]
        omega
      · have e2 : (rspOf st2.data).toNat = (rspOf m0).toNat - 16 := by
          rw [hrsp2, M.rsp, KeccakGkr.toNat_sub_of_le (by rw [KeccakGkr.toNat_sub_of_le (by omega)]; omega),
            KeccakGkr.toNat_sub_of_le (by omega)]
          omega
        have ep : (rspOf mp).toNat = (rspOf m0).toNat - 8 := by
          rw [P.rsp, KeccakGkr.toNat_sub_of_le (by omega)]
        rw [scratch_iff (by omega), e2] at hq
        rw [scratch_iff (by omega), ep]
        omega
    · rcases hq with (hq | hq) | hq
      · exact .inl hq
      · exact hq.elim
      · rw [hrdi2] at hq
        exact .inr hq
    · rw [hl3, hrdi2, hlive]


end

section
variable [Host] {k : Nat} {v : Nat → Buf}

/-- The drop's end: back at the entry's return address, RSP 8 above, `DropPost`. -/
def Done (rt : Runtime) (S : Nat) (σ0 : RtState) (v : Nat → Buf) (m0 : MachineData)
    (st : MachineState) : Prop :=
  st.pc = retOf m0 ∧ rspOf st.data = rspOf m0 + 8#64 ∧ DropPost rt S σ0 v m0 st.data

/-- The writes before a test: the saved RBX and the scratch stack of the calls so far. -/
theorem w_mid {a : BitVec 64} (C : Ctx rt S σ0 m0) (P : Pushed rt S σ0 m0 mp)
    (h : (InRange (rspOf m0 - 8#64) 8 a ∨ scratch mp (S + 8) a)) : scratch m0 (S + 16) a :=
  h.elim (slot_scratch C.T) fun h ↦ (scratch_mp P.rsp C.T C.top h).2.2

/-- The effect from the entry to a test. -/
theorem Mid.frame0 {G : BitVec 64 → Prop} {live : List (BitVec 64 × Nat)} {st : MachineState}
    (C : Ctx rt S σ0 m0) (P : Pushed rt S σ0 m0 mp) (M : Mid rt S σ0 m0 mp G live st) :
    ∃ σ', Frame rt σ0 σ' (scratch m0 (S + 16)) G m0 st.data ∧ σ'.live = live := by
  obtain ⟨σ', hf, hl⟩ := M.frame
  refine ⟨σ', ((Frame.of_writes C.pre P.kept P.same fun _ h ↦ slot_scratchRet C.T C.top h).trans
    hf).mono (fun _ h ↦ w_mid C P h) (fun _ h ↦ h.elim False.elim id), hl⟩

/-- The hole from the entry to a test. -/
theorem Mid.hole0 {G : BitVec 64 → Prop} {live : List (BitVec 64 × Nat)} {st : MachineState}
    (C : Ctx rt S σ0 m0) (P : Pushed rt S σ0 m0 mp) (M : Mid rt S σ0 m0 mp G live st) :
    HoleKept m0 st.data :=
  (holeKept_of_writes C.pre P.same fun _ h ↦ slot_scratchRet C.T C.top h).trans M.hole

/-- RBX restored from its slot by a block that reads it at offset 8 of region 0. -/
theorem rbx_restored {G : BitVec 64 → Prop} {live : List (BitVec 64 × Nat)} {st : MachineState}
    (C : Ctx rt S σ0 m0) (P : Pushed rt S σ0 m0 mp) (M : Mid rt S σ0 m0 mp G live st)
    (hG : ∀ a, G a → Off m0 S a) : (midEnv m0 st.data 0).load 0 8 8 = reg m0 .rbx := by
  refine KeccakF.load_of_wordAt ?_
  show KeccakF.WordAt st.data.dmem (stackBelow m0 16 + BitVec.ofNat 64 8) _
  rw [stackBelow_add_8]
  exact M.slot C P hG

/-- `RtPost` with more given to the runtime. -/
theorem RtPost.mono_gift {T : Nat} {σ σ' : RtState} {G G' : BitVec 64 → Prop} {m m' : MachineData}
    (h : RtPost rt T σ σ' G m m') (hG : ∀ p, G p → G' p) : RtPost rt T σ σ' G' m m' := by
  obtain ⟨hs, hinv, hla, hso, ho, hgs⟩ := h
  refine ⟨hs, hinv, hla, fun p hp ↦ hso p fun h ↦ hp ?_, fun p hp ↦ ?_, hgs⟩
  · rcases h with h | h | h | h
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr (.inl (hG p h)))
    · exact .inr (.inr (.inr h))
  · rcases ho p hp with h | h | h
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr (hG p h))

/-- **A tail call of `free`** on a live block, at a state with the entry's RSP, callee-saved
registers and return address, and the run's effect since the entry a `Frame`: `free` returns to
the entry's caller with the drop's `RtPost`, the block given back too and no longer live. -/
theorem tail_free (C : Ctx rt S σ0 m0) (hfree : FreeSpec rt S) {G : BitVec 64 → Prop} {σ' : RtState}
    {st5 : MachineState} (hpc : st5.pc = Kraken.label! "free") (ersp : rspOf st5.data = rspOf m0)
    (hsv : ∀ r, calleeSaved r = true → st5.data.regs.get64 r = m0.regs.get64 r)
    (hdf : st5.data.df = false) (hf : Frame rt σ0 σ' (scratch m0 (S + 16)) G m0 st5.data)
    (hhk : HoleKept m0 st5.data)
    (hG : ∀ a, G a → ¬ scratchRet m0 (S + 16) a) (hret : retOf st5.data = retOf m0) {n : Nat}
    (hl : (reg st5.data .rdi, n) ∈ σ'.live) :
    Eventually (step1 Host.exe) (fun st ↦ st.pc = retOf m0 ∧ rspOf st.data = rspOf m0 + 8#64 ∧
      ∃ σ'', RtPost rt (S + 16) σ0 σ'' (fun a ↦ G a ∨ InRange (reg st5.data .rdi) n a) m0 st.data ∧
        σ''.live = σ'.live.erase (reg st5.data .rdi, n) ∧ st.data.df = false ∧
        HoleKept m0 st.data) st5 := by
  have hT := C.T
  have hpre : RtPre rt S σ' st5.data := RtPre.of_frame C.pre hf ersp (by omega) hG
  refine free_call hfree hpc hpre hdf hl
    fun st6 σ'' hpc6 hrsp6 hsv6 hdf6 hf6 hl6 hhk6 ↦ .done _ ⟨by rw [hpc6, hret], by rw [hrsp6, ersp], σ'',
      RtPost.of_frame (fun r hr ↦ (hsv6.1 r hr).trans (hsv r hr))
        ((hf.trans hf6).mono (fun q hq ↦ ?_) fun _ h ↦ h) fun _ h ↦ h, hl6, hdf6, hhk.trans hhk6⟩
  rcases hq with hq | hq
  · exact hq
  · rw [scratch_iff (by rw [ersp]; omega), ersp] at hq
    rw [scratch_iff hT]
    omega

/-- **After the push**, the entry block's state (RBX pushed to the slot below the return address,
RBX the block, the other callee-saved registers kept): `Pushed`, and `Mid` with nothing freed. -/
theorem pushed_of {G : BitVec 64 → Prop} (C : Ctx rt S σ0 m0) (hwf : (midEnv m0 m0 0).WF)
    {S0 : SState} {st1 : MachineState} (hm1 : Match (midEnv m0 m0 0) S0 st1.data)
    (hmem : S0.mem = [⟨0, 8, 8, .reg .rbx⟩]) (hrsp : S0.reg .rsp = some (.ptr 0 8))
    (hrbx : S0.reg .rbx = some (.ptr 1 0))
    (hkr : ∀ r ∈ [Reg64.rbp, .r12, .r13, .r14, .r15], S0.reg r = some (.reg r))
    (hdf1 : st1.data.df = false) :
    Pushed rt S σ0 m0 st1.data ∧ Mid rt S σ0 m0 st1.data G σ0.live st1 := by
  have hb0 : (midEnv m0 m0 0).regions[0]? = some (stackBelow m0 16, 16 + 8) := rfl
  have ersp : rspOf st1.data = rspOf m0 - 8#64 := by
    show st1.data.regs.get64 .rsp = _
    rw [hm1.regs .rsp _ hrsp]
    exact ptr8
  have hso : SameOutside m0.dmem st1.data.dmem (InRange (rspOf m0 - 8#64) 8) := by
    intro q hq
    refine hm1.get?_mem0 hwf fun ⟨w, hw', b, sz, hbs, h1, h2⟩ ↦ hq ?_
    rw [hmem, List.mem_singleton] at hw'
    subst hw'
    rw [hb0] at hbs
    cases hbs
    unfold InRange stackBelow at *
    simp only at h1 h2
    generalize rspOf m0 = r at *
    bv_omega
  have hslot : KeccakF.WordAt st1.data.dmem (rspOf m0 - 8#64) (reg m0 .rbx) := by
    have := hm1.bytesAt_write hb0 (o := 8) (n := 8) (by decide) (v := .reg .rbx)
      fun i hi ↦ by rw [hmem]; exact findWrite_head hi
    rwa [stackBelow_add_8] at this
  have hkept : Kept m0.dmem st1.data.dmem := hm1.kept hwf
  have P : Pushed rt S σ0 m0 st1.data :=
    ⟨ersp, hkept, hso, hslot, RtPre.of_push (j := 8) (S := S + 8) (σ := σ0)
      (show RtPre rt (S + 8 + 8) σ0 m0 by rw [show S + 8 + 8 = S + 16 by omega]; exact C.pre) ersp
      hkept hso⟩
  refine ⟨P, ersp, ?_, hdf1, fun r hr hne ↦ ?_, ⟨σ0, Frame.refl P.pre, rfl⟩, HoleKept.refl _⟩
  · show st1.data.regs.get64 .rbx = _
    rw [hm1.regs .rbx _ hrbx]
    exact BitVec.add_zero _
  · rw [hm1.regs r _ (hkr r (calleeSaved_other hr hne))]
    rfl

/-- The environment at entry describes the machine. -/
theorem match_entry (C : Ctx rt S σ0 m0) : Match (midEnv m0 m0 0) entryS m0 := by
  have hb := match_ofMachine (m := m0) (regions := regsOf m0) (vars := fun _ ↦ 0) (ret := 0)
    (sregions := [24, 128, 8]) (known := [(.rsp, .ptr 0 16), (.rdi, .ptr 1 0)]) (labels := [])
    (bounds := []) (aliases := [(.label "free@GOTPCREL", 2, 0)]) ⟨rfl, rfl, rfl, trivial⟩
    ⟨?_, ?_, trivial⟩ trivial trivial ⟨(BitVec.add_zero _).symm, trivial⟩
  · apply hb.withKnownBytes (r := 2) (off := 0) (n := 8) (v := .label "free")
    intro i hi
    simp only [Env.ofMachine_mem0, Env.base_ofMachine_eq, regsOf, List.getElem?_cons_succ,
      List.getElem?_cons_zero, Option.map_some, Option.getD_some, Nat.zero_add, Sym.eval]
    exact C.got.byte (List.mem_singleton_self _) hi
  · show rspOf m0 = stackBelow m0 16 + BitVec.ofInt 64 16
    unfold stackBelow
    rw [show BitVec.ofInt 64 16 = 16#64 by decide]
    bv_omega
  · show reg m0 .rdi = hdrOf m0 + BitVec.ofInt 64 0
    exact (BitVec.add_zero _).symm


end

/-! ## The five buffers -/

theorem off_le {i : Nat} (hi : i < 5) : off i + 24 ≤ 128 := by
  interval_cases i <;> decide

theorem done_succ (v : Nat → Buf) (i : Nat) : done v (i + 1) = done v i ++ [(v i).blk] := by
  simp [done, List.range_succ]

theorem liveAfter_succ (v : Nat → Buf) (i : Nat) (l : List (BitVec 64 × Nat)) :
    liveAfter v (i + 1) l = (liveAfter v i l).erase (v i).blk := by
  simp [liveAfter, done_succ, List.foldl_append]

theorem gdone_succ {v : Nat → Buf} {i : Nat} {a : BitVec 64} :
    Gdone v i a ∨ InRange (v i).buf (v i).n a → Gdone v (i + 1) a := by
  rintro (⟨j, hj, h⟩ | h)
  · exact ⟨j, by omega, h⟩
  · exact ⟨i, by omega, h⟩

theorem mem_liveAfter {v : Nat → Buf} {b : BitVec 64 × Nat} {l : List (BitVec 64 × Nat)}
    (hb : b ∈ l) : ∀ i, (∀ j < i, (v j).blk ≠ b) → b ∈ liveAfter v i l
  | 0, _ => hb
  | i + 1, h => by
    rw [liveAfter_succ]
    exact (List.mem_erase_of_ne (h i (by omega)).symm).mpr
      (mem_liveAfter hb i fun j hj ↦ h j (by omega))

section
variable [Host] {k : Nat} {v : Nat → Buf} {st : MachineState}

/-- **A test and a call**: vector `i`'s capacity tested (not zero: the run falls through), then its
buffer freed; `Mid` with `i + 1` buffers given back. -/
theorem pair_step (C : Ctx rt S σ0 m0) (P : Pushed rt S σ0 m0 mp) (hdk : DfKept)
    (hfree : FreeSpec rt S) {i : Nat} (hi : i < 5) (hv : VecOk σ0 m0 S (v i) (off i))
    (hmem : (v i).blk ∈ liveAfter v i σ0.live) (hG : ∀ a, Gdone v (i + 1) a → Off m0 S a)
    {bt bc : List Directive} {kt : Nat} {S1 S2 : SState} {l : Label}
    (hkt : bt.IsInfixAt Host.prog kt) (hxt : exec bt midS = some (S1, .cond (capZero (off i)) l))
    (hm1 : S1.mem = []) (hr1 : S1.reg .rsp = some (.ptr 0 8)) (hk1 : keeps midS S1 = true)
    (hkc : bc.IsInfixAt Host.prog (kt + bt.length)) (hxc : exec bc midS = some (S2, .call "free"))
    (hm2 : S2.mem = [⟨0, 0, 8, .retAddr⟩]) (hr2 : S2.reg .rsp = some (.ptr 0 0))
    (hrdi : S2.reg .rdi = some (.load 1 (off i + 8) 8)) (hk2 : keeps midS S2 = true)
    (hpc : st.pc = Host.addrOf kt)
    (M : Mid rt S σ0 m0 mp (Gdone v i) (liveAfter v i σ0.live) st) :
    Eventually (step1 Host.exe) (fun st' ↦ st'.pc = Host.addrOf (kt + bt.length + bc.length) ∧
      Mid rt S σ0 m0 mp (Gdone v (i + 1)) (liveAfter v (i + 1) σ0.live) st') st := by
  have hGi : ∀ a, Gdone v i a → Off m0 S a := fun a h ↦ hG a (gdone_succ (.inl h))
  have ho := off_le hi
  refine Eventually.bind (test_step C P hdk hkt hxt hm1 hr1 hk1 (by omega) hv.1 hpc M hGi)
    fun st1 ⟨hbr, M1⟩ ↦ ?_
  rcases hbr with ⟨hc, -⟩ | ⟨-, hpc1⟩
  · exact absurd hc hv.2.2.1
  refine Eventually.mono (call_step C P hdk hfree hkc hxc hm2 hr2 hrdi hk2 (by omega) hv.2.1 hmem
    hpc1 M1 hGi) fun st2 ⟨h1, M2⟩ ↦ ⟨h1, M2.weaken (fun _ h ↦ gdone_succ h) (liveAfter_succ v i _)⟩

/-- **The drop meets its contract**, five buffers given back, using `free`'s (`FreeSpec`). -/
theorem drop_spec (hp : Placed code k) (hdk : DfKept) (hfree : FreeSpec rt S) (σ : RtState)
    (v : Nat → Buf) : Spec (Kraken.label! entryLabel) (DropPre rt S σ v) (DropPost rt S σ v) := by
  intro m0 D
  have C : Ctx rt S σ m0 := ⟨D.pre, D.hm, D.hnw, D.hap, D.hown, D.got⟩
  have hG5 : ∀ a, Gdone v 5 a → Off m0 S a := fun a ⟨j, hj, h⟩ ↦ vec_off C (D.vec j hj) h
  have hG : ∀ i ≤ 5, ∀ a, Gdone v i a → Off m0 S a := fun i hi a ⟨j, hj, h⟩ ↦
    hG5 a ⟨j, by omega, h⟩
  have hmem : ∀ i < 5, (v i).blk ∈ liveAfter v i σ.live := fun i hi ↦
    mem_liveAfter (D.vec i hi).2.2.2.1 i fun j hj e ↦
      D.ne j (by omega) i hi (by omega) (congrArg Prod.fst e)
  have hT := C.T
  have htop := C.top
  rw [hp.label entry_at, entry_eq]
  have hwf := Mid.wf C (st := ⟨m0, Host.addrOf k⟩) (fun _ h ↦ h) 0
  have hk0 : b0.IsInfixAt Host.prog (k + b0Offset) := b0_in_code.trans hp.1 (List.cons_ne_nil _ _)
  refine df_then hdk (exec_then (R := fun st ↦ Match (midEnv m0 m0 0) p0.out st.data ∧
      PcOk (midEnv m0 m0 0) p0.exit (Host.addrOf (k + b0Offset + b0.length)) st) hk0 p0.run hwf
    (fun _ h ↦ by rw [p0_exit] at h; cases h) (match_entry C) fun st h1 h2 ↦ .done _ ⟨h1, h2⟩)
    fun st1 ⟨hm1, hpc1⟩ hdf1 ↦ ?_
  rw [p0_exit] at hpc1
  obtain ⟨hrsp0, hrbx0, hkr0⟩ := p0_regs
  obtain ⟨P, M⟩ := pushed_of (G := Gdone v 0) C hwf hm1 p0_mem hrsp0 hrbx0 hkr0 (hdf1.trans D.df)
  have hcap : (capZero 0).eval (midEnv m0 m0 0) = ((v 0).cap == 0) := by
    simp only [capZero, SBool.eval, Sym.eval, CmpOp.apply, low_W64,
      KeccakF.load_of_wordAt (env := midEnv m0 m0 0) (r := 1) (off := 0) (D.vec 0 (by decide)).1]
    rfl
  simp only [PcOk, hcap, beq_iff_eq, (D.vec 0 (by decide)).2.2.1, ↓reduceIte] at hpc1
  rw [Nat.add_assoc, b0_next] at hpc1
  -- `b1`: the first buffer.
  have hk1 : b1.IsInfixAt Host.prog (k + b1Offset) := b1_in_code.trans hp.1 (List.cons_ne_nil _ _)
  refine Eventually.bind (call_step C P hdk hfree hk1 (p1_exit ▸ p1.run) p1_mem p1_regs.1
    p1_regs.2 p1_keeps (by decide) (D.vec 0 (by decide)).2.1 (hmem 0 (by decide)) hpc1 M
    (hG 0 (by decide))) fun st2 ⟨hpc2, M2⟩ ↦ ?_
  rw [Nat.add_assoc, b1_next] at hpc2
  replace M2 := M2.weaken (G' := Gdone v 1) (fun _ h ↦ gdone_succ h) (liveAfter_succ v 0 _)
  -- `b2` to `b7`: three more.
  have hk2 : b2.IsInfixAt Host.prog (k + b2Offset) := b2_in_code.trans hp.1 (List.cons_ne_nil _ _)
  have hk3 : b3.IsInfixAt Host.prog (k + b2Offset + b2.length) := by
    rw [Nat.add_assoc, b2_next]; exact b3_in_code.trans hp.1 (List.cons_ne_nil _ _)
  refine Eventually.bind (pair_step C P hdk hfree (i := 1) (by decide) (D.vec 1 (by decide))
    (hmem 1 (by decide)) (hG 2 (by decide)) hk2 (p2_exit ▸ p2.run) p2_mem p2_rsp p2_keeps hk3
    (p3_exit ▸ p3.run) p3_mem p3_regs.1 p3_regs.2 p3_keeps hpc2 M2) fun st3 ⟨hpc3, M3⟩ ↦ ?_
  replace hpc3 : st3.pc = Host.addrOf (k + b4Offset) := by
    rw [hpc3]; have := b2_next; have := b3_next; congr 1
  have hk4 : b4.IsInfixAt Host.prog (k + b4Offset) := b4_in_code.trans hp.1 (List.cons_ne_nil _ _)
  have hk5 : b5.IsInfixAt Host.prog (k + b4Offset + b4.length) := by
    rw [Nat.add_assoc, b4_next]; exact b5_in_code.trans hp.1 (List.cons_ne_nil _ _)
  refine Eventually.bind (pair_step C P hdk hfree (i := 2) (by decide) (D.vec 2 (by decide))
    (hmem 2 (by decide)) (hG 3 (by decide)) hk4 (p4_exit ▸ p4.run) p4_mem p4_rsp p4_keeps hk5
    (p5_exit ▸ p5.run) p5_mem p5_regs.1 p5_regs.2 p5_keeps hpc3 M3) fun st4 ⟨hpc4, M4⟩ ↦ ?_
  replace hpc4 : st4.pc = Host.addrOf (k + b6Offset) := by
    rw [hpc4]; have := b4_next; have := b5_next; congr 1
  have hk6 : b6.IsInfixAt Host.prog (k + b6Offset) := b6_in_code.trans hp.1 (List.cons_ne_nil _ _)
  have hk7 : b7.IsInfixAt Host.prog (k + b6Offset + b6.length) := by
    rw [Nat.add_assoc, b6_next]; exact b7_in_code.trans hp.1 (List.cons_ne_nil _ _)
  refine Eventually.bind (pair_step C P hdk hfree (i := 3) (by decide) (D.vec 3 (by decide))
    (hmem 3 (by decide)) (hG 4 (by decide)) hk6 (p6_exit ▸ p6.run) p6_mem p6_rsp p6_keeps hk7
    (p7_exit ▸ p7.run) p7_mem p7_regs.1 p7_regs.2 p7_keeps hpc4 M4) fun st5 ⟨hpc5, M5⟩ ↦ ?_
  replace hpc5 : st5.pc = Host.addrOf (k + b8Offset) := by
    rw [hpc5]; have := b6_next; have := b7_next; congr 1
  -- `b8`: the last test.
  have hk8 : b8.IsInfixAt Host.prog (k + b8Offset) := b8_in_code.trans hp.1 (List.cons_ne_nil _ _)
  have hv4 := D.vec 4 (by decide)
  refine Eventually.bind (test_step C P hdk hk8 (p8_exit ▸ p8.run) p8_mem p8_rsp p8_keeps
    (o := off 4) (by decide) hv4.1 hpc5 M5 (hG 4 (by decide))) fun st6 ⟨hbr, M6⟩ ↦ ?_
  rcases hbr with ⟨hc, -⟩ | ⟨-, hpc6⟩
  · exact absurd hc hv4.2.2.1
  rw [Nat.add_assoc, b8_next] at hpc6
  -- `b9`: the tail call of `free` on the last buffer.
  have hst16 : StackOk m0 16 := StackOk.mono C.pre.1 (by omega)
  have hm := M6.match C P (hG 4 (by decide)) 0
  have hwf6 := Mid.wf C (M6.kept P) (st := st6) 0
  obtain ⟨σ', hf, hl⟩ := M6.frame0 C P
  have hk9 : b9.IsInfixAt Host.prog (k + b9Offset) := b9_in_code.trans hp.1 (List.cons_ne_nil _ _)
  refine df_then hdk (exec_at (R := fun st' ↦ Match (midEnv m0 st6.data 0) p9.out st'.data ∧
      PcOk (midEnv m0 st6.data 0) p9.exit (Host.addrOf (k + b9Offset + b9.length)) st') hk9 p9.run
    hwf6 (fun _ h ↦ by rw [p9_exit] at h; cases h) hpc6 hm fun st' h1 h2 ↦ .done _ ⟨h1, h2⟩)
    fun st9 ⟨hm9, hpc9⟩ hdf9 ↦ ?_
  rw [p9_exit] at hpc9
  obtain ⟨hrsp9, hrdi9, hrbx9, hkr9⟩ := p9_regs
  have hd9 : st9.data.dmem = st6.data.dmem := hm9.dmem_eq hwf6 p9_mem
  have ersp : rspOf st9.data = rspOf m0 := by
    show st9.data.regs.get64 .rsp = _
    rw [hm9.regs .rsp _ hrsp9]
    exact (frame_rsp (rest := [(hdrOf m0, hdrSize), (gotAddr "free", 8)]) 16 0).trans
      (BitVec.add_zero _)
  have erdi : reg st9.data .rdi = (v 4).buf := by
    show st9.data.regs.get64 .rdi = _
    rw [hm9.regs .rdi _ hrdi9]
    exact M6.load C P (hG 4 (by decide)) 0 (by decide) hv4.2.1
  have hsv9 : ∀ r, calleeSaved r = true → st9.data.regs.get64 r = m0.regs.get64 r := by
    intro r hr
    by_cases hrb : r = .rbx
    · subst hrb
      rw [hm9.regs .rbx _ hrbx9]
      exact rbx_restored C P M6 (hG 4 (by decide))
    · rw [hm9.regs r _ (hkr9 r (calleeSaved_other hr hrb))]
      exact M6.regs r hr hrb
  refine Eventually.mono (tail_free C hfree hpc9 ersp hsv9 (hdf9.trans M6.df) (hf.congr hd9)
    (fun p hp hn ↦ by rw [hd9]; exact M6.hole0 C P p hp hn)
    (fun p h ↦ (hG 4 (by decide) p h).1)
    (retOf_congr ersp fun j hj ↦ by rw [hd9]; exact M6.ret C P (hG 4 (by decide)) hj)
    (n := (v 4).n) (by rw [erdi, hl]; exact hmem 4 (by decide)))
    fun st' ⟨h1, h2, σ'', hpost, hl', hdf', hhk'⟩ ↦ ⟨h1, h2, σ'', ?_, ?_, hdf', hhk'⟩
  · rw [erdi] at hpost
    exact RtPost.mono_gift hpost fun _ h ↦ gdone_succ h
  · rw [hl', erdi, hl, ← liveAfter_succ]

end

end

/-! ## `GPowDropSpec` -/

open ProverAsm.Statement.TranscriptTier ProverAsm.Model.Hints

theorem liveAfter_sublist (v : Nat → Buf) (l : List (BitVec 64 × Nat)) :
    ∀ i, List.Sublist (liveAfter v i l) l
  | 0 => List.Sublist.refl _
  | i + 1 => by rw [liveAfter_succ]; exact (List.erase_sublist).trans (liveAfter_sublist v l i)

/-- The live blocks after the drop: the five buffers erased, the live blocks pairwise apart and the
buffers not empty. -/
theorem mem_liveAfter_iff {v : Nat → Buf} {l : List (BitVec 64 × Nat)}
    (hl : l.Pairwise fun b b' ↦ Apart b.1 b.2 b'.1 b'.2) {b : BitVec 64 × Nat} :
    ∀ i, (∀ j < i, 0 < (v j).n) → (b ∈ liveAfter v i l ↔ b ∈ l ∧ ∀ j < i, b ≠ (v j).blk)
  | 0, _ => by simp [liveAfter, done]
  | i + 1, hn => by
    rw [liveAfter_succ, mem_erase_iff ((hl.sublist (liveAfter_sublist v l i)))
      (x := (v i).blk) (by have := hn i (by omega); simp only [Apart]; omega),
      mem_liveAfter_iff hl i fun j hj ↦ hn j (by omega)]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      exact ⟨h1, fun j hj ↦ by
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
        · exact h2 j hj
        · exact h3⟩
    · rintro ⟨h1, h2⟩
      exact ⟨⟨h1, fun j hj ↦ h2 j (by omega)⟩, h2 i (by omega)⟩

theorem apart_shrink {a b : BitVec 64} {n n' k : Nat} (h : Apart a n b n') (hk : k ≤ n') :
    Apart a n b k := by
  unfold Apart at *; omega

theorem ne_of_apart {a b : BitVec 64} {n n' : Nat} (h : Apart a n b n') (hn : 0 < n) (hn' : 0 < n') :
    a ≠ b := by
  rintro rfl; unfold Apart at h; omega

theorem add_ofNat_add (a : BitVec 64) (o p : Nat) :
    a + BitVec.ofNat 64 o + BitVec.ofNat 64 p = a + BitVec.ofNat 64 (o + p) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]

/-- A vector of the `GPow` from its header words. -/
theorem vecOk_of [Kraken.Labels] {σ : RtState} {m : MachineData} {S o : Nat} {cap buf : BitVec 64}
    {n : Nat} (hc : WordAt m.dmem (hdrOf m + BitVec.ofNat 64 o) 8 cap.toNat)
    (hp : WordAt m.dmem (hdrOf m + BitVec.ofNat 64 o + 8#64) 8 buf.toNat) (hc0 : cap ≠ 0)
    (hl : (buf, n) ∈ σ.live) (h1 : Apart buf n (hdrOf m) gpowBytes)
    (h2 : Apart (rspOf m - BitVec.ofNat 64 (S + 16)) (S + 16 + 8) buf n) :
    VecOk σ m S ⟨cap, buf, n⟩ o :=
  ⟨kword_of_wordAt hc, by rw [← add_ofNat_add]; exact kword_of_wordAt hp, hc0, hl,
    apart_shrink h1 (by decide), apart_symm h2⟩

/-- An index's capacity word, the slot count, is not zero. -/
theorem cap_ne {d : DataMem} {a p : BitVec 64} {n : Nat} (h : VecHdrAt d a ⟨BitVec.ofNat 64 n, p⟩ n)
    (hn : 0 < n) : BitVec.ofNat 64 n ≠ 0 := by
  intro e
  have := h.2.2.2
  rw [e] at this
  simp at this
  omega

theorem slots_pos {t : Index} (h : t.WF) : 0 < t.slots.size := by
  obtain ⟨e, he, h⟩ := h.pow
  rw [h]
  exact Nat.pow_pos (by decide)

/-- The five buffers of the `GPow` `t` in the blocks `h`. -/
def bufsOf (h : GPowHdr) (t : GPow) : Nat → Buf
  | 0 => ⟨h.cap, h.strides, 8 * h.cap.toNat⟩
  | 1 => ⟨BitVec.ofNat 64 t.index.slots.size, h.index.slots, 16 * t.index.slots.size⟩
  | 2 => ⟨BitVec.ofNat 64 t.index.slots.size, h.index.tags, t.index.slots.size⟩
  | 3 => ⟨BitVec.ofNat 64 t.coarse.slots.size, h.coarse.slots, 16 * t.coarse.slots.size⟩
  | _ => ⟨BitVec.ofNat 64 t.coarse.slots.size, h.coarse.tags, t.coarse.slots.size⟩

theorem done_bufsOf (h : GPowHdr) (t : GPow) : done (bufsOf h t) 5 = h.blocks t := rfl

/-- **`drop_glue::<GPow>` meets `GPowDropSpec`**, using `free`'s contract. -/
public theorem gpow_drop_spec [Host] {k : Nat} {rt : Runtime} {S : Nat} (hp : Placed code k) (hdk : DfKept)
    (hfree : FreeSpec rt S) : GPowDropSpec rt S := by
  rintro σ h t m ⟨hrt, hdf, -, -, hg, hinv, ⟨hlive, hmap, hdis, hown, hga⟩, -⟩
  have entry : Kraken.label! gpowDropLabel = Kraken.label! entryLabel := rfl
  rw [entry]
  have hn1 : 0 < t.index.slots.size := slots_pos hinv.index_wf
  have hn2 : 0 < t.coarse.slots.size := slots_pos hinv.coarse_wf
  obtain ⟨hsv, hcap, -, hidx, hcoa, -, -⟩ := hg
  obtain ⟨hi1, hi2, -, -, -, -⟩ := hidx
  obtain ⟨hc1, hc2, -, -, -, -⟩ := hcoa
  have hcap0 : 0 < h.cap.toNat := by
    rcases Nat.eq_zero_or_pos h.cap.toNat with e | e
    · exact absurd (BitVec.eq_of_toNat_eq (by simpa using e)) hcap
    · exact e
  -- The ranges: the stack, the `GPow`, the five buffers.
  simp only [GPowHdr.blocks, IndexHdr.blocks, List.cons_append, List.nil_append] at hdis hlive
  have P := List.pairwise_iff_getElem.mp hdis.2
  have hnwo : NoWrap (reg m .rdi) gpowBytes := hdis.1 (reg m .rdi, gpowBytes) (by simp)
  have hnw : NoWrap (hdrOf m) hdrSize := by unfold NoWrap at *; exact Nat.le_trans (by
    show (reg m .rdi).toNat + 128 ≤ (reg m .rdi).toNat + 648; omega) hnwo
  have e48 : reg m .rdi + BitVec.ofNat 64 indexOff + 24#64 = hdrOf m + BitVec.ofNat 64 48 :=
    add_ofNat_add _ 24 24
  have e104 : reg m .rdi + BitVec.ofNat 64 coarseOff + 24#64 = hdrOf m + BitVec.ofNat 64 104 :=
    add_ofNat_add _ 80 24
  have e0 : reg m .rdi = hdrOf m + BitVec.ofNat 64 0 := (BitVec.add_zero _).symm
  rw [e48] at hi2
  rw [e104] at hc2
  rw [e0] at hsv
  have D : DropPre rt S σ (bufsOf h t) m := by
    refine ⟨hrt, hdf, fun i hi ↦ hmap i (by simp only [hdrSize, gpowBytes] at hi ⊢; omega), hnw, ?_, ?_, ?_,
      fun i hi ↦ ?_, fun i hi j hj hij ↦ ?_⟩
    · have := P 0 1 (by simp) (by simp) (by decide)
      simp only [List.getElem_cons_zero, List.getElem_cons_succ, stackRegion, dropFrame,
        gpowBytes] at this
      unfold Apart at this ⊢; simp only [hdrOf, hdrSize]; omega
    · intro i hi
      exact hown _ ⟨_, List.mem_singleton_self _, inRange_of_add hnwo (by simp only [hdrSize, gpowBytes] at hi ⊢; omega)⟩
    · exact gotAt_of_rt hrt (by decide) hnw (fun l hl i hi h' ↦ hga l hl i hi (by
        unfold InRange at h' ⊢; simp only [hdrOf, hdrSize, gpowBytes] at h' ⊢; omega)) (by decide)
    · have hap : ∀ j (hj : j + 2 < 7), Apart (rspOf m - BitVec.ofNat 64 (S + 16)) (S + 16 + 8)
          ([(reg m .rdi, gpowBytes), (h.strides, 8 * h.cap.toNat),
            (h.index.slots, 16 * t.index.slots.size), (h.index.tags, t.index.slots.size),
            (h.coarse.slots, 16 * t.coarse.slots.size), (h.coarse.tags, t.coarse.slots.size)][j + 1]'(by simp; omega)).1
          ([(reg m .rdi, gpowBytes), (h.strides, 8 * h.cap.toNat),
            (h.index.slots, 16 * t.index.slots.size), (h.index.tags, t.index.slots.size),
            (h.coarse.slots, 16 * t.coarse.slots.size), (h.coarse.tags, t.coarse.slots.size)][j + 1]'(by simp; omega)).2 :=
        fun j hj ↦ P 0 (j + 2) (by simp) (by simp; omega) (by omega)
      have hob : ∀ j (hj : j + 2 < 7), Apart (reg m .rdi) gpowBytes
          ([(h.strides, 8 * h.cap.toNat),
            (h.index.slots, 16 * t.index.slots.size), (h.index.tags, t.index.slots.size),
            (h.coarse.slots, 16 * t.coarse.slots.size), (h.coarse.tags, t.coarse.slots.size)][j]'(by simp; omega)).1
          ([(h.strides, 8 * h.cap.toNat),
            (h.index.slots, 16 * t.index.slots.size), (h.index.tags, t.index.slots.size),
            (h.coarse.slots, 16 * t.coarse.slots.size), (h.coarse.tags, t.coarse.slots.size)][j]'(by simp; omega)).2 :=
        fun j hj ↦ P 1 (j + 2) (by simp) (by simp; omega) (by omega)
      interval_cases i
      · exact vecOk_of hsv.1 hsv.2.1 hcap (hlive _ (by simp)).1 (apart_symm (hob 0 (by decide)))
          (hap 0 (by decide))
      · exact vecOk_of hi1.1 hi1.2.1 (cap_ne hi1 hn1) (hlive _ (by simp)).1
          (apart_symm (hob 1 (by decide))) (hap 1 (by decide))
      · exact vecOk_of hi2.1 hi2.2.1 (cap_ne hi2 hn1) (hlive _ (by simp)).1
          (apart_symm (hob 2 (by decide))) (hap 2 (by decide))
      · exact vecOk_of hc1.1 hc1.2.1 (cap_ne hc1 hn2) (hlive _ (by simp)).1
          (apart_symm (hob 3 (by decide))) (hap 3 (by decide))
      · exact vecOk_of hc2.1 hc2.2.1 (cap_ne hc2 hn2) (hlive _ (by simp)).1
          (apart_symm (hob 4 (by decide))) (hap 4 (by decide))
    · have hb : ∀ a b (ha : a + 2 < 7) (hb : b + 2 < 7), a < b →
          (bufsOf h t a).buf ≠ (bufsOf h t b).buf := by
        intro a b ha hb hab
        have ha' : a < 5 := by omega
        have hb' : b < 5 := by omega
        have := P (a + 2) (b + 2) (by simp; omega) (by simp; omega) (by omega)
        interval_cases a <;> interval_cases b <;>
          simp only [List.getElem_cons_zero, List.getElem_cons_succ] at this <;>
          exact ne_of_apart this (by omega) (by omega)
      rcases Nat.lt_or_gt_of_ne hij with hl | hl
      · exact hb i j (by omega) (by omega) hl
      · exact (hb j i (by omega) (by omega) hl).symm
  refine (drop_spec hp hdk hfree σ (bufsOf h t) m D).mono fun st ⟨h1, h2, σ', hpost, hl', hdf', hhk⟩ ↦
    ⟨h1, h2, hdf', σ', RtPost.mono_gift hpost fun a ⟨j, hj, hin⟩ ↦ ⟨(bufsOf h t j).blk, ?_, hin⟩,
      ⟨fun b ↦ ?_, hhk⟩⟩
  · rw [← done_bufsOf]
    exact List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩
  · have hpos : ∀ j < 5, 0 < (bufsOf h t j).n := fun j hj ↦ by
      interval_cases j <;> simp only [bufsOf] <;> omega
    rw [hl', mem_liveAfter_iff hrt.2.2.1.2.1 5 hpos, ← done_bufsOf]
    simp only [done, List.mem_map, List.mem_range, List.not_mem_nil, or_false, not_exists, not_and]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, fun j hj e ↦ h2 j hj e.symm⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, fun j hj e ↦ h2 j hj e.symm⟩⟩

#guard_axioms ProverX64V3Clmul.Hints.Drop.gpow_drop_spec

end ProverX64V3Clmul.Hints.Drop

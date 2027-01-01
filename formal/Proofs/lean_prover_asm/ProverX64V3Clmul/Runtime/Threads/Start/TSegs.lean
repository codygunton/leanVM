module

public import ProverX64V3Clmul.Runtime.Threads.Start.ThreadStart
public import ProverX64V3Clmul.Runtime.Threads.Start.Frame
import all ProverX64V3Clmul.Runtime.Threads.Start.ThreadStart

/-!
# The segments of `thread_start` on its frame (threads, a thread's start)

The frame walks of `Start/ThreadStart.lean` as runs whose every step reads and writes only `thread_start`'s frame
(`TAcc`): the 88 bytes at `fb`, the 80 below the return address and the return address. `fb` is 8 modulo 16 (the
entry's RSP is, by the System V call), so `vmovaps` finds its words at 8 and 24 aligned. Each segment goes from one cut
of `tCuts` to the next. The frame is in the thread's stack, so each is a run within the rely (`Start/Lift.lean`).

After the prologue a thread stands at a place `j` (`TAt`): RSP `fb + 8`, RBP `fb + 72`, the frame mapped. A segment
keeps the callee-saved registers RBX, R12 to R15 (`Saved`) except where it sets them: the box into RBX (14), the
thread-local block into R14 (18), the handle's `Thread` into R15 (35). A leaf's branch condition is stated on the
registers and flags at the segment's start, which the access or the call before it set.

On the start's path (to the shim's call at 68):

- `head_run` (0 → 8), `inc_run` (10 → 14, or the overflow's `ud2` at its label 98), `cur_run` (16 → 18, or the
  abort at its label 100 when `CURRENT` is already set), `id_run` (20 → 24, or 85 to set the id, or the abort on
  another id), `key_run` (25 → 29, or 90 where
  `DTORS` is `0`), `spec_run` (30 → 35, or 97 on `pthread_setspecific`'s failure), `name_run` (38 → 40, or 58 with
  no name), `copy_run` (41 → 49 or 53), `self_run` (50 → 53), `setn_run` (54 → 56), `named_run` (57 → 58),
  `drop_run` (61 → 62 or 66), `free_run` (64 → 66), `clos_run` (67 → 68);
- `DTORS`' registration: `key2_run` (87 → 29 or 90), `lazy_run` (91 → 93), `spec2_run` (94 → 35 or 97).
-/

namespace ProverAsm.Threads.Start.ThreadStart

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime

@[expose] public section

/-- A step of `thread_start` that reads and writes only its frame, the 88 bytes at `fb`. -/
abbrev TAcc [Host] (fb : BitVec 64) : MachineState → (MachineState → Prop) → Prop := FAcc fb 88

/-- A step of `thread_start` before its box is freed (`TsBox`) that reads and writes only its frame. -/
abbrev TAccB [Host] (fb : BitVec 64) (s : MachineState) (P : MachineState → Prop) : Prop :=
  FAccR fb 88 s P ∧ TsBox s.pc

/-- The frame walks' environment: the frame alone. -/
abbrev envT (fb : BitVec 64) (u : MachineData) (ret : BitVec 64) : Env := envF fb 88 u ret

/-- **A thread at `thread_start`'s entry** (placed at `k`): RSP the return address's slot, `fb + 80`, the frame
mapped. -/
structure TEntry [Host] (k : Nat) (fb : BitVec 64) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 0)
  rsp : rspOf st.data = fb + 80#64
  mapped : Mapped st.data.dmem fb 88

/-- **A thread in `thread_start` at its place `j`**, after the prologue: RSP `fb + 8`, RBP `fb + 72`, the frame
mapped. -/
structure TAt [Host] (k : Nat) (fb : BitVec 64) (j : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + j)
  rsp : rspOf st.data = fb + 8#64
  rbp : reg st.data .rbp = fb + 72#64
  mapped : Mapped st.data.dmem fb 88

end

public section

section
variable [Host] {k : Nat} {fb : BitVec 64}

theorem entry_match {u : MachineData} (h : rspOf u = fb + 80#64) (ret : BitVec 64) :
    Match (envT fb u ret) tEntry u :=
  match_ofMachine ⟨rfl, trivial⟩ ⟨by
    show rspOf u = fb + BitVec.ofInt 64 80
    rw [h]; rfl, trivial⟩ trivial trivial trivial

theorem fr_match {u : MachineData} (h : rspOf u = fb + 8#64) (hb : reg u .rbp = fb + 72#64) (ret : BitVec 64) :
    Match (envT fb u ret) tFr u :=
  match_ofMachine ⟨rfl, trivial⟩ ⟨by
    show rspOf u = fb + BitVec.ofInt 64 8
    rw [h]; rfl, by
    show reg u .rbp = fb + BitVec.ofInt 64 72
    rw [hb]; rfl, trivial⟩ trivial trivial trivial

theorem frA_match {u : MachineData} (hal : fb.toNat % 16 = 8) (h : rspOf u = fb + 8#64)
    (hb : reg u .rbp = fb + 72#64) (ret : BitVec 64) : Match (envT fb u ret) tFrA u :=
  match_ofMachine ⟨rfl, trivial⟩ ⟨by
    show rspOf u = fb + BitVec.ofInt 64 8
    rw [h]; rfl, by
    show reg u .rbp = fb + BitVec.ofInt 64 72
    rw [hb]; rfl, trivial⟩ trivial
    ⟨align_ok (by omega), align_ok (by omega), trivial⟩ trivial

/-- **A leaf of a frame walk is a place**: RSP `fb + 8`, RBP `fb + 72`, the frame mapped. -/
theorem leaf_tat (hnw : fb.toNat + 88 ≤ 2 ^ 64) {u : MachineState} (hf : Mapped u.data.dmem fb 88)
    {ret : BitVec 64} {S : SState} {st : MachineState} (hs : Match (envT fb u.data ret) S st.data)
    (hsp : S.reg .rsp = some (.ptr 0 8)) (hbp : S.reg .rbp = some (.ptr 0 72)) {j : Nat}
    (hpc : st.pc = Host.addrOf (k + j)) : TAt k fb j st where
  pc := hpc
  rsp := (hs.regs .rsp _ hsp).trans (by show fb + BitVec.ofInt 64 8 = _; rfl)
  rbp := (hs.regs .rbp _ hbp).trans (by show fb + BitVec.ofInt 64 72 = _; rfl)
  mapped := leaf_mapped hnw hf hs

/-- **A directive of `thread_start` off `tOff` is one before the box's `free`** (`TsBox`). -/
theorem tsBox_of (hp : Placed ThreadStart.code k) {j : Nat} (hj : j ∉ tOff) (hl : j < ThreadStart.code.length) :
    TsBox (Host.addrOf (k + j)) := by
  have hlen : ThreadStart.code.length = 136 := by decide +kernel
  simp only [tOff, List.mem_append, List.mem_range'_1, not_or, not_and, Nat.not_lt] at hj
  exact ⟨k, j, hp, hl, by omega, rfl⟩

/-- **Every directive of a walk cut at `c` and at `tOff` is one before the box's `free`.** -/
theorem tsOk (hp : Placed ThreadStart.code k) {c : Nat} :
    ∀ j, j ∉ c :: tOff → j < ThreadStart.code.length → TsBox (Host.addrOf (k + j)) :=
  fun _ hj hl ↦ tsBox_of hp (fun h ↦ hj (.tail _ h)) hl

/-- **Every directive of a walk cut at `tCutsB` is one before the box's `free`.** -/
theorem tsOkB (hp : Placed ThreadStart.code k) :
    ∀ j, j ∉ tCutsB → j < ThreadStart.code.length → TsBox (Host.addrOf (k + j)) :=
  fun _ hj hl ↦ tsBox_of hp (fun h ↦ hj (List.mem_append_right _ h)) hl

/-! ## The runs

The segments before the box's `free` cut at `tCutsB`, so their steps stand at `TsBox` (`TAccB`). -/

variable (hp : Placed ThreadStart.code k) (hnw : fb.toNat + 88 ≤ 2 ^ 64)
include hp hnw

/-- **The prologue** (0 → 8): the pushes and the frame; RDI (the box) and the direction flag kept. -/
theorem head_run {u : MachineState} (hu : TEntry k fb u) :
    Eventually (TAccB fb) (fun st ↦ TAt k fb 8 st ∧ Saved u.data st.data ∧ reg st.data .rdi = reg u.data .rdi ∧
      st.data.df = u.data.df) u :=
  fwalkOk (ret := 0) hp wHead hnw hu.pc hu.mapped (entry_match hu.rsp 0) ⟨trivial, trivial⟩
    ⟨fun _ ⟨hs, _, hq⟩ ↦ .done _ ⟨leaf_tat hnw hu.mapped hs rfl rfl hq, leaf_saved hs rfl rfl rfl rfl rfl,
      hs.regs .rdi _ rfl, hs.df⟩, trivial⟩
    (tsOkB hp) (by decide)

/-- **After the handle's `lock incq`** (10): to the overflow's `ud2` (its label 98) where the count went to `0` or
below as a signed word, else to the call of `__tls_get_addr` (14) with the box in RBX and RDI `CURRENT`'s
`tls_index`. -/
theorem inc_run {u : MachineState} (hu : TAt k fb 10 u) :
    Eventually (TAccB fb) (fun st ↦
      (TAt k fb 98 st ∧ (u.data.status.sf ≠ u.data.status.of ∨ u.data.status.zf = true)) ∨
      (TAt k fb 14 st ∧ (u.data.status.sf = u.data.status.of ∧ u.data.status.zf = false) ∧
        reg st.data .rbx = reg u.data .rdi ∧ reg st.data .r12 = reg u.data .r12 ∧ reg st.data .r13 = reg u.data .r13 ∧
        reg st.data .r14 = reg u.data .r14 ∧ reg st.data .r15 = reg u.data .r15 ∧
        reg st.data .rdi = addrOf currentTlsIndexLabel ∧ st.data.df = u.data.df)) u :=
  fwalkOk (ret := 0) hp wInc hnw hu.pc hu.mapped (fr_match hu.rsp hu.rbp 0) ⟨trivial, trivial, trivial⟩
    ⟨fun _ ⟨hs, hc, hq⟩ ↦ .done _ (.inl ⟨leaf_tat hnw hu.mapped hs rfl rfl hq, by
        simpa [SBool.eval, envT, Env.ofMachine] using hc.1⟩),
      fun _ ⟨hs, hc, hq⟩ ↦ .done _ (.inr ⟨leaf_tat hnw hu.mapped hs rfl rfl hq, by
        simpa [SBool.eval, envT, Env.ofMachine] using hc.1, hs.regs .rbx _ rfl, hs.regs .r12 _ rfl, hs.regs .r13 _ rfl,
        hs.regs .r14 _ rfl, hs.regs .r15 _ rfl, (hs.regs .rdi _ rfl).trans rfl, hs.df⟩), trivial⟩
    (tsOkB hp) (by decide)

/-- **After `CURRENT`'s load** (16): where it was set (ZF clear) to the abort (its label 100), else to the thread's block
(18, `__tls_get_addr`'s result in R14). -/
theorem cur_run {u : MachineState} (hu : TAt k fb 16 u) :
    Eventually (TAccB fb) (fun st ↦ (TAt k fb 100 st ∧ u.data.status.zf = false) ∨
      (TAt k fb 18 st ∧ u.data.status.zf = true ∧ reg st.data .rbx = reg u.data .rbx ∧
        reg st.data .r12 = reg u.data .r12 ∧ reg st.data .r13 = reg u.data .r13 ∧
        reg st.data .r14 = reg u.data .rax ∧ reg st.data .r15 = reg u.data .r15 ∧
        reg st.data .rax = reg u.data .rax ∧ st.data.df = u.data.df)) u :=
  fwalkOk (ret := 0) hp wCur hnw hu.pc hu.mapped (fr_match hu.rsp hu.rbp 0) ⟨trivial, trivial, trivial⟩
    ⟨fun _ ⟨hs, hc, hq⟩ ↦ .done _ (.inl ⟨leaf_tat hnw hu.mapped hs rfl rfl hq, by
        simpa [SBool.eval, envT, Env.ofMachine] using hc.1⟩),
      fun _ ⟨hs, hc, hq⟩ ↦ .done _ (.inr ⟨leaf_tat hnw hu.mapped hs rfl rfl hq, by
        simpa [SBool.eval, envT, Env.ofMachine] using hc.1, hs.regs .rbx _ rfl, hs.regs .r12 _ rfl,
        hs.regs .r13 _ rfl, hs.regs .r14 _ rfl, hs.regs .r15 _ rfl, hs.regs .rax _ rfl, hs.df⟩), trivial⟩
    (tsOkB hp) (by decide)

/-- **After the id's load** (20, the old id in RDX, the handle's in RCX): no id yet to 85 (RAX the id's word), the
same id to `DTORS`' load (24), another to the abort (its label 100). -/
theorem id_run {u : MachineState} (hu : TAt k fb 20 u) :
    Eventually (TAccB fb) (fun st ↦
      (TAt k fb 85 st ∧ reg u.data .rdx = 0 ∧ Saved u.data st.data ∧
        reg st.data .rax = reg u.data .rax + addrOf idDtpoffLabel ∧ st.data.df = u.data.df) ∨
      (TAt k fb 100 st ∧ reg u.data .rdx ≠ 0 ∧ reg u.data .rdx ≠ reg u.data .rcx) ∨
      (TAt k fb 24 st ∧ (reg u.data .rdx ≠ 0 ∧ reg u.data .rdx = reg u.data .rcx) ∧ Saved u.data st.data)) u :=
  fwalkOk (ret := 0) hp wId hnw hu.pc hu.mapped (fr_match hu.rsp hu.rbp 0) ⟨trivial, trivial, trivial, trivial⟩
    ⟨fun _ ⟨hs, hc, hq⟩ ↦ .done _ (.inl ⟨leaf_tat hnw hu.mapped hs rfl rfl hq, by
        simpa [zero64_eval] using hc.1, leaf_saved hs rfl rfl rfl rfl rfl, hs.regs .rax _ rfl, hs.df⟩),
      fun _ ⟨hs, hc, hq⟩ ↦ .done _ (.inr (.inl ⟨leaf_tat hnw hu.mapped hs rfl rfl hq, by
        simpa [zero64_eval] using hc.2.1, by simpa [not_eval, eq64_eval] using hc.1⟩)),
      fun _ ⟨hs, hc, hq⟩ ↦ .done _ (.inr (.inr ⟨leaf_tat hnw hu.mapped hs rfl rfl hq,
        ⟨by simpa [zero64_eval] using hc.2.1, by simpa [not_eval, eq64_eval] using hc.1⟩,
        leaf_saved hs rfl rfl rfl rfl rfl⟩)), trivial⟩
    (tsOkB hp) (by decide)

/-- **After `DTORS`' load** (25, the key in RDI): a key to `pthread_setspecific` (29, RSI `1`), no key to
`lazy_init` (90). -/
theorem key_run {u : MachineState} (hu : TAt k fb 25 u) :
    Eventually (TAccB fb) (fun st ↦ (TAt k fb 90 st ∧ reg u.data .rdi = 0 ∧ Saved u.data st.data) ∨
      (TAt k fb 29 st ∧ reg u.data .rdi ≠ 0 ∧ Saved u.data st.data ∧ reg st.data .rdi = reg u.data .rdi ∧
        reg st.data .rsi = 1#64)) u :=
  fwalkOk (ret := 0) hp wKey hnw hu.pc hu.mapped (fr_match hu.rsp hu.rbp 0) ⟨trivial, trivial, trivial⟩
    ⟨fun _ ⟨hs, hc, hq⟩ ↦ .done _ (.inl ⟨leaf_tat hnw hu.mapped hs rfl rfl hq, by
        simpa [zero64_eval] using hc.1, leaf_saved hs rfl rfl rfl rfl rfl⟩),
      fun _ ⟨hs, hc, hq⟩ ↦ .done _ (.inr ⟨leaf_tat hnw hu.mapped hs rfl rfl hq, by
        simpa [zero64_eval] using hc.1, leaf_saved hs rfl rfl rfl rfl rfl, hs.regs .rdi _ rfl,
        hs.regs .rsi _ rfl⟩), trivial⟩
    (tsOkB hp) (by decide)

/-- **After `pthread_setspecific`** (30, its result in EAX): a failure to 97, success to `CURRENT`'s store (35) with
RAX `CURRENT`'s word in the block (R14) and R15 the handle's `Thread` (16 past its `ArcInner`). -/
theorem spec_run {u : MachineState} (hu : TAt k fb 30 u) :
    Eventually (TAccB fb) (fun st ↦ (TAt k fb 97 st ∧ (reg u.data .rax).setWidth 32 ≠ 0 ∧ st.data.df = u.data.df) ∨
      (TAt k fb 35 st ∧ (reg u.data .rax).setWidth 32 = 0 ∧ reg st.data .rbx = reg u.data .rbx ∧
        reg st.data .r12 = reg u.data .r12 ∧ reg st.data .r13 = reg u.data .r13 ∧
        reg st.data .r14 = reg u.data .r14 ∧ reg st.data .r15 = 16#64 + reg u.data .r15 ∧
        reg st.data .rax = reg u.data .r14 + addrOf currentDtpoffLabel ∧ st.data.df = u.data.df)) u :=
  fwalkOk (ret := 0) hp wSpec hnw hu.pc hu.mapped (fr_match hu.rsp hu.rbp 0) ⟨trivial, trivial, trivial⟩
    ⟨fun _ ⟨hs, hc, hq⟩ ↦ .done _ (.inl ⟨leaf_tat hnw hu.mapped hs rfl rfl hq, by
        simpa [not_eval, zero32_eval] using hc.1, hs.df⟩),
      fun _ ⟨hs, hc, hq⟩ ↦ .done _ (.inr ⟨leaf_tat hnw hu.mapped hs rfl rfl hq, by
        simpa [not_eval, zero32_eval] using hc.1, hs.regs .rbx _ rfl, hs.regs .r12 _ rfl, hs.regs .r13 _ rfl,
        hs.regs .r14 _ rfl, (hs.regs .r15 _ rfl).trans (by simp [Sym.eval, BinOp.apply]),
        (hs.regs .rax _ rfl).trans (by simp [Sym.eval, BinOp.apply]; rfl), hs.df⟩), trivial⟩
    (tsOkB hp) (by decide)

/-- **After the name's pointer** (38, in RSI): no name to 58, else to its length's load (40), RSI kept. -/
theorem name_run {u : MachineState} (hu : TAt k fb 38 u) :
    Eventually (TAccB fb) (fun st ↦
      (TAt k fb 58 st ∧ reg u.data .rsi = 0 ∧ Saved u.data st.data ∧ st.data.df = u.data.df) ∨
      (TAt k fb 40 st ∧ reg u.data .rsi ≠ 0 ∧ Saved u.data st.data ∧ reg st.data .rsi = reg u.data .rsi ∧
        st.data.df = u.data.df)) u :=
  fwalkOk (ret := 0) hp wName hnw hu.pc hu.mapped (fr_match hu.rsp hu.rbp 0) ⟨trivial, trivial, trivial⟩
    ⟨fun _ ⟨hs, hc, hq⟩ ↦ .done _ (.inl ⟨leaf_tat hnw hu.mapped hs rfl rfl hq, by
        simpa [zero64_eval] using hc.1, leaf_saved hs rfl rfl rfl rfl rfl, hs.df⟩),
      fun _ ⟨hs, hc, hq⟩ ↦ .done _ (.inr ⟨leaf_tat hnw hu.mapped hs rfl rfl hq, by
        simpa [zero64_eval] using hc.1, leaf_saved hs rfl rfl rfl rfl rfl, hs.regs .rsi _ rfl, hs.df⟩), trivial⟩
    (tsOkB hp) (by decide)

/-- **After the name's length** (41, in RAX, with its nul): an empty name to `pthread_self` (53), else to `memcpy`
(49) of at most 15 bytes (RDX) from the name (RSI, kept) into the frame's buffer at `fb + 24` (RDI). Both clear the
buffer's 16 bytes at `fb + 24` first; the empty name also clears the copy at `fb + 8`. So the copy's last byte
(`fb + 23`) is `0` at 53, and the buffer's (`fb + 39`, which `memcpy`'s at most 15 bytes do not reach) at 49. -/
theorem copy_run (hal : fb.toNat % 16 = 8) {u : MachineState} (hu : TAt k fb 41 u) :
    Eventually (TAccB fb) (fun st ↦
      (TAt k fb 53 st ∧ reg u.data .rax - 1#64 = 0 ∧ Saved u.data st.data ∧ st.data.df = u.data.df ∧
        st.data.dmem.get? (fb + 23#64) = some 0) ∨
      (TAt k fb 49 st ∧ reg u.data .rax - 1#64 ≠ 0 ∧ Saved u.data st.data ∧ reg st.data .rdi = fb + 24#64 ∧
        reg st.data .rdx = (if (reg u.data .rax - 1#64).ult 15#64 then reg u.data .rax - 1#64 else 15#64) ∧
        reg st.data .rsi = reg u.data .rsi ∧ st.data.df = u.data.df ∧
        st.data.dmem.get? (fb + 39#64) = some 0)) u :=
  fwalkOk (ret := 0) hp wCopy hnw hu.pc hu.mapped (frA_match hal hu.rsp hu.rbp 0) ⟨trivial, trivial, trivial⟩
    ⟨fun _ ⟨hs, hc, hq⟩ ↦ .done _ (.inl ⟨leaf_tat hnw hu.mapped hs rfl rfl hq, by
        simpa [dec64_eval] using hc.1, leaf_saved hs rfl rfl rfl rfl rfl, hs.df,
        leaf_byte_zero hs (o := 23) (t := 7) (by omega) rfl⟩),
      fun _ ⟨hs, hc, hq⟩ ↦ .done _ (.inr ⟨leaf_tat hnw hu.mapped hs rfl rfl hq, by
        simpa [dec64_eval] using hc.1, leaf_saved hs rfl rfl rfl rfl rfl,
        (hs.regs .rdi _ rfl).trans (by show fb + BitVec.ofInt 64 24 = _; rfl),
        (hs.regs .rdx _ rfl).trans (by
          simp [Sym.eval, SBool.eval, CmpOp.apply, BinOp.apply, Env.ofMachine, NativeRustcX64.reg]),
        hs.regs .rsi _ rfl, hs.df, leaf_byte_zero hs (o := 39) (t := 7) (by omega) rfl⟩),
      trivial⟩
    (tsOkB hp) (by decide)

/-- **After `memcpy`** (50): to `pthread_self` (53), the buffer's 16 bytes at `fb + 24` copied to `fb + 8` (its last
byte among them). -/
theorem self_run (hal : fb.toNat % 16 = 8) {u : MachineState} (hu : TAt k fb 50 u) :
    Eventually (TAccB fb) (fun st ↦ TAt k fb 53 st ∧ Saved u.data st.data ∧
      st.data.dmem.get? (fb + 23#64) = u.data.dmem.get? (fb + 39#64) ∧ st.data.df = u.data.df) u :=
  fwalkOk (ret := 0) hp wSelf hnw hu.pc hu.mapped (frA_match hal hu.rsp hu.rbp 0) ⟨trivial, trivial⟩
    ⟨fun _ ⟨hs, _, hq⟩ ↦ .done _ ⟨leaf_tat hnw hu.mapped hs rfl rfl hq, leaf_saved hs rfl rfl rfl rfl rfl,
      leaf_byte_load hs hu.mapped (o := 23) (off := 32) (t := 7) (by omega) (by omega) (by omega) rfl, hs.df⟩,
      trivial⟩
    (tsOkB hp) (by decide)

/-- **After `pthread_self`** (54): to `pthread_setname_np` (56) with RDI the thread (RAX) and RSI the buffer at
`fb + 8`, whose last byte is kept. -/
theorem setn_run {u : MachineState} (hu : TAt k fb 54 u) :
    Eventually (TAccB fb) (fun st ↦ TAt k fb 56 st ∧ Saved u.data st.data ∧ reg st.data .rdi = reg u.data .rax ∧
      reg st.data .rsi = fb + 8#64 ∧ st.data.dmem.get? (fb + 23#64) = u.data.dmem.get? (fb + 23#64) ∧
      st.data.df = u.data.df) u :=
  fwalkOk (ret := 0) hp wSetn hnw hu.pc hu.mapped (fr_match hu.rsp hu.rbp 0) ⟨trivial, trivial⟩
    ⟨fun _ ⟨hs, _, hq⟩ ↦ .done _ ⟨leaf_tat hnw hu.mapped hs rfl rfl hq, leaf_saved hs rfl rfl rfl rfl rfl,
      hs.regs .rdi _ rfl, (hs.regs .rsi _ rfl).trans (by show fb + BitVec.ofInt 64 8 = _; rfl),
      leaf_byte_kept hs (o := 23) (by omega) rfl, hs.df⟩, trivial⟩
    (tsOkB hp) (by decide)

/-- **After `pthread_setname_np`** (57): to the box's load (58). -/
theorem named_run {u : MachineState} (hu : TAt k fb 57 u) :
    Eventually (TAccB fb) (fun st ↦ TAt k fb 58 st ∧ Saved u.data st.data ∧ st.data.df = u.data.df) u :=
  fwalkOk (ret := 0) hp wNamed hnw hu.pc hu.mapped (fr_match hu.rsp hu.rbp 0) ⟨trivial, trivial⟩
    ⟨fun _ ⟨hs, _, hq⟩ ↦ .done _ ⟨leaf_tat hnw hu.mapped hs rfl rfl hq, leaf_saved hs rfl rfl rfl rfl rfl, hs.df⟩,
      trivial⟩
    (tsOkB hp) (by decide)

/-- **After the handle's `lock decq`** (61): a count left (ZF clear) to `free` of the box (66, RDI RBX), the last
reference to the box's load before `drop_slow` (62). -/
theorem drop_run {u : MachineState} (hu : TAt k fb 61 u) :
    Eventually (TAccB fb) (fun st ↦
      (TAt k fb 66 st ∧ u.data.status.zf = false ∧ Saved u.data st.data ∧ reg st.data .rdi = reg u.data .rbx ∧
        st.data.df = u.data.df) ∨
      (TAt k fb 62 st ∧ u.data.status.zf = true ∧ Saved u.data st.data)) u :=
  fwalkOk (ret := 0) hp wDrop hnw hu.pc hu.mapped (fr_match hu.rsp hu.rbp 0) ⟨trivial, trivial, trivial⟩
    ⟨fun _ ⟨hs, hc, hq⟩ ↦ .done _ (.inl ⟨leaf_tat hnw hu.mapped hs rfl rfl hq, by
        simpa [SBool.eval, envT, Env.ofMachine] using hc.1, leaf_saved hs rfl rfl rfl rfl rfl, hs.regs .rdi _ rfl,
        hs.df⟩),
      fun _ ⟨hs, hc, hq⟩ ↦ .done _ (.inr ⟨leaf_tat hnw hu.mapped hs rfl rfl hq, by
        simpa [SBool.eval, envT, Env.ofMachine] using hc.1, leaf_saved hs rfl rfl rfl rfl rfl⟩), trivial⟩
    (tsOkB hp) (by decide)

/-- **After `drop_slow`** (64): to `free` of the box (66, RDI RBX). -/
theorem free_run {u : MachineState} (hu : TAt k fb 64 u) :
    Eventually (TAccB fb) (fun st ↦ TAt k fb 66 st ∧ Saved u.data st.data ∧ reg st.data .rdi = reg u.data .rbx) u :=
  fwalkOk (ret := 0) hp wFree hnw hu.pc hu.mapped (fr_match hu.rsp hu.rbp 0) ⟨trivial, trivial⟩
    ⟨fun _ ⟨hs, _, hq⟩ ↦ .done _ ⟨leaf_tat hnw hu.mapped hs rfl rfl hq, leaf_saved hs rfl rfl rfl rfl rfl,
      hs.regs .rdi _ rfl⟩, trivial⟩
    (tsOkB hp) (by decide)

/-- **After `free`** (67): to the call through the vtable (68, RDI the closure's data, R14). -/
theorem clos_run {u : MachineState} (hu : TAt k fb 67 u) :
    Eventually (TAcc fb) (fun st ↦ TAt k fb 68 st ∧ Saved u.data st.data ∧ reg st.data .rdi = reg u.data .r14 ∧
      st.data.df = u.data.df) u :=
  fwalk (ret := 0) hp wClos hnw hu.pc hu.mapped (fr_match hu.rsp hu.rbp 0) ⟨trivial, trivial⟩
    ⟨fun _ ⟨hs, _, hq⟩ ↦ .done _ ⟨leaf_tat hnw hu.mapped hs rfl rfl hq, leaf_saved hs rfl rfl rfl rfl rfl,
      hs.regs .rdi _ rfl, hs.df⟩, trivial⟩

/-- **After `DTORS`' second load** (87, the key in RDI): a key to `pthread_setspecific` (29, RSI `1`), none to
`lazy_init` (90). -/
theorem key2_run {u : MachineState} (hu : TAt k fb 87 u) :
    Eventually (TAccB fb) (fun st ↦
      (TAt k fb 29 st ∧ reg u.data .rdi ≠ 0 ∧ Saved u.data st.data ∧ reg st.data .rdi = reg u.data .rdi ∧
        reg st.data .rsi = 1#64 ∧ st.data.df = u.data.df) ∨
      (TAt k fb 90 st ∧ reg u.data .rdi = 0 ∧ Saved u.data st.data ∧ st.data.df = u.data.df)) u :=
  fwalkOk (ret := 0) hp wKey2 hnw hu.pc hu.mapped (fr_match hu.rsp hu.rbp 0) ⟨trivial, trivial, trivial⟩
    ⟨fun _ ⟨hs, hc, hq⟩ ↦ .done _ (.inl ⟨leaf_tat hnw hu.mapped hs rfl rfl hq, by
        simpa [not_eval, zero64_eval] using hc.1, leaf_saved hs rfl rfl rfl rfl rfl, hs.regs .rdi _ rfl,
        hs.regs .rsi _ rfl, hs.df⟩),
      fun _ ⟨hs, hc, hq⟩ ↦ .done _ (.inr ⟨leaf_tat hnw hu.mapped hs rfl rfl hq, by
        simpa [not_eval, zero64_eval] using hc.1, leaf_saved hs rfl rfl rfl rfl rfl, hs.df⟩), trivial⟩
    (tsOkB hp) (by decide)

/-- **After `lazy_init`** (91, the key in RAX): to `pthread_setspecific` (93, RDI the key, RSI `1`). -/
theorem lazy_run {u : MachineState} (hu : TAt k fb 91 u) :
    Eventually (TAccB fb) (fun st ↦ TAt k fb 93 st ∧ Saved u.data st.data ∧ reg st.data .rdi = reg u.data .rax ∧
      reg st.data .rsi = 1#64) u :=
  fwalkOk (ret := 0) hp wLazy hnw hu.pc hu.mapped (fr_match hu.rsp hu.rbp 0) ⟨trivial, trivial⟩
    ⟨fun _ ⟨hs, _, hq⟩ ↦ .done _ ⟨leaf_tat hnw hu.mapped hs rfl rfl hq, leaf_saved hs rfl rfl rfl rfl rfl,
      hs.regs .rdi _ rfl, hs.regs .rsi _ rfl⟩, trivial⟩
    (tsOkB hp) (by decide)

/-- **After the second `pthread_setspecific`** (94): success to `CURRENT`'s store (35), as `spec_run`; a failure
to 97. -/
theorem spec2_run {u : MachineState} (hu : TAt k fb 94 u) :
    Eventually (TAccB fb) (fun st ↦ (TAt k fb 97 st ∧ (reg u.data .rax).setWidth 32 ≠ 0) ∨
      (TAt k fb 35 st ∧ (reg u.data .rax).setWidth 32 = 0 ∧ reg st.data .rbx = reg u.data .rbx ∧
        reg st.data .r12 = reg u.data .r12 ∧ reg st.data .r13 = reg u.data .r13 ∧
        reg st.data .r14 = reg u.data .r14 ∧ reg st.data .r15 = 16#64 + reg u.data .r15 ∧
        reg st.data .rax = reg u.data .r14 + addrOf currentDtpoffLabel)) u :=
  fwalkOk (ret := 0) hp wSpec2 hnw hu.pc hu.mapped (fr_match hu.rsp hu.rbp 0) ⟨trivial, trivial, trivial⟩
    ⟨fun _ ⟨hs, hc, hq⟩ ↦ .done _ (.inr ⟨leaf_tat hnw hu.mapped hs rfl rfl hq, by
        simpa [zero32_eval] using hc.1, hs.regs .rbx _ rfl, hs.regs .r12 _ rfl, hs.regs .r13 _ rfl,
        hs.regs .r14 _ rfl, (hs.regs .r15 _ rfl).trans (by simp [Sym.eval, BinOp.apply]),
        (hs.regs .rax _ rfl).trans (by simp [Sym.eval, BinOp.apply]; rfl)⟩),
      fun _ ⟨hs, hc, hq⟩ ↦ .done _ (.inl ⟨leaf_tat hnw hu.mapped hs rfl rfl hq, by
        simpa [zero32_eval] using hc.1⟩), trivial⟩
    (tsOkB hp) (by decide)

end

end

end ProverAsm.Threads.Start.ThreadStart

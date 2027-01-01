module

public import ProverX64V3Clmul.Runtime.Threads.Start.LazyInit
public import ProverX64V3Clmul.Runtime.Threads.Start.Frame
import all ProverX64V3Clmul.Runtime.Threads.Start.LazyInit

/-!
# The segments of `LazyKey::lazy_init` on its frame (threads, a thread's start)

The frame walks of `Start/LazyInit.lean` as runs on `lazy_init`'s frame alone (`LAcc fb`, each step from a directive of
`lazy_init`): the 40 bytes below the
return address and the return address. After the prologue a thread stands at a place `j` (`LAt`): RSP `fb`, RBP
`fb + 32`, the frame mapped. The keys `pthread_key_create` writes are 4-byte words of the frame: the first at
`fb + 16`, the second at `fb + 12` (`keyAt`). A leaf's branch condition is stated on the registers and the frame at
the segment's start; the two leaves at the return (42) restore RBP and RBX from the frame (`LRet`).

- `lhead_run` (0 → 5), `make_run` (6 → `pthread_key_create` at 8, RDI the first key's word);
- `made_run` (9): a failure to 47, a key `0` to `DTORS+8`'s second load (14), else to the `lock cmpxchgq` (30) with
  RDI the key;
- `make2_run` (15 → 17, RDI the second key's word); `made2_run` (18): a failure to 47, else to
  `pthread_key_delete` of the first key (22);
- `del_run` (23): a failure to 60, a second key `0` to 55, else to the `lock cmpxchgq` (30);
- `swap_run` (31): installed (ZF set) to the return with the key, else to `pthread_key_delete` of its own (33);
- `del2_run` (34): a failure to 60, else to the return with the installed key.
-/

namespace ProverAsm.Threads.Start.LazyInit

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime

@[expose] public section

/-- **A thread at `lazy_init`'s entry** (placed at `k`): RSP the return address's slot, `fb + 40`, the frame mapped. -/
structure LEntry [Host] (k : Nat) (fb : BitVec 64) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 0)
  rsp : rspOf st.data = fb + 40#64
  mapped : Mapped st.data.dmem fb 48

/-- **A thread in `lazy_init` at its place `j`**, after the prologue: RSP `fb`, RBP `fb + 32`, the frame mapped. -/
structure LAt [Host] (k : Nat) (fb : BitVec 64) (j : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + j)
  rsp : rspOf st.data = fb
  rbp : reg st.data .rbp = fb + 32#64
  mapped : Mapped st.data.dmem fb 48

/-- A step of `lazy_init` that reads and writes only its frame, the 48 bytes at `fb`, from one of its directives
(`LzPc`: before the box's `free`, so a place where the box is live). -/
abbrev LAcc [Host] (fb : BitVec 64) (s : MachineState) (P : MachineState → Prop) : Prop :=
  FAccR fb 48 s P ∧ LzPc s.pc

/-- The address of the message "out of TLS keys" (`Spawn.noKeysMessageLabel`), printed after a failed
`pthread_key_create`. -/
abbrev noKeysMsg [Kraken.Labels] : BitVec 64 := (Kraken.label! ".Lanon.d74135bdccc798679365a46b1d65ca28.461").toBitVec

/-- The address of the message on two keys `0` (`Spawn.zeroKeyMessageLabel`). -/
abbrev zeroKeyMsg [Kraken.Labels] : BitVec 64 := (Kraken.label! ".Lanon.d74135bdccc798679365a46b1d65ca28.180").toBitVec

/-- std's `Stderr::write_fmt`, which `lazy_init` calls with a message on keys before aborting. -/
def writeFmtLabel : Label :=
  "_RNvYNtNtNtNtCs8ZKwes1zzDd_3std3sys5stdio4unix6StderrNtNtNtCskADBYZwJmSU_4core2io5write5Write9write_fmtBa_"

/-- std's `key::unix::fail`, which reports a failed `pthread_key_delete`. -/
def keyFailLbl : Label := "_RNvNtNtNtNtCs8ZKwes1zzDd_3std3sys12thread_local3key4unix4fail"

/-- The 4-byte key word of the frame at `fb + off` in the memory `d`, as a register holds it. -/
def keyAt (d : DataMem) (fb : BitVec 64) (off : Nat) : BitVec 64 := BitVec.ofNat 64 (wordOf d (fb + BitVec.ofNat 64 off) 4)

/-- **At the return** (42): RSP the return address's slot, RBP and RBX the words the prologue saved (in `u`'s memory,
the segment's start), the frame mapped. -/
structure LRet [Host] (k : Nat) (fb : BitVec 64) (u : MachineData) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 42)
  rsp : rspOf st.data = fb + 40#64
  rbp : reg st.data .rbp = BitVec.ofNat 64 (wordOf u.dmem (fb + 32#64) 8)
  rbx : reg st.data .rbx = BitVec.ofNat 64 (wordOf u.dmem (fb + 24#64) 8)
  mapped : Mapped st.data.dmem fb 48

end

public section

section
variable [Host] {k : Nat} {fb : BitVec 64}

theorem lentry_match {u : MachineData} (h : rspOf u = fb + 40#64) (ret : BitVec 64) :
    Match (envF fb 48 u ret) lEntry u :=
  match_ofMachine ⟨rfl, trivial⟩ ⟨by
    show rspOf u = fb + BitVec.ofInt 64 40
    rw [h]; rfl, trivial⟩ trivial trivial trivial

theorem lfr_match {u : MachineData} (h : rspOf u = fb) (hb : reg u .rbp = fb + 32#64) (ret : BitVec 64) :
    Match (envF fb 48 u ret) lFr u :=
  match_ofMachine ⟨rfl, trivial⟩ ⟨by
    show rspOf u = fb + BitVec.ofInt 64 0
    rw [h, show BitVec.ofInt 64 0 = 0#64 by decide, BitVec.add_zero], by
    show reg u .rbp = fb + BitVec.ofInt 64 32
    rw [hb]; rfl, trivial⟩ trivial trivial trivial

/-- **A leaf of a frame walk is a place**: RSP `fb`, RBP `fb + 32`, the frame mapped. -/
theorem leaf_lat (hnw : fb.toNat + 48 ≤ 2 ^ 64) {u : MachineState} (hf : Mapped u.data.dmem fb 48)
    {ret : BitVec 64} {S : SState} {st : MachineState} (hs : Match (envF fb 48 u.data ret) S st.data)
    (hsp : S.reg .rsp = some (.ptr 0 0)) (hbp : S.reg .rbp = some (.ptr 0 32)) {j : Nat}
    (hpc : st.pc = Host.addrOf (k + j)) : LAt k fb j st where
  pc := hpc
  rsp := (leaf_ptr (o := 0) hs hsp).trans (by rw [BitVec.add_zero])
  rbp := leaf_ptr (o := 32) hs hbp
  mapped := leaf_mapped hnw hf hs

/-- **A leaf at the return**: RSP `fb + 40`, RBP and RBX loaded from the frame's words at 32 and 24. -/
theorem leaf_lret (hnw : fb.toNat + 48 ≤ 2 ^ 64) {u : MachineState} (hf : Mapped u.data.dmem fb 48)
    {ret : BitVec 64} {S : SState} {st : MachineState} (hs : Match (envF fb 48 u.data ret) S st.data)
    (hsp : S.reg .rsp = some (.ptr 0 40)) (hbp : S.reg .rbp = some (.load 0 32 8))
    (hbx : S.reg .rbx = some (.load 0 24 8)) (hpc : st.pc = Host.addrOf (k + 42)) : LRet k fb u.data st where
  pc := hpc
  rsp := leaf_ptr (o := 40) hs hsp
  rbp := (hs.regs .rbp _ hbp).trans (load_frame hf (by omega))
  rbx := (hs.regs .rbx _ hbx).trans (load_frame hf (by omega))
  mapped := leaf_mapped hnw hf hs

/-- Every directive of `lazy_init` is a place of `LzPc`. -/
theorem lzOk (hp : Placed LazyKeyLazyInit.code k) {cuts : List Nat} :
    ∀ j, j ∉ cuts → j < LazyKeyLazyInit.code.length → LzPc (Host.addrOf (k + j)) :=
  fun j _ hj ↦ ⟨k, j, hp, hj, rfl⟩

/-- **What a segment after the prologue keeps**, from `u` to `st`: R14, R15 and DF (`lazy_init` saves neither
register, and its callers' are live across it), and the frame's 24 bytes at `fb + 24`: the saved RBX and RBP and the
return address, which the return (42) reads. -/
def LKeep (fb : BitVec 64) (u st : MachineData) : Prop :=
  reg st .r14 = reg u .r14 ∧ reg st .r15 = reg u .r15 ∧ st.df = u.df ∧
    ∀ q, InRange (fb + BitVec.ofNat 64 24) 24 q → st.dmem.get? q = u.dmem.get? q

omit [Host] in
theorem LKeep.trans {fb : BitVec 64} {a b c : MachineData} (h₁ : LKeep fb a b) (h₂ : LKeep fb b c) :
    LKeep fb a c :=
  ⟨h₂.1.trans h₁.1, h₂.2.1.trans h₁.2.1, h₂.2.2.1.trans h₁.2.2.1, fun q hq ↦ (h₂.2.2.2 q hq).trans (h₁.2.2.2 q hq)⟩

/-- A leaf that keeps R14, R15 and the frame's bytes from 24 on (checked on its writes). -/
theorem leaf_lkeep {u : MachineData} {ret : BitVec 64} {S : SState} {st : MachineData}
    (hs : Match (envF fb 48 u ret) S st) (h14 : S.reg .r14 = some (.reg .r14)) (h15 : S.reg .r15 = some (.reg .r15))
    (hw : ∀ i < 24, findWrite 0 (24 + i) S.mem = none) : LKeep fb u st :=
  ⟨hs.regs .r14 _ h14, hs.regs .r15 _ h15, hs.df, leaf_bytes_kept hs (by omega) hw⟩

/-! ## The runs -/

variable (hp : Placed LazyKeyLazyInit.code k) (hnw : fb.toNat + 48 ≤ 2 ^ 64)
include hp hnw

/-- **The prologue** (0 → 5): the pushes and the frame. -/
theorem lhead_run {u : MachineState} (hu : LEntry k fb u) :
    Eventually (LAcc fb) (fun st ↦ LAt k fb 5 st ∧ Saved u.data st.data) u :=
  fwalkOk (ret := 0) hp lHead hnw hu.pc hu.mapped (lentry_match hu.rsp 0) ⟨trivial, trivial⟩
    ⟨fun _ ⟨hs, _, hq⟩ ↦ .done _ ⟨leaf_lat hnw hu.mapped hs rfl rfl hq, leaf_saved hs rfl rfl rfl rfl rfl⟩, trivial⟩
    (lzOk hp) (by decide)

/-- **The prologue's saved words** (0 → 5): RBP and RBX at the entry pushed to `fb + 32` and `fb + 24`, the words
`LRet` restores them from; the return address at `fb + 40` kept, and DF. -/
theorem lhead_saved {u : MachineState} (hu : LEntry k fb u) :
    Eventually (LAcc fb) (fun st ↦ LAt k fb 5 st ∧ Saved u.data st.data ∧
      WordAt st.data.dmem (fb + BitVec.ofNat 64 24) 8 (reg u.data .rbx).toNat ∧
      WordAt st.data.dmem (fb + BitVec.ofNat 64 32) 8 (reg u.data .rbp).toNat ∧
      (∀ q, InRange (fb + BitVec.ofNat 64 40) 8 q → st.data.dmem.get? q = u.data.dmem.get? q) ∧
      st.data.df = u.data.df) u :=
  fwalkOk (ret := 0) hp lHead hnw hu.pc hu.mapped (lentry_match hu.rsp 0) ⟨trivial, trivial⟩
    ⟨fun _ ⟨hs, _, hq⟩ ↦ .done _ ⟨leaf_lat hnw hu.mapped hs rfl rfl hq, leaf_saved hs rfl rfl rfl rfl rfl,
      leaf_word_reg hs (by omega) (by decide), leaf_word_reg hs (by omega) (by decide),
      leaf_bytes_kept hs (by omega) (by decide), hs.df⟩, trivial⟩
    (lzOk hp) (by decide)

/-- **After the destructor's load** (6): to `pthread_key_create` (8), RDI the first key's word at `fb + 16`. -/
theorem make_run {u : MachineState} (hu : LAt k fb 6 u) :
    Eventually (LAcc fb) (fun st ↦ LAt k fb 8 st ∧ Saved u.data st.data ∧ reg st.data .rdi = fb + 16#64 ∧
      LKeep fb u.data st.data) u :=
  fwalkOk (ret := 0) hp lMake hnw hu.pc hu.mapped (lfr_match hu.rsp hu.rbp 0) ⟨trivial, trivial⟩
    ⟨fun _ ⟨hs, _, hq⟩ ↦ .done _ ⟨leaf_lat hnw hu.mapped hs rfl rfl hq, leaf_saved hs rfl rfl rfl rfl rfl,
      leaf_ptr (o := 16) hs rfl, leaf_lkeep hs rfl rfl (by decide)⟩, trivial⟩
    (lzOk hp) (by decide)

/-- **After `pthread_key_create`** (9, its result in EAX, the key at `fb + 16`): a failure to 47; a key `0` to the
destructor's second load (14); else to the `lock cmpxchgq` (30) with RDI and RBX the key and RAX `0`. -/
theorem made_run {u : MachineState} (hu : LAt k fb 9 u) :
    Eventually (LAcc fb) (fun st ↦ (LAt k fb 47 st ∧ (reg u.data .rax).setWidth 32 ≠ 0 ∧
        reg st.data .rsi = noKeysMsg ∧ LKeep fb u.data st.data) ∨
      (LAt k fb 30 st ∧ (reg u.data .rax).setWidth 32 = 0 ∧ (keyAt u.data.dmem fb 16).setWidth 32 ≠ 0 ∧
        reg st.data .rax = 0#64 ∧ reg st.data .rdi = keyAt u.data.dmem fb 16 ∧
        reg st.data .rbx = keyAt u.data.dmem fb 16 ∧ LKeep fb u.data st.data) ∨
      (LAt k fb 14 st ∧ (reg u.data .rax).setWidth 32 = 0 ∧ (keyAt u.data.dmem fb 16).setWidth 32 = 0 ∧
        LKeep fb u.data st.data)) u :=
  fwalkOk (ret := 0) hp lMade hnw hu.pc hu.mapped (lfr_match hu.rsp hu.rbp 0) ⟨trivial, trivial, trivial, trivial⟩
    ⟨fun _ ⟨hs, hc, hq⟩ ↦ .done _ (.inl ⟨leaf_lat hnw hu.mapped hs rfl rfl hq, by
        simpa [not_eval, zero32_eval] using hc.1, hs.regs .rsi _ rfl, leaf_lkeep hs rfl rfl (by decide)⟩),
      fun _ ⟨hs, hc, hq⟩ ↦ .done _ (.inr (.inl ⟨leaf_lat hnw hu.mapped hs rfl rfl hq, by
        simpa [not_eval, zero32_eval] using hc.2.1, by
        simpa [not_eval, zero32s_eval, load_frame hu.mapped (show 16 + 4 ≤ 48 by omega), keyAt] using hc.1,
        hs.regs .rax _ rfl,
        (hs.regs .rdi _ rfl).trans (load_frame hu.mapped (by omega)),
        (hs.regs .rbx _ rfl).trans (load_frame hu.mapped (by omega)), leaf_lkeep hs rfl rfl (by decide)⟩)),
      fun _ ⟨hs, hc, hq⟩ ↦ .done _ (.inr (.inr ⟨leaf_lat hnw hu.mapped hs rfl rfl hq, by
        simpa [not_eval, zero32_eval] using hc.2.1, by
        simpa [not_eval, zero32s_eval, load_frame hu.mapped (show 16 + 4 ≤ 48 by omega), keyAt] using hc.1,
        leaf_lkeep hs rfl rfl (by decide)⟩)),
      trivial⟩
    (lzOk hp) (by decide)

/-- **After the destructor's second load** (15): to `pthread_key_create` (17), RDI the second key's word at
`fb + 12`. -/
theorem make2_run {u : MachineState} (hu : LAt k fb 15 u) :
    Eventually (LAcc fb) (fun st ↦ LAt k fb 17 st ∧ Saved u.data st.data ∧ reg st.data .rdi = fb + 12#64 ∧
      LKeep fb u.data st.data) u :=
  fwalkOk (ret := 0) hp lMake2 hnw hu.pc hu.mapped (lfr_match hu.rsp hu.rbp 0) ⟨trivial, trivial⟩
    ⟨fun _ ⟨hs, _, hq⟩ ↦ .done _ ⟨leaf_lat hnw hu.mapped hs rfl rfl hq, leaf_saved hs rfl rfl rfl rfl rfl,
      leaf_ptr (o := 12) hs rfl, leaf_lkeep hs rfl rfl (by decide)⟩, trivial⟩
    (lzOk hp) (by decide)

/-- **After the second `pthread_key_create`** (18): a failure to 47, else to `pthread_key_delete` of the first key
(22, RDI `0`, the first key) with RBX the second key. -/
theorem made2_run {u : MachineState} (hu : LAt k fb 18 u) :
    Eventually (LAcc fb) (fun st ↦ (LAt k fb 47 st ∧ (reg u.data .rax).setWidth 32 ≠ 0 ∧
        reg st.data .rsi = noKeysMsg ∧ LKeep fb u.data st.data) ∨
      (LAt k fb 22 st ∧ (reg u.data .rax).setWidth 32 = 0 ∧ reg st.data .rdi = 0#64 ∧
        reg st.data .rbx = keyAt u.data.dmem fb 12 ∧ LKeep fb u.data st.data)) u :=
  fwalkOk (ret := 0) hp lMade2 hnw hu.pc hu.mapped (lfr_match hu.rsp hu.rbp 0) ⟨trivial, trivial, trivial⟩
    ⟨fun _ ⟨hs, hc, hq⟩ ↦ .done _ (.inl ⟨leaf_lat hnw hu.mapped hs rfl rfl hq, by
        simpa [not_eval, zero32_eval] using hc.1, hs.regs .rsi _ rfl, leaf_lkeep hs rfl rfl (by decide)⟩),
      fun _ ⟨hs, hc, hq⟩ ↦ .done _ (.inr ⟨leaf_lat hnw hu.mapped hs rfl rfl hq, by
        simpa [not_eval, zero32_eval] using hc.1, hs.regs .rdi _ rfl,
        (hs.regs .rbx _ rfl).trans (load_frame hu.mapped (by omega)), leaf_lkeep hs rfl rfl (by decide)⟩), trivial⟩
    (lzOk hp) (by decide)

/-- **After `pthread_key_delete`** (23, the second key in RBX): a failure to 60; a second key `0` to 55; else to the
`lock cmpxchgq` (30) with RDI the second key (its low 32 bits) and RAX `0`. -/
theorem del_run {u : MachineState} (hu : LAt k fb 23 u) :
    Eventually (LAcc fb) (fun st ↦ (LAt k fb 60 st ∧ (reg u.data .rax).setWidth 32 ≠ 0 ∧ LKeep fb u.data st.data) ∨
      (LAt k fb 55 st ∧ (reg u.data .rax).setWidth 32 = 0 ∧ (reg u.data .rbx).setWidth 32 = 0 ∧
        reg st.data .rsi = zeroKeyMsg ∧ LKeep fb u.data st.data) ∨
      (LAt k fb 30 st ∧ (reg u.data .rax).setWidth 32 = 0 ∧ (reg u.data .rbx).setWidth 32 ≠ 0 ∧
        reg st.data .rax = 0#64 ∧ reg st.data .rdi = ((reg u.data .rbx).setWidth 32).setWidth 64 ∧
        LKeep fb u.data st.data)) u :=
  fwalkOk (ret := 0) hp lDel hnw hu.pc hu.mapped (lfr_match hu.rsp hu.rbp 0) ⟨trivial, trivial, trivial, trivial⟩
    ⟨fun _ ⟨hs, hc, hq⟩ ↦ .done _ (.inl ⟨leaf_lat hnw hu.mapped hs rfl rfl hq, by
        simpa [not_eval, zero32_eval] using hc.1, leaf_lkeep hs rfl rfl (by decide)⟩),
      fun _ ⟨hs, hc, hq⟩ ↦ .done _ (.inr (.inl ⟨leaf_lat hnw hu.mapped hs rfl rfl hq, by
        simpa [not_eval, zero32_eval] using hc.2.1, by simpa [zero32_eval] using hc.1, hs.regs .rsi _ rfl,
        leaf_lkeep hs rfl rfl (by decide)⟩)),
      fun _ ⟨hs, hc, hq⟩ ↦ .done _ (.inr (.inr ⟨leaf_lat hnw hu.mapped hs rfl rfl hq, by
        simpa [not_eval, zero32_eval] using hc.2.1, by simpa [zero32_eval] using hc.1, hs.regs .rax _ rfl,
        (hs.regs .rdi _ rfl).trans (by simp [Sym.eval, UnOp.apply, envF, Env.ofMachine, NativeRustcX64.reg, low,
          ext]), leaf_lkeep hs rfl rfl (by decide)⟩)), trivial⟩
    (lzOk hp) (by decide)

/-- **After the `lock cmpxchgq`** (31): installed (ZF set) to the return with RAX the key (RDI); another thread's key
there first (ZF clear) to `pthread_key_delete` of its own (33), RBX the installed key (RAX). -/
theorem swap_run {u : MachineState} (hu : LAt k fb 31 u) :
    Eventually (LAcc fb) (fun st ↦ (LRet k fb u.data st ∧ u.data.status.zf = true ∧
        reg st.data .rax = reg u.data .rdi ∧ LKeep fb u.data st.data) ∨
      (LAt k fb 33 st ∧ u.data.status.zf = false ∧ reg st.data .rbx = reg u.data .rax ∧
        reg st.data .rdi = reg u.data .rdi ∧ LKeep fb u.data st.data)) u :=
  fwalkOk (ret := 0) hp lSwap hnw hu.pc hu.mapped (lfr_match hu.rsp hu.rbp 0) ⟨trivial, trivial, trivial⟩
    ⟨fun _ ⟨hs, hc, hq⟩ ↦ .done _ (.inl ⟨leaf_lret hnw hu.mapped hs rfl rfl rfl hq, by
        simpa [SBool.eval, envF, Env.ofMachine] using hc.1, hs.regs .rax _ rfl, leaf_lkeep hs rfl rfl (by decide)⟩),
      fun _ ⟨hs, hc, hq⟩ ↦ .done _ (.inr ⟨leaf_lat hnw hu.mapped hs rfl rfl hq, by
        simpa [SBool.eval, envF, Env.ofMachine] using hc.1, hs.regs .rbx _ rfl, hs.regs .rdi _ rfl,
        leaf_lkeep hs rfl rfl (by decide)⟩), trivial⟩
    (lzOk hp) (by decide)

/-- **After deleting its own key** (34, the installed key in RBX): a failure to 60, else to the return with RAX the
installed key. -/
theorem del2_run {u : MachineState} (hu : LAt k fb 34 u) :
    Eventually (LAcc fb) (fun st ↦ (LAt k fb 60 st ∧ (reg u.data .rax).setWidth 32 ≠ 0 ∧ LKeep fb u.data st.data) ∨
      (LRet k fb u.data st ∧ (reg u.data .rax).setWidth 32 = 0 ∧ reg st.data .rax = reg u.data .rbx ∧
        LKeep fb u.data st.data)) u :=
  fwalkOk (ret := 0) hp lDel2 hnw hu.pc hu.mapped (lfr_match hu.rsp hu.rbp 0) ⟨trivial, trivial, trivial⟩
    ⟨fun _ ⟨hs, hc, hq⟩ ↦ .done _ (.inl ⟨leaf_lat hnw hu.mapped hs rfl rfl hq, by
        simpa [not_eval, zero32_eval] using hc.1, leaf_lkeep hs rfl rfl (by decide)⟩),
      fun _ ⟨hs, hc, hq⟩ ↦ .done _ (.inr ⟨leaf_lret hnw hu.mapped hs rfl rfl rfl hq, by
        simpa [not_eval, zero32_eval] using hc.1, hs.regs .rax _ rfl, leaf_lkeep hs rfl rfl (by decide)⟩), trivial⟩
    (lzOk hp) (by decide)

/-- **The return** (42, RSP `fb + 40`): one step to the return address (the frame's word at `fb + 40`), RSP
`fb + 48`, every other register and DF kept, the frame still mapped. -/
theorem lret_run {u : MachineState} (hpc : u.pc = Host.addrOf (k + 42)) (hrsp : rspOf u.data = fb + 40#64)
    (hf : Mapped u.data.dmem fb 48) :
    Eventually (LAcc fb) (fun st ↦
      st.pc = Int64.ofBitVec (BitVec.ofNat 64 (wordOf u.data.dmem (fb + BitVec.ofNat 64 40) 8)) ∧
      rspOf st.data = fb + BitVec.ofNat 64 48 ∧ (∀ r, r ≠ .rsp → reg st.data r = reg u.data r) ∧
      st.data.df = u.data.df ∧ Mapped st.data.dmem fb 48) u :=
  fwalkOk (ret := 0) hp lRet42 hnw hpc hf
    (match_ofMachine ⟨rfl, trivial⟩ ⟨by show rspOf u.data = fb + BitVec.ofInt 64 40; rw [hrsp]; rfl, trivial⟩
      trivial trivial trivial) ⟨trivial, trivial⟩
    ⟨fun _ ⟨hs, _, hq⟩ ↦ .done _ ⟨hq.trans (congrArg Int64.ofBitVec (load_frame hf (by omega))),
      leaf_ptr hs rfl, fun r hr ↦ hs.regs r (.reg r) (by cases r <;> first | rfl | exact absurd rfl hr), hs.df,
      leaf_mapped hnw hf hs⟩, trivial⟩
    (lzOk hp) (by decide)

variable (hnw8 : (fb - 8#64).toNat + 56 ≤ 2 ^ 64)
include hnw8

omit hnw in
/-- **The calls that end the start** (47 and 55, the message on keys' printing; 60, `key::unix::fail`): one step on
the frame and the return address's slot below it (the 56 bytes at `fb - 8`) to the callee, RSI kept. -/
theorem lend_run {j : Nat} (hj : j = 47 ∨ j = 55 ∨ j = 60) {u : MachineState} (hu : LAt k fb j u)
    (hf : Mapped u.data.dmem (fb - 8#64) 56) :
    Eventually (fun s P ↦ FAccR (fb - 8#64) 56 s P ∧ LzPc s.pc) (fun st ↦
      (j ≠ 60 → st.pc = Kraken.label! writeFmtLabel) ∧ (j = 60 → st.pc = Kraken.label! keyFailLbl) ∧
      reg st.data .rsi = reg u.data .rsi) u := by
  have hm : ∀ ret, Match (envF (fb - 8#64) 56 u.data ret) lCall u.data := fun _ ↦
    match_ofMachine ⟨rfl, trivial⟩
      ⟨by
          show rspOf u.data = fb - 8#64 + BitVec.ofInt 64 8
          rw [hu.rsp, show BitVec.ofInt 64 8 = 8#64 from rfl]; bv_omega,
        by
          show reg u.data .rbp = fb - 8#64 + BitVec.ofInt 64 40
          rw [hu.rbp, show BitVec.ofInt 64 40 = 40#64 from rfl]; bv_omega, trivial⟩
      trivial trivial trivial
  rcases hj with rfl | rfl | rfl
  · exact fwalkOk (ret := (Host.addrOf (k + 48)).toBitVec) hp lCall47 hnw8 hu.pc hf (hm _) ⟨rfl, trivial⟩
      ⟨fun _ ⟨hs, _, hq⟩ ↦ .done _ ⟨fun _ ↦ hq.1, fun h ↦ absurd h (by decide), hs.regs .rsi _ rfl⟩, trivial⟩
      (lzOk hp) (by decide)
  · exact fwalkOk (ret := (Host.addrOf (k + 56)).toBitVec) hp lCall55 hnw8 hu.pc hf (hm _) ⟨rfl, trivial⟩
      ⟨fun _ ⟨hs, _, hq⟩ ↦ .done _ ⟨fun _ ↦ hq.1, fun h ↦ absurd h (by decide), hs.regs .rsi _ rfl⟩, trivial⟩
      (lzOk hp) (by decide)
  · exact fwalkOk (ret := (Host.addrOf (k + 61)).toBitVec) hp lCall60 hnw8 hu.pc hf (hm _) ⟨rfl, trivial⟩
      ⟨fun _ ⟨hs, _, hq⟩ ↦ .done _ ⟨fun h ↦ absurd rfl h, fun _ ↦ hq.1, hs.regs .rsi _ rfl⟩, trivial⟩
      (lzOk hp) (by decide)

end

end

end ProverAsm.Threads.Start.LazyInit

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
`LRet` restores them from. -/
theorem lhead_saved {u : MachineState} (hu : LEntry k fb u) :
    Eventually (LAcc fb) (fun st ↦ LAt k fb 5 st ∧ Saved u.data st.data ∧
      WordAt st.data.dmem (fb + BitVec.ofNat 64 24) 8 (reg u.data .rbx).toNat ∧
      WordAt st.data.dmem (fb + BitVec.ofNat 64 32) 8 (reg u.data .rbp).toNat) u :=
  fwalkOk (ret := 0) hp lHead hnw hu.pc hu.mapped (lentry_match hu.rsp 0) ⟨trivial, trivial⟩
    ⟨fun _ ⟨hs, _, hq⟩ ↦ .done _ ⟨leaf_lat hnw hu.mapped hs rfl rfl hq, leaf_saved hs rfl rfl rfl rfl rfl,
      leaf_word_reg hs (by omega) (by decide), leaf_word_reg hs (by omega) (by decide)⟩, trivial⟩
    (lzOk hp) (by decide)

/-- **After the destructor's load** (6): to `pthread_key_create` (8), RDI the first key's word at `fb + 16`. -/
theorem make_run {u : MachineState} (hu : LAt k fb 6 u) :
    Eventually (LAcc fb) (fun st ↦ LAt k fb 8 st ∧ Saved u.data st.data ∧ reg st.data .rdi = fb + 16#64) u :=
  fwalkOk (ret := 0) hp lMake hnw hu.pc hu.mapped (lfr_match hu.rsp hu.rbp 0) ⟨trivial, trivial⟩
    ⟨fun _ ⟨hs, _, hq⟩ ↦ .done _ ⟨leaf_lat hnw hu.mapped hs rfl rfl hq, leaf_saved hs rfl rfl rfl rfl rfl,
      leaf_ptr (o := 16) hs rfl⟩, trivial⟩
    (lzOk hp) (by decide)

/-- **After `pthread_key_create`** (9, its result in EAX, the key at `fb + 16`): a failure to 47; a key `0` to the
destructor's second load (14); else to the `lock cmpxchgq` (30) with RDI and RBX the key and RAX `0`. -/
theorem made_run {u : MachineState} (hu : LAt k fb 9 u) :
    Eventually (LAcc fb) (fun st ↦ (LAt k fb 47 st ∧ (reg u.data .rax).setWidth 32 ≠ 0) ∨
      (LAt k fb 30 st ∧ (reg u.data .rax).setWidth 32 = 0 ∧ (keyAt u.data.dmem fb 16).setWidth 32 ≠ 0 ∧
        reg st.data .rax = 0#64 ∧ reg st.data .rdi = keyAt u.data.dmem fb 16 ∧
        reg st.data .rbx = keyAt u.data.dmem fb 16) ∨
      (LAt k fb 14 st ∧ (reg u.data .rax).setWidth 32 = 0 ∧ (keyAt u.data.dmem fb 16).setWidth 32 = 0)) u :=
  fwalkOk (ret := 0) hp lMade hnw hu.pc hu.mapped (lfr_match hu.rsp hu.rbp 0) ⟨trivial, trivial, trivial, trivial⟩
    ⟨fun _ ⟨hs, hc, hq⟩ ↦ .done _ (.inl ⟨leaf_lat hnw hu.mapped hs rfl rfl hq, by
        simpa [not_eval, zero32_eval] using hc.1⟩),
      fun _ ⟨hs, hc, hq⟩ ↦ .done _ (.inr (.inl ⟨leaf_lat hnw hu.mapped hs rfl rfl hq, by
        simpa [not_eval, zero32_eval] using hc.2.1, by
        simpa [not_eval, zero32s_eval, load_frame hu.mapped (show 16 + 4 ≤ 48 by omega), keyAt] using hc.1,
        hs.regs .rax _ rfl,
        (hs.regs .rdi _ rfl).trans (load_frame hu.mapped (by omega)),
        (hs.regs .rbx _ rfl).trans (load_frame hu.mapped (by omega))⟩)),
      fun _ ⟨hs, hc, hq⟩ ↦ .done _ (.inr (.inr ⟨leaf_lat hnw hu.mapped hs rfl rfl hq, by
        simpa [not_eval, zero32_eval] using hc.2.1, by
        simpa [not_eval, zero32s_eval, load_frame hu.mapped (show 16 + 4 ≤ 48 by omega), keyAt] using hc.1⟩)),
      trivial⟩
    (lzOk hp) (by decide)

/-- **After the destructor's second load** (15): to `pthread_key_create` (17), RDI the second key's word at
`fb + 12`. -/
theorem make2_run {u : MachineState} (hu : LAt k fb 15 u) :
    Eventually (LAcc fb) (fun st ↦ LAt k fb 17 st ∧ Saved u.data st.data ∧ reg st.data .rdi = fb + 12#64) u :=
  fwalkOk (ret := 0) hp lMake2 hnw hu.pc hu.mapped (lfr_match hu.rsp hu.rbp 0) ⟨trivial, trivial⟩
    ⟨fun _ ⟨hs, _, hq⟩ ↦ .done _ ⟨leaf_lat hnw hu.mapped hs rfl rfl hq, leaf_saved hs rfl rfl rfl rfl rfl,
      leaf_ptr (o := 12) hs rfl⟩, trivial⟩
    (lzOk hp) (by decide)

/-- **After the second `pthread_key_create`** (18): a failure to 47, else to `pthread_key_delete` of the first key
(22, RDI `0`, the first key) with RBX the second key. -/
theorem made2_run {u : MachineState} (hu : LAt k fb 18 u) :
    Eventually (LAcc fb) (fun st ↦ (LAt k fb 47 st ∧ (reg u.data .rax).setWidth 32 ≠ 0) ∨
      (LAt k fb 22 st ∧ (reg u.data .rax).setWidth 32 = 0 ∧ reg st.data .rdi = 0#64 ∧
        reg st.data .rbx = keyAt u.data.dmem fb 12)) u :=
  fwalkOk (ret := 0) hp lMade2 hnw hu.pc hu.mapped (lfr_match hu.rsp hu.rbp 0) ⟨trivial, trivial, trivial⟩
    ⟨fun _ ⟨hs, hc, hq⟩ ↦ .done _ (.inl ⟨leaf_lat hnw hu.mapped hs rfl rfl hq, by
        simpa [not_eval, zero32_eval] using hc.1⟩),
      fun _ ⟨hs, hc, hq⟩ ↦ .done _ (.inr ⟨leaf_lat hnw hu.mapped hs rfl rfl hq, by
        simpa [not_eval, zero32_eval] using hc.1, hs.regs .rdi _ rfl,
        (hs.regs .rbx _ rfl).trans (load_frame hu.mapped (by omega))⟩), trivial⟩
    (lzOk hp) (by decide)

/-- **After `pthread_key_delete`** (23, the second key in RBX): a failure to 60; a second key `0` to 55; else to the
`lock cmpxchgq` (30) with RDI the second key (its low 32 bits) and RAX `0`. -/
theorem del_run {u : MachineState} (hu : LAt k fb 23 u) :
    Eventually (LAcc fb) (fun st ↦ (LAt k fb 60 st ∧ (reg u.data .rax).setWidth 32 ≠ 0) ∨
      (LAt k fb 55 st ∧ (reg u.data .rax).setWidth 32 = 0 ∧ (reg u.data .rbx).setWidth 32 = 0) ∨
      (LAt k fb 30 st ∧ (reg u.data .rax).setWidth 32 = 0 ∧ (reg u.data .rbx).setWidth 32 ≠ 0 ∧
        reg st.data .rax = 0#64 ∧ reg st.data .rdi = ((reg u.data .rbx).setWidth 32).setWidth 64)) u :=
  fwalkOk (ret := 0) hp lDel hnw hu.pc hu.mapped (lfr_match hu.rsp hu.rbp 0) ⟨trivial, trivial, trivial, trivial⟩
    ⟨fun _ ⟨hs, hc, hq⟩ ↦ .done _ (.inl ⟨leaf_lat hnw hu.mapped hs rfl rfl hq, by
        simpa [not_eval, zero32_eval] using hc.1⟩),
      fun _ ⟨hs, hc, hq⟩ ↦ .done _ (.inr (.inl ⟨leaf_lat hnw hu.mapped hs rfl rfl hq, by
        simpa [not_eval, zero32_eval] using hc.2.1, by simpa [zero32_eval] using hc.1⟩)),
      fun _ ⟨hs, hc, hq⟩ ↦ .done _ (.inr (.inr ⟨leaf_lat hnw hu.mapped hs rfl rfl hq, by
        simpa [not_eval, zero32_eval] using hc.2.1, by simpa [zero32_eval] using hc.1, hs.regs .rax _ rfl,
        (hs.regs .rdi _ rfl).trans (by simp [Sym.eval, UnOp.apply, envF, Env.ofMachine, NativeRustcX64.reg, low,
          ext])⟩)), trivial⟩
    (lzOk hp) (by decide)

/-- **After the `lock cmpxchgq`** (31): installed (ZF set) to the return with RAX the key (RDI); another thread's key
there first (ZF clear) to `pthread_key_delete` of its own (33), RBX the installed key (RAX). -/
theorem swap_run {u : MachineState} (hu : LAt k fb 31 u) :
    Eventually (LAcc fb) (fun st ↦ (LRet k fb u.data st ∧ u.data.status.zf = true ∧
        reg st.data .rax = reg u.data .rdi) ∨
      (LAt k fb 33 st ∧ u.data.status.zf = false ∧ reg st.data .rbx = reg u.data .rax)) u :=
  fwalkOk (ret := 0) hp lSwap hnw hu.pc hu.mapped (lfr_match hu.rsp hu.rbp 0) ⟨trivial, trivial, trivial⟩
    ⟨fun _ ⟨hs, hc, hq⟩ ↦ .done _ (.inl ⟨leaf_lret hnw hu.mapped hs rfl rfl rfl hq, by
        simpa [SBool.eval, envF, Env.ofMachine] using hc.1, hs.regs .rax _ rfl⟩),
      fun _ ⟨hs, hc, hq⟩ ↦ .done _ (.inr ⟨leaf_lat hnw hu.mapped hs rfl rfl hq, by
        simpa [SBool.eval, envF, Env.ofMachine] using hc.1, hs.regs .rbx _ rfl⟩), trivial⟩
    (lzOk hp) (by decide)

/-- **After deleting its own key** (34, the installed key in RBX): a failure to 60, else to the return with RAX the
installed key. -/
theorem del2_run {u : MachineState} (hu : LAt k fb 34 u) :
    Eventually (LAcc fb) (fun st ↦ (LAt k fb 60 st ∧ (reg u.data .rax).setWidth 32 ≠ 0) ∨
      (LRet k fb u.data st ∧ (reg u.data .rax).setWidth 32 = 0 ∧ reg st.data .rax = reg u.data .rbx)) u :=
  fwalkOk (ret := 0) hp lDel2 hnw hu.pc hu.mapped (lfr_match hu.rsp hu.rbp 0) ⟨trivial, trivial, trivial⟩
    ⟨fun _ ⟨hs, hc, hq⟩ ↦ .done _ (.inl ⟨leaf_lat hnw hu.mapped hs rfl rfl hq, by
        simpa [not_eval, zero32_eval] using hc.1⟩),
      fun _ ⟨hs, hc, hq⟩ ↦ .done _ (.inr ⟨leaf_lret hnw hu.mapped hs rfl rfl rfl hq, by
        simpa [not_eval, zero32_eval] using hc.1, hs.regs .rax _ rfl⟩), trivial⟩
    (lzOk hp) (by decide)

end

end

end ProverAsm.Threads.Start.LazyInit

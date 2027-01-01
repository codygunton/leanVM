module

public import ProverX64V3Clmul.Runtime.Threads.Start.Hooks
public import ProverX64V3Clmul.Runtime.Threads.Start.Frame
import all ProverX64V3Clmul.Runtime.Threads.Start.Hooks

/-!
# The segments of the spawn hooks on their frame (threads, a thread's start)

The frame walks of `Start/Hooks.lean`'s spawn hooks (`Closure0Closure1Closure0`) as runs on their frame alone
(`FAcc fb 112`): the 104 bytes below the return address and the return address. After the prologue a thread stands
at a place `j` (`HkAt`): RSP `fb`, the frame mapped. A leaf's branch condition is stated on the registers at the
segment's start.

- `hkHead_run` (0 → the closure's hooks at 9, RBX the closure's data);
- `hkRead_run` (10 → `__tls_get_addr` at 13, RDI `SPAWN_HOOKS`' `tls_index`);
- `hkGetAddr_run` (14 → 15, R14 `SPAWN_HOOKS`' word in the block);
- `hkState_run` (16, the state byte in EAX): `0` to the word (19), `1` to the registration (91), any other to
  `panic_access_error` (96);
- `hkTake_run` (20 → 21), `hkSet_run` (22 → `SpawnHooks::drop` at 23, RDI the old hooks' word at `fb + 8`),
  `hkReg_run` (93 → 19);
- `hkDropped_run` (24, the old hooks' word `0`: `SpawnHooks::drop` took it) to the vector's loads (32);
- `hkVec0_run` (35, the vector empty) to its drop (72, RDI its buffer, RSI its length `0`);
- `hkEnd0_run` (73, no capacity) to the return (85), the callee-saved registers loaded from the frame.
-/

namespace ProverAsm.Threads.Start.Hooks

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Pool

@[expose] public section

/-- **A thread at the spawn hooks' entry** (placed at `k`): RSP the return address's slot, `fb + 104`, the frame
mapped. -/
structure HkEntry [Host] (k : Nat) (fb : BitVec 64) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 0)
  rsp : rspOf st.data = fb + 104#64
  mapped : Mapped st.data.dmem fb 112

/-- **A thread in the spawn hooks at its place `j`**, after the prologue: RSP `fb`, the frame mapped. -/
structure HkAt [Host] (k : Nat) (fb : BitVec 64) (j : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + j)
  rsp : rspOf st.data = fb
  mapped : Mapped st.data.dmem fb 112

/-- `SPAWN_HOOKS`' `tls_index` (`@TLSLD`). -/
def hooksTlsldLabel : Label :=
  "_RNvNCNKNvNtNtCs8ZKwes1zzDd_3std6thread9spawnhook11SPAWN_HOOKS0023___RUST_STD_INTERNAL_VAL@TLSLD"

/-- The frame's 8-byte word at `fb + off` in `d`, as a register holds it. -/
def frameWord (d : DataMem) (fb : BitVec 64) (off : Nat) : BitVec 64 :=
  BitVec.ofNat 64 (wordOf d (fb + BitVec.ofNat 64 off) 8)

/-- **At the return** (85): RSP the return address's slot; RBX, RBP and R12 to R15 the words the prologue saved (in
`u`'s memory, the segment's start); the frame mapped. -/
structure HkRet [Host] (k : Nat) (fb : BitVec 64) (u : MachineData) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 85)
  rsp : rspOf st.data = fb + 104#64
  rbx : reg st.data .rbx = frameWord u.dmem fb 56
  r12 : reg st.data .r12 = frameWord u.dmem fb 64
  r13 : reg st.data .r13 = frameWord u.dmem fb 72
  r14 : reg st.data .r14 = frameWord u.dmem fb 80
  r15 : reg st.data .r15 = frameWord u.dmem fb 88
  rbp : reg st.data .rbp = frameWord u.dmem fb 96
  mapped : Mapped st.data.dmem fb 112

end

public section

section
variable [Host] {k : Nat} {fb : BitVec 64}

theorem hkEntry_match {u : MachineData} (h : rspOf u = fb + 104#64) (ret : BitVec 64) :
    Match (envF fb 112 u ret) hkEntry u :=
  match_ofMachine ⟨rfl, trivial⟩ ⟨by
    show rspOf u = fb + BitVec.ofInt 64 104
    rw [h]; rfl, trivial⟩ trivial trivial trivial

theorem hkFr_match {u : MachineData} (h : rspOf u = fb) (ret : BitVec 64) : Match (envF fb 112 u ret) hkFr u :=
  match_ofMachine ⟨rfl, trivial⟩ ⟨by
    show rspOf u = fb + BitVec.ofInt 64 0
    rw [h, show BitVec.ofInt 64 0 = 0#64 by decide, BitVec.add_zero], trivial⟩ trivial trivial trivial

/-- `hkTaken`: the frame, its word at `fb + 8` (the old hooks) `0`. -/
theorem hkTaken_match {u : MachineData} (h : rspOf u = fb)
    (h0 : ∀ i < 8, u.dmem.get? (fb + BitVec.ofNat 64 (8 + i)) = some 0) (ret : BitVec 64) :
    Match (envF fb 112 u ret) hkTaken u :=
  (hkFr_match h ret).withKnownBytes fun i hi ↦ by
    show u.dmem.get? (fb + BitVec.ofNat 64 (8 + i)) = some (byteOf (BitVec.ofNat 64 0) i)
    rw [h0 i hi]
    simp [byteOf]

/-- `hkEmpty`: the frame, RAX and R12 (the vector's length and capacity) `0`. -/
theorem hkEmpty_match {u : MachineData} (h : rspOf u = fb) (hax : reg u .rax = 0) (h12 : reg u .r12 = 0)
    (ret : BitVec 64) : Match (envF fb 112 u ret) hkEmpty u :=
  match_ofMachine ⟨rfl, trivial⟩ ⟨by
    show rspOf u = fb + BitVec.ofInt 64 0
    rw [h, show BitVec.ofInt 64 0 = 0#64 by decide, BitVec.add_zero], hax, h12, trivial⟩ trivial trivial trivial

/-- `hkNoCap`: the frame, R12 (the vector's capacity) `0`. -/
theorem hkNoCap_match {u : MachineData} (h : rspOf u = fb) (h12 : reg u .r12 = 0) (ret : BitVec 64) :
    Match (envF fb 112 u ret) hkNoCap u :=
  match_ofMachine ⟨rfl, trivial⟩ ⟨by
    show rspOf u = fb + BitVec.ofInt 64 0
    rw [h, show BitVec.ofInt 64 0 = 0#64 by decide, BitVec.add_zero], h12, trivial⟩ trivial trivial trivial

/-- **A leaf of a frame walk is a place**: RSP `fb`, the frame mapped. -/
theorem leaf_hkat (hnw : fb.toNat + 112 ≤ 2 ^ 64) {u : MachineState} (hf : Mapped u.data.dmem fb 112)
    {ret : BitVec 64} {S : SState} {st : MachineState} (hs : Match (envF fb 112 u.data ret) S st.data)
    (hsp : S.reg .rsp = some (.ptr 0 0)) {j : Nat} (hpc : st.pc = Host.addrOf (k + j)) : HkAt k fb j st where
  pc := hpc
  rsp := (leaf_ptr (o := 0) hs hsp).trans (by rw [BitVec.add_zero])
  mapped := leaf_mapped hnw hf hs

/-! ## The runs -/

variable (hp : Placed Closure0Closure1Closure0.code k) (hnw : fb.toNat + 112 ≤ 2 ^ 64)
include hp hnw

/-- The return address's 8 bytes at `fb + 104` of `st` are those of `u`. -/
def HkRetKept (fb : BitVec 64) (u st : MachineData) : Prop :=
  ∀ q, InRange (fb + BitVec.ofNat 64 104) 8 q → st.dmem.get? q = u.dmem.get? q

/-- **The prologue** (0 → 9): the pushes and the frame, RBX the closure's data (RDI); DF and the return address
kept. -/
theorem hkHead_run {u : MachineState} (hu : HkEntry k fb u) :
    Eventually (FAcc fb 112) (fun st ↦ HkAt k fb 9 st ∧ reg st.data .rbx = reg u.data .rdi ∧
      reg st.data .r12 = reg u.data .r12 ∧ reg st.data .r13 = reg u.data .r13 ∧
      reg st.data .r14 = reg u.data .r14 ∧ reg st.data .r15 = reg u.data .r15 ∧ st.data.df = u.data.df ∧
      HkRetKept fb u.data st.data ∧ reg st.data .rdi = reg u.data .rdi) u :=
  fwalk (ret := 0) hp hkHead hnw hu.pc hu.mapped (hkEntry_match hu.rsp 0) ⟨trivial, trivial⟩
    ⟨fun _ ⟨hs, _, hq⟩ ↦ .done _ ⟨leaf_hkat hnw hu.mapped hs rfl hq, hs.regs .rbx _ rfl, hs.regs .r12 _ rfl,
      hs.regs .r13 _ rfl, hs.regs .r14 _ rfl, hs.regs .r15 _ rfl, hs.df,
      leaf_bytes_kept hs (by omega) (by decide), hs.regs .rdi _ rfl⟩, trivial⟩

/-- **The prologue's saved words** (0 → 9): RBX, R12 to R15 and RBP at the entry pushed to the frame's words at 56
to 96, the words `HkRet` restores them from. -/
theorem hkHead_saved {u : MachineState} (hu : HkEntry k fb u) :
    Eventually (FAcc fb 112) (fun st ↦ HkAt k fb 9 st ∧
      WordAt st.data.dmem (fb + BitVec.ofNat 64 56) 8 (reg u.data .rbx).toNat ∧
      WordAt st.data.dmem (fb + BitVec.ofNat 64 64) 8 (reg u.data .r12).toNat ∧
      WordAt st.data.dmem (fb + BitVec.ofNat 64 72) 8 (reg u.data .r13).toNat ∧
      WordAt st.data.dmem (fb + BitVec.ofNat 64 80) 8 (reg u.data .r14).toNat ∧
      WordAt st.data.dmem (fb + BitVec.ofNat 64 88) 8 (reg u.data .r15).toNat ∧
      WordAt st.data.dmem (fb + BitVec.ofNat 64 96) 8 (reg u.data .rbp).toNat) u :=
  fwalk (ret := 0) hp hkHead hnw hu.pc hu.mapped (hkEntry_match hu.rsp 0) ⟨trivial, trivial⟩
    ⟨fun _ ⟨hs, _, hq⟩ ↦ .done _ ⟨leaf_hkat hnw hu.mapped hs rfl hq, leaf_word_reg hs (by omega) (by decide),
      leaf_word_reg hs (by omega) (by decide), leaf_word_reg hs (by omega) (by decide),
      leaf_word_reg hs (by omega) (by decide), leaf_word_reg hs (by omega) (by decide),
      leaf_word_reg hs (by omega) (by decide)⟩, trivial⟩

/-- **After the closure's hooks** (10): to `__tls_get_addr` (13), RDI `SPAWN_HOOKS`' `tls_index`; DF and the return
address kept. -/
theorem hkRead_run {u : MachineState} (hu : HkAt k fb 10 u) :
    Eventually (FAcc fb 112) (fun st ↦ HkAt k fb 13 st ∧ Saved u.data st.data ∧
      reg st.data .rdi = (Kraken.label! hooksTlsldLabel).toBitVec ∧ st.data.df = u.data.df ∧
      HkRetKept fb u.data st.data) u :=
  fwalk (ret := 0) hp hkRead hnw hu.pc hu.mapped (hkFr_match hu.rsp 0) ⟨trivial, trivial⟩
    ⟨fun _ ⟨hs, _, hq⟩ ↦ .done _ ⟨leaf_hkat hnw hu.mapped hs rfl hq, leaf_saved hs rfl rfl rfl rfl rfl,
      hs.regs .rdi _ rfl, hs.df, leaf_bytes_kept hs (by omega) (by decide)⟩, trivial⟩

/-- **After `__tls_get_addr`** (14, the module's block in RAX): to the state byte's load (15), R14 `SPAWN_HOOKS`'
word; RAX, DF and the return address kept. -/
theorem hkGetAddr_run {u : MachineState} (hu : HkAt k fb 14 u) :
    Eventually (FAcc fb 112) (fun st ↦ HkAt k fb 15 st ∧ reg st.data .rbx = reg u.data .rbx ∧
      reg st.data .r12 = reg u.data .r12 ∧ reg st.data .r13 = reg u.data .r13 ∧
      reg st.data .r14 = reg u.data .rax + (Kraken.label! hooksDtpoffLabel).toBitVec ∧
      reg st.data .r15 = reg u.data .r15 ∧ reg st.data .rax = reg u.data .rax ∧ st.data.df = u.data.df ∧
      HkRetKept fb u.data st.data) u :=
  fwalk (ret := 0) hp hkGetAddr hnw hu.pc hu.mapped (hkFr_match hu.rsp 0) ⟨trivial, trivial⟩
    ⟨fun _ ⟨hs, _, hq⟩ ↦ .done _ ⟨leaf_hkat hnw hu.mapped hs rfl hq, hs.regs .rbx _ rfl, hs.regs .r12 _ rfl,
      hs.regs .r13 _ rfl, (hs.regs .r14 _ rfl).trans (by simp [Sym.eval, BinOp.apply]; rfl),
      hs.regs .r15 _ rfl, hs.regs .rax _ rfl, hs.df, leaf_bytes_kept hs (by omega) (by decide)⟩, trivial⟩

/-- **After the state byte's load** (16, in EAX): `0` (alive) to the word (19); `1` (not registered) to the
registration (91, RDI the word); any other (destroyed) to `panic_access_error` (96). -/
theorem hkState_run {u : MachineState} (hu : HkAt k fb 16 u) :
    Eventually (FAcc fb 112) (fun st ↦
      (HkAt k fb 96 st ∧ (reg u.data .rax).setWidth 32 ≠ 1 ∧ (reg u.data .rax).setWidth 32 ≠ 0) ∨
      (HkAt k fb 91 st ∧ (reg u.data .rax).setWidth 32 = 1 ∧ Saved u.data st.data ∧
        reg st.data .rdi = reg u.data .r14 ∧ st.data.df = u.data.df ∧ HkRetKept fb u.data st.data) ∨
      (HkAt k fb 19 st ∧ (reg u.data .rax).setWidth 32 = 0 ∧ Saved u.data st.data)) u :=
  fwalk (ret := 0) hp hkState16 hnw hu.pc hu.mapped (hkFr_match hu.rsp 0) ⟨trivial, trivial, trivial, trivial⟩
    ⟨fun _ ⟨hs, hc, hq⟩ ↦ .done _ (.inl ⟨leaf_hkat hnw hu.mapped hs rfl hq, by
        simpa [not_eval, SBool.eval, Sym.eval, CmpOp.apply, envF, Env.ofMachine, NativeRustcX64.reg, low,
          Bool.beq_eq_decide_eq] using hc.1, by simpa [not_eval, zero32_eval] using hc.2.1⟩),
      fun _ ⟨hs, hc, hq⟩ ↦ .done _ (.inr (.inl ⟨leaf_hkat hnw hu.mapped hs rfl hq, by
        simpa [not_eval, SBool.eval, Sym.eval, CmpOp.apply, envF, Env.ofMachine, NativeRustcX64.reg, low,
          Bool.beq_eq_decide_eq] using hc.1, leaf_saved hs rfl rfl rfl rfl rfl, hs.regs .rdi _ rfl, hs.df,
        leaf_bytes_kept hs (by omega) (by decide)⟩)),
      fun _ ⟨hs, hc, hq⟩ ↦ .done _ (.inr (.inr ⟨leaf_hkat hnw hu.mapped hs rfl hq, by
        simpa [not_eval, zero32_eval] using hc.1, leaf_saved hs rfl rfl rfl rfl rfl⟩)), trivial⟩

/-- **After `SPAWN_HOOKS`' first access** (20): to its second (21), the old hooks (RAX) stored at `fb + 8`; DF and
the return address kept. -/
theorem hkTake_run {u : MachineState} (hu : HkAt k fb 20 u) :
    Eventually (FAcc fb 112) (fun st ↦ HkAt k fb 21 st ∧ Saved u.data st.data ∧ st.data.df = u.data.df ∧
      HkRetKept fb u.data st.data ∧ WordAt st.data.dmem (fb + BitVec.ofNat 64 8) 8 (reg u.data .rax).toNat) u :=
  fwalk (ret := 0) hp hkTake hnw hu.pc hu.mapped (hkFr_match hu.rsp 0) ⟨trivial, trivial⟩
    ⟨fun _ ⟨hs, _, hq⟩ ↦ .done _ ⟨leaf_hkat hnw hu.mapped hs rfl hq, leaf_saved hs rfl rfl rfl rfl rfl, hs.df,
      leaf_bytes_kept hs (by omega) (by decide), leaf_word_reg hs (by omega) (by decide)⟩, trivial⟩

/-- **After `SPAWN_HOOKS`' second access** (22): to `SpawnHooks::drop` (23), RDI the old hooks' word at `fb + 8`;
DF, that word and the return address kept. -/
theorem hkSet_run {u : MachineState} (hu : HkAt k fb 22 u) :
    Eventually (FAcc fb 112) (fun st ↦ HkAt k fb 23 st ∧ Saved u.data st.data ∧ reg st.data .rdi = fb + 8#64 ∧
      st.data.df = u.data.df ∧ HkRetKept fb u.data st.data ∧
      ∀ q, InRange (fb + BitVec.ofNat 64 8) 8 q → st.data.dmem.get? q = u.data.dmem.get? q) u :=
  fwalk (ret := 0) hp hkSet hnw hu.pc hu.mapped (hkFr_match hu.rsp 0) ⟨trivial, trivial⟩
    ⟨fun _ ⟨hs, _, hq⟩ ↦ .done _ ⟨leaf_hkat hnw hu.mapped hs rfl hq, leaf_saved hs rfl rfl rfl rfl rfl,
      leaf_ptr (o := 8) hs rfl, hs.df, leaf_bytes_kept hs (by omega) (by decide),
      leaf_bytes_kept hs (by omega) (by decide)⟩, trivial⟩

/-- **After the registration** (93): to the word (19); DF and the return address kept. -/
theorem hkReg_run {u : MachineState} (hu : HkAt k fb 93 u) :
    Eventually (FAcc fb 112) (fun st ↦ HkAt k fb 19 st ∧ Saved u.data st.data ∧ st.data.df = u.data.df ∧
      HkRetKept fb u.data st.data) u :=
  fwalk (ret := 0) hp hkReg hnw hu.pc hu.mapped (hkFr_match hu.rsp 0) ⟨trivial, trivial⟩
    ⟨fun _ ⟨hs, _, hq⟩ ↦ .done _ ⟨leaf_hkat hnw hu.mapped hs rfl hq, leaf_saved hs rfl rfl rfl rfl rfl, hs.df,
      leaf_bytes_kept hs (by omega) (by decide)⟩, trivial⟩

/-- **After `SpawnHooks::drop`** (24), which took the old hooks (their word at `fb + 8` is `0`): to the vector's
loads (32), RAX `0`; DF and the return address kept. -/
theorem hkDropped_run {u : MachineState} (hu : HkAt k fb 24 u)
    (h0 : ∀ i < 8, u.data.dmem.get? (fb + BitVec.ofNat 64 (8 + i)) = some 0) :
    Eventually (FAcc fb 112) (fun st ↦ HkAt k fb 32 st ∧ Saved u.data st.data ∧ reg st.data .rax = 0#64 ∧
      st.data.df = u.data.df ∧ HkRetKept fb u.data st.data) u :=
  fwalk (ret := 0) hp hkDropped hnw hu.pc hu.mapped (hkTaken_match hu.rsp h0 0) ⟨trivial, trivial⟩
    ⟨fun _ ⟨hs, _, hq⟩ ↦ .done _ ⟨leaf_hkat hnw hu.mapped hs rfl hq, leaf_saved hs rfl rfl rfl rfl rfl,
      hs.regs .rax _ rfl, hs.df, leaf_bytes_kept hs (by omega) (by decide)⟩, trivial⟩

/-- **After the vector's loads** (35), its length (RAX) and capacity (R12) `0`: to its drop (72), RDI its buffer
(R15) and RSI its length `0`; DF and the return address kept. -/
theorem hkVec0_run {u : MachineState} (hu : HkAt k fb 35 u) (hax : reg u.data .rax = 0)
    (h12 : reg u.data .r12 = 0) :
    Eventually (FAcc fb 112) (fun st ↦ HkAt k fb 72 st ∧ reg st.data .r12 = 0#64 ∧
      reg st.data .r13 = reg u.data .r13 ∧ reg st.data .r14 = reg u.data .r14 ∧
      reg st.data .r15 = reg u.data .r15 ∧ reg st.data .rdi = reg u.data .r15 ∧ reg st.data .rsi = 0#64 ∧
      st.data.df = u.data.df ∧ HkRetKept fb u.data st.data) u :=
  fwalk (ret := 0) hp hkVec0 hnw hu.pc hu.mapped (hkEmpty_match hu.rsp hax h12 0) ⟨trivial, trivial⟩
    ⟨fun _ ⟨hs, _, hq⟩ ↦ .done _ ⟨leaf_hkat hnw hu.mapped hs rfl hq, hs.regs .r12 _ rfl, hs.regs .r13 _ rfl,
      hs.regs .r14 _ rfl, hs.regs .r15 _ rfl, hs.regs .rdi _ rfl,
      (hs.regs .rsi _ rfl).trans (by simp [Sym.eval, BinOp.apply]), hs.df,
      leaf_bytes_kept hs (by omega) (by decide)⟩, trivial⟩

/-- **After the vector's drop** (73), no capacity (R12 `0`): to the return (85), the callee-saved registers loaded
from the frame; DF and the return address kept. -/
theorem hkEnd0_run {u : MachineState} (hu : HkAt k fb 73 u) (h12 : reg u.data .r12 = 0) :
    Eventually (FAcc fb 112) (fun st ↦ HkRet k fb u.data st ∧ st.data.df = u.data.df ∧
      HkRetKept fb u.data st.data) u :=
  fwalk (ret := 0) hp hkEnd0 hnw hu.pc hu.mapped (hkNoCap_match hu.rsp h12 0) ⟨trivial, trivial⟩
    ⟨fun _ ⟨hs, _, hq⟩ ↦ .done _ ⟨⟨hq, leaf_ptr (o := 104) hs rfl,
      (hs.regs .rbx _ rfl).trans (load_frame hu.mapped (by omega)),
      (hs.regs .r12 _ rfl).trans (load_frame hu.mapped (by omega)),
      (hs.regs .r13 _ rfl).trans (load_frame hu.mapped (by omega)),
      (hs.regs .r14 _ rfl).trans (load_frame hu.mapped (by omega)),
      (hs.regs .r15 _ rfl).trans (load_frame hu.mapped (by omega)),
      (hs.regs .rbp _ rfl).trans (load_frame hu.mapped (by omega)), leaf_mapped hnw hu.mapped hs⟩, hs.df,
      leaf_bytes_kept hs (by omega) (by decide)⟩, trivial⟩

/-- **The return** (85, RSP `fb + 104`): one step to the return address (the frame's word at `fb + 104`), RSP
`fb + 112`, every other register and DF kept, the frame still mapped. -/
theorem hkRet_run {u : MachineState} (hpc : u.pc = Host.addrOf (k + 85)) (hrsp : rspOf u.data = fb + 104#64)
    (hf : Mapped u.data.dmem fb 112) :
    Eventually (FAcc fb 112) (fun st ↦
      st.pc = Int64.ofBitVec (BitVec.ofNat 64 (wordOf u.data.dmem (fb + BitVec.ofNat 64 104) 8)) ∧
      rspOf st.data = fb + BitVec.ofNat 64 112 ∧ (∀ r, r ≠ .rsp → reg st.data r = reg u.data r) ∧
      st.data.df = u.data.df ∧ Mapped st.data.dmem fb 112) u :=
  fwalk (ret := 0) hp hkRet85 hnw hpc hf (hkEntry_match hrsp 0) ⟨trivial, trivial⟩
    ⟨fun _ ⟨hs, _, hq⟩ ↦ .done _ ⟨hq.trans (congrArg Int64.ofBitVec (load_frame hf (by omega))),
      leaf_ptr hs rfl, fun r hr ↦ hs.regs r (.reg r) (by cases r <;> first | rfl | exact absurd rfl hr), hs.df,
      leaf_mapped hnw hf hs⟩, trivial⟩

end

end

end ProverAsm.Threads.Start.Hooks

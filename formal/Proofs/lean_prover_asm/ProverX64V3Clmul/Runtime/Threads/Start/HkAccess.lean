module

public import ProverX64V3Clmul.Runtime.Threads.Start.Access
public import ProverX64V3Clmul.Runtime.Threads.Start.Hooks
public import ProverAsm.Runtime.X64.PoolInit.Kit
import all ProverX64V3Clmul.Runtime.Threads.Start.Hooks

/-!
# The spawn hooks' single accesses (threads, a thread's start)

The accesses at the spawn hooks' cuts (`Start/Hooks.lean`) as runs on their bytes alone, each one step to the next
directive:

- the closure's data, read only (the first 32 bytes of the worker closure's data `dp`): its hooks' word at 24 into
  R15 (9, through RDI), the vector's capacity (32, into R12), buffer (33, into R15) and length (34, into RAX), through
  RBX; the capacity and the length are `0` (`StartBox.cap`, `StartBox.len`);
- `SPAWN_HOOKS`' 9 bytes (its word and state byte) in the thread's block (`a`, RAX plus its `@DTPOFF` at 15, R14
  after): the state byte at `a + 8` into EAX (15), the hooks' word at `a` into RAX (19), R15 stored there (21), the
  byte `0` stored at `a + 8` on the registration (92).

The closure's data is kept by the rely and read only (`ro_stepAt`); `SPAWN_HOOKS` is a thread-local, kept and the
thread's to write (`word_stepAt`). The shim's one access, the copy of the closure's 56 bytes, is in its head's walk
(`Start/ShSegs.lean`'s `shHead_run`, read only there).
-/

namespace ProverAsm.Threads.Start.Hooks

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Pool

public section

variable [Host] {k : Nat} (hp : Placed Closure0Closure1Closure0.code k)
include hp

/-- **The closure's hooks' word** (9, the word at RDI plus 24 into R15): every other register kept, no byte
changed. -/
theorem data9_run {u : MachineState} {dp : BitVec 64} (hpc : u.pc = Host.addrOf (k + 9))
    (hrb : reg u.data .rdi = dp) (hf : Mapped u.data.dmem dp 32) (hnw : NoWrap dp 32) :
    Eventually (AccPc (InRange dp 32) (fun _ ↦ False)) (fun st ↦ st.pc = Host.addrOf (k + 10) ∧
      reg st.data .r15 = BitVec.ofNat 64 (wordOf u.data.dmem (dp + BitVec.ofNat 64 24) 8) ∧
      (∀ r, r ≠ .r15 → reg st.data r = reg u.data r) ∧ st.data.df = u.data.df ∧
      ∀ q, st.data.dmem.get? q = u.data.dmem.get? q) u :=
  reg_read hp data9 rfl (by decide) rfl (fun r h1 h2 ↦ by cases r <;> first | rfl | exact absurd rfl h1 |
    exact absurd rfl h2) hpc (base0 hrb) hf hnw (codeOk hp)

omit hp in
/-- The state at the vector's loads: the closure's first 32 bytes at RBX, the capacity's and the length's words
`0`. -/
theorem match_vec {u : MachineData} {dp : BitVec 64} (hrb : reg u .rbx = dp) (hcap : WordAt u.dmem dp 8 0)
    (hlen : WordAt u.dmem (dp + 16#64) 8 0) : Match (envR dp 32 u) hkVecData u :=
  ((match_envR (n := 32) (po := 0) (base0 hrb)).withKnownBytes
    (ProverAsm.Runtime.X64.PoolInit.known_word (r := 0) (o := 0) (x := 0)
      (by show WordAt u.dmem (dp + 0#64) 8 0; rw [BitVec.add_zero]; exact hcap) (by decide) rfl)).withKnownBytes
    (ProverAsm.Runtime.X64.PoolInit.known_word (r := 0) (o := 16) (x := 0) hlen (by decide) rfl)

/-- **The vector's capacity and length** (32 into R12, 34 into RAX, through RBX), both `0`: the register `0`, every
other register kept, no byte changed. -/
theorem vec0_run {j : Nat} {rd : Reg64} (hj : (j = 32 ∧ rd = .r12) ∨ (j = 34 ∧ rd = .rax)) {u : MachineState}
    {dp : BitVec 64} (hpc : u.pc = Host.addrOf (k + j)) (hrb : reg u.data .rbx = dp) (hf : Mapped u.data.dmem dp 32)
    (hnw : NoWrap dp 32) (hcap : WordAt u.data.dmem dp 8 0) (hlen : WordAt u.data.dmem (dp + 16#64) 8 0) :
    Eventually (AccPc (InRange dp 32) (fun _ ↦ False)) (fun st ↦ st.pc = Host.addrOf (k + (j + 1)) ∧
      reg st.data rd = 0#64 ∧ (∀ r, r ≠ rd → reg st.data r = reg u.data r) ∧ st.data.df = u.data.df ∧
      ∀ q, st.data.dmem.get? q = u.data.dmem.get? q) u := by
  have hw : ∃ S', run Closure0Closure1Closure0.code Closure0Closure1Closure0.jumpTargets [j + 1] j hkVecData =
      some [⟨[], S', .at (j + 1)⟩] ∧ S'.reg rd = some (.lit 0) ∧ S'.reg .rbx = some (.ptr 0 0) ∧
      ∀ r, r ≠ rd → r ≠ .rbx → S'.reg r = some (.reg r) := by
    rcases hj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨_, data32, rfl, rfl, fun r h1 h2 ↦ by cases r <;> first | rfl | exact absurd rfl h1 |
        exact absurd rfl h2⟩
    · exact ⟨_, data34, rfl, rfl, fun r h1 h2 ↦ by cases r <;> first | rfl | exact absurd rfl h1 |
        exact absurd rfl h2⟩
  obtain ⟨S', hrun, hd, hb, hrest⟩ := hw
  exact (acc_oneOk hp hrun (envR_wf hf hnw) (envR_in (by unfold NoWrap at hnw; omega)) envR_ro hpc
    (match_vec hrb hcap hlen) (codeOk hp) (by simp)).monoR
    fun st ⟨hpc', hs, hso⟩ ↦ ⟨hpc', (hs.regs rd _ hd).trans rfl, fun r hr ↦ by
      by_cases hrb' : r = .rbx
      · subst hrb'
        exact (hs.regs .rbx _ hb).trans (base0 hrb).symm
      · exact hs.regs r _ (hrest r hr hrb'), hs.df, fun q ↦ hso q id⟩

/-- **The vector's buffer** (33, the word at RBX plus 8 into R15): every other register kept, no byte changed. -/
theorem data33_run {u : MachineState} {dp : BitVec 64} (hpc : u.pc = Host.addrOf (k + 33))
    (hrb : reg u.data .rbx = dp) (hf : Mapped u.data.dmem dp 32) (hnw : NoWrap dp 32) (hcap : WordAt u.data.dmem dp 8 0)
    (hlen : WordAt u.data.dmem (dp + 16#64) 8 0) :
    Eventually (AccPc (InRange dp 32) (fun _ ↦ False)) (fun st ↦ st.pc = Host.addrOf (k + 34) ∧
      reg st.data .r15 = BitVec.ofNat 64 (wordOf u.data.dmem (dp + BitVec.ofNat 64 8) 8) ∧
      (∀ r, r ≠ .r15 → reg st.data r = reg u.data r) ∧ st.data.df = u.data.df ∧
      ∀ q, st.data.dmem.get? q = u.data.dmem.get? q) u :=
  (acc_oneOk hp data33 (envR_wf hf hnw) (envR_in (by unfold NoWrap at hnw; omega)) envR_ro hpc
    (match_vec hrb hcap hlen) (codeOk hp) (by decide)).monoR fun st ⟨hpc', hs, hso⟩ ↦ ⟨hpc',
      (hs.regs .r15 _ rfl).trans (load_envR hf (by omega)), fun r hr ↦ by
        by_cases hrb' : r = .rbx
        · subst hrb'
          exact (hs.regs .rbx _ rfl).trans (base0 hrb).symm
        · exact hs.regs r (.reg r) (by cases r <;> first | rfl | exact absurd rfl hr | exact absurd rfl hrb'),
      hs.df, fun q ↦ hso q id⟩

omit hp in
/-- The state at `SPAWN_HOOKS`' state byte: its 9 bytes at `a`, RAX plus its `@DTPOFF`. -/
theorem match_state {u : MachineData} {a : BitVec 64} (ha : reg u .rax + addrOf hooksDtpoffLabel = a) :
    Match (envF a 9 u 0) hkState u :=
  match_ofMachine ⟨rfl, trivial⟩ trivial trivial trivial ⟨by
    show reg u .rax + (addrOf hooksDtpoffLabel + BitVec.ofNat 64 8) = a + BitVec.ofInt 64 8
    rw [← ha, BitVec.add_assoc]
    rfl, trivial⟩

/-- **`SPAWN_HOOKS`' state byte** (15, the byte at `a + 8` zero-extended into EAX, `a` RAX plus its `@DTPOFF`): RAX
the byte, every other register kept, no byte changed. -/
theorem state15_run {u : MachineState} {a : BitVec 64} (hpc : u.pc = Host.addrOf (k + 15))
    (ha : reg u.data .rax + addrOf hooksDtpoffLabel = a) (hf : Mapped u.data.dmem a 9) (hnw : NoWrap a 9) :
    Eventually (AccPc (InRange a 9) (InRange a 9)) (fun st ↦ st.pc = Host.addrOf (k + 16) ∧
      reg st.data .rax = BitVec.ofNat 64 (wordOf u.data.dmem (a + 8#64) 1) ∧
      (∀ r, r ≠ .rax → reg st.data r = reg u.data r) ∧ st.data.df = u.data.df ∧
      ∀ q, st.data.dmem.get? q = u.data.dmem.get? q) u :=
  (w_oneOk hp state15 hpc hf hnw (match_state ha) (codeOk hp) (by decide)).monoR
    fun st ⟨hpc', hs, hso⟩ ↦ ⟨hpc', by
      refine (hs.regs .rax _ rfl).trans ?_
      have h := load_frame (ret := 0) hf (off := 8) (m := 1) (by omega)
      have hlt : wordOf u.data.dmem (a + 8#64) 1 < 256 := by simpa using wordOf_lt_pow u.data.dmem (a + 8#64) 1
      simp only [Sym.eval] at h ⊢
      rw [h]
      apply BitVec.eq_of_toNat_eq
      simp [UnOp.apply, low, ext]
      omega,
    fun r hr ↦ hs.regs r (.reg r) (by cases r <;> first | rfl | exact absurd rfl hr), hs.df,
    same_of_nowr rfl hs hso⟩

omit hp in
/-- The state at an access of `SPAWN_HOOKS` through R14: its 9 bytes at `a`. -/
theorem match_r14 {u : MachineData} {a : BitVec 64} (h : reg u .r14 = a) : Match (envF a 9 u 0) hkTls u :=
  match_ofMachine ⟨rfl, trivial⟩ ⟨base0 h, trivial⟩ trivial trivial trivial

/-- **`SPAWN_HOOKS`' word** (19, the word at R14 into RAX): every other register kept, no byte changed. -/
theorem tls19_run {u : MachineState} {a : BitVec 64} (hpc : u.pc = Host.addrOf (k + 19)) (h14 : reg u.data .r14 = a)
    (hf : Mapped u.data.dmem a 9) (hnw : NoWrap a 9) :
    Eventually (AccPc (InRange a 9) (InRange a 9)) (fun st ↦ st.pc = Host.addrOf (k + 20) ∧
      reg st.data .rax = BitVec.ofNat 64 (wordOf u.data.dmem a 8) ∧ (∀ r, r ≠ .rax → reg st.data r = reg u.data r) ∧
      st.data.df = u.data.df ∧ ∀ q, st.data.dmem.get? q = u.data.dmem.get? q) u :=
  (w_oneOk hp tls19 hpc hf hnw (match_r14 h14) (codeOk hp) (by decide)).monoR
    fun st ⟨hpc', hs, hso⟩ ↦ ⟨hpc', by
      have h := load_frame (ret := 0) hf (off := 0) (m := 8) (by omega)
      rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at h
      exact (hs.regs .rax _ rfl).trans h,
    fun r hr ↦ by
      by_cases h' : r = .r14
      · subst h'; exact (hs.regs .r14 _ rfl).trans (base0 h14).symm
      · exact hs.regs r (.reg r) (by cases r <;> first | rfl | exact absurd rfl hr | exact absurd rfl h'),
    hs.df, same_of_nowr rfl hs hso⟩

/-- **`SPAWN_HOOKS`' word set** (21, R15 into the word at R14): the word is R15, every register kept, no other byte
changed. -/
theorem tls21_run {u : MachineState} {a : BitVec 64} (hpc : u.pc = Host.addrOf (k + 21)) (h14 : reg u.data .r14 = a)
    (hf : Mapped u.data.dmem a 9) (hnw : NoWrap a 9) :
    Eventually (AccPc (InRange a 9) (InRange a 9)) (fun st ↦ st.pc = Host.addrOf (k + 22) ∧
      WordAt st.data.dmem a 8 (reg u.data .r15).toNat ∧ (∀ r, reg st.data r = reg u.data r) ∧
      st.data.df = u.data.df ∧ SameOutside u.data.dmem st.data.dmem (InRange a 9) ∧ Mapped st.data.dmem a 9) u :=
  (w_oneOk hp tls21 hpc hf hnw (match_r14 h14) (codeOk hp) (by decide)).monoR
    fun st ⟨hpc', hs, hso⟩ ↦ ⟨hpc', by
      have h := word_sym_at hs (r := 0) (o := 0) (v := .reg .r15) rfl (by omega) (by decide)
      rwa [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at h,
    fun r ↦ by
      by_cases h' : r = .r14
      · subst h'; exact (hs.regs .r14 _ rfl).trans (base0 h14).symm
      · exact hs.regs r (.reg r) (by cases r <;> first | rfl | exact absurd rfl h'),
    hs.df, hso, leaf_mapped (by unfold NoWrap at hnw; omega) hf hs⟩

/-- **`SPAWN_HOOKS`' registration** (92, the byte `0` at R14 plus 8): the state byte is `0`, every register kept, no
other byte changed, the word's 8 bytes among them. -/
theorem tls92_run {u : MachineState} {a : BitVec 64} (hpc : u.pc = Host.addrOf (k + 92)) (h14 : reg u.data .r14 = a)
    (hf : Mapped u.data.dmem a 9) (hnw : NoWrap a 9) :
    Eventually (AccPc (InRange a 9) (InRange a 9)) (fun st ↦ st.pc = Host.addrOf (k + 93) ∧
      WordAt st.data.dmem (a + 8#64) 1 0 ∧ (∀ r, reg st.data r = reg u.data r) ∧
      st.data.df = u.data.df ∧ SameOutside u.data.dmem st.data.dmem (InRange a 9) ∧ Mapped st.data.dmem a 9 ∧
      ∀ q, InRange a 8 q → st.data.dmem.get? q = u.data.dmem.get? q) u :=
  (w_oneOk hp tls92 hpc hf hnw (match_r14 h14) (codeOk hp) (by decide)).monoR
    fun st ⟨hpc', hs, hso⟩ ↦ ⟨hpc',
      word_val_at hs (r := 0) (o := 8) (m := 1) (v := .lit 0) rfl (by omega) (by decide) (by decide) rfl
        (by decide),
    fun r ↦ by
      by_cases h' : r = .r14
      · subst h'; exact (hs.regs .r14 _ rfl).trans (base0 h14).symm
      · exact hs.regs r (.reg r) (by cases r <;> first | rfl | exact absurd rfl h'),
    hs.df, hso, leaf_mapped (by unfold NoWrap at hnw; omega) hf hs, fun q hq ↦
      leaf_bytes_kept hs (o := 0) (m := 8) (by omega) (by decide) q
        (by rwa [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero])⟩

end

end ProverAsm.Threads.Start.Hooks

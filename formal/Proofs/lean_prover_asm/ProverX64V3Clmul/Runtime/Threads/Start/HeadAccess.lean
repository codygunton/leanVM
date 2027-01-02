module

public import ProverX64V3Clmul.Runtime.Threads.Start.Access
public import ProverX64V3Clmul.Runtime.Threads.Start.Walks
public import ProverAsm.Runtime.X64.PoolInit.Kit
import all ProverX64V3Clmul.Runtime.Threads.Start.Walks

/-!
# The loop head's single accesses (threads, a thread's start)

The accesses at the loop head's cuts (`Start/Walks.lean`) as runs on their bytes alone, each one step to the next
directive: the thread-local stores of `WORKER_ID` (12, RBX) and `IN_TASK` (13, `1`) and the load of `CURRENT` (24,
into RAX), each at RAX (the thread's block) plus the variable's `@DTPOFF`; the load of the record's `Once` word (31,
into EAX, R13 8 below it), read only; the GOT loads of `syscall` (48, into RBX) and `__errno_location` (49, into
RBP), read only, from `ThreadImage`'s slots. The count's `lock incq` (27) and `lock decq` (39) are
`Start/Count.lean`'s `incStep27`, `decStep39`. A thread-local word is kept by the rely and the thread's to write
(`word_stepAt`); the `Once` word and a GOT slot are kept and read only (`ro_stepAt`). Each step stands at a place of
the head (`HeadPc`: the walks cut at `hOff` too, `acc_oneOk`).
-/

namespace ProverAsm.Threads.Start

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Pool

public section

variable [Host] {k : Nat} (hp : Placed Closure0Closure1Closure12.code k)
include hp

/-- **`WORKER_ID`'s store** (12, RBX into the word at RAX plus its `@DTPOFF`): the word is RBX, every register kept,
no other byte changed. -/
theorem tls12_run {u : MachineState} {a : BitVec 64} (hpc : u.pc = Host.addrOf (k + 12))
    (ha : reg u.data .rax + addrOf workerIdDtpoffLabel = a) (hf : Mapped u.data.dmem a 8) (hnw : NoWrap a 8) :
    Eventually (fun s P ↦ step1Acc (InRange a 8) (InRange a 8) Host.exe s P ∧ HeadPc s.pc)
      (fun st ↦ st.pc = Host.addrOf (k + 13) ∧
      WordAt st.data.dmem a 8 (reg u.data .rbx).toNat ∧ (∀ r, reg st.data r = reg u.data r) ∧
      st.data.df = u.data.df ∧ SameOutside u.data.dmem st.data.dmem (InRange a 8)) u :=
  (w_oneOk hp tls12 hpc hf hnw (match_tls ha) (headPc_cons hp) (by decide)).monoR fun st ⟨hpc', hs, hso⟩ ↦
    ⟨hpc', word_of_wr rfl hs, fun r ↦ hs.regs r (.reg r) (by cases r <;> rfl), hs.df, hso⟩

omit hp in
/-- A leaf that wrote the byte `1` at its one region's base: the byte there is `1`. -/
theorem byte_of_wr1 {S' : SState} {a : BitVec 64} {u st : MachineData} (hf : Mapped st.dmem a 1)
    (hmem : S'.mem = [⟨0, 0, 1, .lit 1⟩]) (hs : Match (envF a 1 u 0) S' st) : WordAt st.dmem a 1 1 := by
  refine ⟨hf, ?_⟩
  have h := hs.mem 0 a 1 rfl 0 (by decide)
  rw [hmem, show a + BitVec.ofNat 64 0 = a + 0#64 from rfl, BitVec.add_zero] at h
  simp only [wordOf, List.range_one, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, pow_zero,
    Nat.mul_one, Nat.add_zero, BitVec.add_zero, h]
  simp [memByte, findWrite, Sym.eval]
  decide

/-- **`IN_TASK`'s store** (13, the byte `1` at RAX plus its `@DTPOFF`): the byte is `1`, every register kept, no other
byte changed. -/
theorem tls13_run {u : MachineState} {a : BitVec 64} (hpc : u.pc = Host.addrOf (k + 13))
    (ha : reg u.data .rax + addrOf inTaskDtpoffLabel = a) (hf : Mapped u.data.dmem a 1) (hnw : NoWrap a 1) :
    Eventually (fun s P ↦ step1Acc (InRange a 1) (InRange a 1) Host.exe s P ∧ HeadPc s.pc)
      (fun st ↦ st.pc = Host.addrOf (k + 14) ∧
      WordAt st.data.dmem a 1 1 ∧ (∀ r, reg st.data r = reg u.data r) ∧
      st.data.df = u.data.df ∧ SameOutside u.data.dmem st.data.dmem (InRange a 1)) u :=
  (w_oneOk hp tls13 hpc hf hnw (match_tls ha) (headPc_cons hp) (by decide)).monoR fun st ⟨hpc', hs, hso⟩ ↦
    ⟨hpc', byte_of_wr1 (leaf_mapped (by unfold NoWrap at hnw; omega) hf hs) rfl hs,
      fun r ↦ hs.regs r (.reg r) (by cases r <;> rfl), hs.df, hso⟩

/-- **`CURRENT`'s load** (24, the word at RAX plus its `@DTPOFF` into RAX): every other register kept, no byte
changed. -/
theorem tls24_run {u : MachineState} {a : BitVec 64} (hpc : u.pc = Host.addrOf (k + 24))
    (ha : reg u.data .rax + addrOf currentDtpoffLabel = a) (hf : Mapped u.data.dmem a 8) (hnw : NoWrap a 8) :
    Eventually (fun s P ↦ step1Acc (InRange a 8) (InRange a 8) Host.exe s P ∧ HeadPc s.pc)
      (fun st ↦ st.pc = Host.addrOf (k + 25) ∧
      reg st.data .rax = BitVec.ofNat 64 (wordOf u.data.dmem a 8) ∧ (∀ r, r ≠ .rax → reg st.data r = reg u.data r) ∧
      st.data.df = u.data.df ∧ ∀ q, st.data.dmem.get? q = u.data.dmem.get? q) u :=
  (w_oneOk hp tls24 hpc hf hnw (match_tls ha) (headPc_cons hp) (by decide)).monoR
    fun st ⟨hpc', hs, hso⟩ ↦ ⟨hpc', by
      have h := load_frame (ret := 0) hf (off := 0) (m := 8) (by omega)
      rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at h
      exact (hs.regs .rax _ rfl).trans h,
    fun r hr ↦ hs.regs r (.reg r) (by cases r <;> first | rfl | exact absurd rfl hr), hs.df,
    same_of_nowr rfl hs hso⟩

/-- **The record's `Once` word's load** (31, the 4 bytes 8 past R13 into EAX, a read-only region, so the step writes
nothing): RAX their word, every other register kept, no byte changed. -/
theorem once31_run {u : MachineState} {a : BitVec 64} (hpc : u.pc = Host.addrOf (k + 31))
    (ha : reg u.data .r13 = a + BitVec.ofInt 64 (-8)) (hf : Mapped u.data.dmem a 4) (hnw : NoWrap a 4) :
    Eventually (fun s P ↦ step1Acc (InRange a 4) (fun _ ↦ False) Host.exe s P ∧ HeadPc s.pc)
      (fun st ↦ st.pc = Host.addrOf (k + 32) ∧
      reg st.data .rax = BitVec.ofNat 64 (wordOf u.data.dmem a 4) ∧ (∀ r, r ≠ .rax → reg st.data r = reg u.data r) ∧
      st.data.df = u.data.df ∧ ∀ q, st.data.dmem.get? q = u.data.dmem.get? q) u :=
  (acc_oneOk hp once31 (envR_wf hf hnw) (envR_in (by unfold NoWrap at hnw; omega)) envR_ro hpc (match_envR ha)
    (headPc_cons hp) (by decide)).monoR
    fun st ⟨hpc', hs, hso⟩ ↦ ⟨hpc', by
      have h := load_envR hf (off := 0) (m := 4) (by omega)
      rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at h
      exact (hs.regs .rax _ rfl).trans h,
    fun r hr ↦ by
      by_cases h13 : r = .r13
      · subst h13; exact (hs.regs .r13 _ rfl).trans ha.symm
      · exact hs.regs r (.reg r) (by cases r <;> first | rfl | exact absurd rfl hr | exact absurd rfl h13),
    hs.df, fun q ↦ hso q id⟩

/-- **A GOT load of the loop head** (48 `syscall` into RBX, 49 `__errno_location` into RBP), from the slot holding
the function's address (`ThreadImage`'s for `__errno_location`; `syscall`'s slot is not in `threadSyms`): the register
holds the function's address, every other register kept, reading the slot only, no byte changed. -/
theorem got_run {j : Nat} {l : Label} {rd : Reg64}
    (hj : (j = 48 ∧ l = "syscall" ∧ rd = .rbx) ∨ (j = 49 ∧ l = "__errno_location" ∧ rd = .rbp))
    {u : MachineState} (hpc : u.pc = Host.addrOf (k + j))
    (hslot : WordAt u.data.dmem (gotAddr l) 8 (Kraken.label! l).toBitVec.toNat)
    (hf : Mapped u.data.dmem (gotAddr l) 8) (hnw : NoWrap (gotAddr l) 8) :
    Eventually (fun s P ↦ step1Acc (InRange (gotAddr l) 8) (fun _ ↦ False) Host.exe s P ∧ HeadPc s.pc) (fun st ↦
      st.pc = Host.addrOf (k + (j + 1)) ∧ reg st.data rd = (Kraken.label! l).toBitVec ∧
      (∀ r, r ≠ rd → reg st.data r = reg u.data r) ∧ st.data.df = u.data.df ∧
      ∀ q, st.data.dmem.get? q = u.data.dmem.get? q) u := by
  have hm0 : Match (envR (gotAddr l) 8 u.data) ({ init [8] [] [] [] [(.label (l ++ "@GOTPCREL"), 0, 0)] with
      roRegions := [0] }) u.data :=
    match_ofMachine_ro ⟨rfl, trivial⟩ trivial trivial trivial ⟨by
      show (Kraken.label! (l ++ "@GOTPCREL")).toBitVec = gotAddr l + BitVec.ofInt 64 0
      rw [show BitVec.ofInt 64 0 = 0#64 by decide, BitVec.add_zero]; rfl, trivial⟩
  have hm : Match (envR (gotAddr l) 8 u.data) (hGot l) u.data := hm0.withKnownBytes
    (ProverAsm.Runtime.X64.PoolInit.known_word (x := (Kraken.label! l).toBitVec.toNat)
      (show WordAt u.data.dmem (gotAddr l + 0#64) 8 _ by rw [BitVec.add_zero]; exact hslot) (by decide)
      (by simp [Sym.eval]))
  have hi : j ∉ (j + 1) :: hOff := by rcases hj with ⟨rfl, -, -⟩ | ⟨rfl, -, -⟩ <;> decide
  have hw : ∃ S', run Closure0Closure1Closure12.code Closure0Closure1Closure12.jumpTargets ((j + 1) :: hOff) j
      (hGot l) =
      some [⟨[], S', .at (j + 1)⟩] ∧ S'.reg rd = some (.label l) ∧ ∀ r, r ≠ rd → S'.reg r = some (.reg r) := by
    rcases hj with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact ⟨_, got48, rfl, fun r hr ↦ by cases r <;> first | rfl | exact absurd rfl hr⟩
    · exact ⟨_, got49, rfl, fun r hr ↦ by cases r <;> first | rfl | exact absurd rfl hr⟩
  obtain ⟨S', hrun, hd, hrest⟩ := hw
  exact (acc_oneOk hp hrun (envR_wf hf hnw) (envR_in (by unfold NoWrap at hnw; omega)) envR_ro hpc hm
    (headPc_cons hp) hi).monoR
    fun st ⟨hpc', hs, hso⟩ ↦ ⟨hpc', (hs.regs rd _ hd).trans (by simp [Sym.eval]),
      fun r hr ↦ hs.regs r (.reg r) (hrest r hr), hs.df, fun q ↦ hso q id⟩

end

end ProverAsm.Threads.Start

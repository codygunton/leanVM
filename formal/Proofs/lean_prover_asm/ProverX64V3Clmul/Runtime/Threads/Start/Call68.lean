module

public import ProverX64V3Clmul.Runtime.Threads.Start.ThreadStart
public import ProverX64V3Clmul.Runtime.Threads.Start.Frame
public import ProverAsm.Runtime.X64.PoolInit.Kit
public import Elf.X64.Sym.WalkAcc
public import ProverAsm.Runtime.ClaimIn
import all ProverX64V3Clmul.Runtime.Threads.Start.ThreadStart

/-!
# `thread_start`'s call through the closure's vtable, from the image (threads, a thread's start)

`thread_start` calls the worker's closure by `callq *24(%r12)` (directive 68), R12 the vtable that the box names. The
walk `call68` takes the slot to hold the shim's address (`tVtCall`, `withKnownBytes`). Here that comes from the image:
the pool's vtable for a worker's closure is `startVtableLabel`, and its slot at `24` holds `startCallLabel`, the shim
(`shim_label`): `ThreadImage`'s clause, a fact of the loaded image (`.data.rel.ro`, bound by the final link) that
`StartReady` and `WorkerImage` carry. So the call is one step to the shim, with the return address 69 pushed
(`call68_run`), from a directive of `thread_start` (`CodePc`), reading the vtable's 32 bytes and the frame and writing
only the frame, which stays mapped.
-/

namespace ProverAsm.Threads.Start.ThreadStart

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime

public section

/-- The shim that the worker's closure's vtable names is `startCallLabel`, the trusted statement's name for it. -/
theorem shim_label : ProverX64V3Clmul.Pool.Closure0Closure1Shim.entryLabel = startCallLabel := rfl

variable [Host] {k : Nat}

/-- The environment of the call: region 0 the vtable's 32 bytes at `vt`, read only; region 1 the frame's 88 bytes, 8
below RSP; the return address the directive after the call. -/
abbrev envV (k : Nat) (m : MachineData) (vt : BitVec 64) : Env :=
  { Env.ofMachine m [(vt, 32), (rspOf m - 8#64, 88)] (fun _ ↦ 0) (Host.addrOf (k + 69)).toBitVec with
    roRegions := [0] }

/-- **The call through the vtable, from the image** (`ThreadImage`'s slot): at directive 68, R12 the pool's vtable for a
worker's closure, whose slot at `24` holds the shim, the call is one step that reads the vtable and the frame (the 88
bytes 8 below RSP) and writes only the frame, and lands at the shim's entry with the return address 69 pushed, RSP 8
lower, every other register and the direction flag as they were, and the frame still mapped; the step stands at a
directive of `thread_start` (`CodePc`). -/
theorem call68_run (hp : Placed ThreadStart.code k) {u : MachineState} (hpc : u.pc = Host.addrOf (k + 68))
    (h12 : reg u.data .r12 = addrOf startVtableLabel)
    (hslot : WordAt u.data.dmem (addrOf startVtableLabel + 24#64) 8 (addrOf startCallLabel).toNat)
    (hvm : Mapped u.data.dmem (addrOf startVtableLabel) 32) (hvn : NoWrap (addrOf startVtableLabel) 32)
    (hfm : Mapped u.data.dmem (rspOf u.data - 8#64) 88) (hfn : NoWrap (rspOf u.data - 8#64) 88)
    (hfv : Apart (rspOf u.data - 8#64) 88 (addrOf startVtableLabel) 32) :
    Eventually (fun s P ↦ step1Acc (fun q ↦ InRange (addrOf startVtableLabel) 32 q ∨
        InRange (rspOf u.data - 8#64) 88 q) (InRange (rspOf u.data - 8#64) 88) Host.exe s P ∧ CodePc s.pc)
      (fun st ↦ st.pc = Kraken.label! startCallLabel ∧ retOf st.data = Host.addrOf (k + 69) ∧
        rspOf st.data = rspOf u.data - 8#64 ∧ (∀ r, r ≠ .rsp → reg st.data r = reg u.data r) ∧
        st.data.df = u.data.df ∧ Mapped st.data.dmem (rspOf u.data - 8#64) 88) u := by
  have hwf : (envV k u.data (addrOf startVtableLabel)).WFRo := Env.wf_of_ro ⟨⟨hvm, hvn⟩, ⟨hfm, hfn⟩, trivial⟩ fun r r' b b' n n' hro hne hb hb' ↦ by
    match r, r', hb, hb' with
    | 0, _, _, _ => exact absurd (List.mem_singleton_self 0) hro
    | 1, 0, hb, hb' => cases hb; cases hb'; exact hfv
    | 1, 1, _, _ => exact absurd rfl hne
    | 1, _ + 2, _, hb' => simp at hb'
    | _ + 2, _, hb, _ => simp at hb
  have hm0 : Match (envV k u.data (addrOf startVtableLabel)) ({ init [32, 88] [(.r12, .ptr 0 0), (.rsp, .ptr 1 8)] with roRegions := [0] }) u.data :=
    match_ofMachine_ro ⟨rfl, rfl, trivial⟩
      ⟨by show reg u.data .r12 = addrOf startVtableLabel + BitVec.ofInt 64 0
          rw [h12, show BitVec.ofInt 64 0 = 0#64 by decide, BitVec.add_zero],
        by show rspOf u.data = rspOf u.data - 8#64 + BitVec.ofInt 64 8
           rw [show BitVec.ofInt 64 8 = 8#64 by decide, BitVec.sub_add_cancel], trivial⟩ trivial trivial trivial
  have hm : Match (envV k u.data (addrOf startVtableLabel)) tVtCall u.data := hm0.withKnownBytes
    (ProverAsm.Runtime.X64.PoolInit.known_word (x := (addrOf startCallLabel).toNat) hslot (by decide)
      (by simp [Sym.eval, addrOf]))
  have hsp : call68.S0.reg .rsp = some (.ptr 1 0) := rfl
  have hrest : ∀ r, r ≠ .rsp → call68.S0.reg r = tVtCall.reg r := fun r hr ↦ by
    cases r <;> first | rfl | exact absurd rfl hr
  refine walkOk (C := (· ∉ [69])) hp call68 hwf (fun r b n hb i hi ↦ ?_) (fun r b n hb _ i hi ↦ ?_) hpc hm
    ⟨rfl, trivial⟩ ⟨fun st ⟨hs, _, hq1, hq2⟩ ↦ .done _ ⟨hq1, hq2, ?_, fun r hr ↦ ?_, hs.df,
      fun j hj ↦ hs.kept_ro hwf _ (hfm j hj)⟩, trivial⟩ (fun _ h ↦ h)
    (fun _ _ hl ↦ codePc_of hp (by simp [startCodes]) hl) (by decide)
  · match r, hb with
    | 0, hb => cases hb; exact .inl (inRange_ofNat hi (by decide))
    | 1, hb => cases hb; exact .inr (inRange_ofNat hi (by decide))
    | _ + 2, hb => simp at hb
  · match r, hb with
    | 0, _ => exact absurd (List.mem_singleton_self 0) ‹_›
    | 1, hb => cases hb; exact inRange_ofNat hi (by decide)
    | _ + 2, hb => simp at hb
  · refine (hs.regs .rsp _ hsp).trans ?_
    show rspOf u.data - 8#64 + BitVec.ofInt 64 0 = rspOf u.data - 8#64
    rw [show BitVec.ofInt 64 0 = 0#64 by decide, BitVec.add_zero]
  · obtain ⟨v, hv⟩ : ∃ v, tVtCall.reg r = some v := by cases r <;> exact ⟨_, rfl⟩
    exact (hs.regs r v ((hrest r hr).trans hv)).trans (hm.regs r v hv).symm

/-- **The same, from `ThreadImage`**: the memory holds the image's words that the threads' code reads. -/
theorem call68_image (hp : Placed ThreadStart.code k) {u : MachineState} (hpc : u.pc = Host.addrOf (k + 68))
    (h12 : reg u.data .r12 = addrOf startVtableLabel) (hi : ThreadImage u.data.dmem)
    (hvm : Mapped u.data.dmem (addrOf startVtableLabel) 32) (hvn : NoWrap (addrOf startVtableLabel) 32)
    (hfm : Mapped u.data.dmem (rspOf u.data - 8#64) 88) (hfn : NoWrap (rspOf u.data - 8#64) 88)
    (hfv : Apart (rspOf u.data - 8#64) 88 (addrOf startVtableLabel) 32) :
    Eventually (fun s P ↦ step1Acc (fun q ↦ InRange (addrOf startVtableLabel) 32 q ∨
        InRange (rspOf u.data - 8#64) 88 q) (InRange (rspOf u.data - 8#64) 88) Host.exe s P ∧ CodePc s.pc)
      (fun st ↦ st.pc = Kraken.label! startCallLabel ∧ retOf st.data = Host.addrOf (k + 69) ∧
        rspOf st.data = rspOf u.data - 8#64 ∧ (∀ r, r ≠ .rsp → reg st.data r = reg u.data r) ∧
        st.data.df = u.data.df ∧ Mapped st.data.dmem (rspOf u.data - 8#64) 88) u :=
  call68_run hp hpc h12 hi.2.1 hvm hvn hfm hfn hfv

end

end ProverAsm.Threads.Start.ThreadStart

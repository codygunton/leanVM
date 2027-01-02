module

public import ProverX64V3Clmul.Runtime.Threads.Start.RegWalks
public import ProverX64V3Clmul.Runtime.Threads.Start.Frame
public import ProverAsm.Runtime.X64.PoolInit.Kit
import all ProverX64V3Clmul.Runtime.Threads.Start.RegWalks
import all ProverX64V3Clmul.Runtime.Threads.Start.CallSites

/-!
# `register` on a worker's start (threads, a thread's start)

- `callLeaf_reg91`: the spawn hooks' call of `register` (91) ends at a `CallLeaf`;
- `rg_run`: `register` from its entry to its tail jump to `__cxa_thread_atexit_impl`, the GOT slot holding that
  function's address, not `0` (`CxaThreadAtexitLinked`): it writes the 56 bytes below RSP alone, reads them, the
  return address and the slot, and jumps with RSP as at its entry, RDI the destructor (RSI at the entry), RSI the
  object (RDI), RDX `__dso_handle`'s word, the callee-saved registers and DF as at its entry.
-/

namespace ProverAsm.Threads.Start

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime
open ProverAsm.Runtime.LibcWitness (inRange_ofNat)

@[expose] public section

/-- `register`'s environment: region 0 the 56 bytes below RSP and the return address (at `fb`), region 1 the GOT slot
of `__cxa_thread_atexit_impl` (read only). -/
abbrev envRg [Kraken.Labels] (fb : BitVec 64) (u : MachineData) : Env :=
  { Env.ofMachine u [(fb, 64), (gotAddr "__cxa_thread_atexit_impl", 8)] (fun _ ↦ 0) 0 with roRegions := [1] }

end

public section

/-- The spawn hooks' call of `register` (91) ends at a `CallLeaf`. -/
theorem callLeaf_reg91 : CallLeaf hkReg91.S0 8 :=
  ⟨rfl, fun r hr ↦ by cases r <;> first | rfl | exact absurd rfl hr, rfl⟩

section
variable [Host] {k : Nat}

/-- **`register`, from its entry to its tail jump** (`rgRun`): the slot not `0` (`hln`), the branch to the fallback
is not taken. -/
theorem rg_run (hp : Placed ProverX64V3Clmul.Runtime.Register.code k)
    (hln : (Kraken.label! "__cxa_thread_atexit_impl").toBitVec ≠ 0) {fb : BitVec 64} {u : MachineState}
    (hpc : u.pc = Host.addrOf (k + 0)) (hrsp : rspOf u.data = fb + 56#64)
    (hslot : WordAt u.data.dmem (gotAddr "__cxa_thread_atexit_impl") 8
      (Kraken.label! "__cxa_thread_atexit_impl").toBitVec.toNat)
    (hgn : NoWrap (gotAddr "__cxa_thread_atexit_impl") 8) (hfm : Mapped u.data.dmem fb 64) (hfn : NoWrap fb 64)
    (hap : Apart fb 64 (gotAddr "__cxa_thread_atexit_impl") 8) :
    Eventually (fun s P ↦ step1Acc (fun q ↦ InRange fb 64 q ∨ InRange (gotAddr "__cxa_thread_atexit_impl") 8 q)
        (InRange fb 64) Host.exe s P ∧ CodePc s.pc)
      (fun st ↦ st.pc = Kraken.label! "__cxa_thread_atexit_impl" ∧ rspOf st.data = fb + 56#64 ∧
        reg st.data .rdi = reg u.data .rsi ∧ reg st.data .rsi = reg u.data .rdi ∧
        reg st.data .rdx = (Kraken.label! dsoHandleWordLabel).toBitVec ∧ Saved u.data st.data ∧
        reg st.data .rbp = reg u.data .rbp ∧ st.data.df = u.data.df ∧
        SameOutside u.data.dmem st.data.dmem (InRange fb 56) ∧ Mapped st.data.dmem fb 64) u := by
  have hwf : (envRg fb u.data).WFRo :=
    Env.wf_of_ro ⟨⟨hfm, hfn⟩, ⟨hslot.1, hgn⟩, trivial⟩ fun r r' b b' n n' hro hne hb hb' ↦ by
      match r, r', hb, hb' with
      | 0, 0, _, _ => exact absurd rfl hne
      | 0, 1, hb, hb' => cases hb; cases hb'; exact hap
      | 0, _ + 2, _, hb' => simp at hb'
      | 1, _, _, _ => exact absurd (List.mem_singleton_self 1) hro
      | _ + 2, _, hb, _ => simp at hb
  have hm0 : Match (envRg fb u.data)
      (initRo [1] [64, 8] [(.rsp, .ptr 0 56)] [(gotLabel "__cxa_thread_atexit_impl", 1)]) u.data :=
    match_ofMachine_ro ⟨rfl, rfl, trivial⟩
      ⟨by show rspOf u.data = fb + BitVec.ofInt 64 56
          rw [hrsp]; rfl, trivial⟩ ⟨rfl, trivial⟩ trivial trivial
  have hs0 : WordAt (envRg fb u.data).mem0 ((envRg fb u.data).base 1 + BitVec.ofNat 64 0) 8
      (Kraken.label! "__cxa_thread_atexit_impl").toBitVec.toNat := by
    show WordAt u.data.dmem (gotAddr "__cxa_thread_atexit_impl" + BitVec.ofNat 64 0) 8 _
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
    exact hslot
  have hm : Match (envRg fb u.data) rgEntry u.data :=
    hm0.withKnownBytes (ProverAsm.Runtime.X64.PoolInit.known_word hs0 (by decide) (by simp [Sym.eval]))
  have hnw := hfn
  unfold NoWrap at hnw
  refine walkOk (C := fun _ ↦ True) hp rgRun hwf (fun r b n hb i hi ↦ ?_) (fun r b n hb hro i hi ↦ ?_) hpc hm
    ⟨trivial, trivial, trivial⟩ ⟨fun st ⟨_, hc, _⟩ ↦ ?_, fun st ⟨hs, _, hq⟩ ↦ .done _ ⟨hq, ?_, hs.regs .rdi _ rfl,
      hs.regs .rsi _ rfl, (hs.regs .rdx _ rfl).trans rfl,
      ⟨hs.regs .rbx _ rfl, hs.regs .r12 _ rfl, hs.regs .r13 _ rfl, hs.regs .r14 _ rfl, hs.regs .r15 _ rfl⟩,
      hs.regs .rbp _ rfl, hs.df, fun q hq ↦ ?_, fun j hj ↦ hs.kept_ro hwf _ (hfm j hj)⟩, trivial⟩
    (fun _ _ ↦ trivial) (fun _ _ hl ↦ codePc_of hp (by simp [startCodes]) hl) trivial
  · match r, hb with
    | 0, hb => cases hb; exact .inl (inRange_ofNat hi (by decide))
    | 1, hb => cases hb; exact .inr (inRange_ofNat hi (by decide))
    | _ + 2, hb => simp at hb
  · match r, hb with
    | 0, hb => cases hb; exact inRange_ofNat hi (by decide)
    | 1, _ => exact absurd (List.mem_singleton_self 1) hro
    | _ + 2, hb => simp at hb
  · -- the fallback: the slot `0`
    have h := hc.1
    simp only [SBool.eval, Sym.eval, CmpOp.apply, low_W64, beq_iff_eq] at h
    exact absurd h hln
  · refine (hs.regs .rsp _ rfl).trans ?_
    show fb + BitVec.ofInt 64 56 = fb + 56#64
    rfl
  · refine hs.get?_mem0_ro hwf fun ⟨w, hw, b, sz, hbs, h1, h2⟩ ↦ hq ?_
    simp only [rgRun.S1, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> cases hbs <;> unfold InRange <;>
      simp only at h1 h2 <;> bv_omega

end

end

end ProverAsm.Threads.Start

module

public import ProverAsm.Commit.X64.Absorb.OnceSplit
public import ProverAsm.Runtime.X64.CallRule

/-!
# The `Once` closure in segments

On the pool's machine the closure's call of `calloc` ends a segment (`RtCallIn`), and other claims move before the
closure's next step. `closure_specIn` takes `calloc` as a step inside one run. This module gives the parts:

- `closure_toCalloc`: from the closure's entry to `calloc`, each step one of a segment (`RunStepIn`), and there the call
  as the segment's end. Right after it the closure is at `AtBack`, with the block that `calloc` gave;
- `AtBack.of_mem`: `AtBack` in another memory that has the closure's frame as it was and keeps `lock` mapped, which is
  what other claims' moves leave;
- `closure_toRet`: from `AtBack` in that memory to the closure's return (`BoxRet`), each step one of a segment;
- `once_end_at`: at the closure's return in any memory, the move `OnceEndIn`. `once_end` asks for the closure's whole
  run in one memory (`ClosurePost`). This asks for the registers, `Once::call`'s frame and the word RUNNING.

No part has the `Once` word in its footprint.
-/

namespace ProverAsm.Commit.X64.Once

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Commit.Merkle
open ProverX64V3Clmul.Calib ProverX64V3Clmul.KeccakGkr
open ProverAsm.Bus.X64 (UsizeAt.of_eq)
open ProverX64V3Clmul.Commit.MerkleProgressClosure02

@[expose] public section

section
variable [Host] {k : Nat} {rt : Runtime} {Sc n : Nat} {σ : RtState} {c nptr lock : BitVec 64} {m : MachineData}

/-- **The closure's first segment**: from its entry to its call of `calloc`, each step one of a segment (no captures and
a count from `2 ^ 63` on, for which it panics, are left to the caller), within `Rd` and `Wr`. There the call ends the segment (`RtCallIn`), and each return of `calloc` leaves the closure at
`AtBack`, with `n` in RBX and what `calloc`'s contract gives. -/
theorem closure_toCalloc (hp : NativeRustcX64.Placed code k) (hpre : ClosurePre rt Sc σ c nptr lock n m)
    (hb : rt.budget ≤ Sc) (hσ : rt.pre σ) (tb : BitVec 64) {stop : MachineState → Prop} {Rd Wr : BitVec 64 → Prop}
    (hRd : ∀ q, closureRd Sc c nptr lock m q → Rd q) (hWr : ∀ q, closureWr Sc c lock m q → Wr q) :
    Eventually (RunStepIn Host.exe rt.loose Rd Wr) (fun s ↦ (AtCalloc k c lock n m s ∧ RtCallIn rt tb Rd Wr stop s fun s' ↦
      AtBack k lock m s' ∧ reg s'.data .rbx = BitVec.ofNat 64 n ∧ s'.data.df = false ∧
        CallocPost rt Sc σ s.data s'.data Host.refuses) ∨ nptr = 0 ∨ 2 ^ 63 ≤ n) ⟨m, Kraken.label! claimOnceClosureLabel⟩ := by
  refine (closure_front (tr := RunStepIn Host.exe rt.loose Rd Wr) hp hpre fun s P h ↦ ?_).monoR
    fun s hs ↦ hs.imp (fun h ↦ ⟨h, ?_⟩) And.right
  · exact .single (.inl (step1Acc_iff.mp (Kraken.Effects.AllAcc.mono hRd hWr h)))
  · obtain ⟨hpre4, hnn, hdf4, hsr4⟩ := h.pre hpre
    refine .inr (.inr (.inr (.inr ⟨Sc, σ, ⟨hb, hσ⟩, h.pc, hpre4, by rw [hnn]; exact hpre.2.2.2.2.2.2.1, hdf4,
      fun q hq ↦ ?_, fun s' ⟨hpc, hrsp, hcp, hdf⟩ ↦ ?_⟩)))
    · have hw : closureWr Sc c lock m q := .inl (hsr4 q hq)
      exact ⟨hRd q (.inl hw), hWr q hw⟩
    · obtain ⟨_, ⟨hpost, -⟩, -⟩ := id hcp
      exact ⟨h.back hpre (hpc.trans h.ret) hrsp hpost, (hpost.1.1 .rbx rfl).trans h.rbx, hdf, hcp⟩

omit [Host] in
/-- A byte of the closure's frame, return address included. -/
theorem frame_in {i j : Nat} (h : i + j < 40) :
    InRange (stackBelow m 32) 40 (stackBelow m 32 + BitVec.ofNat 64 i + BitVec.ofNat 64 j) := by
  rw [NativeRustcX64.Sym.addr_add]
  exact Cfg.inRange_base_add h

/-- **`AtBack` after other claims' moves**: the registers as they were, the closure's frame as it was, and `lock` still
data memory. -/
theorem AtBack.of_mem {s s' : MachineState} (h : AtBack k lock m s) (hpc : s'.pc = s.pc)
    (hr : ∀ r, s'.data.regs.get64 r = s.data.regs.get64 r)
    (hf : ∀ q, InRange (stackBelow m 32) 40 q → s'.data.dmem.get? q = s.data.dmem.get? q)
    (hl : Mapped s'.data.dmem lock 16) : AtBack k lock m s' where
  pc := hpc.trans h.pc
  rsp := (hr .rsp).trans h.rsp
  r14 := (hr .r14).trans h.r14
  regs r h' := (hr r).trans (h.regs r h')
  oldRbx := UsizeAt.of_eq h.oldRbx fun _ hi ↦ hf _ (frame_in (by omega))
  oldR14 := UsizeAt.of_eq h.oldR14 fun _ hi ↦ hf _ (frame_in (by omega))
  ret j hj := by
    refine (hf _ ?_).trans (h.ret j hj)
    rw [show rspOf m = stackBelow m 32 + BitVec.ofNat 64 32 from (BitVec.sub_add_cancel _ _).symm]
    exact frame_in (by omega)
  frame i hi := by
    rw [hf _ (Cfg.inRange_base_add hi)]
    exact h.frame i hi
  slot := hl

/-- **The closure's last segment**: from right after `calloc`, in the memory there, to its return (`BoxRet`), or the
stop that names `calloc`'s call when it gave no block. Each step is one of a segment within `Rd` and `Wr`, which need hold only the closure's
frame and `lock`. -/
theorem closure_toRet (hp : NativeRustcX64.Placed code k) (hpre : ClosurePre rt Sc σ c nptr lock n m)
    {s : MachineState} (h : AtBack k lock m s) {Rd Wr : BitVec 64 → Prop} (hRd : ∀ q, backSet lock m q → Rd q)
    (hWr : ∀ q, backSet lock m q → Wr q) (href : reg s.data .rax = 0 → Host.refuses) :
    Eventually (RunStepIn Host.exe rt.loose Rd Wr) (fun st ↦ BoxRet lock m s.data st ∨ ClaimNull (boxCalls k) st) s := by
  have hcf : closureFrame = 32 := rfl
  obtain ⟨hlN, hlA⟩ := lock_nums hpre
  exact ((closure_back hp (StackOk.mono hpre.1.1 (by omega)) hlN (by omega) h href).of_imp fun _ _ h ↦
    .inl (step1Acc_iff.mp (Kraken.Effects.AllAcc.mono hRd hWr h))).monoR fun _ h ↦ h.imp_right And.right

end

end

end ProverAsm.Commit.X64.Once

namespace ProverAsm.Commit.X64.OnceInit

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Commit.Merkle
open ProverX64V3Clmul.Commit.MerkleProgressClosure0 ProverX64V3Clmul.Calib ProverX64V3Clmul.KeccakGkr
open ProverAsm.Commit.X64.Once (closureFrame)

@[expose] public section

section
variable [Host] {k : Nat} {rt : Runtime} {Sc n : Nat} {σ : RtState} {fp : Option (BitVec 64 × Nat)}
  {m0 m m1 : MachineData}

/-- **`initialize` right after `Once::call`**, entered at `m0`, from the state `m2` at the closure's return: the
callee-saved registers `m0`'s, the word COMPLETE, and memory as at `m2` but for the word and the stack. -/
structure Published (k Sc : Nat) (m0 m2 : MachineData) (s : MachineState) : Prop where
  pc : s.pc = Host.addrOf (k + b3Offset)
  rsp : rspOf s.data = stackBelow m0 48 + 8#64
  saved : ∀ r, calleeSaved r = true → s.data.regs.get64 r = m0.regs.get64 r
  df : s.data.df = false
  kept : Kept m2.dmem s.data.dmem
  hole : HoleKept m2 s.data
  word : WordAt s.data.dmem (off (reg m0 .rdi) 16) 4 0
  same : SameOutside m2.dmem s.data.dmem fun q ↦
    InRange (off (reg m0 .rdi) 16) 4 q ∨ scratch m0 (initStack Sc) q

/-- **The call ends, in any memory**: at the closure's return, in the call that `once_begin` opened from `m`, the
closure entered at `m1`. It asks for the callee-saved registers and `Once::call`'s frame as at `m1`, and the word
RUNNING, with a waiting caller or not. Other claims can have moved since `m1`. One move of the machine (`OnceEndIn`)
sets the word COMPLETE and returns to `initialize` (`Published`). -/
theorem once_end_at (h : OnceInitPre rt (initStack Sc) σ n fp m0) (a : AtCall m0 m)
    (hret : retOf m = Host.addrOf (k + b3Offset)) {st : MachineState} (hpc : st.pc = retOf m1)
    (hrsp : rspOf st.data = rspOf m1 + 8#64)
    (hsv : ∀ r, calleeSaved r = true → st.data.regs.get64 r = m1.regs.get64 r) (hdf : st.data.df = false)
    (hfr : ∀ q, InRange (rspOf m1) ((rspOf m - rspOf m1).toNat + 8) q → st.data.dmem.get? q = m1.dmem.get? q)
    (hrun : OnceRunning st.data.dmem (reg m .rdi)) {Rd Wr : BitVec 64 → Prop}
    (hRd : ∀ q, scratchRet m0 (initStack Sc) q → Rd q) (hWr : ∀ q, scratch m0 (initStack Sc) q → Wr q) :
    OnceEndIn Rd Wr ⟨Sc + closureFrame, m, m1⟩ st (Published k Sc m0 st.data) := by
  obtain ⟨hsr, hs⟩ := once_stack h a
  refine ⟨hpc, hrsp, hsv, hdf, hfr, hrun, fun q hq ↦ hRd q (hsr q hq), fun q hq ↦ hWr q (hs q hq),
    fun st' h1 h2 h3 h4 h5 h6 h7 h8 ↦ ?_⟩
  refine ⟨h1.trans hret, by rw [h2]; exact congrArg (· + 8#64) a.rsp, fun r hr ↦ (h3 r hr).trans (a.saved.1 r hr), h4,
    h5, h6, by rw [← a.rdi]; exact h7, fun q hq ↦ h8 q fun hx ↦ hq ?_⟩
  rcases hx with hx | hx
  · exact .inl (by rw [← a.rdi]; exact hx)
  · exact .inr (hs q hx)

/-- **From the closure's return to the end of the call** (`BoxRet`, `once_end_at`), the closure's last segment run from
`m1'`: the closure's entry state `m1` with the memory of its first segment. That memory has `Once::call`'s frame as at
`m1` (`hf1`), and right after `calloc` that frame is still so (`hf5`). `lock` is off that frame (`hoff`). -/
theorem once_end_box (h : OnceInitPre rt (initStack Sc) σ n fp m0) (a : AtCall m0 m)
    (hret : retOf m = Host.addrOf (k + b3Offset)) {m1' m5 : MachineData} {lock : BitVec 64}
    (hreg : ∀ r, m1'.regs.get64 r = m1.regs.get64 r) (hrt1 : retOf m1' = retOf m1) (hdf5 : m5.df = false)
    {st : MachineState} (hb : Once.BoxRet lock m1' m5 st)
    (hf5 : ∀ q, InRange (rspOf m1) ((rspOf m - rspOf m1).toNat + 8) q → m5.dmem.get? q = m1.dmem.get? q)
    (hoff : ∀ q, InRange (rspOf m1) ((rspOf m - rspOf m1).toNat + 8) q → ¬InRange lock 16 q)
    (hrun : OnceRunning st.data.dmem (reg m .rdi)) {Rd Wr : BitVec 64 → Prop}
    (hRd : ∀ q, scratchRet m0 (initStack Sc) q → Rd q) (hWr : ∀ q, scratch m0 (initStack Sc) q → Wr q) :
    OnceEndIn Rd Wr ⟨Sc + closureFrame, m, m1⟩ st (Published k Sc m0 st.data) :=
  once_end_at h a hret (hb.pc.trans hrt1) (by rw [hb.rsp]; exact congrArg (· + 8#64) (hreg .rsp))
    (fun r hr ↦ (hb.saved r hr).trans (hreg r)) (hb.df.trans hdf5)
    (fun q hq ↦ (hb.same q (hoff q hq)).trans (hf5 q hq)) hrun hRd hWr

end

end

#guard_axioms Once.closure_toCalloc
#guard_axioms Once.closure_toRet
#guard_axioms once_end_at
#guard_axioms once_end_box

end ProverAsm.Commit.X64.OnceInit

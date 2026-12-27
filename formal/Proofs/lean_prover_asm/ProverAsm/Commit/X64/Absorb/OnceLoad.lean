module

public import ProverAsm.Commit.X64.Absorb.OnceSplit
public import ProverAsm.Runtime.AtomicLoad

/-!
# `initialize`'s test of the `Once` word, split at its load

`once_init_to` runs `initialize` to its return or to the entry of `Once::call`. It reads the `Once` word as a byte of
its footprint and decides by the memory at the entry. On the pool's machine the load is the end of a segment, and other
claims move after it. So this module has two parts:

- `init_load`: at `initialize`'s entry the machine is at the word's load, an atomic access. That one step reads the word
  alone, writes nothing, and leaves the word's value in EAX (`Loaded`);
- `init_test`: from right after the load, in the memory there, with one of the word's four values in EAX: `0` returns,
  and each other value calls `Once::call` (`AtCall`). The run reads and writes only `initialize`'s 48 bytes of stack and
  its return address. The word's value now is no premise: it can be another one than EAX.
-/

namespace ProverAsm.Commit.X64.OnceInit

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Commit.Merkle
open ProverX64V3Clmul.Commit.MerkleProgressClosure0 ProverX64V3Clmul.Calib ProverX64V3Clmul.KeccakGkr
open ProverAsm.Bus.X64.Coarsen (usize_leaf)
open ProverAsm.Commit.X64.Finish (load_of_wordAt)

@[expose] public section

/-- **`v` was loaded into RAX** from the state `m`: no other register and no byte of memory changed. -/
def Loaded (v : Nat) (m m' : MachineData) : Prop :=
  m'.dmem = m.dmem ∧ m'.df = m.df ∧ reg m' .rax = BitVec.ofNat 64 v ∧
    ∀ r, r ≠ .rax → m'.regs.get64 r = m.regs.get64 r

/-- The state at the load: one region, the `Once` word, 16 above RDI, which the code only reads. -/
def lS : SState := { init [4] [(.rdi, .ptr 0 (-16))] with roRegions := [0] }

/-- The state after the load. -/
def lOut : SState := (Cfg.stepAt code 1 lS).getD lS

/-- The state after the load, for the rest of the function: one region, the 48 bytes of stack and the return address. -/
def tS : SState := init [56] [(.rsp, .ptr 0 48)]

/-- The test of EAX. -/
def eaxNe : SBool := .not (.cmp .eq .W32 (.bin .and .W32 (.reg .rax) (.reg .rax)) (.lit 0))

/-- The states after the test, after `b1` and after `b2`. -/
def tOut : SState := ((exec (b0.drop 2) tS).map (·.1)).getD tS
def rOut : SState := ((exec b1 tOut).map (·.1)).getD tS
def cOut : SState := ((exec b2 tOut).map (·.1)).getD tS

theorem load_run : Cfg.stepAt code 1 lS = some lOut := by decide +kernel
theorem lOut_mem : lOut.mem = [] := by decide +kernel
theorem lOut_rax : lOut.reg .rax = some (.load 0 0 4) := by decide +kernel
theorem lOut_regs : ∀ r ∈ allRegs, r = .rax ∨ ((lS.reg r).isSome = true ∧ lOut.reg r = lS.reg r) := by decide +kernel

theorem tOut_run : exec (b0.drop 2) tS = some (tOut, .cond eaxNe label_1) := by decide +kernel
theorem test_next : 2 + (b0.drop 2).length = b1Offset := by decide +kernel

theorem rOut_run : exec b1 tOut = some (rOut, .ret (.load 0 48 8)) := by decide +kernel
theorem rOut_mem : rOut.mem = [] := by decide +kernel
theorem rOut_keeps : keeps tS rOut = true := by decide +kernel
theorem rOut_rsp : rOut.reg .rsp = some (.ptr 0 56) := by decide +kernel

theorem cOut_run : exec b2 tOut = some (cOut, .call ProverAsm.Runtime.onceCallLabel) := by decide +kernel
theorem cOut_mem : cOut.mem = [⟨0, 0, 8, .retAddr⟩, ⟨0, 16, 8, .ptr 0 24⟩, ⟨0, 40, 8, .ptr 0 15⟩,
    ⟨0, 32, 8, .reg .rdi⟩, ⟨0, 24, 8, .reg .rsi⟩] := by decide +kernel
theorem cOut_keeps : keeps tS cOut = true := by decide +kernel
theorem cOut_regs : cOut.reg .rsp = some (.ptr 0 0) ∧ cOut.reg .rdi = some (.bin .add .W64 (.lit 16) (.reg .rdi)) ∧
    cOut.reg .rsi = some (.ptr 0 16) ∧ cOut.reg .rdx = some (.label claimOnceVtableLabel) := by decide +kernel

/-- The test of EAX, for the values that a `Once` word has. -/
theorem eaxNe_eval [Kraken.Labels] {env : Env} {v : Nat} (h : env.regs .rax = BitVec.ofNat 64 v)
    (hv : v = 0 ∨ v = 1 ∨ v = 3 ∨ v = 5) : eaxNe.eval env = decide (v ≠ 0) := by
  simp only [eaxNe, SBool.eval, Sym.eval, BinOp.apply, CmpOp.apply, h]
  rcases hv with rfl | rfl | rfl | rfl <;> decide

section
variable [Host] {k : Nat}

/-- **The load is an atomic access, and one step.** At `initialize`'s entry the machine is at the load of the `Once`
word. The step reads the word alone and writes nothing. It leaves the word's value `v` in RAX. -/
theorem init_load (hp : NativeRustcX64.Placed code k) {m0 : MachineData} {v : Nat}
    (hw : WordAt m0.dmem (off (reg m0 .rdi) 16) 4 v) (hnw : NoWrap (off (reg m0 .rdi) 16) 4) :
    AtomicAt Host.exe [(off (reg m0 .rdi) 16, 4)] ⟨m0, Kraken.label! onceInitLabel⟩ ∧
      step1In Host.exe (InRange (off (reg m0 .rdi) 16) 4) (fun _ ↦ False) ⟨m0, Kraken.label! onceInitLabel⟩
        fun s ↦ s.pc = Host.addrOf (k + 2) ∧ Loaded v m0 s.data := by
  have he : Kraken.label! onceInitLabel = Host.addrOf (k + 1) := by
    rw [show onceInitLabel = entryLabel from rfl, hp.label entry_at]
    exact (addrOf_label (hp.1.getElem?_of entry_at rfl)).symm
  let env : Env := { Env.ofMachine m0 [(off (reg m0 .rdi) 16, 4)] with roRegions := [0] }
  have hwf : env.WF := Env.wf_of ⟨⟨hw.1, hnw⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hm : Match env lS m0 := by
    refine match_ofMachine_ro ⟨rfl, trivial⟩ ⟨?_, trivial⟩ trivial trivial trivial
    show reg m0 .rdi = off (reg m0 .rdi) 16 + BitVec.ofInt 64 (-16)
    rw [off, show BitVec.ofInt 64 (-16) = 18446744073709551600#64 by decide]
    bv_omega
  rw [he]
  refine ⟨?_, allIn_mono (fun _ h ↦ h) (fun _ h ↦ h) (fun s hs ↦ ?_) _
    (step1In_at hp hwf.toWFRo hm load_run (Env.rd_sub fun r b n hb i hi ↦ ?_) (Env.wr_sub fun r b n hb hr i hi ↦ ?_))⟩
  · obtain ⟨r, e, hi, hx⟩ : ∃ r e,
        ProverX64V3Clmul.Commit.MerkleProgressClosure0.code[1]? =
            some (.instr (.regular .W64 .W32 (.mov (.reg r) (.regOrMem (.mem e))))) ∧
          lS.addr e = some (.ptr 0 0) := ⟨_, _, rfl, rfl⟩
    refine atomicAt_load32 hp hi hm hx ?_
    show off (reg m0 .rdi) 16 + BitVec.ofInt 64 0 = _
    rw [show BitVec.ofInt 64 0 = 0#64 by decide, BitVec.add_zero]
  · obtain ⟨hs, hpc⟩ := hs
    refine ⟨hpc, hs.dmem_eq hwf lOut_mem, hs.df, ?_, fun r hr ↦ ?_⟩
    · refine (hs.regs _ _ lOut_rax).trans ?_
      refine load_of_wordAt (env := env) (r := 0) (o := 0) (n := 4) ?_
      show WordAt m0.dmem (off (reg m0 .rdi) 16 + BitVec.ofNat 64 0) 4 v
      rw [BitVec.add_zero]
      exact hw
    · obtain ⟨h1, h2⟩ := (lOut_regs r (mem_allRegs r)).resolve_left hr
      obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp h1
      exact (hs.regs r x (h2.trans hx)).trans (hm.regs r x hx).symm
  · match r, hb with
    | 0, hb => cases hb; exact Cfg.inRange_base_add hi
    | _ + 1, hb => cases hb
  · match r, hb with
    | 0, _ => exact hr (List.mem_singleton_self 0)
    | _ + 1, hb => cases hb

/-- `b0` after the load. -/
theorem test_in (hp : NativeRustcX64.Placed code k) : (b0.drop 2).IsInfixAt Host.prog (k + 2) := by
  have h0 : b0.IsInfixAt Host.prog (k + b0Offset) := b0_in_code.trans hp.1 (List.cons_ne_nil _ _)
  exact h0.cons.2.cons.2

/-- **From right after the load**: EAX `0` returns, with memory, the callee-saved registers and the direction flag as
they are; each other value calls `Once::call`, at its entry as `AtCall` says, from the state `m` right after the load.
Each step is within the 48 bytes of stack and the return address. -/
theorem init_test (hp : NativeRustcX64.Placed code k) {m : MachineData} (hst : StackOk m 48) (hdf : m.df = false)
    {v : Nat} (hv : v = 0 ∨ v = 1 ∨ v = 3 ∨ v = 5) (hax : reg m .rax = BitVec.ofNat 64 v) :
    Eventually (step1Acc (scratchRet m 48) (scratchRet m 48) Host.exe)
      (fun s ↦ (v = 0 ∧ RetOf (fun m m' ↦ (∀ r, calleeSaved r = true → m'.regs.get64 r = m.regs.get64 r) ∧
          m'.df = false ∧ m'.dmem = m.dmem) m s) ∨
        (v ≠ 0 ∧ AtCall m s.data ∧ s.pc = Kraken.label! onceCallLabel ∧ retOf s.data = Host.addrOf (k + b3Offset)))
      ⟨m, Host.addrOf (k + 2)⟩ := by
  have hB : (stackBelow m 48).toNat = (rspOf m).toNat - 48 := stackBelow_toNat hst.1
  have h48 := hst.1
  have htop := hst.2.1
  let env : Env := Env.ofMachine m [(stackBelow m 48, 56)] (fun _ ↦ 0) (Host.addrOf (k + b2Offset + b2.length)).toBitVec
  have hb0 : env.regions[0]? = some (stackBelow m 48, 56) := rfl
  have hwf : env.WF := by
    refine Env.wf_of ⟨⟨fun i hi ↦ hst.2.2 i hi, ?_⟩, trivial⟩ (List.pairwise_singleton _ _)
    show (stackBelow m 48).toNat + 56 ≤ 2 ^ 64
    omega
  have hm : Match env tS m := by
    refine match_ofMachine ⟨rfl, trivial⟩ ⟨?_, trivial⟩ trivial trivial trivial
    show rspOf m = stackBelow m 48 + BitVec.ofInt 64 48
    rw [show BitVec.ofInt 64 48 = 48#64 by decide]
    exact (BitVec.sub_add_cancel _ _).symm
  have hA : ∀ (r : Nat) (b : BitVec 64) (l : Nat), env.regions[r]? = some (b, l) → ∀ i < l,
      scratchRet m 48 (b + BitVec.ofNat 64 i) := fun r b l hb i hi ↦ by
    match r, hb with
    | 0, hb => cases hb; exact Cfg.inRange_base_add hi
    | _ + 1, hb => cases hb
  refine exec_thenAcc (test_in hp) tOut_run hwf.toWFRo (fun _ h ↦ by cases h) hm hA (fun r b l hb _ ↦ hA r b l hb)
    fun st1 hm1 hpc1 ↦ ?_
  simp only [PcOk] at hpc1
  rw [eaxNe_eval (env := env) hax hv] at hpc1
  by_cases h0 : v = 0
  · -- `b1`: the return
    subst h0
    simp only [ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte] at hpc1
    rw [Nat.add_assoc, test_next] at hpc1
    have hk1 : b1.IsInfixAt Host.prog (k + b1Offset) := b1_in_code.trans hp.1 (List.cons_ne_nil _ _)
    refine exec_atAcc hk1 rOut_run hwf.toWFRo (fun _ h ↦ by cases h) hpc1 hm1 hA (fun r b l hb _ ↦ hA r b l hb)
      fun st2 hm2 hpc2 ↦ .done _ (.inl ⟨rfl, ?_, ?_, (hm.saved hm2 hwf rfl rOut_keeps).1, hm2.df.trans hdf,
        hm2.dmem_eq hwf rOut_mem⟩)
    · simp only [PcOk] at hpc2
      rw [hpc2]
      exact load_ret (F := 48) (rest := []) hst fun _ _ ↦ rfl
    · show st2.data.regs.get64 .rsp = _
      rw [hm2.regs .rsp _ rOut_rsp]
      exact frame_rsp (m := m) (rest := []) 48 8
  · -- `b2`: the locals written, the call of `Once::call`
    simp only [ne_eq, h0, not_false_eq_true, decide_true, ↓reduceIte] at hpc1
    rw [hp.label label_1_at, label_1_eq] at hpc1
    have hk2 : b2.IsInfixAt Host.prog (k + b2Offset) := b2_in_code.trans hp.1 (List.cons_ne_nil _ _)
    refine exec_atAcc hk2 cOut_run hwf.toWFRo (fun _ _ ↦ rfl) hpc1 hm1 hA (fun r b l hb _ ↦ hA r b l hb)
      fun st2 hm2 hpc2 ↦ .done _ (.inr ⟨h0, ?_, ?_⟩)
    · obtain ⟨hrsp, hrdi, hrsi, hrdx⟩ := cOut_regs
      refine ⟨?_, ?_, ?_, ?_, hm2.kept hwf, ?_, ?_, ?_, ?_, hm.saved hm2 hwf rfl cOut_keeps, hm2.df.trans hdf⟩
      · show st2.data.regs.get64 .rsp = _
        rw [hm2.regs .rsp _ hrsp]
        show stackBelow m 48 + BitVec.ofInt 64 0 = _
        rw [show BitVec.ofInt 64 0 = 0#64 by decide, BitVec.add_zero]
      · show st2.data.regs.get64 .rdi = _
        rw [hm2.regs .rdi _ hrdi]
        show BinOp.apply .add .W64 (BitVec.ofNat 64 16) (reg m .rdi) = reg m .rdi + BitVec.ofNat 64 16
        simp only [BinOp.apply, low_W64, ext_W64]
        exact BitVec.add_comm _ _
      · show st2.data.regs.get64 .rsi = _
        rw [hm2.regs .rsi _ hrsi]
        show stackBelow m 48 + BitVec.ofInt 64 16 = _
        rw [show BitVec.ofInt 64 16 = 16#64 by decide]
      · show st2.data.regs.get64 .rdx = _
        rw [hm2.regs .rdx _ hrdx]; rfl
      · intro q hq
        refine hm2.get?_mem0 hwf fun ⟨w, hw', b, sz, hbs, h1, h2⟩ ↦ hq ?_
        rw [cOut_mem] at hw'
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hw'
        have hwr : w.r = 0 ∧ w.off + w.n ≤ 48 := by rcases hw' with rfl | rfl | rfl | rfl | rfl <;> simp
        rw [hwr.1, hb0] at hbs
        cases hbs
        rw [inRange_num hB (by omega)]
        omega
      · have h := usize_leaf hm2 hb0 (off := 16) (v := .ptr 0 24) (by omega) (by rw [cOut_mem]; decide)
        rwa [show (Sym.ptr 0 24).eval env = off (stackBelow m 48) 24 by
          show stackBelow m 48 + BitVec.ofInt 64 24 = _; rw [show BitVec.ofInt 64 24 = 24#64 by decide]] at h
      · exact usize_leaf hm2 hb0 (off := 24) (v := .reg .rsi) (by omega) (by rw [cOut_mem]; decide)
      · have h := usize_leaf hm2 hb0 (off := 32) (v := .reg .rdi) (by omega) (by rw [cOut_mem]; decide)
        rw [show stackBelow m 48 + BitVec.ofNat 64 32 = off (off (stackBelow m 48) 24) 8 by
          rw [off, off, addr_add]] at h
        exact h
    · simp only [PcOk] at hpc2
      exact ⟨hpc2.1, by rw [hpc2.2, Nat.add_assoc, b2_next]⟩

end

end

#guard_axioms init_load
#guard_axioms init_test

end ProverAsm.Commit.X64.OnceInit

module

public import ProverAsm.Commit.X64.Absorb.ALd
public import ProverAsm.Commit.X64.Absorb.OnceLoad

/-!
# `absorb`'s load of the `Once` word, and what follows from its value

- `claim_load`: at the load, the machine is at an atomic access to the `Once` word. That one step reads the word alone,
  writes nothing, and leaves the word's value in EAX;
- `claim_test`: from right after the load, in any memory that has 8 bytes of stack, with one of the word's four values
  in EAX: `0` goes to the claim (`c13`), with no access; each other value calls `initialize` on the builder's
  `OnceLock` (`InitEntry`). The word's value now is no premise: it can be another one than EAX.
-/

namespace ProverAsm.Commit.X64.Absorb

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Commit.Merkle
open ProverX64V3Clmul.Calib ProverX64V3Clmul.KeccakGkr
open ProverAsm.Commit.X64.Finish (load_of_wordAt)
open ProverAsm.Commit.X64.OnceInit (Loaded eaxNe eaxNe_eval)

@[expose] public section

/-- The state at the load: one region, the `Once` word, 304 above RDI, which the code only reads. -/
def ldS : SState := { init [4] [(.rdi, .ptr 0 (-304))] with roRegions := [0] }

/-- The state after the load. -/
def ldOut : SState := (Cfg.stepAt ProverX64V3Clmul.Commit.MerkleBuilderAbsorb.code 80 ldS).getD ldS

theorem ld_run : Cfg.stepAt ProverX64V3Clmul.Commit.MerkleBuilderAbsorb.code 80 ldS = some ldOut := by decide +kernel
theorem ldOut_mem : ldOut.mem = [] := by decide +kernel
theorem ldOut_rax : ldOut.reg .rax = some (.load 0 0 4) := by decide +kernel
theorem ldOut_regs : ∀ r ∈ allRegs, r = .rax ∨ ((ldS.reg r).isSome = true ∧ ldOut.reg r = ldS.reg r) := by
  decide +kernel

/-- The state after the load, for the test: one region, the 8 bytes below RSP. -/
def ctS : SState := init [8] [(.rsp, .ptr 0 8)]

/-- The leaves of the walk from after the load. -/
def ctL : List Leaf := (run ProverX64V3Clmul.Commit.MerkleBuilderAbsorb.code
  (jumpTable ProverX64V3Clmul.Commit.MerkleBuilderAbsorb.code) cuts 81 ctS).getD []

/-- The states at the call of `initialize` and at `c13`. -/
def ctCall : SState := ((ctL[0]?).map (·.S)).getD ctS
def ctDone : SState := ((ctL[1]?).map (·.S)).getD ctS

theorem ct_run : run ProverX64V3Clmul.Commit.MerkleBuilderAbsorb.code
    (jumpTable ProverX64V3Clmul.Commit.MerkleBuilderAbsorb.code) cuts 81 ctS =
      some [⟨[(eaxNe, true)], ctCall, .call onceInitLabel 295⟩, ⟨[(eaxNe, false)], ctDone, .at 83⟩] := by
  decide +kernel
theorem ctDone_mem : ctDone.mem = [] := by decide +kernel
theorem ctDone_regs : ∀ r ∈ allRegs, (ctS.reg r).isSome = true ∧ ctDone.reg r = ctS.reg r := by decide +kernel
theorem ctCall_mem : ctCall.mem = [⟨0, 0, 8, .retAddr⟩] := by decide +kernel
theorem ctCall_keeps : keeps ctS ctCall = true := by decide +kernel
theorem ctCall_regs : ctCall.reg .rsp = some (.ptr 0 0) ∧ ctCall.reg .rsi = some (.ptr 0 24) := by decide +kernel
theorem ctCall_rdi : ctCall.reg .rdi = some (.bin .add .W64 (.reg .r15) (.lit 288)) ∨
    ctCall.reg .rdi = some (.bin .add .W64 (.lit 288) (.reg .r15)) := by decide +kernel

/-- **`absorb`'s call of `initialize`, from the state `m` right after its load of the `Once` word**: at `initialize`'s
entry, RDI the `OnceLock` of the builder in R15, RSI the frame's slot with the blocks' count, the return address `cO`'s.
Memory changed only in the 8 bytes below `m`'s RSP. -/
structure InitEntry [Host] (k : Nat) (m : MachineData) (s : MachineState) : Prop where
  pc : s.pc = Kraken.label! onceInitLabel
  ret : retOf s.data = Host.addrOf (k + 295)
  rsp : rspOf s.data = rspOf m - 8#64
  rdi : reg s.data .rdi = off (reg m .r15) 288
  rsi : reg s.data .rsi = rspOf m + 16#64
  saved : ∀ r, calleeSaved r = true → s.data.regs.get64 r = m.regs.get64 r
  df : s.data.df = m.df
  kept : Kept m.dmem s.data.dmem
  same : ∀ q, ¬InRange (rspOf m - 8#64) 8 q → s.data.dmem.get? q = m.dmem.get? q

section
variable [Host] {k : Nat}

/-- **The load is an atomic access, and one step.** With the builder in RDI, the step reads the `Once` word alone and
writes nothing. It leaves the word's value `v` in RAX. -/
theorem claim_load (hp : NativeRustcX64.Placed ProverX64V3Clmul.Commit.MerkleBuilderAbsorb.code k) {m : MachineData}
    {v : Nat} (hw : WordAt m.dmem (off (reg m .rdi) 304) 4 v) (hnw : NoWrap (off (reg m .rdi) 304) 4) :
    AtomicAt Host.exe [(off (reg m .rdi) 304, 4)] ⟨m, Host.addrOf (k + 80)⟩ ∧
      step1In Host.exe (InRange (off (reg m .rdi) 304) 4) (fun _ ↦ False) ⟨m, Host.addrOf (k + 80)⟩
        fun s ↦ s.pc = Host.addrOf (k + 81) ∧ Loaded v m s.data := by
  let env : Env := { Env.ofMachine m [(off (reg m .rdi) 304, 4)] with roRegions := [0] }
  have hwf : env.WF := Env.wf_of ⟨⟨hw.1, hnw⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hm : Match env ldS m := by
    refine match_ofMachine_ro ⟨rfl, trivial⟩ ⟨?_, trivial⟩ trivial trivial trivial
    show reg m .rdi = off (reg m .rdi) 304 + BitVec.ofInt 64 (-304)
    rw [off, show BitVec.ofInt 64 (-304) = 18446744073709551312#64 by decide]
    bv_omega
  refine ⟨?_, allIn_mono (fun _ h ↦ h) (fun _ h ↦ h) (fun s hs ↦ ?_) _
    (step1In_at hp hwf.toWFRo hm ld_run (Env.rd_sub fun r b n hb i hi ↦ ?_) (Env.wr_sub fun r b n hb hr i hi ↦ ?_))⟩
  · obtain ⟨r, e, hi, hx⟩ : ∃ r e,
        ProverX64V3Clmul.Commit.MerkleBuilderAbsorb.code[80]? =
            some (.instr (.regular .W64 .W32 (.mov (.reg r) (.regOrMem (.mem e))))) ∧
          ldS.addr e = some (.ptr 0 0) := ⟨_, _, rfl, rfl⟩
    refine atomicAt_load32 hp hi hm hx ?_
    show off (reg m .rdi) 304 + BitVec.ofInt 64 0 = _
    rw [show BitVec.ofInt 64 0 = 0#64 by decide, BitVec.add_zero]
  · obtain ⟨hs, hpc⟩ := hs
    refine ⟨hpc, hs.dmem_eq hwf ldOut_mem, hs.df, ?_, fun r hr ↦ ?_⟩
    · refine (hs.regs _ _ ldOut_rax).trans ?_
      refine load_of_wordAt (env := env) (r := 0) (o := 0) (n := 4) ?_
      show WordAt m.dmem (off (reg m .rdi) 304 + BitVec.ofNat 64 0) 4 v
      rw [BitVec.add_zero]
      exact hw
    · obtain ⟨h1, h2⟩ := (ldOut_regs r (mem_allRegs r)).resolve_left hr
      obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp h1
      exact (hs.regs r x (h2.trans hx)).trans (hm.regs r x hx).symm
  · match r, hb with
    | 0, hb => cases hb; exact Cfg.inRange_base_add hi
    | _ + 1, hb => cases hb
  · match r, hb with
    | 0, _ => exact hr (List.mem_singleton_self 0)
    | _ + 1, hb => cases hb

/-- **From right after the load**: EAX `0` goes to the claim, with memory and the registers as they are; each other
value calls `initialize` (`InitEntry`). Each step is within the 8 bytes below RSP. -/
theorem claim_test (hp : NativeRustcX64.Placed ProverX64V3Clmul.Commit.MerkleBuilderAbsorb.code k) {m : MachineData}
    (h8 : 8 ≤ (rspOf m).toNat) (hmap : Mapped m.dmem (rspOf m - 8#64) 8) {v : Nat}
    (hv : v = 0 ∨ v = 1 ∨ v = 3 ∨ v = 5) (hax : reg m .rax = BitVec.ofNat 64 v) :
    Eventually (step1Acc (InRange (rspOf m - 8#64) 8) (InRange (rspOf m - 8#64) 8) Host.exe)
      (fun s ↦ (v = 0 ∧ s.pc = Host.addrOf (k + 83) ∧ s.data.dmem = m.dmem ∧ s.data.df = m.df ∧
          ∀ r, s.data.regs.get64 r = m.regs.get64 r) ∨ (v ≠ 0 ∧ InitEntry k m s))
      ⟨m, Host.addrOf (k + 81)⟩ := by
  have hB : (rspOf m - 8#64).toNat = (rspOf m).toNat - 8 := by
    have := (rspOf m).isLt
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega
  let env : Env := Env.ofMachine m [(rspOf m - 8#64, 8)] (fun _ ↦ 0) (Host.addrOf (k + 295)).toBitVec
  have hb0 : env.regions[0]? = some (rspOf m - 8#64, 8) := rfl
  have hwf : env.WF := by
    refine Env.wf_of ⟨⟨hmap, ?_⟩, trivial⟩ (List.pairwise_singleton _ _)
    show (rspOf m - 8#64).toNat + 8 ≤ 2 ^ 64
    have := (rspOf m).isLt
    omega
  have hm : Match env ctS m := by
    refine match_ofMachine ⟨rfl, trivial⟩ ⟨?_, trivial⟩ trivial trivial trivial
    show rspOf m = rspOf m - 8#64 + BitVec.ofInt 64 8
    rw [show BitVec.ofInt 64 8 = 8#64 by decide]
    exact (BitVec.sub_add_cancel _ _).symm
  have hA : ∀ (r : Nat) (b : BitVec 64) (l : Nat), env.regions[r]? = some (b, l) → ∀ i < l,
      InRange (rspOf m - 8#64) 8 (b + BitVec.ofNat 64 i) := fun r b l hb i hi ↦ by
    match r, hb with
    | 0, hb => cases hb; exact Cfg.inRange_base_add hi
    | _ + 1, hb => cases hb
  have hev := eaxNe_eval (env := env) hax hv
  refine walk_thenAcc (env := env) hp ct_run hwf.toWFRo ⟨rfl, trivial, trivial⟩ hA (fun r b l hb _ ↦ hA r b l hb)
    rfl hm ⟨fun s ⟨hm2, hc, hpc⟩ ↦ .done _ (.inr ?_), fun s ⟨hm2, hc, hpc⟩ ↦ .done _ (.inl ?_), trivial⟩
  · have h0 : v ≠ 0 := of_decide_eq_true (hev.symm.trans hc.1)
    dsimp only at hm2
    obtain ⟨hrsp, hrsi⟩ := ctCall_regs
    refine ⟨h0, hpc.1, hpc.2, ?_, ?_, ?_, (hm.saved hm2 hwf rfl ctCall_keeps).1, hm2.df, hm2.kept hwf, fun q hq ↦ ?_⟩
    · show s.data.regs.get64 .rsp = _
      rw [hm2.regs .rsp _ hrsp]
      show rspOf m - 8#64 + BitVec.ofInt 64 0 = _
      rw [show BitVec.ofInt 64 0 = 0#64 by decide, BitVec.add_zero]
    · show s.data.regs.get64 .rdi = reg m .r15 + BitVec.ofNat 64 288
      rcases ctCall_rdi with hrdi | hrdi
      · rw [hm2.regs .rdi _ hrdi]
        show BinOp.apply .add .W64 (reg m .r15) (BitVec.ofNat 64 288) = _
        simp only [BinOp.apply, low_W64, ext_W64]
      · rw [hm2.regs .rdi _ hrdi]
        show BinOp.apply .add .W64 (BitVec.ofNat 64 288) (reg m .r15) = _
        simp only [BinOp.apply, low_W64, ext_W64]
        exact BitVec.add_comm _ _
    · show s.data.regs.get64 .rsi = _
      rw [hm2.regs .rsi _ hrsi]
      show rspOf m - 8#64 + BitVec.ofInt 64 24 = _
      rw [show BitVec.ofInt 64 24 = 24#64 by decide]
      bv_omega
    · refine hm2.get?_mem0 hwf fun ⟨w, hw', b, sz, hbs, h1, h2⟩ ↦ hq ?_
      rw [ctCall_mem, List.mem_singleton] at hw'
      subst hw'
      rw [show (⟨0, 0, 8, .retAddr⟩ : Write).r = 0 from rfl, hb0] at hbs
      cases hbs
      dsimp only at h1 h2
      rw [inRange_num hB (by have := (rspOf m).isLt; omega)]
      omega
  · have h0 : v = 0 := Decidable.byContradiction fun h ↦ of_decide_eq_false (hev.symm.trans hc.1) h
    dsimp only at hm2
    refine ⟨h0, hpc, hm2.dmem_eq hwf ctDone_mem, hm2.df, fun r ↦ ?_⟩
    obtain ⟨h1, h2⟩ := ctDone_regs r (mem_allRegs r)
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp h1
    exact (hm2.regs r x (h2.trans hx)).trans (hm.regs r x hx).symm

end

end

#guard_axioms claim_load
#guard_axioms claim_test

end ProverAsm.Commit.X64.Absorb

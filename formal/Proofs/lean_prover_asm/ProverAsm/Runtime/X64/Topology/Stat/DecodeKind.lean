module

public import Bridge.ProverX64V3Clmul.Code.Runtime.DecodeErrorKind
public meta import Bridge.ProverX64V3Clmul.Code.Runtime.DecodeErrorKind
public import ProverAsm.Runtime.X64.Topology.Str.Kit
public meta import ProverAsm.Runtime.X64.Topology.Str.Kit
public import ProverAsm.Runtime.X64.Topology.Stat.Contract
public meta import ProverAsm.Runtime.X64.Topology.Stat.Contract
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public import ProverAsm.Heavy
import all Kraken.X64.Semantics

/-!
# `decode_error_kind` meets its contract

It writes nothing: a code of `1` to `122` gives a byte of its table, any other the kind `43`. The walk is cut at `5`,
where the code indexes the table, so that the byte read is a region of its own.
-/

namespace ProverAsm.Runtime.Topo.Stat.DecodeKind

open NativeRustcX64 NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Runtime.Hrk ProverX64V3Clmul.Runtime
open NativeRustcX64.Sym hiding toNat_sub_of_le
open ProverX64V3Clmul.KeccakGkr (toNat_sub_of_le toNat_add_of_lt scratchRet_iff scratch_iff stackOk_mapped)
open ProverX64V3Clmul.Runtime.DecodeErrorKind (code jumpTargets)

@[expose] public section

/-- The index into the table. -/
def idxS : Sym := .un .trunc .W32 (.reg .rdi)

/-- The address of the byte read. -/
def adrS : Sym := .bin .add .W64 idxS (.label decodeKindTable)

/-- The test for a code outside the table. -/
def outS : SBool :=
  .and (.not (.cmp .ult .W32 (.bin .sub .W32 (.reg .rdi) (.lit 1)) (.lit 121)))
    (.not (.cmp .eq .W32 (.bin .sub .W32 (.reg .rdi) (.lit 1)) (.lit 121)))

end

set_option Elab.async false

sym_walk w0 := run code jumpTargets [5] 0 (roCut [8] [(.rsp, .ptr 0 0)])
sym_walk w5 := run code jumpTargets [] 5 (roCut [8, 1] [(.rsp, .ptr 0 0)] [] [] [(adrS, 1, 0)])

public section

section
variable [Kraken.Labels]

omit [Kraken.Labels] in
/-- The stack word that the function returns through. -/
theorem stk_ok {m : MachineData} {S : Nat} (h : StackOk m S) : Mapped m.dmem (rspOf m) 8 ∧ NoWrap (rspOf m) 8 := by
  have := h.2.1
  refine ⟨(ret_word h).1, ?_⟩
  unfold NoWrap
  omega

/-- The code is in the table where the test says so. -/
theorem idx_lt {env : Env} {m : MachineData} (h : outS.eval env = false)
    (hr : reg m .rdi = (Sym.bin .sub .W32 (.reg .rdi) (.lit 1)).eval env) {env' : Env}
    (he : env'.regs .rdi = reg m .rdi) :
    (idxS.eval env').toNat < 122 := by
  have h1 : idxS.eval env' = (((reg m .rdi).setWidth 32).setWidth 64 : BitVec 64) := by
    show ((env'.regs .rdi).setWidth 32).setWidth 64 = _
    rw [he]
  rw [h1, hr]
  generalize hx : (Sym.bin .sub .W32 (.reg .rdi) (.lit 1)).eval env = x at *
  have h2 : (BitVec.ult (x.setWidth 32) 121#32 || x.setWidth 32 == 121#32) = true := by
    have h3 : outS.eval env = (!(BitVec.ult (x.setWidth 32) 121#32) && !(x.setWidth 32 == 121#32)) := by
      rw [← hx]
      rfl
    rw [h3] at h
    revert h
    cases BitVec.ult (x.setWidth 32) 121#32 <;> cases (x.setWidth 32 == 121#32) <;> simp
  rw [Bool.or_eq_true, BitVec.ult, decide_eq_true_eq, beq_iff_eq] at h2
  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (BitVec.isLt _) (by decide))]
  rcases h2 with h2 | h2
  · exact Nat.lt_trans h2 (by decide)
  · rw [h2]
    decide

end

/-- **`decode_error_kind` meets its contract**, with no stack of its own. -/
theorem decode_kind_spec [Host] {k S : Nat} (hp : NativeRustcX64.Placed code k) : DecodeKindSpec S := by
  rintro m0 ⟨hst, hdf, hmap, hnw⟩
  rw [show Kraken.label! decodeKindLabel = Host.addrOf (k + 0) from hp.label (j := 0) rfl]
  have hr0 : WordAt m0.dmem (rspOf m0 + BitVec.ofNat 64 0) 8 (retOf m0).toBitVec.toNat := by
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
    exact (ret_word hst).2
  -- The end of either walk, from a state with the entry's memory, stack and callee-saved registers.
  have fin : ∀ {m1 : MachineData} {st : MachineState} {Sy : SState} {Rs : List (BitVec 64 × Nat)},
      m1.dmem = m0.dmem → m1.df = false → (∀ r, calleeSaved r = true → m1.regs.get64 r = m0.regs.get64 r) →
      Match (roEnv m1 ((rspOf m0, 8) :: Rs)) Sy st.data → st.data.dmem = m1.dmem →
      st.pc = Int64.ofBitVec ((Sym.load 0 0 8).eval (roEnv m1 ((rspOf m0, 8) :: Rs))) →
      Sy.reg .rsp = some (.ptr 0 8) →
      ([Reg64.rbx, .rbp, .r12, .r13, .r14, .r15].all fun r ↦ Sy.reg r == some (.reg r)) = true →
      st.pc = retOf m0 ∧ rspOf st.data = rspOf m0 + 8#64 ∧ NoEffectPost S m0 st.data ∧ st.data.df = false := by
    intro m1 st Sy Rs h1 h2 h3 hm h4 hpc hrsp hsv
    refine ⟨Topo.ret_pc (b := rspOf m0) (o := 0) (by rw [h1]; exact hr0) hpc, hm.regs .rsp _ hrsp,
      ⟨fun _ _ ↦ by rw [h4, h1], fun r hr ↦ (regs_saved hm hsv r hr).trans (h3 r hr), fun p hq ↦ ?_⟩,
      hm.df.trans h2⟩
    rw [h4, h1]
    exact hq
  refine Topo.ro_walk (st := ⟨m0, Host.addrOf (k + 0)⟩) (rs := [(rspOf m0, 8)]) hp w0 (fun r hr ↦ ?_)
    (ro_match rfl ⟨(BitVec.add_zero _).symm, trivial⟩ trivial trivial trivial fun _ h ↦ nomatch h) rfl
    (by decide +kernel) ⟨fun st' hm hc hs hd ↦ ?_, fun st' hm hc hs hd ↦ ?_, trivial⟩
  · rw [List.mem_singleton] at hr
    subst hr
    exact stk_ok hst
  · exact .done _ (fin rfl hdf (fun _ _ ↦ rfl) hm hd hs rfl (by decide +kernel))
  · -- In the table.
    have hlt : (idxS.eval (roEnv st'.data [(rspOf m0, 8)])).toNat < 122 :=
      idx_lt (cond_of hc (c := outS) (v := false) (by decide +kernel)) (hm.regs .rdi _ rfl) rfl
    have hsp : reg st'.data .rsp = rspOf m0 := (hm.regs .rsp (.ptr 0 0) rfl).trans (BitVec.add_zero _)
    refine Topo.ro_walk (st := st') (rs := [(rspOf m0, 8), ((Kraken.label! decodeKindTable).toBitVec +
      idxS.eval (roEnv st'.data [(rspOf m0, 8)]), 1)]) hp w5 (fun r hr ↦ ?_)
      (ro_match rfl ⟨hsp.trans (BitVec.add_zero _).symm, trivial⟩ trivial trivial ⟨?_, trivial⟩ fun _ h ↦ nomatch h) hs
      (by decide +kernel) ⟨fun st2 hm2 _ hs2 hd2 ↦ ?_, trivial⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · rw [hd]
        exact stk_ok hst
      · rw [hd]
        exact part ⟨hmap, hnw⟩ (Nat.zero_lt_succ _) (by omega)
    · show idxS.eval _ + (Kraken.label! decodeKindTable).toBitVec =
        ((Kraken.label! decodeKindTable).toBitVec + idxS.eval _) + BitVec.ofInt 64 0
      rw [show BitVec.ofInt 64 0 = 0#64 by decide, BitVec.add_zero, BitVec.add_comm]
      rfl
    · exact .done _ (fin hd (hm.df.trans hdf) (fun r hr ↦ regs_saved hm (by decide +kernel) r hr) hm2 hd2 hs2 rfl
        (by decide +kernel))

#guard_axioms decode_kind_spec

end

end ProverAsm.Runtime.Topo.Stat.DecodeKind

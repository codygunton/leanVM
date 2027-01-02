module

public import ProverAsm.Bus.X64.BodyKit.Walk
public import ProverAsm.Contract.Bus.Rows.Kit
import ProverAsm.Bus.X64.LayoutTables.Pair.Facts
import ProverAsm.Runtime.Fragment
import ProverAsm.Heavy

/-!
# The return of a body

`leave`: the six registers come back from where the prologue pushed them, and the function returns (`Rows.Back`). It is for any code that ends in `leaq -40(%rbp), %rsp`, the six `popq` and `retq`:
`leaveT j` is the template at that place, `leaveOk` the check of the walk's state at the `retq`.
-/

namespace ProverAsm.Bus.X64.BodyKit

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Prove.Cut
open ProverAsm.Contract.Bus.Rows (Back)

@[expose] public section

/-- **The registers come back.** Region 1 is where the six registers were pushed, with the return address after them. -/
def leaveT [LocalArea] (j : Nat) : Cut2 where
  i := j
  rs := [(17, frameSize), (18, 56)]
  regs := [(.rbp, .ptr 1 40)]
  words := [⟨1, 0, 8, .var 19⟩, ⟨1, 8, 8, .var 20⟩, ⟨1, 16, 8, .var 21⟩, ⟨1, 24, 8, .var 22⟩, ⟨1, 32, 8, .var 23⟩, ⟨1, 40, 8, .var 24⟩, ⟨1, 48, 8, .var 25⟩]

/-- The state at the `retq`: nothing is written, and the registers are the pushed ones. -/
def LeaveOk (S : SState) : Prop :=
  writesWithin S [] = true ∧ S.reg .rsp = some (.ptr 1 56) ∧ S.reg .rbx = some (.var 19) ∧ S.reg .rbp = some (.var 24) ∧ S.reg .r12 = some (.var 20) ∧ S.reg .r13 = some (.var 21) ∧
    S.reg .r14 = some (.var 22) ∧ S.reg .r15 = some (.var 23)

instance (S : SState) : Decidable (LeaveOk S) := by unfold LeaveOk; infer_instance

end

public section

/-- **The registers come back and the function returns.** -/
theorem leave [LocalArea] [Host] {rt : Runtime} {S : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {blocks : List (BitVec 64 × Nat)} {rw W : List (BitVec 64 × Nat)}
    {m0 : MachineData} {lines : Nat → BitVec 64 × Nat} {own : List (BitVec 64 × Nat)} {k j : Nat} {s0 st : MachineState} {R : MachineState → Prop} (H : Home rt S σ T pool wp tb cell sc blocks rw W m0)
    {code : List Directive} (hp : Placed code k) {jt : List (Nat × Nat)} {cuts : List Nat} {S0 : SState} (hrun : run code jt cuts (leaveT j).i (leaveT j).S = some [⟨[], S0, .ret (.var 25)⟩]) (hok : LeaveOk S0)
    (hk : KeptAt rt S σ T pool wp tb cell sc (depth m0) blocks W m0 σ' lines own st.data) (hbp : reg st.data .rbp = rspOf m0 - 8#64) (hpc : st.pc = Host.addrOf (k + j)) (hr : Reaches s0 st)
    (cont : ∀ st', Back rt S σ T pool wp tb cell sc blocks W m0 σ' own st' → (∀ q, st'.data.dmem.get? q = st.data.dmem.get? q) → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  have h1 := H.rsp
  have h2 := H.room
  have hdep := H.depth
  have e : ∀ i ≤ 48, (rspOf m0 - 48#64) + BitVec.ofNat 64 i = rspOf m0 - BitVec.ofNat 64 (48 - i) := fun i hi ↦ by
    apply BitVec.eq_of_toNat_eq
    rw [toNat_add_ofNat _ _ (by have := H.sub (n := 48) (by omega); rw [show (48#64 : BitVec 64) = BitVec.ofNat 64 48 from rfl, this]; omega), show (48#64 : BitVec 64) = BitVec.ofNat 64 48 from rfl, H.sub (by omega), H.sub (by omega)]
    omega
  have e48 : (rspOf m0 - 48#64).toNat = (rspOf m0).toNat - 48 := H.sub (n := 48) (by omega)
  have nw : NoWrap (rspOf m0 - 48#64) 56 := by unfold NoWrap; omega
  have hret : ∀ q, InRange (rspOf m0 - 48#64) 56 q → scratchRet m0 S q := fun q hq ↦ H.stkR.mpr (by have := (inRange_iff nw).mp hq; omega)
  let w : BitVec 64 := BitVec.ofNat 64 (wordOf st.data.dmem (rspOf m0) 8)
  have hw : ByteWord st.data.dmem (rspOf m0) 8 w := .ofNat ⟨fun i hi ↦ hk.stk_map H (H.stkR.mpr (by rw [toNat_add_ofNat _ _ (by omega)]; omega)), rfl⟩
  let gs := ghosts m0 [rspOf m0 - 48#64, reg m0 .rbx, reg m0 .r12, reg m0 .r13, reg m0 .r14, reg m0 .r15, reg m0 .rbp, w]
  have hrs : (leaveT j).regions gs = frameReg m0 :: [(rspOf m0 - 48#64, 56)] := rfl
  have fb := H.base_nat
  have hwf : ((leaveT j).envAt k gs st.data).WFRo := wf_of (fun r hr ↦ by
    rw [hrs] at hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact ⟨frameReg_map H hk, frameReg_wrap H⟩
    · exact ⟨fun i hi ↦ hk.stk_map H (hret _ (inRange_lt' hi)), nw⟩) (by
    rw [hrs]
    refine List.pairwise_pair.mpr (.inl ?_)
    show (frameBase m0).toNat + (LocalArea.bytes + 8) ≤ (rspOf m0 - 48#64).toNat
    rw [e48]
    omega)
  have sv : ∀ r ∈ rbpSlots m0, ByteWord st.data.dmem r.2 8 (reg m0 r.1) := fun r hr ↦ .of (hk.saved r hr) rfl
  refine walk_step hp hrun hpc hwf (Cut2.match_of (fun p hp' ↦ ?_) (fun w' hw' i hi ↦ ?_) (fun _ h ↦ by cases h) (fun _ h ↦ by cases h) (fun _ h ↦ by cases h) (fun _ h ↦ by cases h)) ⟨trivial, trivial⟩ hr
    ⟨fun st1 hl hr1 ↦ ?_, trivial⟩
  · rw [List.mem_singleton.mp hp']
    refine hbp.trans ?_
    show _ = (rspOf m0 - 48#64) + BitVec.ofNat 64 40
    rw [e 40 (by decide)]
  · rw [BitVec.ofNat_add, ← BitVec.add_assoc]
    revert i
    show ByteWord st.data.dmem _ w'.n _
    simp only [leaveT, List.mem_cons, List.not_mem_nil, or_false] at hw'
    rcases hw' with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · show ByteWord _ ((rspOf m0 - 48#64) + BitVec.ofNat 64 0) 8 _
      rw [e 0 (by decide)]; exact sv (.rbx, rspOf m0 - 48#64) (by simp [rbpSlots])
    · show ByteWord _ ((rspOf m0 - 48#64) + BitVec.ofNat 64 8) 8 _
      rw [e 8 (by decide)]; exact sv (.r12, rspOf m0 - 40#64) (by simp [rbpSlots])
    · show ByteWord _ ((rspOf m0 - 48#64) + BitVec.ofNat 64 16) 8 _
      rw [e 16 (by decide)]; exact sv (.r13, rspOf m0 - 32#64) (by simp [rbpSlots])
    · show ByteWord _ ((rspOf m0 - 48#64) + BitVec.ofNat 64 24) 8 _
      rw [e 24 (by decide)]; exact sv (.r14, rspOf m0 - 24#64) (by simp [rbpSlots])
    · show ByteWord _ ((rspOf m0 - 48#64) + BitVec.ofNat 64 32) 8 _
      rw [e 32 (by decide)]; exact sv (.r15, rspOf m0 - 16#64) (by simp [rbpSlots])
    · show ByteWord _ ((rspOf m0 - 48#64) + BitVec.ofNat 64 40) 8 _
      rw [e 40 (by decide)]; exact sv (.rbp, rspOf m0 - 8#64) (by simp [rbpSlots])
    · show ByteWord _ ((rspOf m0 - 48#64) + BitVec.ofNat 64 48) 8 _
      rw [e 48 (by decide), show rspOf m0 - BitVec.ofNat 64 (48 - 48) = rspOf m0 from BitVec.sub_zero _]; exact hw
  · have rg := fun {r v} (hx : S0.reg r = some v) ↦ hl.1.regs r v hx
    have hrsp : rspOf st1.data = rspOf m0 + 8 := by
      refine (rg (r := .rsp) (v := .ptr 1 56) hok.2.1).trans ?_
      show (rspOf m0 - 48#64) + BitVec.ofNat 64 56 = _
      rw [show BitVec.ofNat 64 56 = 48#64 + 8#64 from rfl, ← BitVec.add_assoc, BitVec.sub_add_cancel]
      rfl
    obtain ⟨k1, -, s1⟩ := leaf_keep H hk (env := (leaveT j).envAt k gs st.data) rfl rfl hwf rfl hl.1 (f' := 2 ^ 64 - 8) (by
      rw [hrsp]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
      have : (8 : BitVec 64).toNat = 8 := rfl
      omega) hok.1 (fun _ h ↦ by cases h)
    have same : ∀ q, st1.data.dmem.get? q = st.data.dmem.get? q := fun q ↦ hl.1.sameOutside_within hwf hok.1 q fun ⟨_, h, _⟩ ↦ by cases h
    refine cont st1 ⟨?_, hrsp, k1.df, fun r hr ↦ ?_, ⟨lines, k1.run, k1.offLines⟩, k1.inTask, k1.hole, k1.mem, k1.kept, k1.old, k1.own⟩ same
    · refine (show st1.pc = Int64.ofBitVec w from hl.2.2).trans ((congrArg Int64.ofBitVec ?_).trans hk.ret)
      exact (ProverAsm.Bus.X64.LayoutTables.word_of_bytes fun i hi ↦ hw i hi).symm
    · have := NativeRustcX64.calleeSaved_mem hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at this
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [rg (r := .rbx) (v := .var 19) hok.2.2.1, rg (r := .rbp) (v := .var 24) hok.2.2.2.1, rg (r := .r12) (v := .var 20) hok.2.2.2.2.1, rg (r := .r13) (v := .var 21) hok.2.2.2.2.2.1,
        rg (r := .r14) (v := .var 22) hok.2.2.2.2.2.2.1, rg (r := .r15) (v := .var 23) hok.2.2.2.2.2.2.2]

end

#guard_axioms leave

end ProverAsm.Bus.X64.BodyKit

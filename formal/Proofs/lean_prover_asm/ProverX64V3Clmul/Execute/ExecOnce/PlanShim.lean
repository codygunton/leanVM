module

public import ProverX64V3Clmul.Execute.ExecOnce.Callees
public import ProverX64V3Clmul.KeccakGkr.Frame
public import ProverX64V3Clmul.Calib.Run
public meta import ProverX64V3Clmul.Calib.Run
public import ProverAsm.Runtime.LibcWitness.Heap
public import Bridge.ProverX64V3Clmul.Code.Execute.ExecutePlanShim
public meta import Bridge.ProverX64V3Clmul.Code.Execute.ExecutePlanShim
import ProverAsm.Heavy

/-!
# The `call_once` shim of `Plan::new`'s claim closure (x86-64)

`<for_each<map_collect<…, Plan::new::{closure#0}>>::{closure#0} as FnOnce<(usize, usize)>>::call_once`'s
vtable shim, ingested as `ProverX64V3Clmul.Execute.ExecutePlanShim`: the closure by value, its one
word at RDI, the claim's range in RSI and RDX. It pushes RAX (`b0`), copies the closure's word to
the pushed slot, calls the closure's body `ExecutePlanClosure0` with RDI that slot and the range
unchanged, then pops and returns (`b1`).

`shim_spec` proves it from the body's contract (`Closure0Spec`, any `SpecOrAlloc` `P`, `Q` at the
body's entry): from a state whose closure word `w` is at RDI (`ShimPre`), and in which every state
the copy leaves (`Copied`) meets `P` and every return of the body from it keeps memory mapped and
the shim's return address, the shim either reaches an allocation failure's entry or returns, RSP 8
above, in the state the body left (`ShimPost`) with RSP restored and RAX the popped word.
`plan_shim` instantiates it with `PlanClaimSpec`'s pre- and postcondition.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce.PlanShim

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime ProverX64V3Clmul.Calib
open ProverX64V3Clmul.Execute.ExecutePlanShim
open ProverX64V3Clmul.KeccakGkr (inRange_num toNat_sub_of_le toNat_add_of_lt)
open ProverX64V3Clmul.Shim (SpecOrAlloc)

@[expose] public section

/-- **The body's contract**, `P` and `Q`: from a state meeting `P` at the body's entry, it returns
as `Q` says or reaches an allocation failure's entry. -/
def Closure0Spec [Host] (P : MachineData → Prop) (Q : MachineData → MachineData → Prop) : Prop :=
  SpecOrAlloc (Kraken.label! ProverX64V3Clmul.Execute.ExecutePlanClosure0.entryLabel) P Q

/-- **The state the shim calls the body in**, from the shim's entry `m`: RSP 16 lower, at it the
return address into the shim (`b1`), above it the copy of the closure's word `w`, RDI the copy; the
other general registers but RAX and the direction flag `m`'s, memory `m`'s but for those 16
bytes. -/
structure Copied [Host] (k : Nat) (w : BitVec 64) (m m1 : MachineData) : Prop where
  rsp : rspOf m1 = rspOf m - 16#64
  rdi : reg m1 .rdi = rspOf m - 8#64
  regs : ∀ r, r ≠ .rsp → r ≠ .rdi → r ≠ .rax → reg m1 r = reg m r
  env : WordAt m1.dmem (rspOf m - 8#64) 8 w.toNat
  ret : retOf m1 = Host.addrOf (k + b1Offset)
  same : SameOutside m.dmem m1.dmem (InRange (rspOf m - 16#64) 16)
  kept : Kept m.dmem m1.dmem
  df : m1.df = m.df

/-- **The shim's precondition**, for the body's contract `P`, `Q`: 16 bytes of stack, the closure's
word `w` at RDI, apart from the shim's frame; every state the copy leaves meets `P`, and every
return of the body from it keeps memory mapped and the shim's return address. -/
structure ShimPre [Host] (k : Nat) (P : MachineData → Prop) (Q : MachineData → MachineData → Prop)
    (w : BitVec 64) (m : MachineData) : Prop where
  stack : StackOk m 16
  env : WordAt m.dmem (reg m .rdi) 8 w.toNat
  envWrap : NoWrap (reg m .rdi) 8
  envApart : Apart (stackBelow m 16) 24 (reg m .rdi) 8
  call : ∀ m1, Copied k w m m1 → P m1
  back : ∀ m1 m2, Copied k w m m1 → Q m1 m2 → Kept m1.dmem m2.dmem ∧
    ∀ j < 8, m2.dmem.get? (rspOf m + BitVec.ofNat 64 j) = m1.dmem.get? (rspOf m + BitVec.ofNat 64 j)

/-- **The shim's postcondition**: the body's, from the state the copy left, to a state that the
shim's return leaves as it is but for RSP and RAX. -/
def ShimPost [Host] (k : Nat) (Q : MachineData → MachineData → Prop) (w : BitVec 64)
    (m m' : MachineData) : Prop :=
  ∃ m1 m2, Copied k w m m1 ∧ Q m1 m2 ∧ m'.dmem = m2.dmem ∧
    (∀ r, r ≠ .rsp → r ≠ .rax → reg m' r = reg m2 r) ∧ m'.df = m2.df

/-- The state at entry: region 0 the frame (with the return address), region 1 the closure's
word. -/
def eS : SState := init [24, 8] [(.rsp, .ptr 0 16), (.rdi, .ptr 1 0)]

/-- The state at the return from the body: region 0 the frame. -/
def rS : SState := init [24] [(.rsp, .ptr 0 8)]

end

set_option Elab.async false

sym_part q0 := exec b0 eS
sym_part q1 := exec b1 rS

public section

/-- The general registers but RSP, RDI and RAX. -/
abbrev others : List Reg64 :=
  [.rbx, .rcx, .rdx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15]

theorem q0_exit : q0.exit = .call ProverX64V3Clmul.Execute.ExecutePlanClosure0.entryLabel := by
  decide +kernel
theorem q0_find8 : ∀ j < 8, findWrite 0 (8 + j) q0.out.mem = some (.load 1 0 8, j) := by decide +kernel
theorem q0_written : ∀ w ∈ q0.out.mem, w.r = 0 ∧ w.off + w.n ≤ 16 := by decide +kernel
theorem q0_regs : q0.out.reg .rsp = some (.ptr 0 0) ∧ q0.out.reg .rdi = some (.ptr 0 8) ∧
    ∀ r ∈ others, q0.out.reg r = some (.reg r) := by decide +kernel

theorem q1_exit : q1.exit = .ret (.load 0 16 8) := by decide +kernel
theorem q1_mem : q1.out.mem = [] := by decide +kernel
theorem q1_regs : q1.out.reg .rsp = some (.ptr 0 24) ∧ ∀ r ∈ .rdi :: others, q1.out.reg r = some (.reg r) := by
  decide +kernel

theorem entry_eq : entryOffset = b0Offset := by decide +kernel

theorem mem_others {r : Reg64} (h1 : r ≠ .rsp) (h2 : r ≠ .rax) : r = .rdi ∨ r ∈ others := by
  cases r <;> simp_all

/-! ## The environments -/

variable [Host] {k : Nat} {P : MachineData → Prop} {Q : MachineData → MachineData → Prop}
  {w : BitVec 64} {m : MachineData}

/-- The environment at entry. -/
abbrev eEnv (m : MachineData) (ret : BitVec 64) : Env :=
  Env.ofMachine m [(stackBelow m 16, 24), (reg m .rdi, 8)] (fun _ ↦ 0) ret

theorem ShimPre.wf (V : ShimPre k P Q w m) (ret : BitVec 64) : (eEnv m ret).WF := by
  refine Env.wf_of ⟨⟨V.stack.2.2, frame_noWrap V.stack⟩, ⟨V.env.1, V.envWrap⟩, trivial⟩
    (.cons (fun e he ↦ ?_) (.cons (fun _ h ↦ absurd h List.not_mem_nil) .nil))
  rw [List.mem_singleton] at he
  subst he
  exact V.envApart

/-- The entry state matches `eS`. -/
theorem match0 (m : MachineData) (ret : BitVec 64) : Match (eEnv m ret) eS m := by
  refine match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨?_, (BitVec.add_zero _).symm, trivial⟩ trivial trivial
    trivial
  show rspOf m = stackBelow m 16 + BitVec.ofInt 64 16
  unfold stackBelow
  rw [show BitVec.ofInt 64 16 = 16#64 by decide]
  bv_omega

/-- **The shim meets its contract**, from the body's (`P`, `Q`), in a host whose every step keeps
the direction flag (`DfKept`). -/
theorem shim_spec (hp : Placed code k) (hdk : DfKept) (hc : Closure0Spec P Q) (w : BitVec 64) :
    SpecOrAlloc (Kraken.label! entryLabel) (ShimPre k P Q w) (ShimPost k Q w) := by
  intro m V
  rw [hp.label entry_at, entry_eq]
  have hst := V.stack
  have h16 := hst.1
  have htop := hst.2.1
  have hF : (stackBelow m 16).toNat = (rspOf m).toNat - 16 := stackBelow_toNat h16
  have hb0 : (stackBelow m 16) = rspOf m - 16#64 := rfl
  let ret := (Host.addrOf (k + b0Offset + b0.length)).toBitVec
  have hwf := V.wf ret
  have hk0 : b0.IsInfixAt Host.prog (k + b0Offset) := b0_in_code.trans hp.1 (List.cons_ne_nil _ _)
  have hk1 : b1.IsInfixAt Host.prog (k + b1Offset) := b1_in_code.trans hp.1 (List.cons_ne_nil _ _)
  refine df_then hdk (exec_then (R := fun st ↦ Match (eEnv m ret) q0.out st.data ∧
      PcOk (eEnv m ret) q0.exit (Host.addrOf (k + b0Offset + b0.length)) st) hk0 q0.run hwf
    (fun _ _ ↦ rfl) (match0 m ret) fun st h1 h2 ↦ .done _ ⟨h1, h2⟩)
    fun st1 ⟨hm1, hpc1⟩ hdf1 ↦ ?_
  rw [q0_exit] at hpc1
  obtain ⟨hpc1, hret1⟩ := hpc1
  obtain ⟨hrsp0, hrdi0, hreg0⟩ := q0_regs
  have hreg0 : ∀ r ∈ others, reg st1.data r = reg m r := fun r hr ↦ by
    show st1.data.regs.get64 r = _
    rw [hm1.regs r _ (hreg0 r hr)]; rfl
  -- The copy of the closure's word.
  have hl : (eEnv m ret).load 1 0 8 = w := by
    rw [ProverAsm.Runtime.LibcWitness.load_of_wordAt (v := w.toNat)
      (by rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]; exact V.env),
      BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hcopy : WordAt st1.data.dmem (rspOf m - 8#64) 8 w.toNat := by
    have := hm1.bytesAt_write (r := 0) (o := 8) (n := 8) rfl (by omega) q0_find8
    rw [show (Sym.load 1 0 8).eval (eEnv m ret) = w from hl,
      show stackBelow m 16 + BitVec.ofNat 64 8 = rspOf m - 8#64 by rw [hb0]; bv_omega] at this
    exact ProverAsm.Runtime.LibcWitness.wordAt_of_byteOf this
  have C : Copied k w m st1.data := by
    refine ⟨?_, ?_, fun r h1 h2 h3 ↦ ?_, hcopy, ?_, ?_, hm1.kept hwf, hdf1⟩
    · show st1.data.regs.get64 .rsp = _
      rw [hm1.regs .rsp _ hrsp0]
      show stackBelow m 16 + BitVec.ofInt 64 0 = _
      rw [show BitVec.ofInt 64 0 = 0#64 by decide, BitVec.add_zero]
      exact hb0
    · show st1.data.regs.get64 .rdi = _
      rw [hm1.regs .rdi _ hrdi0]
      show stackBelow m 16 + BitVec.ofInt 64 8 = _
      rw [hb0, show BitVec.ofInt 64 8 = 8#64 by decide]
      bv_omega
    · exact hreg0 r ((mem_others h1 h3).resolve_left h2)
    · rw [hret1, Nat.add_assoc, b0_next]
    · intro q hq
      refine hm1.get?_mem0 hwf fun ⟨w', hw', b, sz, hbs, h1, h2⟩ ↦ hq ?_
      obtain ⟨hr, hle⟩ := q0_written w' hw'
      rw [hr] at hbs
      cases hbs
      rw [inRange_num (toNat_sub_of_le (by omega)) (by omega)]
      rw [hF] at h1 h2
      omega
  -- The body, on the copy.
  obtain ⟨d1, pc1⟩ := st1
  simp only at hpc1
  subst hpc1
  refine Eventually.bind (hc d1 (V.call d1 C)) fun st2 h2 ↦ ?_
  rcases h2 with ⟨hpc2, hrsp2, hQ⟩ | hstop
  · -- The return: `b1`.
    obtain ⟨hk12, hret2⟩ := V.back d1 st2.data C hQ
    have hk2 : Kept m.dmem st2.data.dmem := fun a h ↦ hk12 a (C.kept a h)
    have hwf2 : (frameEnv m st2.data 16 []).WF :=
      Env.wf_of ⟨⟨fun j hj ↦ hk2 _ (hst.2.2 j hj), frame_noWrap hst⟩, trivial⟩
        (.cons (fun _ h ↦ absurd h List.not_mem_nil) .nil)
    have hm2 : Match (frameEnv m st2.data 16 []) rS st2.data := by
      refine match_ofMachine ⟨rfl, trivial⟩ ⟨?_, trivial⟩ trivial trivial trivial
      show rspOf st2.data = stackBelow m 16 + BitVec.ofInt 64 8
      rw [hrsp2, C.rsp, hb0, show BitVec.ofInt 64 8 = 8#64 by decide]
    have hpc2' : st2.pc = Host.addrOf (k + b1Offset) := hpc2.trans C.ret
    refine df_then hdk (exec_at (R := fun st' ↦ Match (frameEnv m st2.data 16 []) q1.out
        st'.data ∧ PcOk (frameEnv m st2.data 16 []) q1.exit
          (Host.addrOf (k + b1Offset + b1.length)) st') hk1 q1.run hwf2
      (fun _ h ↦ by rw [q1_exit] at h; cases h) hpc2' hm2 fun st' h1 h2 ↦ .done _ ⟨h1, h2⟩)
      fun st3 ⟨hm3, hpc3⟩ hdf3 ↦ .done _ (.inl ⟨?_, ?_, d1, st2.data, C, hQ, ?_, fun r hr hr' ↦ ?_, hdf3⟩)
    · rw [q1_exit] at hpc3
      simp only [PcOk] at hpc3
      rw [hpc3]
      exact load_ret (F := 16) (rest := []) hst fun j hj ↦ (hret2 j hj).trans
        (C.same _ fun h ↦ by
          rw [inRange_num (toNat_sub_of_le (by omega)) (by omega),
            toNat_add_of_lt (by omega)] at h
          omega)
    · show st3.data.regs.get64 .rsp = _
      rw [hm3.regs .rsp _ q1_regs.1]
      exact frame_rsp (rest := []) 16 8
    · exact hm3.dmem_eq hwf2 q1_mem
    · show st3.data.regs.get64 r = st2.data.regs.get64 r
      rw [hm3.regs r _ (q1_regs.2 r (by
        rcases mem_others hr hr' with rfl | h
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ h))]
      rfl
  · exact .done _ (.inr hstop)

/-- **The shim on a claim, from `PlanClaimSpec`**: `shim_spec` with the body's contract
`PlanClaimSpec`'s pre- and postcondition on the claim. -/
theorem plan_shim (hp : Placed code k) (hdk : DfKept) {rt : Runtime} {S : Nat}
    (hcl : PlanClaimSpec rt S) (σ : RtState) (e : PlanEnv)
    (ls : List (List ProverAsm.Model.Execute.RHint × Nat))
    (hpl : Nat → BitVec 64) (start stop : Nat) (w : BitVec 64) :
    SpecOrAlloc (Kraken.label! entryLabel)
      (ShimPre k (PlanClaimPre rt S σ e ls hpl start stop) (PlanClaimPost rt S σ e ls hpl start stop) w)
      (ShimPost k (PlanClaimPost rt S σ e ls hpl start stop) w) :=
  shim_spec hp hdk (hcl σ e ls hpl start stop) w

end

#guard_axioms shim_spec
#guard_axioms plan_shim

end ProverX64V3Clmul.Execute.ExecOnce.PlanShim

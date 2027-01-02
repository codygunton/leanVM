module

public import ProverX64V3Clmul.Ntt.RowsDisp.BrEnds
public import ProverX64V3Clmul.Ntt.RowsDisp.Sites
public import Elf.X64.Sym.WalkCmd
public meta import ProverX64V3Clmul.Ntt.RowsDisp.Site
public meta import ProverX64V3Clmul.Ntt.RowsDisp.Join
public meta import ProverX64V3Clmul.Ntt.RowsDisp.Head
public meta import ProverX64V3Clmul.Ntt.RowsDisp.Ends
public meta import Elf.X64.Sym.WalkCmd
public meta import Bridge.ProverX64V3Clmul.Code.Ntt.AdditiveNttF64Rows
import ProverAsm.Heavy

/-!
# `rows`' first dispatch (1386 to 1528), whole

`built_rows` for a codeword kept before its deep layers. `br1_dispatch` runs from the call of `__tls_get_addr` to the
directive after `IN_TASK` is cleared: on the pool with two parts and two threads or more, else in this thread. At the
end (`Br1At`) each part's rows are in the output, and the runtime, the pool and memory are as `Ended` says, which gives
the statement's `DispatchRt` (`Ended.dispatchRt`).

- `br1_join`: from the end of the wait (1465) to the job's end (1526), the pool's locks released.

**Premises beside the job** (`Br1Pre`): the frame's words that hold R15 and R13 (at `8(%rsp)` and `16(%rsp)`), and
`rows`' stack argument at `608(%rsp)`, which holds RBP's value. `ArgOk` says that nobody writes the argument.
-/

namespace ProverX64V3Clmul.Ntt.RowsDisp

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverX64V3Clmul.Ntt.AdditiveNttF64Rows (code)
open ProverX64V3Clmul.Ntt.Transform (po_off Released joinGood joinBad)
open ProverX64V3Clmul.Ntt.BuiltRows (BrArgs)

set_option Elab.async false

@[expose] public section

/-! ## The walks -/

/-- The cuts of the release: the job's end, the payload's path and the slow paths. -/
def br1JoinCuts : List Nat := [1513, 1526, 1657, 1664, 1670, 1680, 1692, 1704, 1712]

/-- The registers at the job's end. -/
def br1Rv : List (Reg64 × Sym) :=
  [(.rbx, .reg .rbx), (.rbp, .load 4 0 8), (.r13, .load 0 24 8), (.r14, .load 0 32 8), (.r15, .reg .r15)]

sym_walk wBr1Join := run code jtD br1JoinCuts 1465 (joinS .r14 (.load 0 40 8))

sym_walk wBr1Test := run code jtD [1521, 1526] 1518 tcS

sym_walk wBr1Call := run code jtD [] 1521 tcS

sym_walk wBr1Clear := run code jtD [1528] 1526 (ceS .rbx)

/-! ## The whole -/

/-- **The frame's words that the code reads back**, at 1386. -/
structure Br1Pre [Kraken.Labels] (c : Call) (d : MachineData) : Prop where
  r15 : WordAt d.dmem (c.fr 16) 8 (reg d .r15).toNat
  r13 : WordAt d.dmem (c.fr 24) 8 (reg d .r13).toNat
  rbp : WordAt d.dmem (c.fr 616) 8 (reg d .rbp).toNat

/-- **After the job** (1526) or after `IN_TASK` is cleared (1528), at directive `j`, `v` `IN_TASK`'s byte, from `d0` at
1386: the registers that the code keeps, and `Ended`. -/
structure Br1At [Host] (c : Call) (x : BrArgs) (k j : Nat) (v : UInt8) (d0 : MachineData) (st : MachineState) :
    Prop where
  pc : st.pc = Host.addrOf (k + j)
  rsp : rspOf st.data = c.fbase + 8#64
  df : st.data.df = false
  rbx : reg st.data .rbx = c.it
  regs : ∀ r ∈ [Reg64.rbp, .r13, .r14, .r15], reg st.data r = reg d0 r
  ended : Ended br1Site c x.Out x.All v st.data.dmem

end

public section

section
variable [Host] {k S Sc kb ka kf kr N0 : Nat} {c : Call} {x : BrArgs} {O : BitVec 64 → Prop}

/-! ## `br1` -/

/-- **The release of the pool's locks after `br1`** (1465 to 1526). -/
theorem br1_join (hk : NativeRustcX64.Placed code k) (hp : Pre br1Site c) (hT : 2 ≤ c.T) (A : ArgOk c O)
    {Q : Claim → List (BitVec 64 × Nat) → DataMem → Prop} {s0 : MachineData} {st : MachineState}
    (h : Joined br1Site c k O Q s0 st) {v : BitVec 64} (hv : WordAt c.m0.dmem (c.fr 616) 8 v.toNat)
    {w : BitVec 64} (h13 : WordAt s0.dmem (c.fr 24) 8 w.toNat) :
    Eventually (step1 Host.exe) (fun s => Released c.pool st.data.dmem s.data.dmem ∧
      s.pc = Host.addrOf (k + 1526) ∧ rspOf s.data = c.fbase + 8#64 ∧
      s.data.df = false ∧ reg s.data .rbx = reg s0 .rbx ∧ reg s.data .rbp = v ∧ reg s.data .r13 = w ∧
      reg s.data .r14 = reg s0 .r14 ∧ reg s.data .r15 = BitVec.ofNat 64 (wordOf s0.dmem (c.fr 16) 8)) st := by
  refine (join_run (rv := br1Rv) (stop := 1526) hk wBr1Join (by decide +kernel) (h.joEnv_wf hp hT A) h.pc h.rsp h.pool
    (jo_load h.lockw) h.waitEnd).mono fun s ⟨h1, h2, h3, h4, h5⟩ => ?_
  have hbx := h4 (.rbx, .reg .rbx) (by simp [br1Rv])
  have hbp := h4 (.rbp, .load 4 0 8) (by simp [br1Rv])
  have h13' := h4 (.r13, .load 0 24 8) (by simp [br1Rv])
  have h14 := h4 (.r14, .load 0 32 8) (by simp [br1Rv])
  have h15 := h4 (.r15, .reg .r15) (by simp [br1Rv])
  exact ⟨h5, h1, h2, h3.trans h.df, hbx.trans (h.regs .rbx (by simp [br1Site])), hbp.trans (h.arg_load hp A hv),
    h13'.trans (jo_load (h.word (by decide) h13)), h14.trans (jo_load (h.saves (32, .r14) (by simp [br1Site]))),
    h15.trans (h.slots (8, .r15) (by simp [br1Site]))⟩

/-- **`rows`' first dispatch**, from 1386 to 1528: `S` bytes of stack for a claim, `Sc` for `__tls_get_addr`. -/
theorem br1_dispatch (hk : NativeRustcX64.Placed code k) (hp : Pre br1Site c) (hi : TaskOk c) (hh : HeadOk c)
    (J : BrJob br1Site c x kb ka kf kr N0) (hO : OutOk c x.Out) (hr : OutRo c br1Site x.Out) (A : ArgOk c x.Out)
    (hn0 : 1 ≤ c.n) (hSc : Sc + 608 ≤ c.S) (hS : S + 1368 ≤ c.S) (hrt : c.rt.budget + 288 ≤ S)
    (hN0 : c.rt.budget + N0 + 208 ≤ S) (htls : TlsGetAddrSpec c.rt Sc (c.sc.tbs 0)) (hlib : LoneLib c.rt (c.sc.tbs 0))
    (hd : DrainSpecMachine c.rt S c.cell c.sc.off) {st : MachineState} (hpc : st.pc = Host.addrOf (k + 1386))
    (hm : st.data.dmem = c.m0.dmem) (hsp : rspOf st.data = c.fbase + 8#64) (hdf : st.data.df = false)
    (hn : (reg st.data .r12).toNat = c.n) (hw : Br1Pre c st.data) :
    Eventually (step1 Host.exe) (fun s => ClaimStop (ProverX64V3Clmul.Runtime.ReservePcsSeg.growCalls kf) s ∨ Br1At c x k 1528 0 st.data s) st := by
  have L0 : c.Rec x.Out c.σ c.sc.lines st.data.dmem := by
    rw [hm]
    exact Call.Rec.base hp
  refine (tls_head hp hi hO hh hSc htls hlib.plt hm hdf (br1_call hk (L0.tcEnv_wf hp) hpc hsp)).bind
    fun s2 ⟨p1, hax, σ, F⟩ => ?_
  refine (br1_flag hk (F.record.fgEnv_wf (tb := c.sc.tbs 0) hp hi hO) p1 F.rsp hax rfl F.zero
    (F.record.ready hp hi hO).1.1 hp.T_lt).bind fun s1 ⟨T1, hbx, hdst⟩ => ?_
  have regs : ∀ r ∈ [Reg64.rbp, .r12, .r13, .r14, .r15], reg s1.data r = reg st.data r := fun r hr =>
    (T1.regs r hr).trans (F.regs r (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl <;> simp [Open.callee]))
  have h12 : (reg s1.data .r12).toNat = c.n := by
    rw [regs .r12 (by simp)]
    exact hn
  have R : Armed br1Site c x.Out σ c.sc.lines s1.data := F.armed br1Site_ok hp hi hm T1.rsp T1.df h12 T1.kept
    (T1.mem.mono fun _ => .inr) T1.set
  have word : ∀ {o v : Nat}, 8 ≤ o ∧ o + 8 ≤ 616 ∧ (∀ w ∈ br1Site.wr, o + 8 ≤ w.1 ∨ w.1 + w.2 ≤ o) →
      WordAt st.data.dmem (c.fr o) 8 v → WordAt s1.data.dmem (c.fr o) 8 v := fun {o v} ho hw =>
    hw.of_agree fun i hlt => by
      rw [show c.fr o + BitVec.ofNat 64 i = c.fr (o + i) from po_off _ _ _, hm]
      exact R.frame _ (by omega) (by omega) ⟨fun w hw => by
        have := ho.2.2 w hw
        omega, fun _ hw => absurd hw List.not_mem_nil⟩
  have clear : ∀ s, Br1At c x k 1526 1 st.data s →
      Eventually (step1 Host.exe) (fun s => ClaimStop (ProverX64V3Clmul.Runtime.ReservePcsSeg.growCalls kf) s ∨ Br1At c x k 1528 0 st.data s) s := fun s h =>
    (clear_run hk (rs := [.rbp, .r13, .r14, .r15]) wBr1Clear (by decide +kernel) hp hi hO all_stable h.pc h.rsp h.rbx
      h.ended).mono fun _ ⟨b1, b2, b3, b4, b5, b6⟩ =>
        .inr ⟨b1, b2, b3.trans h.df, b4, fun r hr => (b5 r hr).trans (h.regs r hr), b6⟩
  rcases hdst with ⟨hpc1, -, hT⟩ | ⟨hpc1, -⟩
  · -- the pool
    have hv : WordAt c.m0.dmem (c.fr 616) 8 (reg st.data .rbp).toNat := by
      rw [← hm]
      exact hw.rbp
    refine (J.pool R hk br1Site_ok hp hi hO hr hT hS hrt hN0 hpc1 hd fun s2 h2 =>
      br1_join hk hp hT A h2 hv (word (by decide) hw.r13)).bind fun s3 h3 => ?_
    rcases h3 with h3 | ⟨⟨b1, b2, b3, b4, b5, b6, b7, b8⟩, hE, -⟩
    · exact .done _ (.inl h3)
    refine clear s3 ⟨b1, b2, b3, b4.trans hbx, fun r hr => ?_, hE⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact b5
    · exact b6
    · exact b7.trans (regs .r14 (by simp))
    · rw [b8, (word (by decide) hw.r15).2]
      exact ProverX64V3Clmul.Trace.ofNat_toNat' _
  · -- this thread
    refine (inline_run hk (nR := .r12) (o := br1Site.env) wBr1Test (by decide +kernel) wBr1Call (by decide +kernel)
      (by simp [Open.callee]) (R.record.tcEnv_wf hp) hpc1 R.rsp (by omega)).bind
      fun s2 ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10⟩ => ?_
    refine (J.inline R br1Site_ok hp hi hO hr hS hrt hN0 hlib hn0 a1 a3 a4 a5 a6 a8 a9 a10).bind fun s3 h3 => ?_
    rcases h3 with h3 | ⟨⟨b1, b2, b3, b4⟩, hE, -⟩
    · exact .done _ (.inl h3)
    refine clear s3 ⟨b1.trans a2, b2, b3, (b4 .rbx rfl).trans ((a7 .rbx (by simp [Open.callee])).trans hbx),
      fun r hr => ?_, hE⟩
    have h2 : calleeSaved r = true ∧ r ∈ Open.callee ∧ r ∈ [Reg64.rbp, .r12, .r13, .r14, .r15] := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl <;> exact ⟨rfl, by simp [Open.callee], by simp⟩
    exact (b4 r h2.1).trans ((a7 r h2.2.1).trans (regs r h2.2.2))

end

end

#guard_axioms br1_dispatch

end ProverX64V3Clmul.Ntt.RowsDisp

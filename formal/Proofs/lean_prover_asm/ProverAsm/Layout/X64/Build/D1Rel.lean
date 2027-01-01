module

public import ProverAsm.Layout.X64.Build.Fences
public import ProverAsm.Layout.X64.Build.Cuts
public import ProverX64V3Clmul.Mle.FillTab.PoolLock
public import ProverX64V3Clmul.Trace.Append.Body.XRelease
public import Elf.X64.Sym.WalkCmd
public import ProverAsm.Heavy
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Layout.X64.Build.Cuts
public meta import ProverX64V3Clmul.Mle.FillTab.Exec
public meta import Bridge.ProverX64V3Clmul.Code.Prove.CpuProveExecution

/-!
# `g_powers`' dispatch (D1): the locks' release (x86-64)

From the wait's end (292) to directive 339: the result mutex taken and released (`544(%r13)`), its poison byte and the
panic payload read, the payload cleared, the dispatch lock (the frame's word at `120(%rsp)`) released. `rel_run`: with
the values that the wait leaves (`XVals`), the walk ends at 339, the buffer in R13, `2^61 - 1` in RBP. The other exits
(a contended lock, a panicking thread, a poisoned mutex, a waiter, a payload) are the walk's other leaves, and their
tests fail.
-/

namespace ProverAsm.Layout.X64.Build.D1

open NativeRustcX64 NativeRustcX64.Sym
open ProverAsm.Runtime ProverX64V3Clmul.Runtime
open ProverX64V3Clmul.Prove.CpuProveExecution (code)
open ProverX64V3Clmul.Mle.FillTab (gpcU ppU plU l2U npU isAt retOk_of_isAt wordAt_of_bytesAt_n)
open ProverX64V3Clmul.Trace (eval_load writesIn get?_of_unwritten)
open ProverX64V3Clmul.Trace.Append.Body (XVals)

set_option Elab.async false

@[expose] public section

/-- At the wait's end: region 0 the frame's `2888` bytes, region 1 the `Pool` (R13, and `536` from it the frame's word
at `120`), region 2 `GLOBAL_PANIC_COUNT`. -/
def relS : SState := initRo [2] [2888, 640, 8] [(.rsp, .ptr 0 0), (.r13, .ptr 1 0)] [(globalPanicCountLabel, 2)] []
  [(.load 0 120 8, 1, 536)]

/-- The end (339), and the blocks of the other exits. -/
abbrev relCuts : List Nat := [339, 1349, 1356, 1362, 1372, 1382, 1391, 1396, 1402]

/-- The other exits' tests: a panicking thread, the mutex poisoned, the mutex contended, a waiter on the dispatch
lock, a payload. -/
abbrev relBad : List (SBool × Bool) := [(gpcU, true), (ppU, true), (plU, false), (l2U, true), (npU.not, true)]

end

sym_walk wRel := run code jt relCuts 292 relS

public section

/-- **The leaves**: 339 with the release's writes, or an exit whose test is one of `relBad`. -/
theorem relLeaves : ∀ lv, run code jt relCuts 292 relS = some lv → ∀ lf ∈ lv,
    isAt lf.stop = true ∧ ((lf.stop = .at 339 ∧ lf.S.reg .rsp = some (.ptr 0 0) ∧ lf.S.reg .r13 = some (.reg .r15) ∧
      lf.S.reg .r15 = some (.reg .r15) ∧ lf.S.reg .r14 = some (.reg .r14) ∧ lf.S.reg .rbp = some
          (.lit 2305843009213693951) ∧
      lf.S.mem = [⟨1, 536, 4, .lit 0⟩, ⟨1, 544, 4, .lit 0⟩, ⟨1, 552, 8, .lit 0⟩] ∧
      writesIn [1] lf.S = true) ∨ ∃ c ∈ relBad, c ∈ lf.conds) := by
  intro lv h
  rw [wRel] at h
  injection h with h
  subst h
  decide +kernel

/-- **What the release leaves** at 339, from the memory `d0` at the wait's end. -/
structure RelEnd [Host] (k : Nat) (pool F base r14 : BitVec 64) (d0 : DataMem) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 339)
  rsp : rspOf st.data = F
  r13 : reg st.data .r13 = base
  r15 : reg st.data .r15 = base
  r14 : reg st.data .r14 = r14
  rbp : reg st.data .rbp = BitVec.ofNat 64 2305843009213693951
  df : st.data.df = false
  kept : Kept d0 st.data.dmem
  off : ∀ q, ¬ InRange pool 640 q → st.data.dmem.get? q = d0.get? q
  words : ∀ i < 640, ¬ (536 ≤ i ∧ i < 540 ∨ 544 ≤ i ∧ i < 548 ∨ 552 ≤ i ∧ i < 560) →
    st.data.dmem.get? (pool + BitVec.ofNat 64 i) = d0.get? (pool + BitVec.ofNat 64 i)
  lock : WordAt st.data.dmem (pool + BitVec.ofNat 64 536) 4 0
  mutex : WordAt st.data.dmem (pool + BitVec.ofNat 64 544) 4 0
  payload : WordAt st.data.dmem (pool + BitVec.ofNat 64 552) 8 0

variable [Host] {k : Nat} {pool F base : BitVec 64}

/-- **The release**, with the values that the wait leaves. -/
theorem rel_run (hp : NativeRustcX64.Sym.PlacedBut 1856 code k) {st : MachineState} (hpc : st.pc = Host.addrOf (k + 292))
    (hrsp : rspOf st.data = F)
    (hr13 : reg st.data .r13 = pool) (hr15 : reg st.data .r15 = base) (hdf : st.data.df = false)
    (hfm : Mapped st.data.dmem F 2888) (hfn : NoWrap F 2888) (hpm : Mapped st.data.dmem pool 640)
        (hpn : NoWrap pool 640)
    (hgn : NoWrap (addrOf globalPanicCountLabel) 8) (h01 : Apart F 2888 pool 640) (h02 : Apart F 2888
        (addrOf globalPanicCountLabel) 8)
    (h12 : Apart pool 640 (addrOf globalPanicCountLabel) 8)
    (hlk : WordAt st.data.dmem (F + BitVec.ofNat 64 120) 8 (pool + BitVec.ofNat 64 536).toNat)
        (hv : XVals pool st.data.dmem) :
    Eventually (step1 Host.exe) (RelEnd k pool F base (reg st.data .r14) st.data.dmem) st := by
  let env : Env := { Env.ofMachine st.data [(F, 2888), (pool, 640), (addrOf globalPanicCountLabel,
      8)] with roRegions := [2] }
  have hwf : env.WFRo := by
    refine Env.wf_of_ro (env := env) ⟨⟨hfm, hfn⟩, ⟨hpm, hpn⟩, ⟨hv.gpc.1, hgn⟩, trivial⟩ ?_
    intro r r' b b' n n' hr hne h1 h2
    have hr3 : r < 3 := (List.getElem?_eq_some_iff.mp h1).1
    have hr3' : r' < 3 := (List.getElem?_eq_some_iff.mp h2).1
    have hr01 : r = 0 ∨ r = 1 := by
      simp only [env, List.mem_cons, List.not_mem_nil, or_false] at hr
      omega
    rcases hr01 with rfl | rfl <;> cases h1
    · rcases (show r' = 1 ∨ r' = 2 by omega) with rfl | rfl <;> cases h2
      · exact h01
      · exact h02
    · rcases (show r' = 0 ∨ r' = 2 by omega) with rfl | rfl <;> cases h2
      · exact ProverX64V3Clmul.Trace.apart_symm h01
      · exact h12
  have hL120 : env.load 0 120 8 = pool + BitVec.ofNat 64 536 := by
    rw [eval_load (show WordAt env.mem0 (env.base 0 + BitVec.ofNat 64 120) 8 _ from hlk), BitVec.ofNat_toNat,
        BitVec.setWidth_eq]
  have hLg : env.load 2 0 8 = BitVec.ofNat 64 0 :=
    eval_load (by show WordAt st.data.dmem (addrOf globalPanicCountLabel + BitVec.ofNat 64 0) 8 0
                  rw [BitVec.add_zero]; exact hv.gpc)
  have hz : ∀ i < 5, st.data.dmem.get? (pool + BitVec.ofNat 64 544 + BitVec.ofNat 64 i) = some 0 :=
      wordAt_zero_iff.mp hv.mutex
  have hL544 : env.load 1 544 4 = BitVec.ofNat 64 0 :=
    eval_load (show WordAt st.data.dmem (pool + BitVec.ofNat 64 544) 4 0 from wordAt_zero_iff.mpr fun i hi ↦ hz i
        (by omega))
  have hL548 : env.load 1 548 1 = BitVec.ofNat 64 0 :=
    eval_load (show WordAt st.data.dmem (pool + BitVec.ofNat 64 548) 1 0 from wordAt_zero_iff.mpr fun i hi ↦ by
      have := hz (4 + i) (by omega)
      rw [BitVec.add_assoc, ← BitVec.ofNat_add] at this ⊢
      rwa [show 548 + i = 544 + (4 + i) by omega])
  have hL536 : env.load 1 536 4 = BitVec.ofNat 64 1 := eval_load hv.lock
  have hL552 : env.load 1 552 8 = BitVec.ofNat 64 0 := eval_load hv.payload
  have hm : Match env relS st.data := by
    refine match_ofMachine_ro ⟨rfl, rfl, rfl, trivial⟩ ⟨?_, ?_, trivial⟩ ⟨rfl, trivial⟩ trivial ⟨?_, trivial⟩
    · show reg st.data .rsp = F + BitVec.ofInt 64 0
      rw [ProverX64V3Clmul.Trace.add_ofInt_zero]
      exact hrsp
    · show reg st.data .r13 = pool + BitVec.ofInt 64 0
      rw [hr13, ProverX64V3Clmul.Trace.add_ofInt_zero]
    · show env.load 0 120 8 = pool + BitVec.ofInt 64 536
      rw [hL120]; rfl
  have c_g : gpcU.eval env = false := by
    show (!CmpOp.apply .eq .W64 (BinOp.apply .and .W64
      (BinOp.apply .shl .W64 (env.load 2 0 8) (BitVec.ofNat 64 1))
      (BinOp.apply .shl .W64 (env.load 2 0 8) (BitVec.ofNat 64 1))) (BitVec.ofNat 64 0)) = false
    rw [hLg]; decide
  have c_pp : ppU.eval env = false := by
    show (!CmpOp.apply .eq .W8 (BinOp.apply .and .W8 (UnOp.apply (.zext .W8) .W32 (env.load 1 548 1))
      (UnOp.apply (.zext .W8) .W32 (env.load 1 548 1))) (BitVec.ofNat 64 0)) = false
    rw [hL548]; decide
  have c_pl : plU.eval env = true := by
    show CmpOp.apply .eq .W32 (BitVec.ofNat 64 0) (env.load 1 544 4) = true
    rw [hL544]; decide
  have c_l2 : l2U.eval env = false := by
    show CmpOp.apply .eq .W32 (env.load 1 536 4) (BitVec.ofNat 64 2) = false
    rw [hL536]; decide
  have c_np : npU.not.eval env = false := by
    show (!CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (env.load 1 552 8) (env.load 1 552 8))
      (BitVec.ofNat 64 0)) = false
    rw [hL552]; decide
  refine hp.walkFrom (by decide +kernel) wRel hwf (fun lf hlf ↦ retOk_of_isAt (relLeaves _ wRel lf hlf).1) hpc hm fun lf hlf st6 h6 ↦ ?_
  obtain ⟨hm6, hcs6, hpc6⟩ := h6
  rcases (relLeaves _ wRel lf hlf).2 with ⟨hst6, hsp6, h13, h15, h14, hbp, hmem6, hwi6⟩ | ⟨c, hc, hcin⟩
  swap
  · have hev := mem_of_allOf hcs6 hcin
    simp only [relBad, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl
    · rw [c_g] at hev; cases hev
    · rw [c_pp] at hev; cases hev
    · rw [c_pl] at hev; cases hev
    · rw [c_l2] at hev; cases hev
    · rw [c_np] at hev; cases hev
  rw [hst6] at hpc6
  have hb1 : env.regions[1]? = some (pool, 640) := rfl
  have hw6 : ∀ {c n : Nat}, c + n ≤ 640 → n ≤ 8 → wroteAt 1 c n (.lit 0) lf.S.mem = true →
      WordAt st6.data.dmem (pool + BitVec.ofNat 64 c) n 0 := fun ho hn hw ↦
    wordAt_of_bytesAt_n (x := BitVec.ofNat 64 0) (n := _) (hm6.bytesAt_write hb1 ho (v := .lit 0) (wroteAt_get hw))
        (Nat.pow_pos (by decide))
  refine .done _ ⟨hpc6, ?_, (hm6.regs _ _ h13).trans hr15, (hm6.regs _ _ h15).trans hr15, hm6.regs _ _ h14,
      hm6.regs _ _ hbp, hm6.df.trans hdf, hm6.kept_ro hwf, fun q hq ↦ ?_,
    fun i hi hn ↦ ?_, hw6 (by decide) (by decide) (by rw [hmem6]; decide), hw6 (by decide) (by decide)
        (by rw [hmem6]; decide),
    hw6 (by decide) (by decide) (by rw [hmem6]; decide)⟩
  · refine (hm6.regs _ _ hsp6).trans ?_
    show F + BitVec.ofInt 64 0 = F
    rw [ProverX64V3Clmul.Trace.add_ofInt_zero]
  · exact get?_of_unwritten hm6 hwf hwi6 fun r hr b sz hb hin ↦ by
      rw [List.mem_singleton] at hr; subst hr; rw [hb1] at hb; cases hb; exact hq hin
  · exact ProverX64V3Clmul.Mle.FillTab.region_byte hm6 hb1 hi (by
      rw [hmem6]
      simp only [findWrite, true_and, show ¬ (536 ≤ i ∧ i < 536 + 4) by omega,
        show ¬ (544 ≤ i ∧ i < 544 + 4) by omega, show ¬ (552 ≤ i ∧ i < 552 + 8) by omega, ite_false])

end

#guard_axioms ProverAsm.Layout.X64.Build.D1.rel_run

end ProverAsm.Layout.X64.Build.D1

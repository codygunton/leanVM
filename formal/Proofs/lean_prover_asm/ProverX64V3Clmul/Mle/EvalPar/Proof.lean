module

import ProverAsm.Heavy
public import ProverX64V3Clmul.Mle.EvalPar.PoolJoin
public import ProverX64V3Clmul.Mle.EvalPar.EntJ
public import ProverX64V3Clmul.Mle.MleEval.Kit

/-!
# `mle_eval_par`'s contract from its parts (x86-64)

`mleEvalPar_run`: the entry (`entry`: the asserts, the empty table, `mle_eval` below
`PAR_THRESHOLD`), `packed_eq` (`packed_call`, `packed_mid`), `high` (`high_spec`), the slots
(`slots_spec`), `IN_TASK` (`task_spec`), the inline path (`inline_path`) or the pool's path
(`pool_path`), each ending in the combine and the tail; at the return the run's state gives
`MleEvalParPost` (`Mid.post`, through `DispParts.post`). Every live block of the entry has a byte
(`LivePos`), from `RtPre`'s `LiveMapped` (`livePos_of_liveMapped`).
-/

namespace ProverX64V3Clmul.Mle.EvalPar

open NativeRustcX64 LeanVM.Parameters ProverX64V3Clmul.Runtime
open ProverAsm.Runtime hiding Disp
open ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverX64V3Clmul.Mle.MleEval (LivePos livePos_of_liveMapped)
open ProverAsm.Contract.Commit.MleEvalPar
open ProverX64V3Clmul.Mle.FillTab (Disp DispAt Born Gf mleDisp DispParts FillTabIn)
open ProverX64V3Clmul.Mle.PackedEq (PackedEqIn)
open ProverAsm.Contract.Commit.Room
open ProverX64V3Clmul.Field.MultilinearMleEvalPar (code)

public section

variable [Kraken.Labels] {rt : Runtime} {S : Nat} {σ σc : RtState} {T : Nat} {pool wp cell : BitVec 64}
  {sc : Scratches} {Lc : Nat → BitVec 64 × Nat} {m0 m : MachineData}

theorem _root_.ProverAsm.Contract.Commit.MleEvalPar.MleEvalParPre.weak {rt' : Runtime} (hw : Weaker rt rt')
    {table : List K} {point : List E} (h : MleEvalParPre rt S σ T pool wp cell sc table point m) :
    MleEvalParPre rt' S σ T pool wp cell sc table point m :=
  ⟨h.1, h.2.1, h.2.2.1.weak hw, h.2.2.2⟩

theorem _root_.ProverAsm.Contract.Commit.MleEvalPar.MleEvalParPost.weak {rt' : Runtime} (hw : Weaker rt rt')
    {table : List K} {point : List E} (h : MleEvalParPost rt S σ T pool wp cell sc table point m0 m) :
    MleEvalParPost rt' S σ T pool wp cell sc table point m0 m :=
  let ⟨⟨σ', ⟨l, hd, h1⟩, h2⟩, h3⟩ := h
  ⟨⟨σ', ⟨l, ⟨⟨hw _ _ hd.1.1, hd.1.2⟩, hd.2⟩, h1⟩, h2⟩, h3⟩

/-- **The return**, at the end of the run with no block newly live (every live block of a byte,
`LivePos`): `mle_eval_par`'s (`MleEvalParPost`). -/
theorem Mid.post {rs ts ro : List (BitVec 64 × Nat)} {table : List K} {point : List E}
    (hP : DispParts rt S σ T pool wp cell sc rs ts ro m0) (hrdi : (reg m0 .rdi, 24) ∈ rs)
    (C : Mid rt S σ (mleDisp T pool wp cell sc σ.thr) sc.lines m0 σc Lc m) (hpos : LivePos σ)
    (hnl : NewLiveIn σ σc T sc.lines Lc [])
    (hsv : ∀ r, calleeSaved r = true → m.regs.get64 r = m0.regs.get64 r) (hdf : m.df = false)
    (hval : BytesAt m.dmem (reg m0 .rdi) (mleValue table point).toBytes) :
    MleEvalParPost rt S σ T pool wp cell sc table point m0 m := by
  have hf := FillTab.Frame.drop_born (C.frame.mono
    (W' := fun q ↦ (scratch m0 S q ∨ InRange (reg m0 .rdi) 24 q ∨
      (mleDisp T pool wp cell sc σ.thr).W sc.lines m0.dmem q) ∨ Born σ m0 q)
    (fun q hq ↦ by
      rcases hq with hq | hq | hq | hq
      · exact .inl (.inl hq)
      · exact .inl (.inr (.inl hq))
      · exact .inl (.inr (.inr hq))
      · exact .inr hq) fun _ h ↦ h)
  have hin : WordAt m.dmem (sc.tbs 0 + addrOf inTaskDtpoffLabel) 1 0 := by
    have := C.disp.pub.inTask
    rwa [FillTab.mleDisp_it] at this
  exact hP.post hrdi hf (fun q hq ↦ hq) (fun q hq ↦ hq)
    (SavedOff.of hsv (C.frame.1.mono fun _ h ↦ h.elim .inl FillTab.gf_iff.mp)) hdf
    (MleEval.live_of_pos hpos C.live) C.disp C.since (fun i hi q hq ↦ FillTab.gf_iff.mp (C.newLines i hi q hq))
    (fun b hb hc ↦ (hnl b hb hc).resolve_left (by simp)) C.hole hin hval

end

public section

variable [Host] {k : Nat}

/-- **`MleEvalParSpecIn` where a return says that the process has few threads**, for a table that is neither empty nor small: for `2 ^ 56` threads or more each run comes to a stop. -/
@[expose] def MleEvalParFewIn (Stp : MachineState → Prop) (rt rt' : Runtime) (S : Nat) (cell tb : BitVec 64) (off T len n : Nat) : Prop :=
  ∀ σ pool wp (sc : Scratches) table point, sc.tbs 0 = tb → sc.off = off → table.length = len → point.length = n →
    ∀ m, MleEvalParPre rt S σ T pool wp cell sc table point m → Eventually (step1 Host.exe)
      (fun st ↦ ((st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ MleEvalParPost rt' S σ T pool wp cell sc table point m st.data) ∧
        (len = 0 ∨ SmallTable len n ∨ FewThreads T)) ∨ Stp st) ⟨m, Kraken.label! mleEvalParLabel⟩

theorem MleEvalParFewIn.toIn {Stp : MachineState → Prop} {rt rt' : Runtime} {S : Nat} {cell tb : BitVec 64} {off T len n : Nat} (h : MleEvalParFewIn Stp rt rt' S cell tb off T len n) :
    MleEvalParSpecIn Stp rt rt' S cell tb off T len n :=
  fun σ pool wp sc table point h1 h2 h3 h4 m hm ↦ (h σ pool wp sc table point h1 h2 h3 h4 m hm).mono fun _ ↦ .imp_left And.left

/-- **`mle_eval_par` from the runtime `rt0` to `rt`, which returns only with few threads**, on the pool of `T` threads, for a table of `len` words and a
point
of `n` coordinates. `packed_eq` takes the runtime to `rt2`, `malloc` to `rt3` and `posix_memalign` to `rt`; the callees'
contracts are as in `mleEvalPar_in_libc`. The run ends at a stop only on sizes that the asserts do not take, in `mle_eval`,
for `2^56` threads or more (`ManyStop`), in a callee as `Stp` says, or when one of its allocations fails (`parCalls`), whose stop is
one of `Stp` (`FailNames`). -/
theorem mleEvalPar_run_few (hp : Placed code k) {kt kE : Nat}
    (hpT : Placed ProverX64V3Clmul.Pool.Closure0Closure1.code kt)
    (hpE : Placed ProverX64V3Clmul.Field.MleEvalParClosure0.code kE) {rt0 rt2 rt3 rt : Runtime} {S Sc : Nat}
    {cell tb : BitVec 64} {off T len n : Nat} {G : Label → MachineState → Prop} {Stp : MachineState → Prop}
    (h02 : Weaker rt0 rt2) (h23 : Weaker rt2 rt3) (h3 : Weaker rt3 rt)
    (hEval : SmallTable len n → MleEvalSpecIn Stp rt0 S cell tb off T len n)
    (hPE : ∀ pool wp (sc : Scratches) thr (r : List E), sc.tbs 0 = tb → sc.off = off → r.length = min n 10 →
      PackedEqIn Stp rt0 rt2 Sc (mleDisp T pool wp cell sc thr) r)
    (hFill : ∀ pool wp (sc : Scratches) thr (r : List E), sc.tbs 0 = tb → sc.off = off → r.length = n - min n 10 →
      FillTabIn Stp rt3 Sc (mleDisp T pool wp cell sc thr) r)
    (hmal : MallocVia rt2 rt3 (G "malloc") Stp Sc (24 * 2 ^ (n - min n 10)))
    (hpm : PosixMemalignVia rt3 rt (G "posix_memalign") Stp Sc 128 (128 * T))
    (hfree : FreeSpec rt Sc) (htls : TlsGetAddrSpec rt Sc tb) (hplt : PltJmp "__tls_get_addr")
    {St Sd : Nat} (htlsT : TlsGetAddrSpec rt St tb)
    (hbud : rt.budget ≤ St) (h24 : 24 ≤ St) (hSt : St + 152 ≤ Sd)
    (hd : ProverX64V3Clmul.Pool.MleEvalPar.MleDrain rt Sd cell off)
    (hSd : Sd + drainFrame ≤ Sc) (hS : stackNeed Sc ≤ S) (hSc : 160 ≤ Sc)
    (hbad : ¬ ParFits len n → ∀ st, AtStop st → Stp st)
    (hfew : ∀ st, ManyStop T st → Stp st) (hNam : FailNames G Stp (parCalls k)) :
    MleEvalParFewIn Stp rt0 rt S cell tb off T len n := by
  intro σ pool wp sc table point htb hoff hlen hn m hpre
  subst htb hoff hlen hn
  have hpre2 := MleEvalParPre.weak h02 hpre
  have hpre3 := MleEvalParPre.weak h23 hpre2
  have hpre4 := MleEvalParPre.weak h3 hpre3
  have hb0 := hpre4.base hS
  have hpos : LivePos σ := livePos_of_liveMapped hb0.rt.2.2.1.2.2
  have hS304 : 304 ≤ S := by unfold stackNeed at hS; omega
  -- The tail's end is the contract's.
  have hgoal : FewThreads T → ∀ st, TailGoal rt S σ (mleDisp T pool wp cell sc σ.thr) sc.lines table point m st →
      ((st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧
        MleEvalParPost rt S σ T pool wp cell sc table point m st.data) ∧ (table.length = 0 ∨ SmallTable table.length point.length ∨ FewThreads T)) ∨ Stp st :=
    fun hT st ⟨hpc, hrsp, ⟨σ', lines', hmid, hnl⟩, hsv, hdf, hval⟩ ↦
      .inl ⟨⟨hpc, hrsp, Mid.post hpre4.parts (by simp [mleRegions]) hmid hpos hnl hsv hdf hval⟩, .inr (.inr hT)⟩
  refine entry hp hEval hS304 rfl rfl hpre
    (fun hs _ ⟨h1, h2, hpo⟩ ↦ .inl ⟨⟨h1, h2, MleEvalParPost.weak (h02.trans (h23.trans h3)) hpo⟩, hs.imp (congrArg List.length ·) .inl⟩)
    (fun h st hs ↦ .inr (hbad h st hs)) (fun _ st hs ↦ .inr hs) fun st hA' ↦ ?_
  refine packed_call (hPE pool wp sc σ.thr _ rfl rfl (by rw [List.length_take]; omega)) hS hSc hpre hA'
    (fun _ h ↦ .inr h) fun st' hpc hrsp hpost ↦ ?_
  have he := hpre2.ent hS hSc hA'.len_ne hA'.len_le hA'.n3 hA'.dvd hA'.big
  have he3 := hpre3.ent hS hSc hA'.len_ne hA'.len_le hA'.n3 hA'.dvd hA'.big
  have he4 := hpre4.ent hS hSc hA'.len_ne hA'.len_le hA'.n3 hA'.dvd hA'.big
  obtain ⟨σc, linesc, p, hH⟩ := packed_mid (hpre2.base hS) he.n hA' hpc hrsp hpost
  refine high_spec hp h23 hmal (hFill pool wp sc σ.thr _ rfl rfl (length_drop_lv point)) hNam he he3 hH (fun _ h ↦ .inr h)
    fun st2 σ2 l2 hi hS2 ↦ ?_
  refine slots_spec hp h3 hpm he3 he4 hS2 (fun st hs ↦ .inr (hfew st hs)) hNam (fun _ h ↦ .inr h)
    fun hfw st3 σ3 l3 sl hT3 ↦ ?_
  have hj := hpre4.entJ
  refine task_spec hp htls hplt he4 hb0 hT3 (fun st4 σ4 dz h4 ↦ ?_) fun st4 σ4 dz _ hT h4 ↦ ?_
  · exact (inline_path hp hpT hpE htlsT hplt (by omega) h24 hfree hb0 he4 hj h4).mono (hgoal hfw)
  · exact (pool_path (X := mleDisp T pool wp cell sc σ.thr) (Sd := Sd) hp hfree hd (by omega) hSd hb0 he4 hj
      (hpre4.entryOk) (fun _ hq ↦ hpre4.ro_free hq) hT h4).mono (hgoal hfw)

/-- **`mle_eval_par` from the runtime `rt0` to `rt`**, on the pool of `T` threads, for a table of `len` words and a
point
of `n` coordinates. `packed_eq` takes the runtime to `rt2`, `malloc` to `rt3` and `posix_memalign` to `rt`; the callees'
contracts are as in `mleEvalPar_in_libc`. The run ends at a stop only on sizes that the asserts do not take, in `mle_eval`,
for `2^56` threads or more (`ManyStop`), in a callee as `Stp` says, or when one of its allocations fails (`parCalls`), whose stop is
one of `Stp` (`FailNames`). -/
theorem mleEvalPar_run (hp : Placed code k) {kt kE : Nat}
    (hpT : Placed ProverX64V3Clmul.Pool.Closure0Closure1.code kt)
    (hpE : Placed ProverX64V3Clmul.Field.MleEvalParClosure0.code kE) {rt0 rt2 rt3 rt : Runtime} {S Sc : Nat}
    {cell tb : BitVec 64} {off T len n : Nat} {G : Label → MachineState → Prop} {Stp : MachineState → Prop}
    (h02 : Weaker rt0 rt2) (h23 : Weaker rt2 rt3) (h3 : Weaker rt3 rt)
    (hEval : SmallTable len n → MleEvalSpecIn Stp rt0 S cell tb off T len n)
    (hPE : ∀ pool wp (sc : Scratches) thr (r : List E), sc.tbs 0 = tb → sc.off = off → r.length = min n 10 →
      PackedEqIn Stp rt0 rt2 Sc (mleDisp T pool wp cell sc thr) r)
    (hFill : ∀ pool wp (sc : Scratches) thr (r : List E), sc.tbs 0 = tb → sc.off = off → r.length = n - min n 10 →
      FillTabIn Stp rt3 Sc (mleDisp T pool wp cell sc thr) r)
    (hmal : MallocVia rt2 rt3 (G "malloc") Stp Sc (24 * 2 ^ (n - min n 10)))
    (hpm : PosixMemalignVia rt3 rt (G "posix_memalign") Stp Sc 128 (128 * T))
    (hfree : FreeSpec rt Sc) (htls : TlsGetAddrSpec rt Sc tb) (hplt : PltJmp "__tls_get_addr")
    {St Sd : Nat} (htlsT : TlsGetAddrSpec rt St tb)
    (hbud : rt.budget ≤ St) (h24 : 24 ≤ St) (hSt : St + 152 ≤ Sd)
    (hd : ProverX64V3Clmul.Pool.MleEvalPar.MleDrain rt Sd cell off)
    (hSd : Sd + drainFrame ≤ Sc) (hS : stackNeed Sc ≤ S) (hSc : 160 ≤ Sc)
    (hbad : ¬ ParFits len n → ∀ st, AtStop st → Stp st)
    (hfew : ∀ st, ManyStop T st → Stp st) (hNam : FailNames G Stp (parCalls k)) :
    MleEvalParSpecIn Stp rt0 rt S cell tb off T len n :=
  (mleEvalPar_run_few hp hpT hpE h02 h23 h3 hEval hPE hFill hmal hpm hfree htls hplt htlsT hbud h24 hSt hd hSd hS hSc hbad hfew hNam).toIn

end

#guard_axioms ProverX64V3Clmul.Mle.EvalPar.mleEvalPar_run_few

end ProverX64V3Clmul.Mle.EvalPar

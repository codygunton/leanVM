module

public import ProverX64V3Clmul.Ntt.Transform.ValDpFin
public import ProverX64V3Clmul.Ntt.Transform.ValHoEntry

/-!
# The deep pass's entry facts, fusing rows, from `TransformEntry`

`Call.seg_dpF` takes the entry's facts beyond `TransformPre` as `Call.DpOpen`, and `drain`'s contract on the sink's
route as `Call.DpRoute`. This file proves both from `TransformEntry`, the extra precondition of `TransformSpecAt`,
which each caller of `transform` proves (as `ValHoEntry` does for the hand-over).

- `Call.dpOpen_of_entry`: `Call.DpOpen`, no premise left;
- `Call.dp_sinkFacts`: the sink's facts on the branch it takes, its claims' footprints off `twiddle`'s tables;
- `Call.dpRoute_of_entry`: `Call.DpRoute` from the runtime's contracts of `drain` and the trampoline's part of the
  linearizable route (`hT`, `Call.DpTramp`, OPEN: the deferred claims call `__tls_get_addr`,
  `__cxa_thread_atexit_impl`, `posix_memalign` and `free`, which the trusted `SegStepIn` does not step over);
- `seg_dpF_of_entry`: the premise `hdpF` of `transform_spec_callees`. CONDITIONAL on `hT`.
-/

namespace ProverX64V3Clmul.Ntt.Transform

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverX64V3Clmul.DispKit
open ProverAsm.Contract.Commit.TransformJobs ProverAsm.Contract.Commit.TransformFacts

@[expose] public section

section
variable [Kraken.Labels] {c : Call} {ev tb : BitVec 64}

/-- A region of the table is one of the entry's writable regions. -/
theorem Call.ntt_mem {r : BitVec 64 × Nat} (hr : r ∈ nttRegions (reg c.m0 .rsi) ev tb c.a.N) :
    r ∈ entryRw c.sc c.a ev tb c.m0 :=
  Call.arg_mem (by unfold TransformArgs.regions; exact List.mem_append_right _ hr)

/-- A region the dispatches read is one of the entry's writable regions. -/
theorem Call.roRs_mem {r : BitVec 64 × Nat} (hr : r ∈ roRs) : r ∈ entryRw c.sc c.a ev tb c.m0 :=
  List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_cons_of_mem _ (mem_ro hr)))

/-- `SCRATCH`'s `tls_index` is one of the entry's writable regions. -/
theorem Call.tls_mem {r : BitVec 64 × Nat} (hr : r ∈ tlsIndexRegions [addrOf scratchTlsIndexLabel]) :
    r ∈ entryRw c.sc c.a ev tb c.m0 :=
  Call.roRs_mem (List.mem_append_right _ hr)

/-- `transform`'s tables are among the entry's. -/
theorem Call.tab_mem {jt : Label × List UInt8} {r : BitVec 64 × Nat} (hr : r ∈ tableRegions transformTables) :
    r ∈ entryRo jt :=
  let ⟨t, ht, he⟩ := List.mem_map.mp hr
  List.mem_map.mpr ⟨t, List.mem_append_left _ ht, he⟩

end

section
variable [Host] {c : Call} {jt : Label × List UInt8} {ev tb : BitVec 64}

/-- A byte of the read-only regions of the deep job is one that `transform` keeps. -/
theorem Call.held_dpRo {q : BitVec 64} (hq : InRegions (c.dpRo ev tb) q) :
    Held c.S c.T c.pool c.wp c.cell c.sc c.a jt ev tb c.m0 q := by
  obtain ⟨r, hr, hin⟩ := hq
  rcases List.mem_append.mp hr with hr | hr
  · rcases List.mem_append.mp hr with hr | hr
    · exact Call.held_rw ⟨r, Call.ntt_mem hr, hin⟩
    · exact .inr (.inl ⟨r, List.mem_append_right _ (Call.tab_mem hr), hin⟩)
  · exact Call.held_rw ⟨r, Call.tls_mem hr, hin⟩

/-- A byte of the regions the dispatches read is one that `transform` keeps. -/
theorem Call.held_roRs {q : BitVec 64} (hq : InRegions roRs q) :
    Held c.S c.T c.pool c.wp c.cell c.sc c.a jt ev tb c.m0 q :=
  let ⟨r, hr, hin⟩ := hq
  Call.held_rw ⟨r, Call.roRs_mem hr, hin⟩

/-- **The entry's facts of the fused deep segment** (`Call.DpOpen`) from `TransformEntry` at the table's buffers. -/
theorem Call.dpOpen_of_entry (h : Pre c) (hN : NttAt c.m0.dmem (reg c.m0 .rsi) ev tb c.a.N)
    (hE : c.EntryAt jt ev tb) (hfr : c.plan.fusesRows = true) : c.DpOpen := by
  have hsk := hE.sink
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, hHS, hHF, -⟩ := hsk
  refine
    { wNz := hE.wNz
      slotR := Call.ho_slotR4 hE
      slotW := Call.ho_slotW hE
      slotJ := Call.ho_slot hE
      argJ := Call.ho_JArg h hE
      tabJ := fun ev' tb' htab p hp ↦ ?_
      roJ := fun p ⟨r, hr, hin⟩ ↦ hE.offJ p ⟨r, Call.roRs_mem hr, hin⟩
      tabs := fun d d' p hi hi' ⟨r, hr, hin⟩ hJ ↦
        (hE.roJ d p hi ⟨r, Call.tab_mem hr, hin⟩ hJ).trans (hE.roJ d' p hi' ⟨r, Call.tab_mem hr, hin⟩ hJ).symm
      heap := Call.ho_heapOff h hE
      heapRo := fun ev' tb' htab q hq ↦ ?_
      fresh := Call.ho_freshOff hE
      freshR := fun ev' tb' htab q hm hq ↦ ?_
      heapSame := hHS
      heapFree := hHF
      conv := hE.conv hfr }
  · obtain ⟨rfl, rfl⟩ := nttAt_unique hN htab.1
    obtain ⟨r, hr, hin⟩ := hp
    exact hE.offJ p ⟨r, (List.mem_append.mp hr).elim Call.ntt_mem Call.tls_mem, hin⟩
  · obtain ⟨rfl, rfl⟩ := nttAt_unique hN htab.1
    exact ⟨fun hr ↦ hE.heap q (Call.held_dpRo hr) hq, fun hr ↦ hE.heap q (Call.held_roRs hr) hq⟩
  · obtain ⟨rfl, rfl⟩ := nttAt_unique hN htab.1
    refine hE.fresh q hm ?_
    rcases hq with hq | hq | hq | hq
    · exact Call.held_rw (Call.argR_rw h hq)
    · exact Call.held_rw ⟨_, Call.slot_mem, hq⟩
    · exact Call.held_dpRo hq
    · exact Call.held_roRs hq

/-- **The sink's facts on its branch** (`SinkFrames`), as `Call.ho_route`, without the hand-over's guard and with what
the deep pass asks more: the claims' footprints off `twiddle`'s tables and, on the race-free branch, the heap's list
off the footprints. -/
theorem Call.dp_sinkFacts (hE : c.EntryAt jt ev tb) (hexe : c.exe = Host.exe) :
    (∃ x : HoLinW, c.HoLinOk x ∧ (∀ cl p, x.W cl p → ¬ InRegions (tableRegions transformTables) p) ∧ c.HoRealIn x) ∨
      ∃ x : HoRFW, c.HoRFOk x ∧ (∀ cl p, x.W cl p → ¬ InRegions (tableRegions transformTables) p) ∧
        HeapIgnores c.H fun p ↦ ∃ cl, x.W cl p := by
  obtain ⟨B, P, W, R, hu, hcf, hB, hif, his, hrsm, hff, -, hWJ, hP, -, -, hr⟩ := hE.sink
  have hWt : ∀ cl p, W cl p → ¬ InRegions (tableRegions transformTables) p := fun cl p hw ⟨r, hr, hin⟩ ↦
    (hWJ cl p hw).2 ⟨r, List.mem_append_left _ (List.mem_append_right _ hr), hin⟩
  rcases hr with ⟨A, hBe, hrace, hat, hcom, hrf, hHW⟩ |
      ⟨Loc, steps, l0, L, O, Place, Wj, hlin, hrs, hifB, hst, hL, hO, hWj, hLJ, hPl, hd0, hreal⟩
  · exact .inr ⟨⟨B, P, W, R, A⟩, ⟨hu, hcf, hBe, hif, his, hrsm, hff, fun cl p hp ↦ (hWJ cl p hp).1, hrace, hat, hcom,
      hrf, hP⟩, hWt, hHW⟩
  · exact .inl ⟨⟨B, P, W, R, Loc, steps, l0, L, O⟩, ⟨hu, hcf, fun d p hp ↦ (hB d p hp).1, hifB, his, hrsm, hff,
      fun cl p hp ↦ (hWJ cl p hp).1, hrs, hlin, hL, hO, fun d p hp ↦ (hB d p hp).2, hP,
      fun cl f hf s ↦ (hst cl f hf s).1, fun cl f hf s ↦ (hst cl f hf s).2⟩, hWt,
      fun d q hq ↦ (hLJ d q hq).imp_left fun h ↦ (hWj q h).1, Place, Wj,
      fun q h ↦ ⟨(hWj q h).1, fun ⟨r, hr, hin⟩ ↦ (hWj q h).2
        ⟨r, List.mem_append_left _ (List.mem_append_right _ hr), hin⟩⟩, hPl, hd0, hexe ▸ hreal⟩

/-- **`drain`'s contract for the fused deep job** (`Call.DpRoute`) from the runtime's contracts and, on the linearizable
route, the trampoline's part (`hT`, OPEN). -/
theorem Call.dpRoute_of_entry {k Sd : Nat} (hE : c.EntryAt jt ev tb) (hexe : c.exe = Host.exe)
    (hdl : DrainSpecLinearizable c.rt Sd c.cell c.sc.off) (hrf : DrainSpecRaceFree c.rt Sd c.cell c.sc.off)
    (hT : ∀ x : HoLinW, c.HoLinOk x → c.HoRealIn x → ∀ ev tb g st w0 st', c.DpTab ev tb →
      At2 k c.m0 fsz c.Out (c.heap 1022) c1022 (fact c c.pm 1022) g st →
      AtDrain dpK k (c.kctx w0) c.dpN Sd st.data st' →
      c.DpTramp ev tb Sd x (c.hoRt st.data).1 (c.hoRt st.data).2 st'.data) : c.DpRoute k Sd := by
  rcases Call.dp_sinkFacts hE hexe with ⟨x, hx, hWt, hR⟩ | ⟨x, hx, hWt, hHw⟩
  · exact .lin x hx hWt hdl fun ev tb g st w0 st' htab hA hA' ↦
      c.dp_stepsRealized (hT x hx hR ev tb g st w0 st' htab hA hA')
  · exact .rf x hx hWt hHw hrf

/-- **`transform_spec_callees`' premise `hdpF`** from the deep job's callees, `drain`'s two contracts and the
trampoline's part of the linearizable route (`hT`, OPEN: the module's docstring). -/
theorem seg_dpF_of_entry {k Sw : Nat} (hk : Placed AdditiveNttF64Transform.code k) {rt : Runtime} {S Ss : Nat}
    {cell tb0 : BitVec 64} {off : Nat} {S0 Salloc kd kr ka kf : Nat}
    (hkd : Placed ProverX64V3Clmul.Ntt.DeepDeepPassClosure0.code kd)
    (htls : TlsGetAddrSpec rt (Deep.deepSc S0 Ss) tb0) (hplt : PltJmp "__tls_get_addr")
    (hset : MemsetSpec (Deep.deepSc S0 Ss)) (hpr : Placed ProverX64V3Clmul.Runtime.Register.code kr)
    (hdk : DfKept) (hcxa : CxaThreadAtexitSpec rt (Deep.deepSrg S0 Ss))
    (hpa : Placed ProverX64V3Clmul.Std.AllocGlobal2.code ka)
    (hpf : Placed ProverX64V3Clmul.Std.RawVecInnerFinishGrow.code kf)
    (hpm : PosixMemalignSpec rt Salloc) (hcpy : MemcpySpec Salloc) (hfree : FreeSpec rt Salloc)
    (hres : Deep.Sres Salloc ProverAsm.Runtime.X64.ReservePcs.Rf ≤ Deep.deepSc S0 Ss)
    (hrl : Deep.RunLayersSpecD (Deep.deepSr S0 Ss)) (hw : FutexWakeSpec Sw)
    (hSd : Deep.deepSd S0 Ss + drainFrame + 8 + fsz ≤ S) (hSw : Sw + 8 + fsz ≤ S)
    (hdl : DrainSpecLinearizable rt (Deep.deepSd S0 Ss) cell off)
    (hrf : DrainSpecRaceFree rt (Deep.deepSd S0 Ss) cell off)
    (hT : ∀ c, Pre c → c.Of rt S Ss cell tb0 off → c.plan.fusesRows = true → ∀ x : HoLinW, c.HoLinOk x →
      c.HoRealIn x → ∀ ev tb g st w0 st', c.DpTab ev tb →
        At2 k c.m0 fsz c.Out (c.heap 1022) c1022 (fact c c.pm 1022) g st →
        AtDrain dpK k (c.kctx w0) c.dpN (Deep.deepSd S0 Ss) st.data st' →
        c.DpTramp ev tb (Deep.deepSd S0 Ss) x (c.hoRt st.data).1 (c.hoRt st.data).2 st'.data) :
    ∀ c, Pre c → c.Of rt S Ss cell tb0 off → c.Meets (TransformEntry Host.exe rt S Ss cell jt) →
      c.plan.fusesRows = true → SegSpec k c.m0 c.Out c.heap (fact c c.pm) AtStop c1022 c1158 := by
  intro c h hc ⟨ev, tb, hN, hE⟩ hfr
  have hE' : c.EntryAt jt ev tb := by
    rw [Call.EntryAt, hc.hexe, hc.hrt, hc.hS, hc.hSs, hc.hcell]
    exact hE
  exact c.seg_dpF hk h hfr hc hkd (by rw [hc.htb]; exact htls) hplt hset hpr hdk hcxa hpa hpf hpm hcpy hfree hres hrl hw
    (by rw [hc.hS]; exact hSd) (by rw [hc.hS]; exact hSw) (Call.dpOpen_of_entry h hN hE' hfr)
    (Call.dpRoute_of_entry hE' hc.hexe (by rw [hc.hrt, hc.hcell, hc.hoff]; exact hdl)
      (by rw [hc.hrt, hc.hcell, hc.hoff]; exact hrf) (hT c h hc hfr))

end

#guard_axioms Call.dpOpen_of_entry
#guard_axioms Call.dpRoute_of_entry
#guard_axioms seg_dpF_of_entry

end

end ProverX64V3Clmul.Ntt.Transform

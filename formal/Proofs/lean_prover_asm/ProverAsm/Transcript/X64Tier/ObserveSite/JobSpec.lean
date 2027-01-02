module

public import ProverAsm.Contract.Bus.AddScalarSite
public import ProverAsm.Transcript.X64Tier.ObserveSite.JobWalks
public import ProverAsm.Transcript.X64Tier.ObserveSite.Calls

/-!
# `add_scalar` inlined into `leaf::prove_balance` meets its contract: a job's value

`observe_step`: from 5274 the walk `wO` ends at the call of `FiatShamirState::observe`, whose contract returns at 5277
(`Mid`). `send_step`: the walk `wS` spills the scalar and calls `ProverState::send`, which appends it, up to 5284.

**`site_spec`**: the fragment meets `JobPre` to `SitePost`, with the value still at `1248(%rsp)`, or stops in the
allocator, given `ObserveSpec` and `SendSpec`; **`site_spec_placed`**: with the code of `observe`, `duplex`, `send`,
`do_reserve_and_handle` and `finish_grow` placed, under the contracts of `malloc` and `realloc`.
-/

namespace ProverAsm.Transcript.X64Tier.ObserveSite.Job

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg NativeRustcX64.Hasher
open ProverAsm.Runtime ProverAsm.Contract.AddScalarSite ProverAsm.Contract.Bus.AddScalarSite
open ProverAsm.Contract.Bus.BalanceCallees
open ProverAsm.Statement.Commit.X64 (frameAt)
open ProverAsm.Statement.Transcript ProverAsm.Statement.TranscriptTier
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open ProverX64V3Clmul.Bus.LeafProveBalance (code)

public section

theorem site_ok : jobSite.Ok := ⟨by decide, by decide, by decide, by decide, by decide⟩

theorem site_limS : LimOk jobSite limS := by
  unfold LimOk
  decide

theorem site_limO : LimOk jobSite limO := by
  unfold LimOk
  decide

section
variable [Kraken.Labels]

/-- The state between the two calls. -/
structure Mid (S : Nat) (sponge : Sponge) (x : E) (ps : BitVec 64) (m d : MachineData) : Prop where
  df : d.df = false
  regs : ∀ r ∈ jobSite.keep, reg d r = reg m r
  rsp : rspOf d = rspOf m
  value : BytesAt d.dmem (frameAt m 1248) x.toBytes
  fs : FsAt d.dmem ps (observed sponge x)
  kept : Kept m.dmem d.dmem
  same : SameOutside m.dmem d.dmem (Wr jobSite S ps m)

end

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ : RtState} {sponge : Sponge} {proof : List UInt8}
  {openings : List (List UInt8)} {h : PsHeap} {x : E} {ps : BitVec 64} {m : MachineData}

/-- The registers of the cuts in a state that keeps those of the start. -/
theorem regs_of {env : Env} (hb0 : env.base 0 = Fragment.fragBase m)
    (hv : ∀ j, (Sym.var j).eval env = ghosts m x ps j) {d : MachineData}
    (hr : ∀ r ∈ jobSite.keep, reg d r = reg m r) (hrsp : rspOf d = rspOf m) :
    ∀ q ∈ keptS, d.regs.get64 q.1 = q.2.eval env := by
  intro q hq
  simp only [keptS, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · show rspOf d = env.base 0 + BitVec.ofInt 64 8
    rw [hb0, hrsp]
    exact (BitVec.sub_add_cancel _ _).symm
  · exact (hr .rbp (by simp [jobSite])).trans (hv 20).symm
  · exact (hr .rbx (by simp [jobSite])).trans (hv 21).symm
  · exact (hr .r12 (by simp [jobSite])).trans (hv 22).symm
  · exact (hr .r13 (by simp [jobSite])).trans (hv 26).symm
  · exact (hr .r14 (by simp [jobSite])).trans (hv 27).symm
  · exact (hr .r15 (by simp [jobSite])).trans (hv 28).symm

/-- The words of the cuts in a state that keeps the `ProverState`'s address and has the value at `1248(%rsp)`. -/
theorem words_of (h1 : JobPre rt S σ sponge proof openings h x ps m) {env : Env}
    (hb0 : env.base 0 = Fragment.fragBase m) (hv : ∀ j, (Sym.var j).eval env = ghosts m x ps j) {d : MachineData}
    (hs : SameOutside m.dmem d.dmem (Wr jobSite S ps m)) (hx : BytesAt d.dmem (frameAt m 1248) x.toBytes) :
    ∀ w ∈ wordsS, ∀ i < w.n, d.dmem.get? (env.base w.r + BitVec.ofNat 64 (w.off + i)) =
      some (Sym.byteOf (w.v.eval env) i) := by
  have hxw : ∀ t < 3, ∀ i < 8, d.dmem.get? (Fragment.fragBase m + BitVec.ofNat 64 (1256 + (8 * t + i))) =
      some (Sym.byteOf (limbX x t) i) := fun t ht i hi => by
    have hlen : 8 * t + i < x.toBytes.length := by
      rw [NativeProver.Transcript.length_toBytes]
      show 8 * t + i < 24
      omega
    have h2 := hx (8 * t + i) hlen
    rw [Init.frame_add] at h2
    rw [Init.frag_at m (by omega), show 1256 + (8 * t + i) - 8 = 1248 + (8 * t + i) by omega, h2,
      ← limbX_byte x t ht i hi, List.getElem?_eq_getElem hlen]
  intro w hw i hi
  simp only [wordsS, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl
  · have hi : i < 8 := hi
    show d.dmem.get? (env.base 0 + BitVec.ofNat 64 (1256 + i)) = _
    rw [hb0, hv 23, show 1256 + i = 1256 + (8 * 0 + i) by omega]
    exact hxw 0 (by decide) i hi
  · have hi : i < 8 := hi
    show d.dmem.get? (env.base 0 + BitVec.ofNat 64 (1264 + i)) = _
    rw [hb0, hv 24, show 1264 + i = 1256 + (8 * 1 + i) by omega]
    exact hxw 1 (by decide) i hi
  · have hi : i < 8 := hi
    show d.dmem.get? (env.base 0 + BitVec.ofNat 64 (1272 + i)) = _
    rw [hb0, hv 25, show 1272 + i = 1256 + (8 * 2 + i) by omega]
    exact hxw 2 (by decide) i hi
  · refine Eq.trans ?_ ((h1.argPs_byte site_ok hs hi).trans (congrArg (fun a => some (Sym.byteOf a i)) (hv 19).symm))
    exact congrArg (fun a => d.dmem.get? (a + BitVec.ofNat 64 (2528 + i))) hb0

/-- The registers kept after a walk that leaves them as the cuts have them. -/
theorem kept_of {env : Env}
    (hv : ∀ j, (Sym.var j).eval env = ghosts m x ps j) {d : MachineData}
    (hr : ∀ q ∈ keptS.tail, d.regs.get64 q.1 = q.2.eval env) : ∀ r ∈ jobSite.keep, reg d r = reg m r := by
  intro r hm
  simp only [jobSite, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
  · exact (hr (.rbp, .var 20) (by simp [keptS])).trans (hv 20)
  · exact (hr (.rbx, .var 21) (by simp [keptS])).trans (hv 21)
  · exact (hr (.r12, .var 22) (by simp [keptS])).trans (hv 22)
  · exact (hr (.r13, .var 26) (by simp [keptS])).trans (hv 26)
  · exact (hr (.r14, .var 27) (by simp [keptS])).trans (hv 27)
  · exact (hr (.r15, .var 28) (by simp [keptS])).trans (hv 28)

/-- A walk keeps the value at `1248(%rsp)`: it writes below it. -/
theorem value_walk (h1 : JobPre rt S σ sponge proof openings h x ps m) {env : Env} {n : Nat}
    (h0 : env.regions[0]? = some (Fragment.fragBase m, n)) (h8 : 8 ≤ (rspOf m).toNat) {lim : List (Nat × Nat × Nat)}
    (hl : ∀ q ∈ lim, q.1 = 0 ∧ q.2.2 ≤ 304) {d d' : DataMem} (hx : BytesAt d (frameAt m 1248) x.toBytes)
    (hs : SameOutside d d' (InLim env lim)) : BytesAt d' (frameAt m 1248) x.toBytes := by
  refine BytesAt.keep hx hs fun i hi ha => ?_
  have hi' : i < 24 := by rwa [NativeProver.Transcript.length_toBytes] at hi
  have hF : jobSite.frame = 2528 := rfl
  have hN := h1.slotN (o := 1248 + i) (by omega)
  obtain ⟨q, hq, b, sz, hb, h3, h4⟩ := ha
  obtain ⟨hq0, hq1⟩ := hl q hq
  rw [hq0, h0, Option.some.injEq, Prod.mk.injEq] at hb
  obtain ⟨rfl, -⟩ := hb
  rw [Init.frame_add, Fragment.fragBase_toNat h8, hN] at h4
  omega

/-- **`observe` at its call.** -/
theorem observe_step (hp : Placed code k) (hO : ObserveSpec) (hSo : observeStack + 16 ≤ S)
    (h1 : JobPre rt S σ sponge proof openings h x ps m) :
    Eventually (step1 Host.exe) (fun st ↦ st.pc = Host.addrOf (k + 5277) ∧ Mid S sponge x ps m st.data)
      ⟨m, Host.addrOf (k + 5274)⟩ := by
  have hOS : observeStack = 344 := rfl
  obtain ⟨n1, n2, n3⟩ := h1.nums
  obtain ⟨g, hge⟩ : ∃ g, g = ghosts m x ps := ⟨_, rfl⟩
  have hreg : (cO.envAt k g m).regions = [(Fragment.fragBase m, 2536)] := by rw [hge]; rfl
  have hv : ∀ j, (Sym.var j).eval (cO.envAt k g m) = ghosts m x ps j := by rw [hge]; exact fun _ => rfl
  have h0 : (cO.envAt k g m).regions[0]? = some (Fragment.fragBase m, 2536) := by rw [hreg]; rfl
  have hb0 : (cO.envAt k g m).base 0 = Fragment.fragBase m := Env.base_eq h0
  have hwfE : (cO.envAt k g m).WFRo := h1.wf (by omega) hreg fun _ h2 => h2
  have hmatch : Match (cO.envAt k g m) cO.S m := by
    exact Cut2.match_of (regs_of hb0 hv (fun _ _ => rfl) rfl) (words_of h1 hb0 hv (fun _ _ => rfl) h1.xAt)
      (fun q hq => by simp [cO] at hq) (fun q hq => by simp [cO] at hq) (fun q hq => by simp [cO] at hq)
      (fun q hq => by simp [cO] at hq)
  refine walk_then hp wO hwfE ⟨rfl, trivial⟩ (st := ⟨m, Host.addrOf (k + 5274)⟩) rfl hmatch
    ⟨fun st1 ⟨hm, _, hpc1⟩ => ?_, trivial⟩
  obtain ⟨l1, l2, l3⟩ := wO_ok
  have hval := value_walk h1 h0 (by omega) (lim := limO) (by decide) h1.xAt (hm.sameOutside_within hwfE l1)
  have hs1 : SameOutside m.dmem st1.data.dmem (Wr jobSite S ps m) :=
    (hm.sameOutside_within hwfE l1).mono fun a ha =>
      .inr (lim_num site_limO h0 (by omega) (by omega) ha)
  have hcall : AtCall jobSite S 1248 sponge x ps m st1.data := by
    refine ⟨hm.df.trans h1.df, ?_, (hm.regs _ _ (l2 (.rdi, .var 19) (by simp [argsO]))).trans (hv 19),
      (hm.regs _ _ (l2 (.rsi, .ptr 0 1256) (by simp [argsO]))).trans ?_, hm.kept_ro hwfE, hs1,
      fs_walk h1.toSiteAt site_ok site_limO h0 (by omega) h1.psAt.1 (hm.sameOutside_within hwfE l1),
      hval⟩
    · refine (hm.regs _ _ (l2 (.rsp, .ptr 0 0) (by simp [argsO]))).trans ?_
      show (cO.envAt k g m).base 0 + BitVec.ofInt 64 0 = _
      rw [hb0]
      exact BitVec.add_zero _
    · show (cO.envAt k g m).base 0 + BitVec.ofInt 64 ((1256 : Nat) : Int) = _
      rw [hb0, BitVec.ofInt_natCast]
      exact Init.frag_at m (by decide)
  refine call_leaf hpc1 (hO sponge x) (observe_pre h1.toSiteAt site_ok hSo (by decide) hcall) fun st2 hpc2 hsp2 hq =>
    .done _ ⟨hpc2, ?_⟩
  have hb := observe_back h1.toSiteAt hSo hcall hsp2 hq
  have hF : jobSite.frame = 2528 := rfl
  refine ⟨hb.df, fun r hr => (hb.regs r (site_ok.keep r hr)).trans
      (kept_of hv (fun q hq => hm.regs _ _ (l3 q hq)) r hr), hb.rsp,
    fun i hi => ?_, hb.fs, hb.kept, hb.same⟩
  have hi' : i < 24 := by rwa [NativeProver.Transcript.length_toBytes] at hi
  have h2 := hval i hi
  rw [Init.frame_add] at h2 ⊢
  exact (hb.slots _ (by omega)).trans h2

/-- **The run comes to `send`'s call** with its precondition; a return as `SendPost` says is the fragment's exit. -/
theorem send_call (hp : Placed code k) (hS : 16 ≤ S)
    (h1 : JobPre rt S σ sponge proof openings h x ps m) {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + 5277)) (hd : Mid S sponge x ps m st.data) :
    Eventually (step1 Host.exe) (fun st1 ↦ st1.pc = Kraken.label! sendLabel ∧ retOf st1.data = Host.addrOf (k + 5284) ∧
      AtCall jobSite S jobSite.spill (observed sponge x) x ps m st1.data ∧ SendPre rt (S - 8) σ (observed sponge x) proof openings h x.toBytes st1.data ∧
      (∀ r ∈ jobSite.keep, reg st1.data r = reg m r) ∧ BytesAt st1.data.dmem (frameAt m 1248) x.toBytes) st := by
  obtain ⟨n1, n2, n3⟩ := h1.nums
  have hF : jobSite.frame = 2528 := rfl
  have hfb := Fragment.fragBase_toNat (m := m) (by omega)
  obtain ⟨g, hge⟩ : ∃ g, g = ghosts m x ps := ⟨_, rfl⟩
  have hreg : (cS.envAt k g st.data).regions = [(Fragment.fragBase m, 2536)] := by rw [hge]; rfl
  have hv : ∀ j, (Sym.var j).eval (cS.envAt k g st.data) = ghosts m x ps j := by rw [hge]; exact fun _ => rfl
  have h0 : (cS.envAt k g st.data).regions[0]? = some (Fragment.fragBase m, 2536) := by rw [hreg]; rfl
  have hb0 : (cS.envAt k g st.data).base 0 = Fragment.fragBase m := Env.base_eq h0
  have hvw : ∀ t < 3, (Sym.var (23 + t)).eval (cS.envAt k g st.data) = limbX x t := fun t ht =>
    (hv (23 + t)).trans (by interval_cases t <;> rfl)
  have hwfE : (cS.envAt k g st.data).WFRo := h1.wf (by omega) hreg hd.kept
  have hmatch : Match (cS.envAt k g st.data) cS.S st.data := by
    refine Cut2.match_of (regs_of hb0 hv hd.regs hd.rsp) (words_of h1 hb0 hv hd.same hd.value)
      (fun q hq => by simp [cS] at hq) (fun q hq => by simp [cS] at hq) (fun q hq => by simp [cS] at hq)
      fun p hq => ?_
    simp only [cS, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact align_slot (o := 1248) h1.align (by omega) hb0 (by decide)
    · exact align_slot (o := 272) h1.align (by omega) hb0 (by decide)
  refine walk_then hp wS hwfE ⟨rfl, trivial⟩ hpc hmatch ⟨fun st1 ⟨hm, _, hpc1⟩ => ?_, trivial⟩
  obtain ⟨l1, l2, l3, l5⟩ := wS_ok
  have hwalk := hm.sameOutside_within hwfE l1
  have hs1 : SameOutside m.dmem st1.data.dmem (Wr jobSite S ps m) :=
    (hd.same.trans hwalk).mono fun a ha => ha.elim id fun ha =>
      .inr (lim_num site_limS h0 (by omega) (by omega) ha)
  have hcall : AtCall jobSite S jobSite.spill (observed sponge x) x ps m st1.data := by
    refine ⟨hm.df.trans hd.df, ?_, (hm.regs _ _ (l2 (.rdi, .var 19) (by simp [argsS]))).trans (hv 19),
      (hm.regs _ _ (l2 (.rsi, .ptr 0 280) (by simp [argsS]))).trans ?_,
      fun p h2 => hm.kept_ro hwfE p (hd.kept p h2), hs1,
      fs_walk h1.toSiteAt site_ok site_limS h0 (by omega) hd.fs hwalk,
      spilled (limbX_byte x) (spill (o := 272) h0 hm (q := fun t => .var (23 + t)) hvw (by decide) l5)⟩
    · refine (hm.regs _ _ (l2 (.rsp, .ptr 0 0) (by simp [argsS]))).trans ?_
      show (cS.envAt k g st.data).base 0 + BitVec.ofInt 64 0 = _
      rw [hb0]
      exact BitVec.add_zero _
    · show (cS.envAt k g st.data).base 0 + BitVec.ofInt 64 ((280 : Nat) : Int) = _
      rw [hb0, BitVec.ofInt_natCast]
      exact Init.frag_at m (by decide)
  exact .done _ ⟨hpc1.1, hpc1.2, hcall, send_pre h1.toSiteAt site_ok hS hcall, kept_of hv fun q hq => hm.regs _ _ (l3 q hq),
    value_walk h1 h0 (by omega) (lim := limS) (by decide) hd.value hwalk⟩

/-- **`send` at its call.** -/
theorem send_step (hp : Placed code k) (hSe : SendSpec rt (S - 8)) (hS : 16 ≤ S)
    (h1 : JobPre rt S σ sponge proof openings h x ps m) {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + 5277)) (hd : Mid S sponge x ps m st.data) :
    Eventually (step1 Host.exe) (fun st ↦ (st.pc = Host.addrOf (k + 5284) ∧
      (∃ σ' pv, SitePost jobSite rt S σ sponge proof openings h x ps m st.data σ' pv) ∧
      BytesAt st.data.dmem (frameAt m 1248) x.toBytes) ∨ AtStop st) st := by
  have hF : jobSite.frame = 2528 := rfl
  refine (send_call hp hS h1 hpc hd).bind fun st1 ⟨hl, hret, hcall, hpre, hr, hval⟩ => ?_
  have hst : st1 = ⟨st1.data, Kraken.label! sendLabel⟩ := by rw [← hl]
  have hrun := hSe σ (observed sponge x) proof openings h x.toBytes st1.data hpre
  rw [← hst] at hrun
  refine hrun.mono fun st2 h2 => h2.imp (fun ⟨hpc2, hsp2, hq⟩ => ⟨hpc2.trans hret, ?_⟩) id
  obtain ⟨σ', pv, hpost, -, hsl⟩ := send_post h1.toSiteAt site_ok hS hcall hr hsp2 hq
  refine ⟨⟨σ', pv, hpost⟩, fun i hi => ?_⟩
  have hi' : i < 24 := by rwa [NativeProver.Transcript.length_toBytes] at hi
  have h2 := hval i hi
  rw [Init.frame_add] at h2 ⊢
  exact (hsl _ (by omega)).trans h2

/-- **The inlined `add_scalar` of a job's value**: the scalar observed and appended, still at `1248(%rsp)`, or a stop in
the allocator, given `observe`'s and `send`'s contracts. -/
theorem site_spec (hp : Placed code k) (hO : ObserveSpec) (hSe : SendSpec rt (S - 8)) (hSo : observeStack + 16 ≤ S)
    (h1 : JobPre rt S σ sponge proof openings h x ps m) :
    Eventually (step1 Host.exe) (fun st ↦ (st.pc = Host.addrOf (k + 5284) ∧
      (∃ σ' pv, SitePost jobSite rt S σ sponge proof openings h x ps m st.data σ' pv) ∧
      BytesAt st.data.dmem (frameAt m 1248) x.toBytes) ∨ AtStop st)
      ⟨m, Host.addrOf (k + 5274)⟩ :=
  (observe_step hp hO hSo h1).bind fun _ h2 => send_step hp hSe (by omega) h1 h2.1 h2.2

/-- **The same with the callees placed**: only `malloc`'s and `realloc`'s contracts are left. -/
theorem site_spec_placed (hp : Placed code k) {ko kd ks kr kf Sr : Nat}
    (hpo : Placed ProverX64V3Clmul.Transcript.FiatShamirStateObserve.code ko)
    (hpd : Placed ProverX64V3Clmul.Transcript.FiatShamirStateDuplex.code kd)
    (hps : Placed ProverX64V3Clmul.Transcript.ProverStateSend.code ks)
    (hpr : Placed ProverX64V3Clmul.Runtime.ReserveFiatShamir.code kr)
    (hpf : Placed ProverX64V3Clmul.Runtime.FinishGrowFiatShamir.code kf) (hmal : MallocSpec rt Sr)
    (hre : ReallocSpec rt Sr) (hSo : observeStack + 16 ≤ S) (hSr : Sr + 136 ≤ S)
    (h1 : JobPre rt S σ sponge proof openings h x ps m) :
    Eventually (step1 Host.exe) (fun st ↦ (st.pc = Host.addrOf (k + 5284) ∧
      (∃ σ' pv, SitePost jobSite rt S σ sponge proof openings h x ps m st.data σ' pv) ∧
      BytesAt st.data.dmem (frameAt m 1248) x.toBytes) ∨ AtStop st)
      ⟨m, Host.addrOf (k + 5274)⟩ :=
  site_spec hp (Callees.observe_spec_placed hpo hpd) (send_spec_placed hps hpr hpf hmal hre hSr) hSo h1

#guard_axioms site_spec
#guard_axioms site_spec_placed

end

end

end ProverAsm.Transcript.X64Tier.ObserveSite.Job

module

public import ProverAsm.Contract.Whir.AddScalarSite
public import ProverAsm.Transcript.X64Tier.ObserveSite.WhirWalks
public import ProverAsm.Transcript.X64Tier.ObserveSite.Calls
public import ProverAsm.Bus.X64.BalanceCallees.Send
public import ProverAsm.Runtime.X64.ReserveStop.Caller
public import ProverAsm.Runtime.X64.ReserveStop.SendCaller
public import ProverAsm.Runtime.X64.ReserveStop.Handoff

/-!
# `add_scalar` inlined into `whir::recursive_prover_with_prepared_basis` meets its contract

`observe_step`: from 3193 the walk `wO` spills the scalar and calls `FiatShamirState::observe`, whose contract returns
at 3201 (`Mid`). `send_step`: the walk `wS` spills it again and calls `ProverState::send`, which appends it, up to 3208.

**`site_spec`**: the fragment meets `SitePre` to `SitePost`, with the scalar's second word in its slot, or stops in the
allocator, given `ObserveSpec` and `SendSpec`; **`site_spec_placed`**: with the code of `observe`, `duplex`, `send`,
`do_reserve_and_handle` and `finish_grow` placed, under the contracts of `malloc` and `realloc`.
-/

namespace ProverAsm.Transcript.X64Tier.ObserveSite.Whir

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg NativeRustcX64.Hasher
open ProverAsm.Runtime ProverAsm.Contract.AddScalarSite ProverAsm.Contract.Whir.AddScalarSite
open ProverAsm.Contract.Bus.BalanceCallees
open ProverAsm.Statement.Commit.X64 (frameAt)
open ProverAsm.Statement.Transcript ProverAsm.Statement.TranscriptTier
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open ProverX64V3Clmul.Whir.WhirRecursiveProverWithPreparedBasis (code)
open ProverAsm.Runtime.X64.ReserveStop

public section

theorem whir_ok : whirSite.Ok := ⟨by decide, by decide, by decide, by decide, by decide⟩

theorem whir_limS : LimOk whirSite limS := by
  unfold LimOk
  decide

theorem whir_limO : LimOk whirSite limO := by
  unfold LimOk
  decide

section
variable [Kraken.Labels]

/-- The state between the two calls. -/
structure Mid (S : Nat) (sponge : Sponge) (x : E) (ps : BitVec 64) (m d : MachineData) : Prop where
  df : d.df = false
  regs : ∀ r ∈ whirSite.keep, reg d r = reg m r
  rsp : rspOf d = rspOf m
  second : ∀ i < 8, d.dmem.get? (frameAt m (1944 + i)) = some (Sym.byteOf (limbX x 1) i)
  fs : FsAt d.dmem ps (observed sponge x)
  kept : Kept m.dmem d.dmem
  same : SameOutside m.dmem d.dmem (Wr whirSite S ps m)

end

section
variable [Host]

open ProverAsm.Runtime.X64.ReserveStop
open ProverAsm.Statement.RawVec (ReservePreFor)

/-- A reserve entry whose block arm ends in `K` ends in `K'` when every state of `K` goes on to `K'`. -/
theorem ReserveAtK.bindK {kr kf ra : Nat} {K K' : MachineState → Prop} {s : MachineState}
    (hK : ∀ r, K r → Eventually (step1 Host.exe) K' r) (hs : ReserveAtK kr kf ra K s) :
    ReserveAtK kr kf ra K' s := by
  obtain ⟨h1, h2, h3, h, hr, hc⟩ := hs
  exact ⟨h1, h2, h3, h, hr, ReserveCases.bind hK hc⟩

/-- **`send`'s contract with its stops told apart**, as `CalleeStop`, from `send_stop`: the return as `SendSpec` says,
or the reserve's entry (return address `ks + 28`, the header at RDI from `ReservePreFor`) with the arms of
`reserve_stop`, the block arm ending in the return. -/
theorem calleeStop_send {ks kr kf Sa Sr : Nat} (hp : Placed ProverX64V3Clmul.Transcript.ProverStateSend.code ks)
    (hpr : Placed ProverX64V3Clmul.Runtime.ReserveFiatShamir.code kr)
    (hpf : Placed ProverX64V3Clmul.Runtime.FinishGrowFiatShamir.code kf) (rt : Runtime) (S : Nat)
    (hmal : MallocSpec rt Sa) (hre : ReallocSpec rt Sa) (hSa : Sa + 80 ≤ Sr) (hSr : Sr + 48 ≤ S)
    (σ : RtState) (sponge : Sponge) (proof : List UInt8) (openings : List (List UInt8)) (h : PsHeap)
    (bs : List UInt8) :
    CalleeStop (SendPre rt S σ sponge proof openings h bs) (SendPost rt S σ sponge proof openings h bs) kr kf (ks + 28)
      (fun _ => False) (Kraken.Labels.label! sendLabel) := by
  intro m hP
  rw [show Kraken.Labels.label! sendLabel = Host.addrOf ks from hp.label (j := 0) rfl]
  refine (ProverAsm.Bus.X64.BalanceCallees.Send.send_stop hp hpr hpf hmal hre hSa hSr σ sponge proof openings h bs m
    hP).mono fun s hs => hs.elim Or.inl fun hs => Or.inr (Or.inl ?_)
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hs
  exact ⟨h1, h2, BitVec.eq_of_toNat_eq (by simpa using h3), _, h5.2.2.1, h6⟩

/-- The state at 3208: the scalar observed and appended, its second word in its slot. -/
@[expose] def AfterSend (k : Nat) (rt : Runtime) (S : Nat) (σ : RtState) (sponge : Sponge) (proof : List UInt8)
    (openings : List (List UInt8)) (h : PsHeap) (x : E) (ps : BitVec 64) (m : MachineData)
    (st : MachineState) : Prop :=
  st.pc = Host.addrOf (k + 3208) ∧
    (∃ σ' pv, SitePost whirSite rt S σ sponge proof openings h x ps m st.data σ' pv) ∧
    ∀ i < 8, st.data.dmem.get? (frameAt m (1944 + i)) = some (Sym.byteOf (limbX x 1) i)

/-- **A call leaf whose callee may stop**, the stop a function of the call's state: its contract takes the machine
to the directive after the call with RSP 8 above, or to `Stp m`; `cont` from the return, `hstop` from a stop. -/
theorem call_leafW {env : Env} {k : Nat} {l : Label} {i : Nat} {st : MachineState} {P : MachineData → Prop}
    {Q : MachineData → MachineData → Prop} {R : MachineState → Prop} {Stp : MachineData → MachineState → Prop}
    (hpc : Stop.Ok env k st (.call l i))
    (hspec : ∀ m, P m → Eventually (step1 Host.exe) (fun st' ↦
      (st'.pc = retOf m ∧ rspOf st'.data = rspOf m + 8#64 ∧ Q m st'.data) ∨ Stp m st')
      ⟨m, Kraken.Labels.label! l⟩)
    (hP : P st.data)
    (cont : ∀ st', st'.pc = Host.addrOf (k + i) → rspOf st'.data = rspOf st.data + 8#64 →
      Q st.data st'.data → Eventually (step1 Host.exe) R st')
    (hstop : ∀ st', Stp st.data st' → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  obtain ⟨m, pc⟩ := st
  have h1 : pc = Kraken.Labels.label! l := hpc.1
  subst h1
  exact Eventually.bind (hspec m hP) fun st' h =>
    h.elim (fun h => cont st' (h.1.trans hpc.2) h.2.1 h.2.2) (hstop st')

end


section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ : RtState} {sponge : Sponge} {proof : List UInt8}
  {openings : List (List UInt8)} {h : PsHeap} {x : E} {ps : BitVec 64} {m : MachineData}

/-- The registers of the cuts in a state that keeps those of the start. -/
theorem regs_of (h1 : SitePre rt S σ sponge proof openings h x ps m) {env : Env}
    (hb0 : env.base 0 = Fragment.fragBase m) (hv : ∀ j, (Sym.var j).eval env = ghosts m x ps j) {d : MachineData}
    (hr : ∀ r ∈ whirSite.keep, reg d r = reg m r) (hrsp : rspOf d = rspOf m) :
    ∀ q ∈ keptS, d.regs.get64 q.1 = q.2.eval env := by
  intro q hq
  simp only [keptS, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · show rspOf d = env.base 0 + BitVec.ofInt 64 8
    rw [hb0, hrsp]
    exact (BitVec.sub_add_cancel _ _).symm
  · exact (hr .rbp (by simp [whirSite])).trans (hv 20).symm
  · exact (hr .rbx (by simp [whirSite])).trans (hv 21).symm
  · exact (hr .r12 (by simp [whirSite])).trans (hv 22).symm
  · exact (hr .r13 (by simp [whirSite])).trans (h1.word2.trans (hv 25).symm)
  · exact (hr .r14 (by simp [whirSite])).trans (h1.word0.trans (hv 23).symm)
  · refine (hr .r15 (by simp [whirSite])).trans (h1.slot.trans ?_)
    show _ = env.base 0 + BitVec.ofInt 64 ((3144 : Nat) : Int)
    rw [hb0, BitVec.ofInt_natCast]
    exact (Init.frag_at m (show 8 ≤ 3144 by decide)).symm

/-- The registers kept after a walk that leaves them as the cuts have them. -/
theorem kept_of (h1 : SitePre rt S σ sponge proof openings h x ps m) {env : Env}
    (hb0 : env.base 0 = Fragment.fragBase m) (hv : ∀ j, (Sym.var j).eval env = ghosts m x ps j) {d : MachineData}
    (hr : ∀ q ∈ keptS.tail, d.regs.get64 q.1 = q.2.eval env) : ∀ r ∈ whirSite.keep, reg d r = reg m r := by
  intro r hm
  simp only [whirSite, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
  · exact (hr (.rbp, .var 20) (by simp [keptS])).trans (hv 20)
  · exact (hr (.rbx, .var 21) (by simp [keptS])).trans (hv 21)
  · exact (hr (.r12, .var 22) (by simp [keptS])).trans (hv 22)
  · exact (hr (.r13, .var 25) (by simp [keptS])).trans ((hv 25).trans h1.word2.symm)
  · exact (hr (.r14, .var 23) (by simp [keptS])).trans ((hv 23).trans h1.word0.symm)
  · refine (hr (.r15, .ptr 0 3144) (by simp [keptS])).trans (Eq.trans ?_ h1.slot.symm)
    show env.base 0 + BitVec.ofInt 64 ((3144 : Nat) : Int) = _
    rw [hb0, BitVec.ofInt_natCast]
    exact Init.frag_at m (by decide)

/-- **`observe` at its call.** -/
theorem observe_step (hp : Placed code k) (hO : ObserveSpec) (hSo : observeStack + 16 ≤ S)
    (h1 : SitePre rt S σ sponge proof openings h x ps m) :
    Eventually (step1 Host.exe) (fun st ↦ st.pc = Host.addrOf (k + 3201) ∧ Mid S sponge x ps m st.data)
      ⟨m, Host.addrOf (k + 3193)⟩ := by
  have hOS : observeStack = 344 := rfl
  obtain ⟨n1, n2, n3⟩ := h1.nums
  obtain ⟨g, hge⟩ : ∃ g, g = ghosts m x ps := ⟨_, rfl⟩
  have hreg : (cO.envAt k g m).regions = [(Fragment.fragBase m, 7840)] := by rw [hge]; rfl
  have hv : ∀ j, (Sym.var j).eval (cO.envAt k g m) = ghosts m x ps j := by rw [hge]; exact fun _ => rfl
  have h0 : (cO.envAt k g m).regions[0]? = some (Fragment.fragBase m, 7840) := by rw [hreg]; rfl
  have hb0 : (cO.envAt k g m).base 0 = Fragment.fragBase m := Env.base_eq h0
  have hvw : ∀ t < 3, (Sym.var (23 + t)).eval (cO.envAt k g m) = limbX x t := fun t ht =>
    (hv (23 + t)).trans (by interval_cases t <;> rfl)
  have hwfE : (cO.envAt k g m).WFRo := h1.wf (by omega) hreg fun _ h2 => h2
  have hmatch : Match (cO.envAt k g m) cO.S m := by
    refine Cut2.match_of (fun q hq => ?_) (fun w hw' i hi => ?_) (fun q hq => by simp [cO] at hq)
      (fun q hq => by simp [cO] at hq) (fun q hq => by simp [cO] at hq) (fun q hq => by simp [cO] at hq)
    · rcases List.mem_append.mp hq with hq | hq
      · exact regs_of h1 hb0 hv (fun _ _ => rfl) rfl q hq
      · obtain rfl := List.mem_singleton.mp hq
        exact h1.word1.trans (hv 24).symm
    · simp only [cO, List.mem_cons, List.not_mem_nil, or_false] at hw'
      subst hw'
      refine Eq.trans ?_ ((slot_byte h1.argPs hi).trans (congrArg (fun a => some (Sym.byteOf a i)) (hv 19).symm))
      exact congrArg (fun a => m.dmem.get? (a + BitVec.ofNat 64 (7832 + i))) hb0
  refine walk_then hp wO hwfE ⟨rfl, trivial⟩ (st := ⟨m, Host.addrOf (k + 3193)⟩) rfl hmatch
    ⟨fun st1 ⟨hm, _, hpc1⟩ => ?_, trivial⟩
  obtain ⟨l1, l2, l3, l4, l5⟩ := wO_ok
  have hs1 : SameOutside m.dmem st1.data.dmem (Wr whirSite S ps m) :=
    (hm.sameOutside_within hwfE l1).mono fun a ha =>
      .inr (lim_num whir_limO h0 (by omega) (by omega) ha)
  have hcall : AtCall whirSite S 3136 sponge x ps m st1.data := by
    refine ⟨hm.df.trans h1.df, ?_, (hm.regs _ _ (l2 (.rdi, .var 19) (by simp [argsS]))).trans (hv 19),
      (hm.regs _ _ (l2 (.rsi, .ptr 0 3144) (by simp [argsS]))).trans ?_, hm.kept_ro hwfE, hs1,
      fs_walk h1.toSiteAt whir_ok whir_limO h0 (by omega) h1.psAt.1 (hm.sameOutside_within hwfE l1),
      spilled (limbX_byte x) (spill (o := 3136) h0 hm (q := fun t => .var (23 + t)) hvw (by decide) l4)⟩
    · refine (hm.regs _ _ (l2 (.rsp, .ptr 0 0) (by simp [argsS]))).trans ?_
      show (cO.envAt k g m).base 0 + BitVec.ofInt 64 0 = _
      rw [hb0]
      exact BitVec.add_zero _
    · show (cO.envAt k g m).base 0 + BitVec.ofInt 64 ((3144 : Nat) : Int) = _
      rw [hb0, BitVec.ofInt_natCast]
      exact Init.frag_at m (by decide)
  have hsec : ∀ i < 8, st1.data.dmem.get? (frameAt m (1944 + i)) = some (Sym.byteOf (limbX x 1) i) := fun i hi => by
    have h2 := hm.bytesAt_write h0 (o := 1952) (n := 8) (by decide) l5 i (by simpa using hi)
    rw [addr_add, Init.frag_at m (by omega), show 1952 + i - 8 = 1944 + i by omega] at h2
    rw [h2, ← hvw 1 (by decide)]
    simp
  refine call_leaf hpc1 (hO sponge x) (observe_pre h1.toSiteAt whir_ok hSo (by decide) hcall) fun st2 hpc2 hsp2 hq =>
    .done _ ⟨hpc2, ?_⟩
  have hb := observe_back h1.toSiteAt hSo hcall hsp2 hq
  have hF : whirSite.frame = 7832 := rfl
  exact ⟨hb.df, fun r hr => (hb.regs r (whir_ok.keep r hr)).trans
      (kept_of h1 hb0 hv (fun q hq => hm.regs _ _ (l3 q hq)) r hr), hb.rsp,
    fun i hi => (hb.slots _ (by omega)).trans (hsec i hi), hb.fs, hb.kept, hb.same⟩

/-- **`send` at its call.** -/
theorem send_step {ks kr kf : Nat} (hp : Placed code k)
    (hSe : ∀ σ sponge proof openings h bs, CalleeStop (SendPre rt (S - 8) σ sponge proof openings h bs)
      (SendPost rt (S - 8) σ sponge proof openings h bs) kr kf (ks + 28) (fun _ => False)
      (Kraken.Labels.label! sendLabel))
    (hS : 16 ≤ S)
    (h1 : SitePre rt S σ sponge proof openings h x ps m) {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + 3201)) (hd : Mid S sponge x ps m st.data) :
    Eventually (step1 Host.exe) (fun st ↦ AfterSend k rt S σ sponge proof openings h x ps m st ∨
      ReserveAtK kr kf (ks + 28) (AfterSend k rt S σ sponge proof openings h x ps m) st) st := by
  obtain ⟨n1, n2, n3⟩ := h1.nums
  have hF : whirSite.frame = 7832 := rfl
  have hfb := Fragment.fragBase_toNat (m := m) (by omega)
  obtain ⟨g, hge⟩ : ∃ g, g = ghosts m x ps := ⟨_, rfl⟩
  have hreg : (cS.envAt k g st.data).regions = [(Fragment.fragBase m, 7840)] := by rw [hge]; rfl
  have hv : ∀ j, (Sym.var j).eval (cS.envAt k g st.data) = ghosts m x ps j := by rw [hge]; exact fun _ => rfl
  have h0 : (cS.envAt k g st.data).regions[0]? = some (Fragment.fragBase m, 7840) := by rw [hreg]; rfl
  have hb0 : (cS.envAt k g st.data).base 0 = Fragment.fragBase m := Env.base_eq h0
  have hvw : ∀ t < 3, (Sym.var (23 + t)).eval (cS.envAt k g st.data) = limbX x t := fun t ht =>
    (hv (23 + t)).trans (by interval_cases t <;> rfl)
  have hwfE : (cS.envAt k g st.data).WFRo := h1.wf (by omega) hreg hd.kept
  have hmatch : Match (cS.envAt k g st.data) cS.S st.data := by
    refine Cut2.match_of (regs_of h1 hb0 hv hd.regs hd.rsp) (fun w hw' i hi => ?_)
      (fun q hq => by simp [cS] at hq) (fun q hq => by simp [cS] at hq) (fun q hq => by simp [cS] at hq)
      (fun q hq => by simp [cS] at hq)
    simp only [cS, List.mem_cons, List.not_mem_nil, or_false] at hw'
    rcases hw' with rfl | rfl
    · refine Eq.trans ?_ ((h1.argPs_byte whir_ok hd.same hi).trans
        (congrArg (fun a => some (Sym.byteOf a i)) (hv 19).symm))
      exact congrArg (fun a => st.data.dmem.get? (a + BitVec.ofNat 64 (7832 + i))) hb0
    · refine Eq.trans ?_ ((hd.second i hi).trans (congrArg (fun a => some (Sym.byteOf a i)) (hv 24).symm))
      show st.data.dmem.get? ((cS.envAt k g st.data).base 0 + BitVec.ofNat 64 (1952 + i)) = _
      have hi : i < 8 := hi
      rw [hb0, Init.frag_at m (by omega), show 1952 + i - 8 = 1944 + i by omega]
  refine walk_then hp wS hwfE ⟨rfl, trivial⟩ hpc hmatch ⟨fun st1 ⟨hm, _, hpc1⟩ => ?_, trivial⟩
  obtain ⟨l1, l2, l3, l5⟩ := wS_ok
  have hwalk := hm.sameOutside_within hwfE l1
  have hs1 : SameOutside m.dmem st1.data.dmem (Wr whirSite S ps m) :=
    (hd.same.trans hwalk).mono fun a ha => ha.elim id fun ha =>
      .inr (lim_num whir_limS h0 (by omega) (by omega) ha)
  have hcall : AtCall whirSite S whirSite.spill (observed sponge x) x ps m st1.data := by
    refine ⟨hm.df.trans hd.df, ?_, (hm.regs _ _ (l2 (.rdi, .var 19) (by simp [argsS]))).trans (hv 19),
      (hm.regs _ _ (l2 (.rsi, .ptr 0 3144) (by simp [argsS]))).trans ?_,
      fun p h2 => hm.kept_ro hwfE p (hd.kept p h2), hs1,
      fs_walk h1.toSiteAt whir_ok whir_limS h0 (by omega) hd.fs hwalk,
      spilled (limbX_byte x) (spill (o := 3136) h0 hm (q := fun t => .var (23 + t)) hvw (by decide) l5)⟩
    · refine (hm.regs _ _ (l2 (.rsp, .ptr 0 0) (by simp [argsS]))).trans ?_
      show (cS.envAt k g st.data).base 0 + BitVec.ofInt 64 0 = _
      rw [hb0]
      exact BitVec.add_zero _
    · show (cS.envAt k g st.data).base 0 + BitVec.ofInt 64 ((3144 : Nat) : Int) = _
      rw [hb0, BitVec.ofInt_natCast]
      exact Init.frag_at m (by decide)
  have hsec : ∀ i < 8, st1.data.dmem.get? (frameAt m (1944 + i)) = some (Sym.byteOf (limbX x 1) i) := fun i hi => by
    refine (hwalk _ fun ha => ?_).trans (hd.second i hi)
    have hN := h1.slotN (o := 1944 + i) (by omega)
    obtain ⟨q, hq, b, sz, hb, h3, h4⟩ := ha
    have hq0 : q.1 = 0 ∧ (q.2.2 ≤ 8 ∨ 3144 ≤ q.2.1) := by
      have : ∀ q ∈ limS, q.1 = 0 ∧ (q.2.2 ≤ 8 ∨ 3144 ≤ q.2.1) := by decide
      exact this q hq
    rw [hq0.1, h0, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, -⟩ := hb
    rw [hfb, hN] at h3 h4
    omega
  have kA : ∀ st2 : MachineState, st2.pc = Host.addrOf (k + 3208) → rspOf st2.data = rspOf st1.data + 8#64 →
      SendPost rt (S - 8) σ (observed sponge x) proof openings h x.toBytes st1.data st2.data →
      AfterSend k rt S σ sponge proof openings h x ps m st2 := by
    intro st2 hpc2 hsp2 hq
    obtain ⟨σ', pv, hpost, -, hsl⟩ := send_post h1.toSiteAt whir_ok hS hcall
      (kept_of h1 hb0 hv fun q hq => hm.regs _ _ (l3 q hq)) hsp2 hq
    exact ⟨hpc2, ⟨σ', pv, hpost⟩, fun i hi => (hsl _ (by omega)).trans (hsec i hi)⟩
  refine call_leafW (Stp := fun m' st' => ReserveAtK kr kf (ks + 28)
      (RetOf (SendPost rt (S - 8) σ (observed sponge x) proof openings h x.toBytes) m') st') hpc1
    (fun m' hm' => ?_) (send_pre h1.toSiteAt whir_ok hS hcall)
    (fun st2 hpc2 hsp2 hq => .done _ (.inl (kA st2 hpc2 hsp2 hq)))
    (fun st2 hs => .done _ (.inr (ReserveAtK.bindK
      (fun r hr => .done _ (kA r (hr.1.trans hpc1.2) hr.2.1 hr.2.2)) hs)))
  exact (hSe σ (observed sponge x) proof openings h x.toBytes m' hm').mono fun _ hh =>
    hh.elim Or.inl fun hh => hh.elim Or.inr False.elim

/-- **The inlined `add_scalar` of `recursive_prover_with_prepared_basis`**: the scalar observed and appended, its second
word at `1944(%rsp)`, or the run is at the entry of `send`'s reserve call with the arms of `reserve_stop`, the block arm
going on to the state at 3208. `send`'s contract is `send_stop`'s. -/
theorem site_spec {ks kr kf : Nat} (hp : Placed code k)
    (hO : ObserveSpec)
    (hSe : ∀ σ sponge proof openings h bs, CalleeStop (SendPre rt (S - 8) σ sponge proof openings h bs)
      (SendPost rt (S - 8) σ sponge proof openings h bs) kr kf (ks + 28) (fun _ => False)
      (Kraken.Labels.label! sendLabel))
    (hSo : observeStack + 16 ≤ S) (h1 : SitePre rt S σ sponge proof openings h x ps m) :
    Eventually (step1 Host.exe) (fun st ↦ AfterSend k rt S σ sponge proof openings h x ps m st ∨
      ReserveAtK kr kf (ks + 28) (AfterSend k rt S σ sponge proof openings h x ps m) st)
      ⟨m, Host.addrOf (k + 3193)⟩ :=
  (observe_step hp hO hSo h1).bind fun _ h2 => send_step hp hSe (by omega) h1 h2.1 h2.2


/-! ## The line's forms, the stops as `AtStop` -/

/-- **`send` at its call.** -/
theorem send_step_atStop (hp : Placed code k) (hSe : SendSpec rt (S - 8)) (hS : 16 ≤ S)
    (h1 : SitePre rt S σ sponge proof openings h x ps m) {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + 3201)) (hd : Mid S sponge x ps m st.data) :
    Eventually (step1 Host.exe) (fun st ↦ (st.pc = Host.addrOf (k + 3208) ∧
      (∃ σ' pv, SitePost whirSite rt S σ sponge proof openings h x ps m st.data σ' pv) ∧
      ∀ i < 8, st.data.dmem.get? (frameAt m (1944 + i)) = some (Sym.byteOf (limbX x 1) i)) ∨ AtStop st) st := by
  obtain ⟨n1, n2, n3⟩ := h1.nums
  have hF : whirSite.frame = 7832 := rfl
  have hfb := Fragment.fragBase_toNat (m := m) (by omega)
  obtain ⟨g, hge⟩ : ∃ g, g = ghosts m x ps := ⟨_, rfl⟩
  have hreg : (cS.envAt k g st.data).regions = [(Fragment.fragBase m, 7840)] := by rw [hge]; rfl
  have hv : ∀ j, (Sym.var j).eval (cS.envAt k g st.data) = ghosts m x ps j := by rw [hge]; exact fun _ => rfl
  have h0 : (cS.envAt k g st.data).regions[0]? = some (Fragment.fragBase m, 7840) := by rw [hreg]; rfl
  have hb0 : (cS.envAt k g st.data).base 0 = Fragment.fragBase m := Env.base_eq h0
  have hvw : ∀ t < 3, (Sym.var (23 + t)).eval (cS.envAt k g st.data) = limbX x t := fun t ht =>
    (hv (23 + t)).trans (by interval_cases t <;> rfl)
  have hwfE : (cS.envAt k g st.data).WFRo := h1.wf (by omega) hreg hd.kept
  have hmatch : Match (cS.envAt k g st.data) cS.S st.data := by
    refine Cut2.match_of (regs_of h1 hb0 hv hd.regs hd.rsp) (fun w hw' i hi => ?_)
      (fun q hq => by simp [cS] at hq) (fun q hq => by simp [cS] at hq) (fun q hq => by simp [cS] at hq)
      (fun q hq => by simp [cS] at hq)
    simp only [cS, List.mem_cons, List.not_mem_nil, or_false] at hw'
    rcases hw' with rfl | rfl
    · refine Eq.trans ?_ ((h1.argPs_byte whir_ok hd.same hi).trans
        (congrArg (fun a => some (Sym.byteOf a i)) (hv 19).symm))
      exact congrArg (fun a => st.data.dmem.get? (a + BitVec.ofNat 64 (7832 + i))) hb0
    · refine Eq.trans ?_ ((hd.second i hi).trans (congrArg (fun a => some (Sym.byteOf a i)) (hv 24).symm))
      show st.data.dmem.get? ((cS.envAt k g st.data).base 0 + BitVec.ofNat 64 (1952 + i)) = _
      have hi : i < 8 := hi
      rw [hb0, Init.frag_at m (by omega), show 1952 + i - 8 = 1944 + i by omega]
  refine walk_then hp wS hwfE ⟨rfl, trivial⟩ hpc hmatch ⟨fun st1 ⟨hm, _, hpc1⟩ => ?_, trivial⟩
  obtain ⟨l1, l2, l3, l5⟩ := wS_ok
  have hwalk := hm.sameOutside_within hwfE l1
  have hs1 : SameOutside m.dmem st1.data.dmem (Wr whirSite S ps m) :=
    (hd.same.trans hwalk).mono fun a ha => ha.elim id fun ha =>
      .inr (lim_num whir_limS h0 (by omega) (by omega) ha)
  have hcall : AtCall whirSite S whirSite.spill (observed sponge x) x ps m st1.data := by
    refine ⟨hm.df.trans hd.df, ?_, (hm.regs _ _ (l2 (.rdi, .var 19) (by simp [argsS]))).trans (hv 19),
      (hm.regs _ _ (l2 (.rsi, .ptr 0 3144) (by simp [argsS]))).trans ?_,
      fun p h2 => hm.kept_ro hwfE p (hd.kept p h2), hs1,
      fs_walk h1.toSiteAt whir_ok whir_limS h0 (by omega) hd.fs hwalk,
      spilled (limbX_byte x) (spill (o := 3136) h0 hm (q := fun t => .var (23 + t)) hvw (by decide) l5)⟩
    · refine (hm.regs _ _ (l2 (.rsp, .ptr 0 0) (by simp [argsS]))).trans ?_
      show (cS.envAt k g st.data).base 0 + BitVec.ofInt 64 0 = _
      rw [hb0]
      exact BitVec.add_zero _
    · show (cS.envAt k g st.data).base 0 + BitVec.ofInt 64 ((3144 : Nat) : Int) = _
      rw [hb0, BitVec.ofInt_natCast]
      exact Init.frag_at m (by decide)
  have hsec : ∀ i < 8, st1.data.dmem.get? (frameAt m (1944 + i)) = some (Sym.byteOf (limbX x 1) i) := fun i hi => by
    refine (hwalk _ fun ha => ?_).trans (hd.second i hi)
    have hN := h1.slotN (o := 1944 + i) (by omega)
    obtain ⟨q, hq, b, sz, hb, h3, h4⟩ := ha
    have hq0 : q.1 = 0 ∧ (q.2.2 ≤ 8 ∨ 3144 ≤ q.2.1) := by
      have : ∀ q ∈ limS, q.1 = 0 ∧ (q.2.2 ≤ 8 ∨ 3144 ≤ q.2.1) := by decide
      exact this q hq
    rw [hq0.1, h0, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, -⟩ := hb
    rw [hfb, hN] at h3 h4
    omega
  refine call_leafS hpc1 (hSe σ (observed sponge x) proof openings h x.toBytes)
    (send_pre h1.toSiteAt whir_ok hS hcall)
    (fun st2 hpc2 hsp2 hq => .done _ (.inl ⟨hpc2, ?_⟩)) fun st2 hs => .done _ (.inr hs)
  obtain ⟨σ', pv, hpost, -, hsl⟩ := send_post h1.toSiteAt whir_ok hS hcall
    (kept_of h1 hb0 hv fun q hq => hm.regs _ _ (l3 q hq)) hsp2 hq
  exact ⟨⟨σ', pv, hpost⟩, fun i hi => (hsl _ (by omega)).trans (hsec i hi)⟩


/-- **The inlined `add_scalar` of `recursive_prover_with_prepared_basis`**: the scalar observed and appended, its second
word at `1944(%rsp)`, or a stop in the allocator, given `observe`'s and `send`'s contracts. -/
theorem site_spec_atStop (hp : Placed code k) (hO : ObserveSpec) (hSe : SendSpec rt (S - 8)) (hSo : observeStack + 16 ≤ S)
    (h1 : SitePre rt S σ sponge proof openings h x ps m) :
    Eventually (step1 Host.exe) (fun st ↦ (st.pc = Host.addrOf (k + 3208) ∧
      (∃ σ' pv, SitePost whirSite rt S σ sponge proof openings h x ps m st.data σ' pv) ∧
      ∀ i < 8, st.data.dmem.get? (frameAt m (1944 + i)) = some (Sym.byteOf (limbX x 1) i)) ∨ AtStop st)
      ⟨m, Host.addrOf (k + 3193)⟩ :=
  (observe_step hp hO hSo h1).bind fun _ h2 => send_step_atStop hp hSe (by omega) h1 h2.1 h2.2


/-- **The same with the callees placed**: only `malloc`'s and `realloc`'s contracts are left. -/
theorem site_spec_placed (hp : Placed code k) {ko kd ks kr kf Sr : Nat}
    (hpo : Placed ProverX64V3Clmul.Transcript.FiatShamirStateObserve.code ko)
    (hpd : Placed ProverX64V3Clmul.Transcript.FiatShamirStateDuplex.code kd)
    (hps : Placed ProverX64V3Clmul.Transcript.ProverStateSend.code ks)
    (hpr : Placed ProverX64V3Clmul.Runtime.ReserveFiatShamir.code kr)
    (hpf : Placed ProverX64V3Clmul.Runtime.FinishGrowFiatShamir.code kf) (hmal : MallocSpec rt Sr)
    (hre : ReallocSpec rt Sr) (hSo : observeStack + 16 ≤ S) (hSr : Sr + 136 ≤ S)
    (h1 : SitePre rt S σ sponge proof openings h x ps m) :
    Eventually (step1 Host.exe) (fun st ↦ (st.pc = Host.addrOf (k + 3208) ∧
      (∃ σ' pv, SitePost whirSite rt S σ sponge proof openings h x ps m st.data σ' pv) ∧
      ∀ i < 8, st.data.dmem.get? (frameAt m (1944 + i)) = some (Sym.byteOf (limbX x 1) i)) ∨ AtStop st)
      ⟨m, Host.addrOf (k + 3193)⟩ :=
  site_spec_atStop hp (Callees.observe_spec_placed hpo hpd) (send_spec_placed hps hpr hpf hmal hre hSr) hSo h1


#guard_axioms site_spec_atStop
#guard_axioms site_spec_placed

end

end

end ProverAsm.Transcript.X64Tier.ObserveSite.Whir

module

public import ProverAsm.Contract.Bus.AddScalarSite
public import ProverAsm.Transcript.X64Tier.ObserveSite.Walks
public import ProverAsm.Transcript.X64Tier.ObserveSite.Calls

/-!
# `add_scalar` inlined into `leaf::prove_balance` meets its contract: `observe`, then `send`

`observe_step`: from 5909 the walk `wO` spills the scalar and calls `FiatShamirState::observe`, whose contract returns
at 5919 (`Mid`). `send_step`: the walk `wS` spills it again and calls `ProverState::send`, which appends it, up to 5925.

**`site_spec`**: the fragment meets `SitePre` to `SitePost`, or stops in the allocator, given `ObserveSpec` and
`SendSpec`; **`site_spec_placed`**: with the code of `observe`, `duplex`, `send`, `do_reserve_and_handle` and
`finish_grow` placed, under the contracts of `malloc` and `realloc`.
-/

namespace ProverAsm.Transcript.X64Tier.ObserveSite

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg NativeRustcX64.Hasher
open ProverAsm.Runtime ProverAsm.Contract.AddScalarSite ProverAsm.Contract.Bus.AddScalarSite
open ProverAsm.Contract.Bus.BalanceCallees
open ProverAsm.Statement.Commit.X64 (frameAt)
open ProverAsm.Statement.Transcript ProverAsm.Statement.TranscriptTier
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open ProverX64V3Clmul.Bus.LeafProveBalance (code)

public section

theorem balance_ok : balanceSite.Ok := ⟨by decide, by decide, by decide, by decide, by decide⟩

theorem balance_lim : LimOk balanceSite lim := by
  unfold LimOk
  decide

section
variable [Kraken.Labels] {rt : Runtime} {S : Nat} {σ : RtState} {sponge : Sponge} {proof : List UInt8}
  {openings : List (List UInt8)} {h : PsHeap} {x : E} {xa ps : BitVec 64} {m : MachineData}

/-! ## The scalar's words -/

/-- Word `t` of the scalar. -/
def limbW (m : MachineData) (xa : BitVec 64) (t : Nat) : BitVec 64 :=
  BitVec.ofNat 64 (wordOf m.dmem (xa + BitVec.ofNat 64 (8 * t)) 8)

theorem _root_.ProverAsm.Contract.Bus.AddScalarSite.SitePre.limb
    (hp : SitePre rt S σ sponge proof openings h x xa ps m) {t : Nat} (ht : t < 3) :
    ProverAsm.Runtime.WordAt m.dmem (xa + BitVec.ofNat 64 (8 * t)) 8 (wordOf m.dmem (xa + BitVec.ofNat 64 (8 * t)) 8) :=
  ⟨fun i hi => by
    rw [addr_add]
    exact BytesAt.mapped hp.xAt _ (by
      rw [NativeProver.Transcript.length_toBytes]
      have : scalarSize = 24 := rfl
      omega), rfl⟩

/-- The words' bytes are the scalar's. -/
theorem _root_.ProverAsm.Contract.Bus.AddScalarSite.SitePre.limb_byte
    (hp : SitePre rt S σ sponge proof openings h x xa ps m) :
    ∀ t < 3, ∀ i < 8, x.toBytes[8 * t + i]? = some (Sym.byteOf (limbW m xa t) i) := fun t ht i hi => by
  have hlen : 8 * t + i < x.toBytes.length := by
    rw [NativeProver.Transcript.length_toBytes]
    show 8 * t + i < 24
    omega
  have h2 := Announce.bytes_of_wordAt (hp.limb ht) hi
  rw [addr_add] at h2
  rw [List.getElem?_eq_getElem hlen]
  exact (hp.xAt _ hlen).symm.trans h2

/-- The ghosts of both cuts. -/
def gO (m : MachineData) (xa ps : BitVec 64) (j : Nat) : BitVec 64 :=
  if j = 17 then Fragment.fragBase m else if j = 18 then xa else if j = 19 then ps else
    if j = 20 then reg m .rbp else if j = 21 then reg m .r13 else if j = 22 then reg m .r14 else limbW m xa (j - 23)

/-- The state between the two calls. -/
structure Mid (S : Nat) (sponge : Sponge) (x : E) (xa ps : BitVec 64) (m d : MachineData) : Prop where
  df : d.df = false
  regs : ∀ r ∈ balanceSite.keep, reg d r = reg m r
  rsp : rspOf d = rspOf m
  words : ∀ q ∈ wordsR, d.regs.get64 q.1 = limbW m xa q.2
  fs : FsAt d.dmem ps (observed sponge x)
  kept : Kept m.dmem d.dmem
  same : SameOutside m.dmem d.dmem (Wr balanceSite S ps m)

end

/-! ## The walks -/

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ : RtState} {sponge : Sponge} {proof : List UInt8}
  {openings : List (List UInt8)} {h : PsHeap} {x : E} {xa ps : BitVec 64} {m : MachineData}

/-- **`observe` at its call.** -/
theorem observe_step (hp : Placed code k) (hO : ObserveSpec) (hSo : observeStack + 16 ≤ S)
    (h1 : SitePre rt S σ sponge proof openings h x xa ps m) :
    Eventually (step1 Host.exe) (fun st ↦ st.pc = Host.addrOf (k + 5919) ∧ Mid S sponge x xa ps m st.data)
      ⟨m, Host.addrOf (k + 5909)⟩ := by
  have hOS : observeStack = 344 := rfl
  have hF : balanceSite.frame = 2528 := rfl
  obtain ⟨n1, n2, n3⟩ := h1.nums
  obtain ⟨⟨w1, w2, w4, w5⟩, ⟨a1, a3, a4⟩, a5, a6⟩ := h1.geo
  have a2 := h1.xApart
  have w3 := h1.xWrap
  rw [hF] at n2 a2
  have hfb := Fragment.fragBase_toNat (m := m) (by omega)
  obtain ⟨g, hge⟩ : ∃ g, g = gO m xa ps := ⟨_, rfl⟩
  have hreg : (cO.envAt k g m).regions = [(Fragment.fragBase m, 2536), (xa, 24)] := by rw [hge]; rfl
  have hv : ∀ j, (Sym.var j).eval (cO.envAt k g m) = gO m xa ps j := by rw [hge]; exact fun _ => rfl
  have h0 : (cO.envAt k g m).regions[0]? = some (Fragment.fragBase m, 2536) := by rw [hreg]; rfl
  have hr1 : (cO.envAt k g m).regions[1]? = some (xa, 24) := by rw [hreg]; rfl
  have hb0 : (cO.envAt k g m).base 0 = Fragment.fragBase m := Env.base_eq h0
  have hb1 : (cO.envAt k g m).base 1 = xa := Env.base_eq hr1
  have hxmap : Mapped m.dmem xa 24 := fun i hi =>
    BytesAt.mapped h1.xAt i (by rw [NativeProver.Transcript.length_toBytes]; exact hi)
  have hapx : Apart (Fragment.fragBase m) 2536 xa 24 := by
    have hXS : scalarSize = 24 := rfl
    unfold Apart at a2 ⊢
    rw [n3, sum_stk n1] at a2
    omega
  have hwfE : (cO.envAt k g m).WFRo := by
    refine ⟨fun r b m' hr' => ?_, fun r b m' hr' => ?_, fun r r' b b' m' m'' _ hne hr' hr'' => ?_⟩ <;> rw [hreg] at hr'
    · match r, hr' with
      | 0, hr' => cases hr'; omega
      | 1, hr' => cases hr'; exact w3
    · match r, hr' with
      | 0, hr' => cases hr'; exact h1.frame_some (by omega)
      | 1, hr' => cases hr'; exact hxmap
    · rw [hreg] at hr''
      unfold Apart at hapx
      match r, r', hr', hr'' with
      | 0, 0, _, _ => exact absurd rfl hne
      | 0, 1, hr', hr'' => cases hr'; cases hr''; omega
      | 1, 0, hr', hr'' => cases hr'; cases hr''; omega
      | 1, 1, _, _ => exact absurd rfl hne
  have hmatch : Match (cO.envAt k g m) cO.S m := by
    refine Cut2.match_of (fun q hq => ?_) (fun w hw' i hi => ?_) (fun q hq => by simp [cO] at hq)
      (fun q hq => by simp [cO] at hq) (fun q hq => by simp [cO] at hq) (fun q hq => by simp [cO] at hq)
    · simp only [cO, keptS, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      · show rspOf m = (cO.envAt k g m).base 0 + BitVec.ofInt 64 8
        rw [hb0]
        exact (BitVec.sub_add_cancel _ _).symm
      · exact (hv 20).symm
      · exact (hv 21).symm
      · exact (hv 22).symm
    · simp only [cO, List.mem_cons, List.not_mem_nil, or_false] at hw'
      rcases hw' with rfl | rfl
      · refine Eq.trans ?_ ((slot_byte h1.argX hi).trans (congrArg (fun a => some (Sym.byteOf a i)) ?_))
        · exact congrArg (fun a => m.dmem.get? (a + BitVec.ofNat 64 (64 + i))) hb0
        · show xa = (cO.envAt k g m).base 1 + BitVec.ofInt 64 0
          rw [hb1]
          exact (BitVec.add_zero _).symm
      · refine Eq.trans ?_ ((slot_byte h1.argPs hi).trans (congrArg (fun a => some (Sym.byteOf a i)) (hv 19).symm))
        exact congrArg (fun a => m.dmem.get? (a + BitVec.ofNat 64 (2528 + i))) hb0
  refine walk_then hp wO hwfE ⟨rfl, trivial⟩ (st := ⟨m, Host.addrOf (k + 5909)⟩) rfl hmatch
    ⟨fun st1 ⟨hm, _, hpc1⟩ => ?_, trivial⟩
  obtain ⟨l1, l2, l3, l4, l5⟩ := wO_ok
  have hs1 : SameOutside m.dmem st1.data.dmem (Wr balanceSite S ps m) :=
    (hm.sameOutside_within hwfE l1).mono fun a ha =>
      .inr (lim_num balance_lim h0 (by omega) (by omega) ha)
  have hld : ∀ t < 3, (Sym.load 1 (8 * t) 8).eval (cO.envAt k g m) = limbW m xa t := fun t ht => by
    show (cO.envAt k g m).load 1 (8 * t) 8 = _
    refine load_of_wordAt ?_
    rw [hb1]
    exact h1.limb ht
  have hcall : AtCall balanceSite S 272 sponge x ps m st1.data := by
    refine ⟨hm.df.trans h1.df, ?_, (hm.regs _ _ (l2 (.rdi, .var 19) (by simp [argsS]))).trans (hv 19),
      (hm.regs _ _ (l2 (.rsi, .ptr 0 280) (by simp [argsS]))).trans ?_, hm.kept_ro hwfE, hs1,
      fs_walk h1.toSiteAt balance_ok balance_lim h0 (by omega) h1.psAt.1 (hm.sameOutside_within hwfE l1),
      spilled h1.limb_byte (spill (o := 272) h0 hm hld (by decide) l5)⟩
    · refine (hm.regs _ _ (l2 (.rsp, .ptr 0 0) (by simp [argsS]))).trans ?_
      show (cO.envAt k g m).base 0 + BitVec.ofInt 64 0 = _
      rw [hb0]
      exact BitVec.add_zero _
    · show (cO.envAt k g m).base 0 + BitVec.ofInt 64 ((280 : Nat) : Int) = _
      rw [hb0, BitVec.ofInt_natCast]
      exact Init.frag_at m (by decide)
  refine call_leaf hpc1 (hO sponge x) (observe_pre h1.toSiteAt balance_ok hSo (by decide) hcall) fun st2 hpc2 hsp2 hq =>
    .done _ ⟨hpc2, ?_⟩
  have hb := observe_back h1.toSiteAt hSo hcall hsp2 hq
  refine ⟨hb.df, fun r hr => (hb.regs r (balance_ok.keep r hr)).trans ?_, hb.rsp, fun q hq => ?_, hb.fs, hb.kept,
    hb.same⟩
  · simp only [balanceSite, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact (hm.regs _ _ (l3 (.rbp, .var 20) (by simp [keptS]))).trans (hv 20)
    · exact (hm.regs _ _ (l3 (.r13, .var 21) (by simp [keptS]))).trans (hv 21)
    · exact (hm.regs _ _ (l3 (.r14, .var 22) (by simp [keptS]))).trans (hv 22)
  · have h2 : ∀ q ∈ wordsR, calleeSaved q.1 = true ∧ q.2 < 3 := by decide
    exact (hb.regs q.1 (h2 q hq).1).trans ((hm.regs _ _ (l4 q hq)).trans (hld q.2 (h2 q hq).2))

/-- **The run comes to `send`'s call** with its precondition; a return as `SendPost` says is the fragment's exit. -/
theorem send_call (hp : Placed code k) (hS : 16 ≤ S)
    (h1 : SitePre rt S σ sponge proof openings h x xa ps m) {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + 5919)) (hd : Mid S sponge x xa ps m st.data) :
    Eventually (step1 Host.exe) (fun st1 ↦ st1.pc = Kraken.label! sendLabel ∧ retOf st1.data = Host.addrOf (k + 5925) ∧
      AtCall balanceSite S balanceSite.spill (observed sponge x) x ps m st1.data ∧ SendPre rt (S - 8) σ (observed sponge x) proof openings h x.toBytes st1.data ∧
      (∀ r ∈ balanceSite.keep, reg st1.data r = reg m r)) st := by
  obtain ⟨n1, n2, n3⟩ := h1.nums
  have hF : balanceSite.frame = 2528 := rfl
  rw [hF] at n2
  have hfb := Fragment.fragBase_toNat (m := m) (by omega)
  obtain ⟨g, hge⟩ : ∃ g, g = gO m xa ps := ⟨_, rfl⟩
  have hreg : (cS.envAt k g st.data).regions = [(Fragment.fragBase m, 2536)] := by rw [hge]; rfl
  have hv : ∀ j, (Sym.var j).eval (cS.envAt k g st.data) = gO m xa ps j := by rw [hge]; exact fun _ => rfl
  have h0 : (cS.envAt k g st.data).regions[0]? = some (Fragment.fragBase m, 2536) := by rw [hreg]; rfl
  have hb0 : (cS.envAt k g st.data).base 0 = Fragment.fragBase m := Env.base_eq h0
  have hvw : ∀ t < 3, (Sym.var (23 + t)).eval (cS.envAt k g st.data) = limbW m xa t := fun t ht =>
    (hv (23 + t)).trans (by interval_cases t <;> rfl)
  have hwfE : (cS.envAt k g st.data).WFRo := by
    refine ⟨fun r b m' hr' => ?_, fun r b m' hr' => ?_, fun r r' b b' m' m'' _ hne hr' hr'' => ?_⟩ <;> rw [hreg] at hr'
    · match r, hr' with
      | 0, hr' => cases hr'; omega
    · match r, hr' with
      | 0, hr' => cases hr'; exact fun i hi => hd.kept _ (h1.frame_some (by omega) i hi)
    · rw [hreg] at hr''
      match r, r', hr', hr'' with
      | 0, 0, _, _ => exact absurd rfl hne
  have hmatch : Match (cS.envAt k g st.data) cS.S st.data := by
    refine Cut2.match_of (fun q hq => ?_) (fun w hw' i hi => ?_) (fun q hq => by simp [cS] at hq)
      (fun q hq => by simp [cS] at hq) (fun q hq => by simp [cS] at hq) (fun q hq => by simp [cS] at hq)
    · simp only [cS, keptS, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · show rspOf st.data = (cS.envAt k g st.data).base 0 + BitVec.ofInt 64 8
        rw [hb0, hd.rsp]
        exact (BitVec.sub_add_cancel _ _).symm
      · exact (hd.regs .rbp (by simp [balanceSite])).trans (hv 20).symm
      · exact (hd.regs .r13 (by simp [balanceSite])).trans (hv 21).symm
      · exact (hd.regs .r14 (by simp [balanceSite])).trans (hv 22).symm
      · exact (hd.words (.rbx, 0) (by simp [wordsR])).trans (hvw 0 (by decide)).symm
      · exact (hd.words (.r15, 1) (by simp [wordsR])).trans (hvw 1 (by decide)).symm
      · exact (hd.words (.r12, 2) (by simp [wordsR])).trans (hvw 2 (by decide)).symm
    · simp only [cS, List.mem_cons, List.not_mem_nil, or_false] at hw'
      subst hw'
      refine Eq.trans ?_ ((h1.argPs_byte balance_ok hd.same hi).trans
        (congrArg (fun a => some (Sym.byteOf a i)) (hv 19).symm))
      exact congrArg (fun a => st.data.dmem.get? (a + BitVec.ofNat 64 (2528 + i))) hb0
  refine walk_then hp wS hwfE ⟨rfl, trivial⟩ hpc hmatch ⟨fun st1 ⟨hm, _, hpc1⟩ => ?_, trivial⟩
  obtain ⟨l1, l2, l3, l5⟩ := wS_ok
  have hs1 : SameOutside m.dmem st1.data.dmem (Wr balanceSite S ps m) :=
    (hd.same.trans (hm.sameOutside_within hwfE l1)).mono fun a ha => ha.elim id fun ha =>
      .inr (lim_num balance_lim h0 (by omega) (by omega) ha)
  have hcall : AtCall balanceSite S balanceSite.spill (observed sponge x) x ps m st1.data := by
    refine ⟨hm.df.trans hd.df, ?_, (hm.regs _ _ (l2 (.rdi, .var 19) (by simp [argsS]))).trans (hv 19),
      (hm.regs _ _ (l2 (.rsi, .ptr 0 280) (by simp [argsS]))).trans ?_,
      fun p h2 => hm.kept_ro hwfE p (hd.kept p h2), hs1,
      fs_walk h1.toSiteAt balance_ok balance_lim h0 (by omega) hd.fs (hm.sameOutside_within hwfE l1),
      spilled h1.limb_byte (spill (o := 272) h0 hm (q := fun t => .var (23 + t)) hvw (by decide) l5)⟩
    · refine (hm.regs _ _ (l2 (.rsp, .ptr 0 0) (by simp [argsS]))).trans ?_
      show (cS.envAt k g st.data).base 0 + BitVec.ofInt 64 0 = _
      rw [hb0]
      exact BitVec.add_zero _
    · show (cS.envAt k g st.data).base 0 + BitVec.ofInt 64 ((280 : Nat) : Int) = _
      rw [hb0, BitVec.ofInt_natCast]
      exact Init.frag_at m (by decide)
  refine .done _ ⟨hpc1.1, hpc1.2, hcall, send_pre h1.toSiteAt balance_ok hS hcall, fun r hr => ?_⟩
  simp only [balanceSite, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl
  · exact (hm.regs _ _ (l3 (.rbp, .var 20) (by simp [keptS]))).trans (hv 20)
  · exact (hm.regs _ _ (l3 (.r13, .var 21) (by simp [keptS]))).trans (hv 21)
  · exact (hm.regs _ _ (l3 (.r14, .var 22) (by simp [keptS]))).trans (hv 22)

/-- **`send` at its call.** -/
theorem send_step (hp : Placed code k) (hSe : SendSpec rt (S - 8)) (hS : 16 ≤ S)
    (h1 : SitePre rt S σ sponge proof openings h x xa ps m) {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + 5919)) (hd : Mid S sponge x xa ps m st.data) :
    Eventually (step1 Host.exe) (fun st ↦ (st.pc = Host.addrOf (k + 5925) ∧
      ∃ σ' pv, SitePost balanceSite rt S σ sponge proof openings h x ps m st.data σ' pv) ∨ AtStop st) st := by
  refine (send_call hp hS h1 hpc hd).bind fun st1 ⟨hl, hret, hcall, hpre, hr⟩ => ?_
  have h2 := hSe σ (observed sponge x) proof openings h x.toBytes st1.data hpre
  rw [← hl] at h2
  refine h2.mono fun st2 hs => hs.imp_left fun ⟨hpc2, hsp2, hq⟩ => ⟨hpc2.trans hret, ?_⟩
  obtain ⟨σ', pv, hpost, -, -⟩ := send_post h1.toSiteAt balance_ok hS hcall hr hsp2 hq
  exact ⟨σ', pv, hpost⟩

/-- **The inlined `add_scalar` of `prove_balance`**: the scalar observed and appended, or a stop in the allocator, given
`observe`'s and `send`'s contracts. -/
theorem site_spec (hp : Placed code k) (hO : ObserveSpec) (hSe : SendSpec rt (S - 8)) (hSo : observeStack + 16 ≤ S)
    (h1 : SitePre rt S σ sponge proof openings h x xa ps m) :
    Eventually (step1 Host.exe) (fun st ↦ (st.pc = Host.addrOf (k + 5925) ∧
      ∃ σ' pv, SitePost balanceSite rt S σ sponge proof openings h x ps m st.data σ' pv) ∨ AtStop st)
      ⟨m, Host.addrOf (k + 5909)⟩ :=
  (observe_step hp hO hSo h1).bind fun _ h2 => send_step hp hSe (by omega) h1 h2.1 h2.2

/-- **The same with the callees placed**: only `malloc`'s and `realloc`'s contracts are left. -/
theorem site_spec_placed (hp : Placed code k) {ko kd ks kr kf Sr : Nat}
    (hpo : Placed ProverX64V3Clmul.Transcript.FiatShamirStateObserve.code ko)
    (hpd : Placed ProverX64V3Clmul.Transcript.FiatShamirStateDuplex.code kd)
    (hps : Placed ProverX64V3Clmul.Transcript.ProverStateSend.code ks)
    (hpr : Placed ProverX64V3Clmul.Runtime.ReserveFiatShamir.code kr)
    (hpf : Placed ProverX64V3Clmul.Runtime.FinishGrowFiatShamir.code kf) (hmal : MallocSpec rt Sr)
    (hre : ReallocSpec rt Sr) (hSo : observeStack + 16 ≤ S) (hSr : Sr + 136 ≤ S)
    (h1 : SitePre rt S σ sponge proof openings h x xa ps m) :
    Eventually (step1 Host.exe) (fun st ↦ (st.pc = Host.addrOf (k + 5925) ∧
      ∃ σ' pv, SitePost balanceSite rt S σ sponge proof openings h x ps m st.data σ' pv) ∨ AtStop st)
      ⟨m, Host.addrOf (k + 5909)⟩ :=
  site_spec hp (Callees.observe_spec_placed hpo hpd) (send_spec_placed hps hpr hpf hmal hre hSr) hSo h1

#guard_axioms site_spec
#guard_axioms site_spec_placed

end

end

end ProverAsm.Transcript.X64Tier.ObserveSite

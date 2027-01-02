module

public import ProverAsm.Contract.Bus.AddScalarSite
public import ProverAsm.Transcript.X64Tier.ObserveSite.JobWalks
public import ProverAsm.Transcript.X64Tier.ObserveSite.Calls

/-!
# `add_scalar` inlined into `leaf::prove_balance` meets its contract: a table's value

`observe_step`: from 5552 the walk `wO` ends at the call of `FiatShamirState::observe`, whose contract returns at 5561
(`Mid`). `send_step`: the walk `wS` spills the scalar and calls `ProverState::send`, which appends it, up to 5568.

**`site_spec`**: the fragment meets `SharePre` to `SitePost`, with the count 16 in R14 and in its slot, or stops in the
allocator, given `ObserveSpec` and `SendSpec`; **`site_spec_placed`**: with the code of `observe`, `duplex`, `send`,
`do_reserve_and_handle` and `finish_grow` placed, under the contracts of `malloc` and `realloc`.
-/

namespace ProverAsm.Transcript.X64Tier.ObserveSite.Share

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg NativeRustcX64.Hasher
open ProverAsm.Runtime ProverAsm.Contract.AddScalarSite ProverAsm.Contract.Bus.AddScalarSite
open ProverAsm.Contract.Bus.BalanceCallees
open ProverAsm.Statement.Commit.X64 (frameAt)
open ProverAsm.Statement.Transcript ProverAsm.Statement.TranscriptTier
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open ProverX64V3Clmul.Bus.LeafProveBalance (code)

public section

theorem site_ok : shareSite.Ok := ⟨by decide, by decide, by decide, by decide, by decide⟩

theorem site_limS : LimOk shareSite limS := by
  unfold LimOk
  decide

theorem site_limO : LimOk shareSite limO := by
  unfold LimOk
  decide

section
variable [Kraken.Labels]

/-- The state between the two calls. -/
structure Mid (S : Nat) (sponge : Sponge) (x : E) (ps : BitVec 64) (m d : MachineData) : Prop where
  df : d.df = false
  regs : ∀ r ∈ shareSite.keep, reg d r = reg m r
  rsp : rspOf d = rspOf m
  count : ∀ i < 8, d.dmem.get? (frameAt m (32 + i)) = some (Sym.byteOf 16#64 i)
  fs : FsAt d.dmem ps (observed sponge x)
  kept : Kept m.dmem d.dmem
  same : SameOutside m.dmem d.dmem (Wr shareSite S ps m)

end

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ : RtState} {sponge : Sponge} {proof : List UInt8}
  {openings : List (List UInt8)} {h : PsHeap} {x : E} {ps : BitVec 64} {m : MachineData}

/-- The registers of the cuts in a state that keeps those of the start. -/
theorem regs_of (h1 : SharePre rt S σ sponge proof openings h x ps m) {env : Env}
    (hb0 : env.base 0 = Fragment.fragBase m) (hv : ∀ j, (Sym.var j).eval env = ghosts m x ps j) {d : MachineData}
    (hr : ∀ r ∈ shareSite.keep, reg d r = reg m r) (hrsp : rspOf d = rspOf m) :
    ∀ q ∈ keptS, d.regs.get64 q.1 = q.2.eval env := by
  intro q hq
  simp only [keptS, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · show rspOf d = env.base 0 + BitVec.ofInt 64 8
    rw [hb0, hrsp]
    exact (BitVec.sub_add_cancel _ _).symm
  · exact (hr .rbp (by simp [shareSite])).trans (hv 20).symm
  · exact (hr .rbx (by simp [shareSite])).trans (h1.word2.trans (hv 25).symm)
  · exact (hr .r12 (by simp [shareSite])).trans (hv 22).symm
  · exact (hr .r13 (by simp [shareSite])).trans (hv 26).symm
  · exact (hr .r15 (by simp [shareSite])).trans (hv 28).symm

/-- The words of the cuts in a state that keeps those of the start. -/
theorem words_of (h1 : SharePre rt S σ sponge proof openings h x ps m) {env : Env}
    (hb0 : env.base 0 = Fragment.fragBase m) (hv : ∀ j, (Sym.var j).eval env = ghosts m x ps j) {d : MachineData}
    (hs : SameOutside m.dmem d.dmem (Wr shareSite S ps m))
    (hk : ∀ i < 16, d.dmem.get? (frameAt m (208 + i)) = m.dmem.get? (frameAt m (208 + i))) :
    ∀ w ∈ cO.words, ∀ i < w.n, d.dmem.get? (env.base w.r + BitVec.ofNat 64 (w.off + i)) =
      some (Sym.byteOf (w.v.eval env) i) := by
  have hxw : ∀ t < 2, ∀ i < 8, m.dmem.get? (frameAt m (208 + (8 * t + i))) = some (Sym.byteOf (limbX x t) i) :=
    fun t ht i hi => by
      have hlen : (K.toBytes (x.limb 0) ++ K.toBytes (x.limb 1)).length = 16 := rfl
      have h2 := h1.words (8 * t + i) (by omega)
      rw [Init.frame_add] at h2
      rw [h2, ← limbX_byte x t (by omega) i hi]
      unfold E.toBytes
      rw [List.getElem?_append_left (by omega), List.getElem?_eq_getElem]
  intro w hw i hi
  simp only [cO, cutAt, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl
  · have hi : i < 8 := hi
    show d.dmem.get? (env.base 0 + BitVec.ofNat 64 (216 + i)) = _
    rw [hb0, hv 23, Init.frag_at m (by omega), show 216 + i - 8 = 208 + (8 * 0 + i) by omega]
    exact (hk _ (by omega)).trans (hxw 0 (by decide) i hi)
  · have hi : i < 8 := hi
    show d.dmem.get? (env.base 0 + BitVec.ofNat 64 (224 + i)) = _
    rw [hb0, hv 24, Init.frag_at m (by omega), show 224 + i - 8 = 208 + (8 * 1 + i) by omega]
    exact (hk _ (by omega)).trans (hxw 1 (by decide) i hi)
  · refine Eq.trans ?_ ((h1.argPs_byte site_ok hs hi).trans (congrArg (fun a => some (Sym.byteOf a i)) (hv 19).symm))
    exact congrArg (fun a => d.dmem.get? (a + BitVec.ofNat 64 (2528 + i))) hb0

/-- The registers kept after a walk that leaves them as the cuts have them. -/
theorem kept_of (h1 : SharePre rt S σ sponge proof openings h x ps m) {env : Env}
    (hv : ∀ j, (Sym.var j).eval env = ghosts m x ps j) {d : MachineData}
    (hr : ∀ q ∈ keptS.tail, d.regs.get64 q.1 = q.2.eval env) : ∀ r ∈ shareSite.keep, reg d r = reg m r := by
  intro r hm
  simp only [shareSite, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact (hr (.rbp, .var 20) (by simp [keptS])).trans (hv 20)
  · exact (hr (.rbx, .var 25) (by simp [keptS])).trans ((hv 25).trans h1.word2.symm)
  · exact (hr (.r12, .var 22) (by simp [keptS])).trans (hv 22)
  · exact (hr (.r13, .var 26) (by simp [keptS])).trans (hv 26)
  · exact (hr (.r15, .var 28) (by simp [keptS])).trans (hv 28)

/-- Bytes of the frame off the written slots are as at the start. -/
theorem same_208 (h1 : SharePre rt S σ sponge proof openings h x ps m) {d : MachineData}
    (hs : SameOutside m.dmem d.dmem (Wr shareSite S ps m)) :
    ∀ i < 16, d.dmem.get? (frameAt m (208 + i)) = m.dmem.get? (frameAt m (208 + i)) := fun i hi => by
  have hF : shareSite.frame = 2528 := rfl
  refine hs _ fun hc => ?_
  obtain ⟨⟨w1, w2, w4, w5⟩, ⟨a1, a3, a4⟩, a5, a6⟩ := h1.geo
  have hN := h1.slotN (o := 208 + i) (by omega)
  rcases hc with hc | hc | ⟨w, hw, hc⟩
  · exact apart_not a3 w1 w4 (h1.stk.mpr (by omega)) (InRange.mono hc (by decide))
  · omega
  · simp only [shareSite, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl <;> simp only at hc <;> omega

/-- **`observe` at its call.** -/
theorem observe_step (hp : Placed code k) (hO : ObserveSpec) (hSo : observeStack + 16 ≤ S)
    (h1 : SharePre rt S σ sponge proof openings h x ps m) :
    Eventually (step1 Host.exe) (fun st ↦ st.pc = Host.addrOf (k + 5561) ∧ Mid S sponge x ps m st.data)
      ⟨m, Host.addrOf (k + 5552)⟩ := by
  have hOS : observeStack = 344 := rfl
  obtain ⟨n1, n2, n3⟩ := h1.nums
  obtain ⟨g, hge⟩ : ∃ g, g = ghosts m x ps := ⟨_, rfl⟩
  have hreg : (cO.envAt k g m).regions = [(Fragment.fragBase m, 2536)] := by rw [hge]; rfl
  have hv : ∀ j, (Sym.var j).eval (cO.envAt k g m) = ghosts m x ps j := by rw [hge]; exact fun _ => rfl
  have h0 : (cO.envAt k g m).regions[0]? = some (Fragment.fragBase m, 2536) := by rw [hreg]; rfl
  have hb0 : (cO.envAt k g m).base 0 = Fragment.fragBase m := Env.base_eq h0
  have hvw : ∀ t < 3, (Sym.var (23 + t)).eval (cO.envAt k g m) = limbX x t := fun t ht =>
    (hv (23 + t)).trans (by interval_cases t <;> rfl)
  have hwfE : (cO.envAt k g m).WFRo := h1.wf (by omega) hreg fun _ h2 => h2
  have hbd : ∀ p ∈ cO.bounds, (p.1.eval (cO.envAt k g m)).toNat < p.2 := by
    intro p hq
    simp only [cO, cutAt, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact align_slot (o := 208) h1.align (by omega) hb0 (by decide)
    · exact align_slot (o := 272) h1.align (by omega) hb0 (by decide)
  have hmatch : Match (cO.envAt k g m) cO.S m := by
    exact Cut2.match_of (regs_of h1 hb0 hv (fun _ _ => rfl) rfl)
      (words_of h1 hb0 hv (fun _ _ => rfl) fun _ _ => rfl)
      (fun q hq => by simp [cO, cutAt] at hq) (fun q hq => by simp [cO, cutAt] at hq)
      (fun q hq => by simp [cO, cutAt] at hq) hbd
  refine walk_then hp wO hwfE ⟨rfl, trivial⟩ (st := ⟨m, Host.addrOf (k + 5552)⟩) rfl hmatch
    ⟨fun st1 ⟨hm, _, hpc1⟩ => ?_, trivial⟩
  obtain ⟨l1, l2, l3, l4, l5⟩ := wO_ok
  have hs1 : SameOutside m.dmem st1.data.dmem (Wr shareSite S ps m) :=
    (hm.sameOutside_within hwfE l1).mono fun a ha =>
      .inr (lim_num site_limO h0 (by omega) (by omega) ha)
  have hcall : AtCall shareSite S 272 sponge x ps m st1.data := by
    refine ⟨hm.df.trans h1.df, ?_, (hm.regs _ _ (l2 (.rdi, .var 19) (by simp [argsS]))).trans (hv 19),
      (hm.regs _ _ (l2 (.rsi, .ptr 0 280) (by simp [argsS]))).trans ?_, hm.kept_ro hwfE, hs1,
      fs_walk h1.toSiteAt site_ok site_limO h0 (by omega) h1.psAt.1 (hm.sameOutside_within hwfE l1),
      spilled (limbX_byte x) (spill (o := 272) h0 hm (q := fun t => .var (23 + t)) hvw (by decide) l4)⟩
    · refine (hm.regs _ _ (l2 (.rsp, .ptr 0 0) (by simp [argsS]))).trans ?_
      show (cO.envAt k g m).base 0 + BitVec.ofInt 64 0 = _
      rw [hb0]
      exact BitVec.add_zero _
    · show (cO.envAt k g m).base 0 + BitVec.ofInt 64 ((280 : Nat) : Int) = _
      rw [hb0, BitVec.ofInt_natCast]
      exact Init.frag_at m (by decide)
  have hsec : ∀ i < 8, st1.data.dmem.get? (frameAt m (32 + i)) = some (Sym.byteOf 16#64 i) := fun i hi => by
    have h2 := hm.bytesAt_write h0 (o := 40) (n := 8) (by decide) l5 i (by simpa using hi)
    rw [addr_add, Init.frag_at m (by omega), show 40 + i - 8 = 32 + i by omega] at h2
    rw [h2]
    simp [Sym.eval]
  refine call_leaf hpc1 (hO sponge x) (observe_pre h1.toSiteAt site_ok hSo (by decide) hcall) fun st2 hpc2 hsp2 hq =>
    .done _ ⟨hpc2, ?_⟩
  have hb := observe_back h1.toSiteAt hSo hcall hsp2 hq
  have hF : shareSite.frame = 2528 := rfl
  exact ⟨hb.df, fun r hr => (hb.regs r (site_ok.keep r hr)).trans
      (kept_of h1 hv (fun q hq => hm.regs _ _ (l3 q hq)) r hr), hb.rsp,
    fun i hi => (hb.slots _ (by omega)).trans (hsec i hi), hb.fs, hb.kept, hb.same⟩

/-- **The run comes to `send`'s call** with its precondition; a return as `SendPost` says is the fragment's exit. -/
theorem send_call (hp : Placed code k) (hS : 16 ≤ S)
    (h1 : SharePre rt S σ sponge proof openings h x ps m) {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + 5561)) (hd : Mid S sponge x ps m st.data) :
    Eventually (step1 Host.exe) (fun st1 ↦ st1.pc = Kraken.label! sendLabel ∧ retOf st1.data = Host.addrOf (k + 5568) ∧
      AtCall shareSite S shareSite.spill (observed sponge x) x ps m st1.data ∧ SendPre rt (S - 8) σ (observed sponge x) proof openings h x.toBytes st1.data ∧
      (∀ r ∈ shareSite.keep, reg st1.data r = reg m r) ∧ reg st1.data .r14 = 16#64 ∧
      ∀ i < 8, st1.data.dmem.get? (frameAt m (32 + i)) = some (Sym.byteOf 16#64 i)) st := by
  obtain ⟨n1, n2, n3⟩ := h1.nums
  have hF : shareSite.frame = 2528 := rfl
  have hfb := Fragment.fragBase_toNat (m := m) (by omega)
  obtain ⟨g, hge⟩ : ∃ g, g = ghosts m x ps := ⟨_, rfl⟩
  have hreg : (cS.envAt k g st.data).regions = [(Fragment.fragBase m, 2536)] := by rw [hge]; rfl
  have hv : ∀ j, (Sym.var j).eval (cS.envAt k g st.data) = ghosts m x ps j := by rw [hge]; exact fun _ => rfl
  have h0 : (cS.envAt k g st.data).regions[0]? = some (Fragment.fragBase m, 2536) := by rw [hreg]; rfl
  have hb0 : (cS.envAt k g st.data).base 0 = Fragment.fragBase m := Env.base_eq h0
  have hvw : ∀ t < 3, (Sym.var (23 + t)).eval (cS.envAt k g st.data) = limbX x t := fun t ht =>
    (hv (23 + t)).trans (by interval_cases t <;> rfl)
  have hwfE : (cS.envAt k g st.data).WFRo := h1.wf (by omega) hreg hd.kept
  have hbd : ∀ p ∈ cS.bounds, (p.1.eval (cS.envAt k g st.data)).toNat < p.2 := by
    intro p hq
    simp only [cS, cutAt, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact align_slot (o := 208) h1.align (by omega) hb0 (by decide)
    · exact align_slot (o := 272) h1.align (by omega) hb0 (by decide)
  have hmatch : Match (cS.envAt k g st.data) cS.S st.data := by
    exact Cut2.match_of (regs_of h1 hb0 hv hd.regs hd.rsp) (words_of h1 hb0 hv hd.same (same_208 h1 hd.same))
      (fun q hq => by simp [cS, cutAt] at hq) (fun q hq => by simp [cS, cutAt] at hq)
      (fun q hq => by simp [cS, cutAt] at hq) hbd
  refine walk_then hp wS hwfE ⟨rfl, trivial⟩ hpc hmatch ⟨fun st1 ⟨hm, _, hpc1⟩ => ?_, trivial⟩
  obtain ⟨l1, l2, l3, l4, l5⟩ := wS_ok
  have hwalk := hm.sameOutside_within hwfE l1
  have hs1 : SameOutside m.dmem st1.data.dmem (Wr shareSite S ps m) :=
    (hd.same.trans hwalk).mono fun a ha => ha.elim id fun ha =>
      .inr (lim_num site_limS h0 (by omega) (by omega) ha)
  have hcall : AtCall shareSite S shareSite.spill (observed sponge x) x ps m st1.data := by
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
  have hsec : ∀ i < 8, st1.data.dmem.get? (frameAt m (32 + i)) = some (Sym.byteOf 16#64 i) := fun i hi => by
    refine (hwalk _ fun ha => ?_).trans (hd.count i hi)
    have hN := h1.slotN (o := 32 + i) (by omega)
    obtain ⟨q, hq, b, sz, hb, h3, h4⟩ := ha
    have hq0 : q.1 = 0 ∧ (q.2.2 ≤ 8 ∨ 280 ≤ q.2.1) := by
      have : ∀ q ∈ limS, q.1 = 0 ∧ (q.2.2 ≤ 8 ∨ 280 ≤ q.2.1) := by decide
      exact this q hq
    rw [hq0.1, h0, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, -⟩ := hb
    rw [hfb, hN] at h3 h4
    omega
  exact .done _ ⟨hpc1.1, hpc1.2, hcall, send_pre h1.toSiteAt site_ok hS hcall, kept_of h1 hv fun q hq => hm.regs _ _ (l3 q hq), hm.regs _ _ l4, hsec⟩

/-- **`send` at its call.** -/
theorem send_step (hp : Placed code k) (hSe : SendSpec rt (S - 8)) (hS : 16 ≤ S)
    (h1 : SharePre rt S σ sponge proof openings h x ps m) {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + 5561)) (hd : Mid S sponge x ps m st.data) :
    Eventually (step1 Host.exe) (fun st ↦ (st.pc = Host.addrOf (k + 5568) ∧
      (∃ σ' pv, SitePost shareSite rt S σ sponge proof openings h x ps m st.data σ' pv) ∧
      reg st.data .r14 = 16#64 ∧
      ∀ i < 8, st.data.dmem.get? (frameAt m (32 + i)) = some (Sym.byteOf 16#64 i)) ∨ AtStop st) st := by
  have hF : shareSite.frame = 2528 := rfl
  refine (send_call hp hS h1 hpc hd).bind fun st1 ⟨hl, hret, hcall, hpre, hr, h14, hsec⟩ => ?_
  have hst : st1 = ⟨st1.data, Kraken.label! sendLabel⟩ := by rw [← hl]
  have hrun := hSe σ (observed sponge x) proof openings h x.toBytes st1.data hpre
  rw [← hst] at hrun
  refine hrun.mono fun st2 h2 => h2.imp (fun ⟨hpc2, hsp2, hq⟩ => ⟨hpc2.trans hret, ?_⟩) id
  obtain ⟨σ', pv, hpost, hsr, hsl⟩ := send_post h1.toSiteAt site_ok hS hcall hr hsp2 hq
  exact ⟨⟨σ', pv, hpost⟩, (hsr .r14 rfl).trans h14, fun i hi => (hsl _ (by omega)).trans (hsec i hi)⟩

/-- **The inlined `add_scalar` of a table's value**: the scalar observed and appended, the count 16 in R14 and at
`32(%rsp)`, or a stop in the allocator, given `observe`'s and `send`'s contracts. -/
theorem site_spec (hp : Placed code k) (hO : ObserveSpec) (hSe : SendSpec rt (S - 8)) (hSo : observeStack + 16 ≤ S)
    (h1 : SharePre rt S σ sponge proof openings h x ps m) :
    Eventually (step1 Host.exe) (fun st ↦ (st.pc = Host.addrOf (k + 5568) ∧
      (∃ σ' pv, SitePost shareSite rt S σ sponge proof openings h x ps m st.data σ' pv) ∧
      reg st.data .r14 = 16#64 ∧
      ∀ i < 8, st.data.dmem.get? (frameAt m (32 + i)) = some (Sym.byteOf 16#64 i)) ∨ AtStop st)
      ⟨m, Host.addrOf (k + 5552)⟩ :=
  (observe_step hp hO hSo h1).bind fun _ h2 => send_step hp hSe (by omega) h1 h2.1 h2.2

/-- **The same with the callees placed**: only `malloc`'s and `realloc`'s contracts are left. -/
theorem site_spec_placed (hp : Placed code k) {ko kd ks kr kf Sr : Nat}
    (hpo : Placed ProverX64V3Clmul.Transcript.FiatShamirStateObserve.code ko)
    (hpd : Placed ProverX64V3Clmul.Transcript.FiatShamirStateDuplex.code kd)
    (hps : Placed ProverX64V3Clmul.Transcript.ProverStateSend.code ks)
    (hpr : Placed ProverX64V3Clmul.Runtime.ReserveFiatShamir.code kr)
    (hpf : Placed ProverX64V3Clmul.Runtime.FinishGrowFiatShamir.code kf) (hmal : MallocSpec rt Sr)
    (hre : ReallocSpec rt Sr) (hSo : observeStack + 16 ≤ S) (hSr : Sr + 136 ≤ S)
    (h1 : SharePre rt S σ sponge proof openings h x ps m) :
    Eventually (step1 Host.exe) (fun st ↦ (st.pc = Host.addrOf (k + 5568) ∧
      (∃ σ' pv, SitePost shareSite rt S σ sponge proof openings h x ps m st.data σ' pv) ∧
      reg st.data .r14 = 16#64 ∧
      ∀ i < 8, st.data.dmem.get? (frameAt m (32 + i)) = some (Sym.byteOf 16#64 i)) ∨ AtStop st)
      ⟨m, Host.addrOf (k + 5552)⟩ :=
  site_spec hp (Callees.observe_spec_placed hpo hpd) (send_spec_placed hps hpr hpf hmal hre hSr) hSo h1

#guard_axioms site_spec
#guard_axioms site_spec_placed

end

end

end ProverAsm.Transcript.X64Tier.ObserveSite.Share

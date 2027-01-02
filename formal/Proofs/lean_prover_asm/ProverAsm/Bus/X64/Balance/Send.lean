module

public import ProverAsm.Bus.X64.Balance.Site
public import ProverAsm.Bus.X64.BalanceCallees.SendHole
public import ProverAsm.Bus.X64.BalanceCallees.ScalarHole
public import ProverAsm.Transcript.X64Tier.ObserveSite.ScalarsStep
import ProverAsm.Transcript.X64Tier.Common
import ProverAsm.Transcript.X64Tier.Duplex
import ProverAsm.Transcript.X64Tier.AddRoot.Store
import ProverAsm.Heavy

/-!
# Scalars sent and challenges drawn in `leaf::prove_balance` (x86-64)

Each from a cut's `Body` and transcript to the next, or to a refused allocation of the proof's growth:

- `Body.wrote`: after what such a fragment writes of its own;
- `Body.sendCall`: from the call of an inlined `add_scalar`'s `send`;
- `Body.scalar`: a call of `add_scalar`; `Body.draw`: a challenge.
-/

namespace ProverAsm.Bus.X64.Balance.CutState

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64
open ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Bus ProverAsm.Contract.Bus.Balance ProverAsm.Contract.Bus.Rows
open ProverAsm.Contract.AddScalarSite (Site SiteAt)
open ProverAsm.Contract.Bus.BalanceCallees (sendLabel SendPre)
open ProverAsm.Contract.ScalarsSite (Val balanceShares)
open ProverAsm.Statement.TranscriptTier (VecHdr DuplexSpec)
open ProverAsm.Transcript.X64Tier.ObserveSite (Wr AtCall addCheck drawCheck)
open ProverAsm.Whir.Rec.Kit ProverAsm.Whir.Open
open LeanVM.Parameters LeanVM.Protocol.Compile

@[expose] public section

/-- The frame's ranges that a fragment writes. -/
def wrs (s : Site) : List (Nat × Nat) := s.writes.map fun w ↦ (w.1, w.1 + w.2)

end

public section

section
variable [Kraken.Labels] {c : Call} {σ' : RtState} {lines : Nat → BitVec 64 × Nat} {R : List (BitVec 64 × Nat)} {δ : Nat} {m m' : MachineData} {q : BitVec 64} {pv : VecHdr}

/-- **The writes of such a fragment** are the body's own: of the `ProverState`'s sponge, below RSP, or of the fragment's words. -/
theorem wr_mine (hE : AtEntry c) (hS : 2464 ≤ c.S) (s : Site) (hw : ∀ w ∈ s.writes, w.1 + w.2 ≤ 2408) (hrsp : rspOf m = rspOf c.m0 - 2456#64) (hq : Wr s (c.S - 2456) (balancePs c.m0) m q) :
    InRange (balancePs c.m0) 240 q ∨ ((scratch c.m0 c.S q ∧ ¬ InRange (rspOf c.m0 - 48#64) 48 q) ∧
      (q.toNat < (rspOf c.m0).toNat - 2456 ∨ ∃ w ∈ s.writes, (rspOf c.m0).toNat - 2456 + w.1 ≤ q.toNat ∧ q.toNat < (rspOf c.m0).toNat - 2456 + w.1 + w.2)) := by
  have H := hE.home
  have h1 := H.rsp
  have h2 : (rspOf m).toNat = (rspOf c.m0).toNat - 2456 := by rw [hrsp]; exact H.sub (n := 2456) (by omega)
  have out : ∀ q : BitVec 64, (rspOf c.m0).toNat - c.S ≤ q.toNat → q.toNat < (rspOf c.m0).toNat - 48 → scratch c.m0 c.S q ∧ ¬ InRange (rspOf c.m0 - 48#64) 48 q := fun q h3 h4 ↦
    ⟨H.stk.mpr (by omega), fun hx ↦ by have := (H.pushes (by omega)).mp hx; omega⟩
  rcases hq with hq | ⟨h3, h4⟩ | ⟨w, hw', h3, h4⟩
  · exact .inl hq
  · rw [h2] at h3 h4
    exact .inr ⟨out q (by omega) (by omega), .inl h4⟩
  · rw [h2] at h3 h4
    have := hw w hw'
    exact .inr ⟨out q (by omega) (by omega), .inr ⟨w, hw', h3, h4⟩⟩

/-- **After such writes**, RSP `δ` below the body's. -/
theorem Body.wrote (hE : AtEntry c) (hS : 2464 ≤ c.S) (hb : Body c σ' lines (psBlocks c pv ++ R) 0 m) (s : Site) (hw : ∀ w ∈ s.writes, w.1 + w.2 ≤ 2408) (hrsp : rspOf m' = rspOf c.m0 - BitVec.ofNat 64 (2456 + δ))
    (hdf : m'.df = m.df) (hk : Kept m.dmem m'.dmem) (hs : SameOutside m.dmem m'.dmem (Wr s (c.S - 2456) (balancePs c.m0) m)) : Body c σ' lines (psBlocks c pv ++ R) δ m' ∧ Stay c (wrs s) R m m' := by
  have H := hE.home
  have hk0 := hb.call
  refine ⟨hb.walk hE (by omega) hrsp hdf hk hs fun q hq ↦ (wr_mine hE hS s hw hk0.rsp hq).elim (fun hx ↦ .inr (.inl (Nat.lt_of_lt_of_le hx (by decide)))) fun hx ↦ .inl hx.1, fun o ho hr' ↦ hs _ fun hq ↦ ?_, fun b hx q hq ↦ hs q fun hq' ↦ ?_⟩
  · have hn := H.slot_nat hE.args.wrap (F := 2456) (by omega) ho
    rcases wr_mine hE hS s hw hk0.rsp hq with hq | ⟨-, hq⟩
    · exact (slot_cases H hE.args (F := 2456) (by omega) ho).1.2.2 ⟨_, List.mem_cons_self, Nat.lt_of_lt_of_le hq (show 240 ≤ 288 by decide)⟩
    · rw [hn] at hq
      rcases hq with hq | ⟨w, hw', hq⟩
      · omega
      · have := hr' (w.1, w.1 + w.2) (List.mem_map.mpr ⟨w, hw', rfl⟩)
        simp only at this
        omega
  · have ho := List.mem_append_right (psBlocks c pv) hx
    rcases wr_mine hE hS s hw hk0.rsp hq' with hq' | ⟨⟨hq', -⟩, -⟩
    · exact hk0.own_ps H ho hq (Nat.lt_of_lt_of_le hq' (by decide))
    · exact hk0.own_stk H ho hq (stk_ret H hq')

end

/-! ## The callees -/

section
variable [Host] {rt : Runtime} {S0 Sw : Nat} {tb cell : BitVec 64} {offS : Nat}

/-- Function `b` of the transcript's directory is placed. -/
theorem transcript_placed (hB : BusCalls rt S0 Sw tb cell offS) {b : Nat} {l : String} {F : List Directive} (hb : ProverAsm.Statement.X64.transcriptFns[b]? = some (l, F)) : ∃ k, Placed F k :=
  hB.list _ (List.mem_flatten.mpr ⟨_, List.mem_of_getElem? (i := 12) rfl, List.mem_of_getElem? hb⟩)

/-- Function `b` of the runtime's directory is placed. -/
theorem runtime_placed (hB : BusCalls rt S0 Sw tb cell offS) {b : Nat} {l : String} {F : List Directive} (hb : ProverAsm.Statement.X64.runtimeFns[b]? = some (l, F)) : ∃ k, Placed F k :=
  hB.list _ (List.mem_flatten.mpr ⟨_, List.mem_of_getElem? (i := 10) rfl, List.mem_of_getElem? hb⟩)

end

/-! ## The steps -/

section
variable [Host] {k : Nat} {c : Call} {σ' : RtState} {lines : Nat → BitVec 64 × Nat} {R : List (BitVec 64 × Nat)} {pv : VecHdr} {sp : Sponge} {bytes : List UInt8} {S0 Sw : Nat} {offS : Nat} {s0 st : MachineState} {x : E}

/-- **From the call of an inlined `add_scalar`'s `send`** to its return: the scalar is observed and sent. `m` is the state at the fragment's start, `st2` that at the call. -/
theorem Body.sendCall {m : MachineData} {st2 : MachineState} (hB : BusCalls c.rt S0 Sw c.tb c.cell offS) (hS : busStack S0 ≤ c.S) (hE : AtEntry c) (hb : Body c σ' lines (psBlocks c pv ++ R) 0 m) (hs : Sent c pv sp bytes σ' m)
    (hl : (c.a.ps.proof ++ bytes).length < 2 ^ 61) (s : Site) (hw : ∀ w ∈ s.writes, w.1 + w.2 ≤ 2408) (hpc : st2.pc = Kraken.label! sendLabel)
    (hc : AtCall s (c.S - 2456) s.spill (Transcript.observed sp x) x (balancePs c.m0) m st2.data)
    (hsp : SendPre c.rt (c.S - 2456 - 8) σ' (Transcript.observed sp x) (c.a.ps.proof ++ bytes) c.a.ps.openings { c.a.ps.heap with proof := pv } x.toBytes st2.data) (hr : Reaches s0 st2) :
    Eventually (step1 Host.exe) (fun st3 ↦ (st3.pc = retOf st2.data ∧ ∃ pv' σ'', Body c σ'' lines (psBlocks c pv' ++ R) 0 st3.data ∧ Sent c pv' (Transcript.observed sp x) (bytes ++ x.toBytes) σ'' st3.data ∧
      Stay c (wrs s) R m st3.data ∧ ∀ r, calleeSaved r = true → reg st3.data r = reg st2.data r) ∨ BalanceRefused k s0 st3) st2 := by
  have hS1 : S0 + 73728 ≤ c.S := hS
  obtain ⟨ks, hks⟩ := transcript_placed hB (b := 10) (F := ProverX64V3Clmul.Transcript.ProverStateSend.code) rfl
  obtain ⟨kf, hkf⟩ := runtime_placed hB (b := 14) (F := ProverX64V3Clmul.Runtime.FinishGrowFiatShamir.code) rfl
  obtain ⟨kr, hkr⟩ := runtime_placed hB (b := 48) (F := ProverX64V3Clmul.Runtime.ReserveFiatShamir.code) rfl
  obtain ⟨-, -, -, -, -, -, hmal, -, hre, -⟩ := hB.contracts.1
  have hrun := ProverAsm.Bus.X64.BalanceCallees.Send.send_ends hks hkr hkf hmal hre (S := c.S - 2456 - 8) (by omega) _ _ _ _ _ _ hl _ hsp
  have hst2 : st2 = ⟨st2.data, Kraken.label! sendLabel⟩ := by rw [← hpc]
  rw [← hst2] at hrun
  refine (eventually_reaches hrun).mono fun st3 ⟨hx3, hr3⟩ ↦ ?_
  rcases hx3 with ⟨hpc3, hsp3, hpost, hhole⟩ | hx3
  swap
  · exact .inr (refused_sub (leafJob_allocs hB.list) send_callee hr hpc hr3 hx3)
  have hrsp2 : rspOf st2.data = rspOf c.m0 - BitVec.ofNat 64 (2456 + 8) := by
    rw [hc.rsp]
    show rspOf m - _ = _
    rw [hb.call.rsp]
    generalize rspOf c.m0 = x
    bv_omega
  obtain ⟨hb2, stay1⟩ := hb.wrote hE (by omega) s hw hrsp2 (hc.df.trans hb.call.df.symm) hc.kept hc.same
  have hg : (Transcript.observed sp x).ground = none := (ProverAsm.Transcript.X64Tier.AddRoot.observed_ground sp _).trans hs.1
  obtain ⟨pv', σ'', hb3, hs3, stay2, hreg3⟩ := hb2.sentBack hE (by omega) (Sr := c.S - 2456 - 8) (by omega) hc.rdi hg hpost hhole hsp3
  refine .inl ⟨hpc3, pv', σ'', hb3, hs3, ⟨(stay1.fr.trans stay2.fr).mono ?_, stay1.own.trans stay2.own⟩, hreg3⟩
  rw [List.append_nil]
  exact List.all_eq_true.mpr fun r hr ↦ Bool.or_eq_true_iff.mpr (.inr (List.any_eq_true.mpr ⟨r, hr, by simp⟩))

omit [Host] in
/-- The callee-saved registers at the start of a run of such calls. -/
theorem shares_held [Kraken.Labels] (ps : BitVec 64) (m : MachineData) : ProverAsm.Transcript.X64Tier.ObserveSite.Held balanceShares balanceShares.start ps m m := by
  refine ⟨rfl, fun q hq ↦ ?_, fun o ho ↦ absurd ho List.not_mem_nil⟩
  simp only [balanceShares, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

omit [Host] in
theorem shares_keep {P : Reg64 → Prop} (h : ∀ q ∈ balanceShares.start, P q.1) : ∀ r, calleeSaved r = true → r ≠ .rsp → P r := fun r hr hs ↦ by
  obtain ⟨q, hq, rfl⟩ : ∃ q ∈ balanceShares.start, q.1 = r := by
    cases r <;> first | exact absurd hr (by decide) | (show ∃ q ∈ [_, _, _, _, _, _], _; simp)
  exact h q hq

/-- **A call of `add_scalar`** from the body, on the scalar `x` at `o(%rsp)`. -/
theorem Body.scalar (hB : BusCalls c.rt S0 Sw c.tb c.cell offS) (hp : Placed balanceCode k) (hS : busStack S0 ≤ c.S) (hE : AtEntry c) (hb : Body c σ' lines (psBlocks c pv ++ R) 0 st.data) (hs : Sent c pv sp bytes σ' st.data)
    (hl : (c.a.ps.proof ++ bytes).length < 2 ^ 61) {i o j : Nat} (hc : addCheck balanceCode balanceShares balanceShares.start i o j balanceShares.start = true) (ho : o + 24 ≤ 2528)
    (hx : BytesAt st.data.dmem (bf c.m0 o) x.toBytes) (hpc : st.pc = Host.addrOf (k + i)) (hr : Reaches s0 st) :
    Eventually (step1 Host.exe) (fun st' ↦ (st'.pc = Host.addrOf (k + j) ∧ ∃ pv' σ'', Body c σ'' lines (psBlocks c pv' ++ R) 0 st'.data ∧ Sent c pv' (Transcript.observed sp x) (bytes ++ x.toBytes) σ'' st'.data ∧
      Stay c [] R st.data st'.data ∧ ∀ r, calleeSaved r = true → r ≠ .rsp → reg st'.data r = reg st.data r) ∨ BalanceRefused k s0 st') st := by
  have hS1 : S0 + 73728 ≤ c.S := hS
  have hk := hb.call
  have H := hE.home
  have hrsp : rspOf st.data = rspOf c.m0 - 2456#64 := hk.rsp
  have sl : ∀ i, frameAt st.data i = bf c.m0 i := fun i ↦ by show rspOf st.data + _ = _; rw [hrsp]; rfl
  have hsite := hb.site hE hs (by omega) balanceShares.site rfl rfl
  have hSt : TranscriptTier.addScalarStack (S0 + 80) + 8 ≤ c.S - 2456 := by show 64 + max 296 (S0 + 80) + 8 ≤ _; omega
  have hcall := ProverAsm.Transcript.X64Tier.ObserveSite.add_call (Sa := S0 + 80) hp hSt hsite (fun q hq ↦ (hE.rc.1.now H hk hq).2.2.1) (shares_held _ _) hc ho (by rw [sl]; exact hx)
  have hst : st = ⟨st.data, Host.addrOf (k + i)⟩ := by rw [← hpc]
  rw [← hst] at hcall
  refine (eventually_reaches hcall).bind fun st1 ⟨⟨hpc1, hret1, hpre1, hdi1, hsp1, hdf1, hk1, hs1, hreg1⟩, hr1⟩ ↦ ?_
  obtain ⟨ka, hka⟩ := transcript_placed hB (b := 6) (F := ProverX64V3Clmul.Transcript.ProverStateAddScalar.code) rfl
  obtain ⟨kd, hkd⟩ := transcript_placed hB (b := 2) (F := ProverX64V3Clmul.Transcript.FiatShamirStateDuplex.code) rfl
  obtain ⟨kf, hkf⟩ := runtime_placed hB (b := 14) (F := ProverX64V3Clmul.Runtime.FinishGrowFiatShamir.code) rfl
  obtain ⟨kr, hkr⟩ := runtime_placed hB (b := 48) (F := ProverX64V3Clmul.Runtime.ReserveFiatShamir.code) rfl
  obtain ⟨-, -, -, -, -, -, hmal, -, hre, -⟩ := hB.contracts.1
  have hrun := ProverAsm.Bus.X64.BalanceCallees.Scalar.add_scalar_ends hka (ProverAsm.Transcript.X64Tier.Duplex.duplex_spec hkd) hkr hkf hmal hre _ _ _ _ _ _ hl _ hpre1
  have hst1 : st1 = ⟨st1.data, Kraken.label! TranscriptTier.addScalarSym⟩ := by rw [← hpc1]
  rw [← hst1] at hrun
  refine (eventually_reaches hrun).mono fun st2 ⟨hx2, hr2⟩ ↦ ?_
  rcases hx2 with ⟨hpc2, hsp2, hpost, hhole⟩ | hx2
  swap
  · exact .inr (refused_sub (leafJob_allocs hB.list) scalar_callee (hr.trans hr1) hpc1 hr2 hx2)
  have hrsp1 : rspOf st1.data = rspOf c.m0 - BitVec.ofNat 64 (2456 + 8) := by
    rw [hsp1]
    show rspOf st.data - _ = _
    rw [hrsp]
    generalize rspOf c.m0 = x
    bv_omega
  have hN := H.sub (n := 2456) (by omega)
  have hH := H.rsp
  have hfb : (Fragment.fragBase st.data).toNat = (rspOf c.m0).toNat - 2464 := by
    have := H.sub (n := 2456 + 8) (by omega)
    rw [← hsp1, hrsp1, this]
  obtain ⟨hb1, stay1⟩ := hb.wrote hE (by omega) ⟨2528, 0, 2520, [], []⟩ (by simp) hrsp1 hdf1 hk1 (hs1.mono fun q hq ↦ .inr (.inl (by
    have hw64 := (rspOf c.m0).isLt
    rw [inRange_iff (by rw [hfb]; clear * - hw64 hH hS1; omega), hfb] at hq
    rw [hrsp, show rspOf c.m0 - 2456#64 = rspOf c.m0 - BitVec.ofNat 64 2456 from rfl, hN]
    obtain ⟨a1, a2⟩ := hq
    have a3 : q.toNat < (rspOf c.m0).toNat - 2464 + 8 := a2
    have hH1 := hH.1
    clear * - a1 a3 hH1 hS1
    omega)))
  have hg : (Transcript.observed sp x).ground = none := (ProverAsm.Transcript.X64Tier.AddRoot.observed_ground sp _).trans hs.1
  obtain ⟨pv', σ'', hb3, hs3, stay2, hreg3⟩ := hb1.sentBack hE (by omega) (Sr := TranscriptTier.addScalarStack (S0 + 80)) (by omega) hdi1 hg hpost hhole hsp2
  exact .inl ⟨hpc2.trans hret1, pv', σ'', hb3, hs3, ⟨(stay1.fr.trans stay2.fr).mono (by decide), stay1.own.trans stay2.own⟩,
    shares_keep fun q hq ↦ (hreg3 _ (hreg1 q hq).1).trans ((hreg1 q hq).2.trans ((shares_held (balancePs c.m0) st.data).regs q hq).symm)⟩

/-- **A challenge**, which `duplex` writes at `896(%rsp)`. -/
theorem Body.draw (hB : BusCalls c.rt S0 Sw c.tb c.cell offS) (hp : Placed balanceCode k) (hS : busStack S0 ≤ c.S) (hE : AtEntry c) (hb : Body c σ' lines (psBlocks c pv ++ R) 0 st.data) (hs : Sent c pv sp bytes σ' st.data)
    {jt : List (Nat × Nat)} {i j : Nat} (hc : drawCheck balanceCode jt balanceShares balanceShares.start i j = true) (hpc : st.pc = Host.addrOf (k + i)) :
    Eventually (step1 Host.exe) (fun st' ↦ st'.pc = Host.addrOf (k + j) ∧ Body c σ' lines (psBlocks c pv ++ R) 0 st'.data ∧ Sent c pv (Transcript.sampled sp).2 bytes σ' st'.data ∧
      BytesAt st'.data.dmem (bf c.m0 896) (Transcript.sampled sp).1.toBytes ∧ Stay c [(896, 920)] R st.data st'.data ∧ ∀ r, calleeSaved r = true → r ≠ .rsp → reg st'.data r = reg st.data r) st := by
  have hS1 : S0 + 73728 ≤ c.S := hS
  have hk := hb.call
  have H := hE.home
  have hrsp : rspOf st.data = rspOf c.m0 - 2456#64 := hk.rsp
  have sl : ∀ i, frameAt st.data i = bf c.m0 i := fun i ↦ by show rspOf st.data + _ = _; rw [hrsp]; rfl
  have hsite := hb.site hE hs (by omega) balanceShares.site rfl rfl
  obtain ⟨kd, hkd⟩ := transcript_placed hB (b := 2) (F := ProverX64V3Clmul.Transcript.FiatShamirStateDuplex.code) rfl
  have hrun := ProverAsm.Transcript.X64Tier.ObserveSite.draw_one hp (ProverAsm.Transcript.X64Tier.Duplex.duplex_spec hkd) (by show 296 + 8 ≤ c.S - 2456; omega)
    (show balanceShares.site.Ok from ⟨by decide, by decide, by decide, by decide, by decide⟩) hsite (shares_held _ _) hc
  have hst : st = ⟨st.data, Host.addrOf (k + i)⟩ := by rw [← hpc]
  rw [← hst] at hrun
  refine hrun.mono fun st1 ⟨hpc1, hsite1, hval, hsame, hsp1, hreg1⟩ ↦ ?_
  have hN := H.sub (n := 2456) (by omega)
  have hH := H.rsp
  have hw : ∀ w ∈ balanceShares.site.writes, w.1 + w.2 ≤ 2408 := by decide
  have hnum : (rspOf st.data).toNat = (rspOf c.m0).toNat - 2456 := by rw [hrsp]; exact hN
  have hnum1 : (rspOf st1.data).toNat = (rspOf c.m0).toNat - 2456 := by rw [hsp1, hnum]
  have hkept : Kept st.data.dmem st1.data.dmem := fun q hq ↦ by
    by_cases hx : Wr balanceShares.site (c.S - 2456) (balancePs c.m0) st.data q
    · rcases hx with hx | ⟨h1, h2⟩ | ⟨w, hw', h1, h2⟩
      · exact mapped_in (ProverAsm.Transcript.X64Tier.ProverStateAt.mapped hsite1.psAt _ List.mem_cons_self) (show InRange (balancePs c.m0) 288 q from Nat.lt_of_lt_of_le hx (by decide))
      · rw [hnum] at h1 h2
        have h3 := sub_nat (rspOf st1.data) (c.S - 2456) (by rw [hnum1]; clear * - hH hS1; omega)
        have hw64 := (rspOf c.m0).isLt
        exact mapped_in hsite1.rtPre.1.2.2 ((inRange_iff (by rw [h3, hnum1]; clear * - hH hS1 hw64; omega)).mpr (by rw [h3, hnum1]; clear * - hH hS1 h1 h2; omega))
      · have := hw w hw'
        rw [hnum] at h1 h2
        have hwr := hE.args.wrap
        exact mapped_in hsite1.frame ((inRange_iff (by rw [hnum1]; show _ + 2528 ≤ _; clear * - hwr hH hS1; omega)).mpr (by rw [hnum1]; show _ ∧ _ < _ + 2528; clear * - this h1 h2; omega))
    · rw [hsame q hx]
      exact hq
  obtain ⟨hb1, stay1⟩ := hb.wrote (δ := 0) hE (by omega) balanceShares.site hw (hsp1.trans hrsp) (hsite1.df.trans hk.df.symm) hkept hsame
  exact ⟨hpc1, hb1, ⟨hsite1.ground, hsite1.psAt⟩, by rw [← sl]; exact hval, stay1, shares_keep fun q hq ↦ (hreg1 q hq).trans ((shares_held (balancePs c.m0) st.data).regs q hq).symm⟩

end

#guard_axioms Body.sendCall
#guard_axioms Body.scalar
#guard_axioms Body.draw

end

end ProverAsm.Bus.X64.Balance.CutState

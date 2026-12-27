module

public import ProverAsm.Contract.Bus.AddScalarSite
public import ProverAsm.Transcript.X64Tier.ObserveSite.Walks
public import ProverAsm.Transcript.X64Tier.Announce.Spec
public import ProverAsm.Transcript.X64Tier.Callees
public import ProverAsm.Bus.X64.BalanceCallees.Send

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
open ProverAsm.Runtime ProverAsm.Contract.Bus.AddScalarSite ProverAsm.Contract.Bus.BalanceCallees
open ProverAsm.Statement.Commit.X64 (frameAt)
open ProverAsm.Statement.Transcript ProverAsm.Statement.TranscriptTier
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open ProverX64V3Clmul.Bus.LeafProveBalance (code)

public section

/-! ## The regions as numbers -/

theorem apart_not {a b p : BitVec 64} {n l : Nat} (h : Apart a n b l) (na : NoWrap a n) (nb : NoWrap b l)
    (h1 : InRange a n p) (h2 : InRange b l p) : False := by
  rw [inRange_iff na] at h1
  rw [inRange_iff nb] at h2
  unfold Apart at h
  omega

/-- The stack below RSP with the bytes above it ends that far above RSP. -/
theorem sum_stk {r S : Nat} (h : S ≤ r) (F : Nat) : r - S + (S + F) = r + F := by omega

/-- What the fragment writes up to the call of `send`: the Fiat-Shamir state, the stack below RSP, the spill slot. -/
def Wr1 (S : Nat) (ps : BitVec 64) (m : MachineData) (p : BitVec 64) : Prop :=
  InRange ps stateSize p ∨ ((rspOf m).toNat ≤ p.toNat + S ∧ p.toNat < (rspOf m).toNat) ∨
    ((rspOf m).toNat + 272 ≤ p.toNat ∧ p.toNat < (rspOf m).toNat + 296)

section
variable [Kraken.Labels] {rt : Runtime} {S : Nat} {σ : RtState} {sponge : Sponge} {proof : List UInt8}
  {openings : List (List UInt8)} {h : PsHeap} {x : E} {xa ps : BitVec 64} {m : MachineData}

/-- The stack and the frame do not wrap around. -/
theorem _root_.ProverAsm.Contract.Bus.AddScalarSite.SitePre.nums
    (hp : SitePre rt S σ sponge proof openings h x xa ps m) :
    S ≤ (rspOf m).toNat ∧ (rspOf m).toNat + 2528 ≤ 2 ^ 64 ∧
      (rspOf m - BitVec.ofNat 64 S).toNat = (rspOf m).toNat - S := by
  have h1 := hp.rtPre.1.1
  have hsN := Fragment.sub_toNat h1
  have h2 := hp.apart.1 _ List.mem_cons_self
  unfold NoWrap at h2
  simp only at h2
  rw [hsN, sum_stk h1] at h2
  exact ⟨h1, h2, hsN⟩

/-- The regions the fragment uses, pairwise apart. -/
theorem _root_.ProverAsm.Contract.Bus.AddScalarSite.SitePre.geo
    (hp : SitePre rt S σ sponge proof openings h x xa ps m) :
    (NoWrap (rspOf m - BitVec.ofNat 64 S) (S + 2528) ∧ NoWrap Statement.TranscriptTier.rcAddr rcSize ∧ NoWrap xa 24 ∧
      NoWrap ps 288 ∧ ∀ b ∈ h.blocks, NoWrap b.1 b.2) ∧
    (Apart (rspOf m - BitVec.ofNat 64 S) (S + 2528) Statement.TranscriptTier.rcAddr rcSize ∧
      Apart (rspOf m - BitVec.ofNat 64 S) (S + 2528) xa 24 ∧ Apart (rspOf m - BitVec.ofNat 64 S) (S + 2528) ps 288 ∧
      ∀ b ∈ h.blocks, Apart (rspOf m - BitVec.ofNat 64 S) (S + 2528) b.1 b.2) ∧
    Apart Statement.TranscriptTier.rcAddr rcSize ps 288 ∧ ∀ b ∈ h.blocks, Apart ps 288 b.1 b.2 := by
  have h1 := hp.apart
  simp only [Statement.TranscriptTier.Disjoint, List.pairwise_cons, List.mem_cons, forall_eq_or_imp] at h1
  obtain ⟨⟨a1, a2, a3, a4, a5⟩, ⟨b1, b2, b3, b4⟩, ⟨-, c2, -⟩, -, ⟨d1, -⟩⟩ := h1
  exact ⟨⟨a1, a2, a3, a4, a5⟩, ⟨b1, b2, b3, b4⟩, c2, d1⟩

/-- A byte of the stack or the frame, by its address. -/
theorem _root_.ProverAsm.Contract.Bus.AddScalarSite.SitePre.stk
    (hp : SitePre rt S σ sponge proof openings h x xa ps m) {p : BitVec 64} :
    InRange (rspOf m - BitVec.ofNat 64 S) (S + 2528) p ↔
      (rspOf m).toNat ≤ p.toNat + S ∧ p.toNat < (rspOf m).toNat + 2528 := by
  obtain ⟨h1, h2, h3⟩ := hp.nums
  rw [inRange_iff (by rw [h3, sum_stk h1]; exact h2), h3, sum_stk h1]
  omega

theorem _root_.ProverAsm.Contract.Bus.AddScalarSite.SitePre.slotN
    (hp : SitePre rt S σ sponge proof openings h x xa ps m) {o : Nat} (ho : o < 2528) :
    (frameAt m o).toNat = (rspOf m).toNat + o := by
  have := hp.nums.2.1
  exact toNat_add_ofNat _ _ (by omega)

/-- **What is written before `send` is held**: a byte of data memory, not the runtime's, in no GOT slot, in no block and
in neither `Vec`'s header. -/
theorem _root_.ProverAsm.Contract.Bus.AddScalarSite.SitePre.held
    (hp : SitePre rt S σ sponge proof openings h x xa ps m) {p : BitVec 64} (hw : Wr1 S ps m p) :
    ¬ σ.own p ∧ (∀ l ∈ runtimeSyms, ∀ i < 8, gotAddr l + BitVec.ofNat 64 i ≠ p) ∧
      (∀ b ∈ h.blocks, ¬ InRange b.1 b.2 p) ∧ ¬ InRange (ps + BitVec.ofNat 64 240) 48 p := by
  obtain ⟨n1, n2, n3⟩ := hp.nums
  obtain ⟨⟨w1, w2, w3, w4, w5⟩, ⟨a1, a2, a3, a4⟩, a5, a6⟩ := hp.geo
  have hSS : stateSize = 240 := rfl
  have hin240 : InRange (ps + BitVec.ofNat 64 240) 48 p → InRange ps 288 p ∧ ps.toNat + 240 ≤ p.toNat := fun hi => by
    have w4' : ps.toNat + 288 ≤ 2 ^ 64 := w4
    have hN := toNat_add_ofNat ps 240 (by omega)
    rw [inRange_iff (by rw [hN]; omega), hN] at hi
    rw [inRange_iff w4']
    omega
  rcases hw with hw | hw
  · have h1 : InRange ps 288 p := InRange.mono hw (by decide)
    refine ⟨hp.own p ⟨(ps, psSize), by simp, h1⟩, fun l hl i hi he => hp.gotPs l hl i hi (by rw [he]; exact h1),
      fun b hb hc => apart_not (a6 b hb) w4 (w5 b hb) h1 hc, fun hc => ?_⟩
    have h2 := (hin240 hc).2
    have w4' : ps.toNat + 288 ≤ 2 ^ 64 := w4
    rw [inRange_iff (by omega)] at hw
    omega
  · have h1 : InRange (rspOf m - BitVec.ofNat 64 S) (S + 2528) p := hp.stk.mpr (by omega)
    have h2 : scratchRet m S p ∨ InRange (rspOf m) 2528 p := by
      rcases hw with hw | hw
      · refine .inl ?_
        unfold scratchRet
        rw [inRange_iff (by rw [n3]; omega), n3]
        omega
      · refine .inr ?_
        rw [inRange_iff n2]
        omega
    refine ⟨?_, fun l hl i hi he => ?_, fun b hb hc => apart_not (a4 b hb) w1 (w5 b hb) h1 hc,
      fun hc => apart_not a3 w1 w4 h1 (hin240 hc).1⟩
    · rcases h2 with h2 | h2
      · exact hp.rtPre.2.2.2.1 p h2
      · exact hp.own p ⟨(rspOf m, frameBytes), by simp, h2⟩
    · rcases h2 with h2 | h2
      · exact hp.rtPre.2.2.2.2.2 l hl i hi (by rw [he]; exact h2)
      · exact hp.got l hl i hi (by rw [he]; exact h2)

omit [Kraken.Labels] in
/-- The `ProverState`'s blocks are live. -/
theorem blocks_live {d : DataMem} {a : BitVec 64} (hps : ProverStateAt σ d a sponge proof openings h) :
    ∀ b ∈ h.blocks, b ∈ σ.live := by
  obtain ⟨-, hpf, -, hob, hlen, hsl, -⟩ := hps
  intro b hb
  simp only [PsHeap.blocks, List.mem_append, List.mem_flatMap] at hb
  rcases hb with (hb | hb) | ⟨v, hv, hb⟩
  · exact (hpf.2.1 b hb).1
  · exact (hob b hb).1
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hv
    exact ((hsl i (hlen ▸ hi) hi).2.1 b hb).1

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

/-- **The spilled words are the scalar's bytes.** -/
theorem _root_.ProverAsm.Contract.Bus.AddScalarSite.SitePre.spilled
    (hp : SitePre rt S σ sponge proof openings h x xa ps m) {d : MachineData}
    (hs : ∀ t < 3, ∀ i < 8, d.dmem.get? (frameAt m (272 + 8 * t + i)) = some (Sym.byteOf (limbW m xa t) i)) :
    BytesAt d.dmem (frameAt m 272) x.toBytes := by
  intro i hi
  have hi' : i < 24 := by rwa [NativeProver.Transcript.length_toBytes] at hi
  have h1 := hs (i / 8) (by omega) (i % 8) (by omega)
  have h2 := Announce.bytes_of_wordAt (hp.limb (t := i / 8) (by omega)) (i := i % 8) (by omega)
  rw [addr_add, show 8 * (i / 8) + i % 8 = i by omega] at h2
  rw [show 272 + 8 * (i / 8) + i % 8 = 272 + i by omega, ← Init.frame_add] at h1
  exact h1.trans (h2.symm.trans (hp.xAt i hi))

/-- The ghosts of both cuts. -/
def gO (m : MachineData) (xa ps : BitVec 64) (j : Nat) : BitVec 64 :=
  if j = 17 then Fragment.fragBase m else if j = 18 then xa else if j = 19 then ps else
    if j = 20 then reg m .rbp else if j = 21 then reg m .r13 else if j = 22 then reg m .r14 else limbW m xa (j - 23)

/-- The state between the two calls. -/
structure Mid (S : Nat) (sponge : Sponge) (x : E) (xa ps : BitVec 64) (m d : MachineData) : Prop where
  df : d.df = false
  regs : ∀ r ∈ keptRegs, reg d r = reg m r
  rsp : rspOf d = rspOf m
  words : ∀ q ∈ wordsR, d.regs.get64 q.1 = limbW m xa q.2
  fs : FsAt d.dmem ps (observed sponge x)
  kept : Kept m.dmem d.dmem
  same : SameOutside m.dmem d.dmem (Wr1 S ps m)

/-- **What the fragment writes before `send` keeps what `send` needs**: its precondition at the call. -/
theorem _root_.ProverAsm.Contract.Bus.AddScalarSite.SitePre.send_pre
    (hp : SitePre rt S σ sponge proof openings h x xa ps m) (hS : 16 ≤ S) {d : MachineData}
    {sponge' : Sponge} (hdf : d.df = false) (hrsp : rspOf d = Fragment.fragBase m) (hrdi : reg d .rdi = ps)
    (hrsi : reg d .rsi = frameAt m 272) (hk : Kept m.dmem d.dmem) (hs : SameOutside m.dmem d.dmem (Wr1 S ps m))
    (hfs : FsAt d.dmem ps sponge') (hx : BytesAt d.dmem (frameAt m 272) x.toBytes) :
    SendPre rt (S - 8) σ sponge' proof openings h x.toBytes d := by
  obtain ⟨n1, n2, n3⟩ := hp.nums
  obtain ⟨⟨w1, w2, w3, w4, w5⟩, ⟨a1, a2, a3, a4⟩, a5, a6⟩ := hp.geo
  have hal := hp.align
  obtain ⟨hstk, hinv, hla, hown, hgot, hoff⟩ := hp.rtPre
  have hfb := Fragment.fragBase_toNat (m := m) (by omega)
  have hbase : rspOf d - BitVec.ofNat 64 (S - 8) = rspOf m - BitVec.ofNat 64 S := by
    refine BitVec.eq_of_toNat_eq ?_
    rw [Fragment.sub_toNat (by rw [hrsp, hfb]; omega), hrsp, hfb, n3]
    omega
  have hlen : S - 8 + 8 = S := by omega
  have hslotN := hp.slotN (o := 272) (by decide)
  -- the call's stack is a part of the fragment's
  have hsub : ∀ p, InRange (rspOf m - BitVec.ofNat 64 S) S p → scratchRet m S p := fun p hq =>
    InRange.mono hq (by omega)
  have hsubF : ∀ p, InRange (rspOf m - BitVec.ofNat 64 S) S p →
      InRange (rspOf m - BitVec.ofNat 64 S) (S + 2528) p := fun p hq => InRange.mono hq (by omega)
  have hslotF : ∀ p, InRange (frameAt m 272) 24 p → InRange (rspOf m) 2528 p := fun p hq => by
    rw [inRange_iff (by rw [hslotN]; omega), hslotN] at hq
    rw [inRange_iff n2]
    omega
  have hSC : scalarSize = 24 := rfl
  refine ⟨⟨hdf, by rw [hrsp, hfb]; omega, ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩,
    NativeProver.Transcript.length_toBytes x, by rw [hrsi]; exact hx⟩
  · rw [hrsp, hfb]; omega
  · rw [hrsp, hfb]; omega
  · rw [hbase, hlen]
    exact fun i hi => hk _ (hstk.2.2 i (by omega))
  · exact rt.inv_frame σ _ _ hinv fun p hq => hs p fun hc => (hp.held hc).1 hq
  · exact LibcWitness.LiveApart.kept hla hk
  · intro p hq
    unfold scratchRet at hq
    rw [hbase, hlen] at hq
    exact hown p (hsub p hq)
  · exact LibcWitness.GotSlots.frame hgot fun l hl i hi => hs _ fun hc => (hp.held hc).2.1 l hl i hi rfl
  · intro l hl i hi hq
    unfold scratchRet at hq
    rw [hbase, hlen] at hq
    exact hoff l hl i hi (hsub _ hq)
  · rw [hrdi]
    refine ProverStateAt.keep_fs_rt hp.psAt hfs hs (fun p hq => ⟨(hp.held hq).2.2.2, ?_⟩) fun b hb => ?_
    · rintro ⟨b, hb, hin⟩
      exact (hp.held hq).2.2.1 b hb hin
    · exact blocks_live hp.psAt b hb
  · rw [hrdi, hrsi]
    have hstkR : stackRegion d (S - 8) = (rspOf m - BitVec.ofNat 64 S, S) := by
      unfold stackRegion
      rw [hbase, hlen]
    rw [hstkR]
    simp only [Statement.TranscriptTier.Disjoint, List.cons_append, List.nil_append, List.pairwise_cons,
      List.mem_cons, forall_eq_or_imp]
    unfold Apart at a3 a4 ⊢
    have hpsd := hp.psAt.2.2.2.2.2.2
    have w1' : (rspOf m - BitVec.ofNat 64 S).toNat + (S + 2528) ≤ 2 ^ 64 := w1
    rw [n3, sum_stk n1] at a3 w1'
    simp only [n3, sum_stk n1] at a4
    rw [n3]
    rw [hslotN]
    refine ⟨⟨?_, ?_, w4, w5⟩, ⟨?_, ?_, fun b hb => ?_⟩, ⟨?_, fun b hb => ?_⟩, fun b hb => a6 b hb, ?_⟩
    · unfold NoWrap; rw [n3]; omega
    · unfold NoWrap; rw [hslotN]; omega
    · left; omega
    · have hPS : psSize = 288 := rfl
      omega
    · have := a4 b hb
      omega
    · have hPS : psSize = 288 := rfl
      omega
    · have := a4 b hb
      omega
    · exact (List.pairwise_cons.mp hpsd.2).2
  · rw [hrdi, hrsi]
    rintro p ⟨r, hr, hin⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact hp.own p ⟨(ps, psSize), by simp, hin⟩
    · exact hp.own p ⟨(rspOf m, frameBytes), by simp, hslotF p hin⟩
  · rw [hrdi]
    exact hp.gotPs

end

/-! ## The walks -/

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ : RtState} {sponge : Sponge} {proof : List UInt8}
  {openings : List (List UInt8)} {h : PsHeap} {x : E} {xa ps : BitVec 64} {m : MachineData}

omit [Host] in
/-- What a walk writes, by address: the return slot and the spill slot. -/
theorem lim_num {env : Env} (h0 : env.regions[0]? = some (Fragment.fragBase m, 2536)) (h8 : 8 ≤ (rspOf m).toNat)
    {a : BitVec 64} (ha : InLim env lim a) : ((rspOf m).toNat ≤ a.toNat + 8 ∧ a.toNat < (rspOf m).toNat) ∨
      ((rspOf m).toNat + 272 ≤ a.toNat ∧ a.toNat < (rspOf m).toNat + 296) := by
  obtain ⟨q, hq, b, sz, hb, h1, h2⟩ := ha
  have hq0 : q.1 = 0 := by
    have : ∀ q ∈ lim, q.1 = 0 := by decide
    exact this q hq
  rw [hq0, h0, Option.some.injEq, Prod.mk.injEq] at hb
  obtain ⟨rfl, -⟩ := hb
  rw [Fragment.fragBase_toNat h8] at h1 h2
  simp only [lim, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl <;> simp only at h1 h2 <;> omega

/-- The spilled words after a walk. -/
theorem spill {env : Env} (h0 : env.regions[0]? = some (Fragment.fragBase m, 2536)) {T : SState} {d : MachineData}
    (hm : Match env T d) {q : Nat → Sym} (hq : ∀ t < 3, (q t).eval env = limbW m xa t)
    (hw : ∀ t < 3, ∀ i < 8, findWrite 0 (280 + 8 * t + i) T.mem = some (q t, i)) :
    ∀ t < 3, ∀ i < 8, d.dmem.get? (frameAt m (272 + 8 * t + i)) = some (Sym.byteOf (limbW m xa t) i) := by
  intro t ht i hi
  have h1 := hm.bytesAt_write h0 (o := 280 + 8 * t) (n := 8) (by omega) (hw t ht) i (by simpa using hi)
  rw [addr_add, Init.frag_at m (by omega), show 280 + 8 * t + i - 8 = 272 + 8 * t + i by omega] at h1
  rw [h1, ← hq t ht]
  simp

/-- The frame region is data memory. -/
theorem _root_.ProverAsm.Contract.Bus.AddScalarSite.SitePre.frame_some
    (hp : SitePre rt S σ sponge proof openings h x xa ps m) (hS : 8 ≤ S) :
    ∀ i < 2536, (m.dmem.get? (Fragment.fragBase m + BitVec.ofNat 64 i)).isSome := fun i hi => by
  obtain ⟨n1, n2, n3⟩ := hp.nums
  by_cases h8 : 8 ≤ i
  · rw [Init.frag_at m h8]
    exact hp.frame _ (by have : frameBytes = 2528 := rfl; omega)
  · have h1 := hp.rtPre.1.2.2 (S - 8 + i) (by omega)
    rwa [show rspOf m - BitVec.ofNat 64 S + BitVec.ofNat 64 (S - 8 + i) = Fragment.fragBase m + BitVec.ofNat 64 i from
      BitVec.eq_of_toNat_eq (by
        rw [toNat_add_ofNat _ _ (by rw [n3]; omega), n3,
          toNat_add_ofNat _ _ (by rw [Fragment.fragBase_toNat (by omega)]; omega),
          Fragment.fragBase_toNat (by omega)]
        omega)] at h1

/-- **`observe` at its call.** -/
theorem observe_step (hp : Placed code k) (hO : ObserveSpec) (hSo : observeStack + 16 ≤ S)
    (h1 : SitePre rt S σ sponge proof openings h x xa ps m) :
    Eventually (step1 Host.exe) (fun st ↦ st.pc = Host.addrOf (k + 5919) ∧ Mid S sponge x xa ps m st.data)
      ⟨m, Host.addrOf (k + 5909)⟩ := by
  have hOS : observeStack = 344 := rfl
  obtain ⟨n1, n2, n3⟩ := h1.nums
  obtain ⟨⟨w1, w2, w3, w4, w5⟩, ⟨a1, a2, a3, a4⟩, a5, a6⟩ := h1.geo
  have hfb := Fragment.fragBase_toNat (m := m) (by omega)
  obtain ⟨g, hge⟩ : ∃ g, g = gO m xa ps := ⟨_, rfl⟩
  have hreg : (cO.envAt k g m).regions = [(Fragment.fragBase m, 2536), (xa, 24)] := by rw [hge]; rfl
  have hv : ∀ j, (Sym.var j).eval (cO.envAt k g m) = gO m xa ps j := by rw [hge]; exact fun _ => rfl
  have h0 : (cO.envAt k g m).regions[0]? = some (Fragment.fragBase m, 2536) := by rw [hreg]; rfl
  have hr1 : (cO.envAt k g m).regions[1]? = some (xa, 24) := by rw [hreg]; rfl
  have hb0 : (cO.envAt k g m).base 0 = Fragment.fragBase m := Env.base_eq h0
  have hb1 : (cO.envAt k g m).base 1 = xa := Env.base_eq hr1
  have hptr : ∀ o : Nat, 8 ≤ o → (Sym.ptr 0 (o : Int)).eval (cO.envAt k g m) = frameAt m (o - 8) := fun o ho => by
    show (cO.envAt k g m).base 0 + BitVec.ofInt 64 (o : Int) = _
    rw [hb0, BitVec.ofInt_natCast]
    exact Init.frag_at m ho
  have hxmap : Mapped m.dmem xa 24 := fun i hi =>
    BytesAt.mapped h1.xAt i (by rw [NativeProver.Transcript.length_toBytes]; exact hi)
  have hapx : Apart (Fragment.fragBase m) 2536 xa 24 := by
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
  have hw : ∀ (o : Nat) (a : BitVec 64), ProverAsm.Runtime.WordAt m.dmem (frameAt m o) 8 a.toNat → ∀ i < 8,
      m.dmem.get? (Fragment.fragBase m + BitVec.ofNat 64 (o + 8 + i)) = some (Sym.byteOf a i) := fun o a ha i hi => by
    have h2 := Announce.bytes_of_wordAt ha hi
    rw [Init.frame_add, BitVec.ofNat_toNat, BitVec.setWidth_eq] at h2
    rw [Init.frag_at m (by omega), show o + 8 + i - 8 = o + i by omega]
    exact h2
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
      · refine Eq.trans ?_ ((hw 56 xa h1.argX i hi).trans (congrArg (fun a => some (Sym.byteOf a i)) ?_))
        · exact congrArg (fun a => m.dmem.get? (a + BitVec.ofNat 64 (64 + i))) hb0
        · show xa = (cO.envAt k g m).base 1 + BitVec.ofInt 64 0
          rw [hb1]
          exact (BitVec.add_zero _).symm
      · refine Eq.trans ?_ ((hw 2520 ps h1.argPs i hi).trans (congrArg (fun a => some (Sym.byteOf a i)) (hv 19).symm))
        exact congrArg (fun a => m.dmem.get? (a + BitVec.ofNat 64 (2528 + i))) hb0
  refine walk_then hp wO hwfE ⟨rfl, trivial⟩ (st := ⟨m, Host.addrOf (k + 5909)⟩) rfl hmatch
    ⟨fun st1 ⟨hm, _, hpc1⟩ => ?_, trivial⟩
  obtain ⟨l1, l2, l3, l4, l5⟩ := wO_ok
  have hk1 := hm.kept_ro hwfE
  have hs1 : SameOutside m.dmem st1.data.dmem (Wr1 S ps m) := (hm.sameOutside_within hwfE l1).mono fun a ha => by
    rcases lim_num h0 (by omega) ha with ha | ha
    · exact .inr (.inl (by omega))
    · exact .inr (.inr ha)
  have hrdi : reg st1.data .rdi = ps := (hm.regs _ _ (l2 (.rdi, .var 19) (by simp [argsS]))).trans (hv 19)
  have hrsi : reg st1.data .rsi = frameAt m 272 :=
    (hm.regs _ _ (l2 (.rsi, .ptr 0 280) (by simp [argsS]))).trans (hptr 280 (by decide))
  have hrsp : rspOf st1.data = Fragment.fragBase m := by
    refine (hm.regs _ _ (l2 (.rsp, .ptr 0 0) (by simp [argsS]))).trans ?_
    show (cO.envAt k g m).base 0 + BitVec.ofInt 64 0 = _
    rw [hb0]
    exact BitVec.add_zero _
  have hld : ∀ t < 3, (Sym.load 1 (8 * t) 8).eval (cO.envAt k g m) = limbW m xa t := fun t ht => by
    show (cO.envAt k g m).load 1 (8 * t) 8 = _
    refine load_of_wordAt ?_
    rw [hb1]
    exact h1.limb ht
  have hx1 := h1.spilled (spill h0 hm hld l5)
  have hfs1 : FsAt st1.data.dmem ps sponge := by
    refine FsAt.keep h1.psAt.1 (hm.sameOutside_within hwfE l1) fun i hi ha => ?_
    have hin : InRange ps 288 (ps + BitVec.ofNat 64 i) :=
      inRange_add _ (Nat.lt_of_lt_of_le hi (by decide))
    refine apart_not a3 w1 w4 (h1.stk.mpr ?_) hin
    have := lim_num h0 (by omega) ha
    omega
  have hsubN : (rspOf st1.data - BitVec.ofNat 64 observeStack).toNat = (rspOf m).toNat - 352 := by
    rw [hrsp, hOS, Fragment.sub_toNat (by rw [hfb]; omega), hfb]
    omega
  have hslotN := h1.slotN (o := 272) (by decide)
  have hrc1 : RcAt st1.data.dmem := by
    refine BytesAt.keep h1.rc (hm.sameOutside_within hwfE l1) fun i hi ha => ?_
    have hi' : i < rcSize := Init.length_rc ▸ hi
    refine apart_not a1 w1 w2 (h1.stk.mpr ?_) (inRange_add _ hi')
    have := lim_num h0 (by omega) ha
    omega
  have hpre : ObservePre sponge x st1.data := by
    refine ⟨hm.df.trans h1.df, ⟨by rw [hrsp, hfb]; omega, by rw [hrsp, hfb]; omega, fun i hi => ?_⟩, hrc1,
      by rw [hrdi]; exact hfs1, h1.ground, by rw [hrsi]; exact hx1, ?_⟩
    · refine hk1 _ ?_
      have h2 := h1.rtPre.1.2.2 (S - 352 + i) (by omega)
      rwa [show rspOf m - BitVec.ofNat 64 S + BitVec.ofNat 64 (S - 352 + i) =
        rspOf st1.data - BitVec.ofNat 64 observeStack + BitVec.ofNat 64 i from BitVec.eq_of_toNat_eq (by
          rw [toNat_add_ofNat _ _ (by rw [n3]; omega), n3, toNat_add_ofNat _ _ (by rw [hsubN]; omega), hsubN]
          omega)] at h2
    · show Statement.TranscriptTier.Disjoint [(rspOf st1.data - BitVec.ofNat 64 observeStack, observeStack + 8),
        (Statement.TranscriptTier.rcAddr, rcSize), (reg st1.data .rdi, stateSize), (reg st1.data .rsi, scalarSize)]
      rw [hrdi, hrsi]
      have hSS : stateSize = 240 := rfl
      have hXS : scalarSize = 24 := rfl
      have hRS : rcSize = 192 := rfl
      unfold Apart at a1 a3 a5
      unfold NoWrap at w2 w4
      rw [n3, sum_stk n1] at a1 a3
      generalize Statement.TranscriptTier.rcAddr = rc at w2 a1 a5 ⊢
      generalize rspOf st1.data - BitVec.ofNat 64 observeStack = sb at hsubN ⊢
      refine disjoint4_iff.mpr ⟨⟨?_, w2, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        (first | unfold NoWrap | unfold Apart) <;> omega
  refine call_leaf hpc1 (hO sponge x) hpre fun st2 hpc2 hsp2 hq => .done _ ⟨hpc2, ?_⟩
  obtain ⟨hfs2, hso, hsv, hdf2⟩ := hq
  rw [hrdi] at hfs2 hso
  refine ⟨hdf2, fun r hr => ?_, ?_, fun q hq => ?_, hfs2, fun p h2 => hsv.2 p (hk1 p h2),
    (hs1.trans hso).mono fun p h2 => ?_⟩
  · have h2 : ∀ r ∈ keptRegs, calleeSaved r = true := by decide
    refine (hsv.1 r (h2 r hr)).trans ?_
    simp only [keptRegs, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact (hm.regs _ _ (l3 (.rbp, .var 20) (by simp [keptS]))).trans (hv 20)
    · exact (hm.regs _ _ (l3 (.r13, .var 21) (by simp [keptS]))).trans (hv 21)
    · exact (hm.regs _ _ (l3 (.r14, .var 22) (by simp [keptS]))).trans (hv 22)
  · rw [hsp2, hrsp]
    exact BitVec.sub_add_cancel _ _
  · have h2 : ∀ q ∈ wordsR, calleeSaved q.1 = true ∧ q.2 < 3 := by decide
    exact (hsv.1 q.1 (h2 q hq).1).trans ((hm.regs _ _ (l4 q hq)).trans (hld q.2 (h2 q hq).2))
  · rcases h2 with h2 | h2 | h2
    · exact h2
    · exact .inl h2
    · refine .inr (.inl ?_)
      unfold scratch at h2
      rw [inRange_iff (by rw [hsubN]; omega), hsubN] at h2
      omega

/-- **`send` at its call.** -/
theorem send_step (hp : Placed code k) (hSe : SendSpec rt (S - 8)) (hS : 16 ≤ S)
    (h1 : SitePre rt S σ sponge proof openings h x xa ps m) {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + 5919)) (hd : Mid S sponge x xa ps m st.data) :
    Eventually (step1 Host.exe) (fun st ↦ (st.pc = Host.addrOf (k + 5925) ∧
      ∃ σ' pv, SitePost rt S σ sponge proof openings h x ps m st.data σ' pv) ∨ AtStop st) st := by
  obtain ⟨n1, n2, n3⟩ := h1.nums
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
  have hargPs : ∀ i < 8, st.data.dmem.get? (Fragment.fragBase m + BitVec.ofNat 64 (2528 + i)) =
      some (Sym.byteOf ps i) := fun i hi => by
    have h2 := Announce.bytes_of_wordAt h1.argPs hi
    rw [Init.frame_add, BitVec.ofNat_toNat, BitVec.setWidth_eq] at h2
    rw [Init.frag_at m (by omega), show 2528 + i - 8 = 2520 + i by omega]
    refine (hd.same _ fun hc => ?_).trans h2
    have hN := h1.slotN (o := 2520 + i) (by omega)
    obtain ⟨⟨w1, w2, w3, w4, w5⟩, ⟨a1, a2, a3, a4⟩, a5, a6⟩ := h1.geo
    rcases hc with hc | hc | hc
    · exact apart_not a3 w1 w4 (h1.stk.mpr (by omega)) (InRange.mono hc (by decide))
    · omega
    · omega
  have hmatch : Match (cS.envAt k g st.data) cS.S st.data := by
    refine Cut2.match_of (fun q hq => ?_) (fun w hw' i hi => ?_) (fun q hq => by simp [cS] at hq)
      (fun q hq => by simp [cS] at hq) (fun q hq => by simp [cS] at hq) (fun q hq => by simp [cS] at hq)
    · simp only [cS, keptS, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · show rspOf st.data = (cS.envAt k g st.data).base 0 + BitVec.ofInt 64 8
        rw [hb0, hd.rsp]
        exact (BitVec.sub_add_cancel _ _).symm
      · exact (hd.regs .rbp (by simp [keptRegs])).trans (hv 20).symm
      · exact (hd.regs .r13 (by simp [keptRegs])).trans (hv 21).symm
      · exact (hd.regs .r14 (by simp [keptRegs])).trans (hv 22).symm
      · exact (hd.words (.rbx, 0) (by simp [wordsR])).trans (hvw 0 (by decide)).symm
      · exact (hd.words (.r15, 1) (by simp [wordsR])).trans (hvw 1 (by decide)).symm
      · exact (hd.words (.r12, 2) (by simp [wordsR])).trans (hvw 2 (by decide)).symm
    · simp only [cS, List.mem_cons, List.not_mem_nil, or_false] at hw'
      subst hw'
      refine Eq.trans ?_ ((hargPs i hi).trans (congrArg (fun a => some (Sym.byteOf a i)) (hv 19).symm))
      exact congrArg (fun a => st.data.dmem.get? (a + BitVec.ofNat 64 (2528 + i))) hb0
  refine walk_then hp wS hwfE ⟨rfl, trivial⟩ hpc hmatch ⟨fun st1 ⟨hm, _, hpc1⟩ => ?_, trivial⟩
  obtain ⟨l1, l2, l3, l5⟩ := wS_ok
  have hk1 : Kept m.dmem st1.data.dmem := fun p h2 => hm.kept_ro hwfE p (hd.kept p h2)
  have hlim : ∀ a, InLim (cS.envAt k g st.data) lim a → Wr1 S ps m a := fun a ha => by
    rcases lim_num h0 (by omega) ha with ha | ha
    · exact .inr (.inl (by omega))
    · exact .inr (.inr ha)
  have hs1 : SameOutside m.dmem st1.data.dmem (Wr1 S ps m) :=
    (hd.same.trans (hm.sameOutside_within hwfE l1)).mono fun a ha => ha.elim id (hlim a)
  have hrdi : reg st1.data .rdi = ps := (hm.regs _ _ (l2 (.rdi, .var 19) (by simp [argsS]))).trans (hv 19)
  have hrsi : reg st1.data .rsi = frameAt m 272 := by
    refine (hm.regs _ _ (l2 (.rsi, .ptr 0 280) (by simp [argsS]))).trans ?_
    show (cS.envAt k g st.data).base 0 + BitVec.ofInt 64 ((280 : Nat) : Int) = _
    rw [hb0, BitVec.ofInt_natCast]
    exact Init.frag_at m (by decide)
  have hrsp : rspOf st1.data = Fragment.fragBase m := by
    refine (hm.regs _ _ (l2 (.rsp, .ptr 0 0) (by simp [argsS]))).trans ?_
    show (cS.envAt k g st.data).base 0 + BitVec.ofInt 64 0 = _
    rw [hb0]
    exact BitVec.add_zero _
  have hfs1 : FsAt st1.data.dmem ps (observed sponge x) := by
    obtain ⟨⟨w1, w2, w3, w4, w5⟩, ⟨a1, a2, a3, a4⟩, a5, a6⟩ := h1.geo
    refine FsAt.keep hd.fs (hm.sameOutside_within hwfE l1) fun i hi ha => ?_
    refine apart_not a3 w1 w4 (h1.stk.mpr ?_) (inRange_add _ (Nat.lt_of_lt_of_le hi (by decide)))
    have := lim_num h0 (by omega) ha
    omega
  have hpre := h1.send_pre hS (hm.df.trans hd.df) hrsp hrdi hrsi hk1 hs1 hfs1
    (h1.spilled (spill h0 hm (q := fun t => .var (23 + t)) hvw l5))
  refine call_leafS hpc1 (hSe σ (observed sponge x) proof openings h x.toBytes) hpre
    (fun st2 hpc2 hsp2 hq => .done _ (.inl ⟨hpc2, ?_⟩)) fun st2 hs => .done _ (.inr hs)
  obtain ⟨σ', pv, ⟨hsv, hinv, hla, hso, hown, hgot, hth⟩, hps, hlive, hmoved, hno, -, hdf2⟩ := hq
  rw [hrdi] at hso hown hps hno
  have hnone : ∀ p, (st1.data.dmem.get? p).isNone → (m.dmem.get? p).isNone := fun p hn => by
    cases hc : m.dmem.get? p with
    | none => rfl
    | some y =>
      have := hk1 p (by rw [hc]; rfl)
      rw [Option.isNone_iff_eq_none.mp hn] at this
      cases this
  refine ⟨σ', pv, hdf2, ?_, fun r hr => ?_, hinv, hla, hgot, hth, fun p hp => ?_, hps, hlive, ?_,
    fun p h2 h3 => hsv.2 p h2 (hk1 p h3), (hs1.trans hso).mono fun p h2 => ?_⟩
  · rw [hsp2, hrsp]
    exact BitVec.sub_add_cancel _ _
  · have h2 : ∀ r ∈ keptRegs, calleeSaved r = true := by decide
    refine (hsv.1 r (h2 r hr)).trans ?_
    simp only [keptRegs, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact (hm.regs _ _ (l3 (.rbp, .var 20) (by simp [keptS]))).trans (hv 20)
    · exact (hm.regs _ _ (l3 (.r13, .var 21) (by simp [keptS]))).trans (hv 21)
    · exact (hm.regs _ _ (l3 (.r14, .var 22) (by simp [keptS]))).trans (hv 22)
  · rcases hown p hp with h2 | h2 | h2 | h2 | h2
    · exact .inl h2
    · exact .inr (.inl (hnone p h2))
    · exact absurd hp (hno p ⟨_, List.mem_singleton_self _, h2⟩)
    · exact .inr (.inr h2)
    · exact h2.elim
  · refine hmoved.imp_right fun h2 b hb i hi => ?_
    exact ((h2 b hb).2.2 i hi).1.imp_right (.imp_left (hnone _))
  · rcases h2 with (h2 | h2 | h2) | h2 | h2 | (h2 | h2 | h2) | h2
    · exact .inr (.inr (.inr (.inr (.inl (InRange.mono h2 (by decide))))))
    · refine .inr (.inr (.inl ?_))
      unfold scratch
      rw [inRange_iff (by rw [n3]; omega), n3]
      omega
    · refine .inr (.inr (.inr (.inl ?_)))
      have hN := h1.slotN (o := 272) (by decide)
      rw [inRange_iff (by rw [hN]; show _ + 24 ≤ _; omega), hN]
      exact h2
    · exact .inl h2
    · refine .inr (.inr (.inl ?_))
      unfold scratch at h2 ⊢
      have hbase : rspOf st1.data - BitVec.ofNat 64 (S - 8) = rspOf m - BitVec.ofNat 64 S := by
        refine BitVec.eq_of_toNat_eq ?_
        rw [Fragment.sub_toNat (by rw [hrsp, hfb]; omega), hrsp, hfb, n3]
        omega
      rw [hbase] at h2
      exact InRange.mono h2 (by omega)
    · exact .inr (.inr (.inr (.inr (.inl h2))))
    · exact .inr (.inr (.inr (.inr (.inr h2))))
    · exact h2.elim
    · exact .inr (.inl (hnone p h2))

/-- **The inlined `add_scalar` of `prove_balance`**: the scalar observed and appended, or a stop in the allocator, given
`observe`'s and `send`'s contracts. -/
theorem site_spec (hp : Placed code k) (hO : ObserveSpec) (hSe : SendSpec rt (S - 8)) (hSo : observeStack + 16 ≤ S)
    (h1 : SitePre rt S σ sponge proof openings h x xa ps m) :
    Eventually (step1 Host.exe) (fun st ↦ (st.pc = Host.addrOf (k + 5925) ∧
      ∃ σ' pv, SitePost rt S σ sponge proof openings h x ps m st.data σ' pv) ∨ AtStop st)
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
      ∃ σ' pv, SitePost rt S σ sponge proof openings h x ps m st.data σ' pv) ∨ AtStop st)
      ⟨m, Host.addrOf (k + 5909)⟩ :=
  site_spec hp (Callees.observe_spec_placed hpo hpd)
    (ProverAsm.Bus.X64.BalanceCallees.Send.send_spec hps
      (ProverAsm.Runtime.X64.ReserveFs.reserve_fs_spec hpr hpf hmal hre (Nat.le_refl _)) (by omega)) hSo h1

#guard_axioms site_spec
#guard_axioms site_spec_placed

end

end

end ProverAsm.Transcript.X64Tier.ObserveSite

module

public import ProverAsm.Layout.X64.Build.S3
public import ProverX64V3Clmul.Runtime.DispKit.DoneRt
public import ProverX64V3Clmul.Runtime.DispKit.Spec

/-!
# A dispatch inline in the build fragment, through lane B's dispatch kit

The fragment's dispatches (D1 to D5) run the pool's dispatch sequence inline: `IN_TASK` checked and set, `TOPOLOGY`,
the inline path or `POOL`, the dispatch lock, the job's words, the wake loop, `drain`, the join. Lane B's dispatch
kit (`ProverX64V3Clmul.DispKit`) proves that sequence for any site that gives its numbers (`DispSite`) and its walks'
checks (`DispCode`), from the head (`AtHeadK`) to the dispatch's end (`AtDoneK`). This module fits the kit to the
fragment, once for every dispatch:

- `bctx`: the kit's context of a dispatch in the fragment: the kit's frame from `8` bytes below the fragment's
  frame (RSP `fragBase + 8` at a cut, the kit's `16`) over the fragment's frame (`K.fsz = bFsz`), the callees' stack
  the `S - 16` bytes below it; `bframeOk`: its numbers (`FrameOk`) from `BuildPre`; `bstk`: the kit's call's stack
  is the start's stack below the frame or the fragment's frame;
- `runOk_done`: **the runtime along the fragment after a dispatch**: from the kit's end, the runtime along the
  fragment `R` at the head (any `R` that meets `RunOk`, and reads only memory) holds after the dispatch
  (`RunOk.dispatch`), the kit's end a call that dispatches (`atDone_dispatchRt`) whose writes are the
  fragment's frame, the start's stack, the pool's memory, the runtime's memory and the job's output `Bf`.

A site then states its walks' checks (`DispCode`) and its job's contract in the kit's shape (`DispPost`), and
rebuilds its cut at the dispatch's end from `AtDoneK`'s registers and slots.
-/

namespace ProverAsm.Layout.X64.Build

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Build.X64 ProverAsm.Contract.Layout
open ProverX64V3Clmul.DispKit
open ProverAsm.Commit.X64 (InRange.exists)

set_option Elab.async false

@[expose] public section

section
variable [Kraken.Labels]

/-- The kit's frame for a dispatch in the fragment: the fragment's frame's `2896` bytes from `fragBase` and the `8`
bytes below it, where a call from a cut pushes its return address. -/
abbrev bFsz : Nat := 2904

/-- **The kit's context of a dispatch in the fragment**, `S` bytes of stack below the start's RSP, `IN_TASK` at
`it`, `WORKER_ID` holding `w0`: the kit's frame from `8` bytes below the fragment's frame, the callees' stack the
`S - 16` bytes below it. -/
def bctx (rt : Runtime) (S T : Nat) (pool wp cell it : BitVec 64) (w0 : Nat) (sc : Scratches) (m0 : MachineData) :
    DispCtx :=
  ⟨rt, ⟨T, pool, wp, it, cell, w0, sc.tbs, sc.off⟩, Fragment.fragBase m0 - 8#64, rspOf m0 - BitVec.ofNat 64 S, S - 8⟩

variable {rt : Runtime} {S : Nat} {σs : RtState} {T : Nat} {pool wp cell tb : BitVec 64} {sc : Scratches}
  {a : BuildArgs} {m0 : MachineData}

/-- The fragment's frame's base, `8` below the start's RSP. -/
theorem fragBase_toNat' (h : BuildPre rt S σs T pool wp cell tb sc proveBuildLoc a m0) :
    (Fragment.fragBase m0).toNat = (rspOf m0).toNat - 8 :=
  Fragment.fragBase_toNat h.frame.1

/-- **The kit's frame numbers** for a dispatch in the fragment (`16 ≤ S`). -/
theorem bframeOk (h : BuildPre rt S σs T pool wp cell tb sc proveBuildLoc a m0) (hS : 16 ≤ S) {K : DispSite}
    (hK : K.fsz = bFsz) (it : BitVec 64) (w0 : Nat) : FrameOk K (bctx rt S T pool wp cell it w0 sc m0) := by
  have h8 := h.frame.1
  have hal := h.2.1
  have hnw : NoWrap (Fragment.fragBase m0) (2888 + 8) := h.frame.noWrap
  have hsS := h.rtPre.1.1
  have e1 := fragBase_toNat' h
  unfold NoWrap at hnw
  have e2 : (Fragment.fragBase m0 - 8#64).toNat = (rspOf m0).toNat - 16 := by
    rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, Fragment.sub_toNat (by omega), e1]; omega
  have e3 : (rspOf m0 - BitVec.ofNat 64 S).toNat = (rspOf m0).toNat - S := Fragment.sub_toNat hsS
  refine ⟨show 8 ≤ S - 8 by omega, ?_, ?_, by rw [hK]; decide, ?_⟩
  · show (rspOf m0 - BitVec.ofNat 64 S).toNat + (S - 8 - 8) = (Fragment.fragBase m0 - 8#64).toNat
    rw [e2, e3]; omega
  · show (Fragment.fragBase m0 - 8#64).toNat + K.fsz ≤ 2 ^ 64
    rw [e2, hK, show bFsz = 2904 from rfl]; omega
  · show (Fragment.fragBase m0 - 8#64).toNat % 16 = 0
    rw [e2]; omega

/-- **The kit's call's stack** is the `S - 8` bytes below the fragment's frame's base or the fragment's frame. -/
theorem bstk (h : BuildPre rt S σs T pool wp cell tb sc proveBuildLoc a m0) (hS : 16 ≤ S) {K : DispSite}
    (hK : K.fsz = bFsz) {it : BitVec 64} {w0 : Nat} {q : BitVec 64}
    (hq : K.Stk (bctx rt S T pool wp cell it w0 sc m0) q) :
    InRange (Fragment.fragBase m0 - BitVec.ofNat 64 (S - 8)) (S - 8) q ∨ Fragment.InFrag m0 2888 q := by
  have hf := bframeOk h hS hK it w0
  have h8 := h.frame.1
  have hsS := h.rtPre.1.1
  have hnw : NoWrap (Fragment.fragBase m0) (2888 + 8) := h.frame.noWrap
  unfold NoWrap at hnw
  have e1 := fragBase_toNat' h
  have e2 : (Fragment.fragBase m0 - 8#64).toNat = (rspOf m0).toNat - 16 := by
    rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, Fragment.sub_toNat (by omega), e1]; omega
  have e3 : (rspOf m0 - BitVec.ofNat 64 S).toNat = (rspOf m0).toNat - S := Fragment.sub_toNat hsS
  have e4 : (Fragment.fragBase m0 - BitVec.ofNat 64 (S - 8)).toNat = (rspOf m0).toNat - S := by
    rw [Fragment.sub_toNat (by omega), e1]; omega
  rw [hf.stk_iff] at hq
  change (rspOf m0 - BitVec.ofNat 64 S).toNat ≤ q.toNat ∧ q.toNat < (Fragment.fragBase m0 - 8#64).toNat + K.fsz
    at hq
  rw [e2, e3, hK, show bFsz = 2904 from rfl] at hq
  by_cases hlo : q.toNat < (rspOf m0).toNat - 8
  · left
    rw [ProverX64V3Clmul.Runtime.inRange_iff (by rw [e4]; omega), e4]
    omega
  · right
    unfold Fragment.InFrag
    rw [ProverX64V3Clmul.Runtime.inRange_iff (by omega), e1]
    omega

/-- **A byte the kit's dispatch writes besides `IN_TASK` and the pool's memory** (`DispW`) is the kit's call's
stack: the frame's lowest `16` bytes, a slot, the callees' stack. -/
theorem dispW_stk {K : DispSite} {c : DispCtx} (hf : FrameOk K c) (hsl : slotsOk K = true) {d0 : MachineData}
    {q : BitVec 64} (hq : DispW K c d0 q) :
    q = c.X.it ∨ (2 ≤ c.X.T ∧ PoolMem c.X.p c.X.wp c.X.T d0.dmem q) ∨ K.Stk c q := by
  rcases hq with h | h | ⟨s, hs, h⟩ | h | h
  · exact .inl h
  · obtain ⟨j, hj, rfl⟩ := InRange.exists h
    exact .inr (.inr (hf.frame_stack (by have := hf.f16; omega)))
  · obtain ⟨j, hj, rfl⟩ := InRange.exists h
    have hs' := List.all_eq_true.mp hsl s hs
    simp only [decide_eq_true_eq] at hs'
    rw [ProverAsm.Runtime.add_ofNat_add]
    exact .inr (.inr (hf.frame_stack (by omega)))
  · exact .inr (.inl h)
  · exact .inr (.inr (hf.out_stack h).1)

end

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σs : RtState} {T : Nat} {pool wp cell tb : BitVec 64}
  {sc : Scratches} {a : BuildArgs} {m0 : MachineData} {tk : List (BitVec 64 × Nat)}
  {R : RtState → MachineData → Prop} {K : DispSite} {w0 : Nat} {σc σ' : RtState}
  {lines lines' : Nat → BitVec 64 × Nat} {Bf : BitVec 64 → Prop}
  {Val : RtState → (Nat → BitVec 64 × Nat) → RtState → (Nat → BitVec 64 × Nat) → MachineData → MachineData → Prop}
  {d0 : MachineData} {st : MachineState}

/-- **The runtime along the fragment after a dispatch the kit runs**: from the kit's end, with the runtime along the
fragment `R` (which reads only memory) at the head, `R` holds at the end, the blocks handed out along the fragment
stay so, each block the dispatch hands out is the fragment's outer memory, unmapped at the start or one of `tk`,
and a block live at the head that is none of `TABLES`' buffers and no scratch line is none after it
(`RunOk.dispatch`). The dispatch's job writes only `Bf`, blocks handed out along the fragment or `TABLES` not yet
built (`hBf`); a block it hands out and keeps holds its bytes or `Bf`'s (`hnl`); `TABLES`' buffers at the end are
off the workers' scratches (`hoff`). The lines at the head hold none of the pool's memory by `SharedApart`, which
`RunOk.ready` gives with the pool ready. -/
theorem runOk_done (h : BuildPre rt S σs T pool wp cell tb sc proveBuildLoc a m0) (hS : 16 ≤ S)
    (hRO : RunOk rt S σs T pool wp cell sc (tb + addrOf inTaskDtpoffLabel) m0 tk R)
    (hRm : ∀ {σ : RtState} {d d' : MachineData}, d'.dmem = d.dmem → R σ d → R σ d')
    (hK : K.fsz = bFsz) (hsl : slotsOk K = true)
    (hI : HeadInv K (bctx rt S T pool wp cell (tb + addrOf inTaskDtpoffLabel) w0 sc m0) σc lines d0)
    (h0 : PoolReady σc T pool wp cell { sc with lines } d0.dmem) {Sr : Nat} {rs : List (BitVec 64 × Nat)}
    (hSA : SharedApart σc Sr pool wp T cell { sc with lines } rs d0) (hr : R σc d0) (hk : Kept m0.dmem d0.dmem)
    (hA : AtDoneK K k (bctx rt S T pool wp cell (tb + addrOf inTaskDtpoffLabel) w0 sc m0) σc lines Bf Val d0 σ'
      lines' st)
    (hreads : ∀ q, PoolReads pool wp T cell sc.tbs sc.off d0.dmem q →
      ¬ K.Stk (bctx rt S T pool wp cell (tb + addrOf inTaskDtpoffLabel) w0 sc m0) q ∧ ¬ Bf q)
    (hcell : ∀ i < T, ∀ q, InRange (scratchCell (sc.tbs i) sc.off) scratchCellBytes q →
      q ≠ tb + addrOf inTaskDtpoffLabel ∧ ¬ PoolMem pool wp T d0.dmem q)
    (htb : sc.tbs 0 = tb)
    (hBf : ∀ q, Bf q → (∃ b, FreshB σs T sc tk σc m0 b d0 ∧ InRange b.1 b.2 q) ∨
      (¬ TablesBuilt d0.dmem ∧ (InRange (addrOf gPowTablesLabel) 56 q ∨ InRegions (gPowBlocks st.data.dmem) q)))
    (hnl : ∀ q, NewLive σc σ' T lines lines' q → st.data.dmem.get? q = d0.dmem.get? q ∨ Bf q)
    (hgt : GPowTablesAt σ' st.data.dmem) (hfr : GPowBuiltFresh σc T lines d0.dmem st.data.dmem)
    (hoff : ∀ b ∈ gPowBlocks st.data.dmem, OffScratchAt st.data.dmem T sc.tbs sc.off b) :
    R σ' st.data ∧ (∀ tk' b, FreshB σs T sc tk' σc m0 b d0 → FreshB σs T sc tk' σ' m0 b st.data) ∧
      (∀ b ∈ σ'.live, b ∉ σc.live → ∀ q, InRange b.1 b.2 q →
        OutB S σs pool wp T sc (tb + addrOf inTaskDtpoffLabel) m0 q ∨ Unm m0 q ∨ InRegions tk q) ∧
      ∀ b ∈ σc.live, b ∉ gPowBlocks d0.dmem → (∀ i < T, b ≠ lineBlock (lines i)) →
        b ∉ gPowBlocks st.data.dmem := by
  have hf := bframeOk h hS hK (tb + addrOf inTaskDtpoffLabel) w0
  have hD := ProverX64V3Clmul.DispKit.atDone_dispatchRt hI h0 hA (fun q hq => (hreads q hq).1)
    (fun q hq => (hreads q (.inl hq)).2) hcell
    (show tb + addrOf inTaskDtpoffLabel = sc.tbs 0 + addrOf inTaskDtpoffLabel by rw [htb])
    fun i hi q hl hpm => (hSA.2.2.2 q (.inl hpm)).2.2.2 ⟨_, List.mem_append_left _
      (List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, List.mem_cons_of_mem _ (List.mem_singleton_self _)⟩), hl⟩
  -- the head's data with RSP at the fragment's frame's base, the end's with the head's registers
  let d0' : MachineData := { d0 with regs := d0.regs.set64 .rsp (Fragment.fragBase m0) }
  let d' : MachineData := { st.data with regs := d0'.regs }
  have hrsp' : rspOf d0' = Fragment.fragBase m0 := by
    show (d0.regs.set64 .rsp (Fragment.fragBase m0)).get64 .rsp = _
    exact NativeRustcX64.Sym.get64_set64_self _ _ _
  obtain ⟨m, m', -, -, hE⟩ := hA.eff
  have hit0 : d0.dmem.get? (tb + addrOf inTaskDtpoffLabel) = some 0 := by
    have := ProverX64V3Clmul.Runtime.wordAt_zero_iff.mp hI.pub.inTask 0 (by decide)
    rwa [BitVec.add_zero] at this
  let W : BitVec 64 → Prop := fun q => Fragment.InFrag m0 2888 q ∨ Bf q
  have hsame : SameOutside d0.dmem d'.dmem (fun p => (DispatchMem (S - 8) σc pool wp T { sc with lines } d0' p ∧
      ¬ NewLive σc σ' T lines lines' p) ∨ W p) := by
    intro p hp
    show st.data.dmem.get? p = d0.dmem.get? p
    by_cases hn : NewLive σc σ' T lines lines' p
    · rcases hnl p hn with e | hb
      · exact e
      · exact absurd (.inr (.inr hb)) hp
    by_cases hpi : p = tb + addrOf inTaskDtpoffLabel
    · rw [hpi, hit0]
      exact hE.it
    have stk : K.Stk (bctx rt S T pool wp cell (tb + addrOf inTaskDtpoffLabel) w0 sc m0) p → False := fun hs => by
      rcases bstk h hS hK hs with hs | hs
      · refine hp (.inl ⟨.inl ?_, hn⟩)
        show InRange (rspOf d0' - BitVec.ofNat 64 (S - 8)) (S - 8) p
        rw [hrsp']
        exact hs
      · exact hp (.inr (.inl hs))
    refine hA.same.2 p fun hw => ?_
    rcases hw with hw | hb | hm
    · rcases dispW_stk hf hsl hw with e | ⟨-, hpm⟩ | hs
      · exact hpi e
      · exact hp (.inl ⟨.inr (.inr (.inr (.inl hpm))), hn⟩)
      · exact stk hs
    · exact hp (.inr (.inr hb))
    · rcases hm with ho | hu | ⟨i, hi, hl⟩
      · exact hp (.inl ⟨.inr (.inl ho), hn⟩)
      · exact hp (.inl ⟨.inr (.inr (.inl hu)), hn⟩)
      · exact hp (.inl ⟨.inr (.inr (.inr (.inr (.inl ⟨i, hi, .inr hl⟩)))), hn⟩)
  have hpost : DispatchPost rt (S - 8) σc σ' pool wp cell T { sc with lines } W d0.dmem d0' d' :=
    ⟨lines', hD, ⟨fun _ _ => rfl, hA.same.1⟩, hA.df, hsame⟩
  have hW : ∀ q, W q → Fragment.InFrag m0 2888 q ∨ (∃ b, FreshB σs T sc tk σc m0 b d0' ∧ InRange b.1 b.2 q) ∨
      (¬ TablesBuilt d0'.dmem ∧ (InRange (addrOf gPowTablesLabel) 56 q ∨ InRegions (gPowBlocks d'.dmem) q)) := by
    rintro q (hq | hq)
    · exact .inl hq
    · exact .inr (hBf q hq)
  obtain ⟨hR', hfb, hnew, hgb⟩ := hRO.dispatch (d := d0') (Sr := S - 8) (by omega)
    (hRm (d := d0) (d' := d0') rfl hr) hk hrsp' h0 hpost hW hgt hfr hoff
  exact ⟨hRm (d := d') (d' := st.data) rfl hR', hfb, hnew, hgb⟩

end

end

end ProverAsm.Layout.X64.Build

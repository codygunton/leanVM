module

public import ProverX64V3Clmul.Execute.SegWalk.HeapBase.Run
public import ProverX64V3Clmul.Execute.SegWalk.HeapBase.Env
public import ProverX64V3Clmul.Execute.SegWalk.Arith.Bump
public import ProverX64V3Clmul.Execute.SegWalk.Ranges

/-!
# `heap_base::<Segment>` (x86-64): steps of the body

The body runs at RSP 72 below the entry's (`Body`). Its frame, the 88 bytes from `F`, 80 below the
entry's RSP, lies in the call's stack `W0` (the `S + 8` bytes from `R - S`), which stays apart from
the machine and off `TABLE` along the run (`Body0.window`). From that:

- `Body0.stack1`, `Body0.notFoot`: a byte of the call's stack is data memory, neither the runtime's
  nor the segment's blocks', and off the machine's footprint;
- `Body0.write`: a run that writes only bytes of the call's stack is a step on the machine;
- `Body0.keeps`: a step writing below the pushes keeps the pushes and the return address;
- `Body0.next`: such a step from a body state to a state at the body's RSP is a body state;
- `Body0.callPre`, `Body0.ofCall`: a call from the body (its return address pushed) is on the
  machine with `T` bytes of stack, and its return is a body state;
- `Body0.base`, `Body.match_plain`: the walks' environment at a body state.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.HeapBase

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.KeccakGkr (Frame toNat_sub_of_le toNat_add_of_lt not_inRange_of_apart'
  not_isNone_of_isSome)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Segments (SegMem)

@[expose] public section

/-- The frame's base, 80 below the entry's RSP. -/
abbrev Ctx.F (c : Ctx) : BitVec 64 := c.R - 80#64

/-- The call's stack and its return address. -/
abbrev Ctx.W0 (c : Ctx) : BitVec 64 := c.R - BitVec.ofNat 64 c.S

/-- A byte of the call's stack below the pushes: where the body writes. -/
def Ctx.Low (c : Ctx) (p : BitVec 64) : Prop := scratch c.m0 c.S p ∧ p.toNat < c.R.toNat - 48

end

public section

variable [Host] {c : Ctx}

namespace Ctx.Pre

variable (P : c.Pre)
include P

theorem W0_toNat : c.W0.toNat = c.R.toNat - c.S := toNat_sub_of_le P.T80

theorem T80' : c.T + 80 ≤ c.R.toNat := P.T80

theorem F_toNat : c.F.toNat = c.R.toNat - 80 := by
  have := P.T80; have hS80 : c.S = c.T + 80 := rfl
  exact toNat_sub_of_le (S := 80) (by omega)

theorem W0_noWrap : NoWrap c.W0 (c.S + 8) := stack_noWrap P.call.rt.1

/-- A byte of the call's stack, as numbers. -/
theorem scratchRet_iff {p : BitVec 64} :
    scratchRet c.m0 c.S p ↔ c.R.toNat - c.S ≤ p.toNat ∧ p.toNat < c.R.toNat + 8 :=
  ProverX64V3Clmul.KeccakGkr.scratchRet_iff P.T80 P.top

theorem scratch_iff {p : BitVec 64} :
    scratch c.m0 c.S p ↔ c.R.toNat - c.S ≤ p.toNat ∧ p.toNat < c.R.toNat :=
  ProverX64V3Clmul.KeccakGkr.scratch_iff P.T80

/-- `R - o` as a number. -/
theorem sub_toNat {o : Nat} (ho : o ≤ 80) : (c.R - BitVec.ofNat 64 o).toNat = c.R.toNat - o := by
  have := P.T80; have hS80 : c.S = c.T + 80 := rfl
  exact toNat_sub_of_le (by omega)

/-- A call from the body returns to the body's RSP. -/
theorem ret80 : c.R - 80#64 + 8#64 = c.R - 72#64 := by
  have := P.T80'
  apply BitVec.eq_of_toNat_eq
  rw [toNat_add_of_lt (i := 8) (by rw [P.sub_toNat (by decide)]; have := P.top; omega),
    P.sub_toNat (by decide), P.sub_toNat (by decide)]
  omega

/-- The frame's bytes are in the call's stack. -/
theorem frame_in {i : Nat} (hi : i < frameBytes) : scratchRet c.m0 c.S (c.F + BitVec.ofNat 64 i) := by
  have := P.T80'
  have hS80 : c.S = c.T + 80 := rfl
  have htop := P.top
  have hF := P.F_toNat
  unfold frameBytes at hi
  rw [P.scratchRet_iff, toNat_add_of_lt (by rw [hF]; omega), hF]
  omega

/-- The frame, the segment and the result are the run's. -/
theorem ownE (d : DataMem) (q : BitVec 64) (h : InRange c.F frameBytes q ∨ InRange c.sa 272 q ∨ InRange c.out 72 q) :
    c.E.Rd d q ∧ c.E.Wr d q := by
  rcases h with h | h | h
  · have e : c.F + BitVec.ofNat 64 (q - c.F).toNat = q := by
      rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]
    exact P.acc.ok.stk d q (P.acc.seg.stk q (e ▸ P.frame_in h))
  · exact P.acc.seg.seg d q h
  · exact P.acc.out d q h

/-- The call's stack, mapped and none of the runtime's at the entry. -/
theorem W0_mapped : Mapped c.m0.dmem c.W0 (c.S + 8) := fun _ hi ↦
  (P.stack0 (ProverX64V3Clmul.Hints.inRange_off0 hi)).1

/-- The call's stack is off `TABLE` at the entry. -/
theorem W0_off : OffTable c.tb [(c.W0, c.S + 8)] := fun r hr ↦ by
  rw [List.mem_singleton.1 hr]
  have O := P.call.toSegOn
  exact ⟨apart_symm' O.tableOff.1, fun hb e b hbb ↦ apart_symm' (O.tableOff.2 hb e b hbb)⟩

end Ctx.Pre

variable {σ1 : RtState} {h1 : SegHdrs} {s1 : SegMem GPow} {tb1 : Option GPowHdr} {st : MachineData}

/-- **The call's stack stays apart from the machine and off `TABLE`.** -/
theorem Body0.window (P : c.Pre) (B : Body0 c σ1 h1 s1 tb1 st) :
    (∀ r ∈ segRegions c.sa c.ga c.pgt c.n c.pg h1 c.gh s1.mem.g, Apart c.W0 (c.S + 8) r.1 r.2) ∧
    OffTable tb1 [(c.W0, c.S + 8)] ∧ ∀ e ∈ emptyCtrls h1, Apart c.W0 (c.S + 8) e 16 := by
  have O := P.call.toSegOn
  have hnw := P.W0_noWrap
  have hpos : 0 < c.S + 8 := by omega
  refine ⟨B.step.apart_regions (x := (c.W0, c.S + 8)) O.held hnw hpos P.W0_mapped
      (fun i hi ↦ (P.stack0 (ProverX64V3Clmul.Hints.inRange_off0 hi)).2.1)
      fun r hr ↦ apart_symm' (O.stack r hr),
    OffTable.of_step B.step hnw hpos P.W0_mapped (fun p hp ↦ (P.stack0 hp).2.1)
      (fun p hp ↦ (P.stack0 hp).2.2) P.W0_off,
    fun e he ↦ apart_symm' (O.emptyStack e (B.step.empty e he))⟩

/-- **A byte of the call's stack at a body state**: data memory, neither the runtime's nor the
segment's blocks'. -/
theorem Body0.stack1 (P : c.Pre) (B : Body0 c σ1 h1 s1 tb1 st) {p : BitVec 64}
    (hp : scratchRet c.m0 c.S p) :
    (st.dmem.get? p).isSome ∧ ¬ σ1.own p ∧ ¬ InRegions h1.blocks p := by
  obtain ⟨hm, hno, hbl⟩ := P.stack0 hp
  refine ⟨B.step.frame.kept_at hm hno hbl, fun ho ↦ ?_, fun ⟨b, hb, hpb⟩ ↦ ?_⟩
  · rcases B.step.own ho with h' | h' | h'
    · exact hno h'
    · exact not_isNone_of_isSome hm h'
    · exact hbl h'
  · have hbR := mem_segRegions (sa := c.sa) (ga := c.ga) (pgt := c.pgt) (n := c.n) (pg := c.pg)
      (gh := c.gh) (t := s1.mem.g) hb
    exact not_inRange_of_apart' P.W0_noWrap (B.on.held.disj.1 b hbR) ((B.window P).1 b hbR) hp hpb

/-- A byte off `TABLE`'s memory: a byte of a region off it. -/
theorem not_tableMem {σ' : RtState} {d : DataMem} {tb' : Option GPowHdr} {x : Region}
    (ht : DlogTableAt σ' d tb') (hnw : NoWrap x.1 x.2) (hoff : OffTable tb' [x]) {p : BitVec 64}
    (hp : InRange x.1 x.2 p) : ¬ TableMem tb' p := by
  rintro (hin | ⟨y, hy, b, hb, hin⟩)
  · exact not_inRange_of_apart' hnw ht.2.1 (hoff _ List.mem_cons_self).1 hp hin
  · have ht' := ht
    rw [hy] at ht'
    exact not_inRange_of_apart' hnw (ht'.2.2.2.2.2.2.2.2.1.1 b (List.mem_cons_of_mem _ hb))
      ((hoff _ List.mem_cons_self).2 y hy b hb) hp hin

/-- **A byte of the call's stack is off the machine's footprint.** -/
theorem Body0.notFoot (P : c.Pre) (B : Body0 c σ1 h1 s1 tb1 st) {p : BitVec 64}
    (hp : scratchRet c.m0 c.S p) : ¬ Foot c.sa h1 s1 c.pg c.pgt c.ga c.n c.gh tb1 p := by
  obtain ⟨hseg, hoff, hemp⟩ := B.window P
  have hnw := P.W0_noWrap
  have H1 := B.on.held
  rintro (⟨x, hx, hin⟩ | hT | ⟨e, he, hin⟩)
  · exact not_inRange_of_apart' hnw (H1.disj.1 x hx) (hseg x hx) hp hin
  · exact not_tableMem H1.table hnw hoff hp hT
  · exact not_inRange_of_apart' hnw (H1.empty e he).1 (hemp e he) hp hin

/-- **A block of the segment's tables** is the run's. -/
theorem Body0.blockE (P : c.Pre) (B : Body0 c σ1 h1 s1 tb1 st) {b : Region} (hb : b ∈ h1.blocks) {q : BitVec 64}
    (hq : InRange b.1 b.2 q) : c.E.Rd st.dmem q ∧ c.E.Wr st.dmem q := by
  have h := P.acc.seg.has_block P.acc.ok B.on.rt.2.1 B.on.rt.2.2.1 B.on.held B.step.g hb (q - b.1).toNat hq
  rwa [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel] at h

/-- **A call's stack** from the body is the run's. -/
theorem Ctx.Pre.onStk (P : c.Pre) {m1 : MachineData} (hr : rspOf m1 = c.R - 80#64) : c.E.OnStk c.T m1 := fun q hq ↦ by
  have hT := P.T80'
  have htop := P.top
  have h80 := P.sub_toNat (o := 80) (by decide)
  refine P.acc.seg.stk q ?_
  rw [ProverX64V3Clmul.KeccakGkr.scratchRet_iff (by rw [hr, h80]; omega) (by rw [hr, h80]; omega), hr, h80] at hq
  rw [P.scratchRet_iff]
  have hS80 : c.S = c.T + 80 := rfl
  omega

/-- **What a call on the segment from the body takes.** -/
theorem Body0.segIn (P : c.Pre) (B : Body0 c σ1 h1 s1 tb1 st) (hs : SegMem.SameRanges c.s s1) {m1 : MachineData}
    (hr : rspOf m1 = c.R - 80#64) : SegIn c.E c.T c.sa h1 s1 c.pg c.pgt c.ga c.n c.gh m1 where
  stk := P.onStk hr
  seg := P.acc.seg.seg
  own d q := fun ⟨k, hk, ho, hq⟩ ↦ P.acc.seg.own d q ⟨k, hk, by unfold segOwn at ho ⊢; rw [← B.own]; exact ho, hq⟩
  cells k hk hr := P.acc.seg.cells k hk (hs.reads ▸ hr)
  pgt := P.acc.seg.pgt
  ga := P.acc.seg.ga
  gblocks := by rw [B.step.g]; exact P.acc.seg.gblocks
  empty e he := P.acc.seg.empty e (B.step.empty e he)
  consts := P.acc.seg.consts
  pools := P.acc.seg.pools
  frozen := by rw [B.step.g]; exact P.acc.seg.frozen
  paged k hk := P.acc.seg.paged k (by unfold segOwn at hk ⊢; rw [← B.own]; exact hk)

/-- **What `grow_one` on a `Vec` of the segment takes** from the body. -/
theorem Body0.growIn (P : c.Pre) (B : Body0 c σ1 h1 s1 tb1 st) {m1 : MachineData} (hr : rspOf m1 = c.R - 80#64)
    (v : SegVec) (hrdi : reg m1 .rdi = c.sa + BitVec.ofNat 64 v.off)
    (O : SegOn c.rt c.T σ1 c.sa h1 s1 c.pg c.pgt c.ga c.n c.gh tb1 m1)
    (hfit : AnyStop c.E ∨ ProverX64V3Clmul.Runtime.GrowFits v.size (v.hdr h1.x)) : GrowIn c.E σ1 c.T v.size (v.hdr h1.x) m1 :=
  have hw : ∀ q, InRange (reg m1 .rdi) 16 q → InRange c.sa segBytes q := fun q hq ↦
    inRange_of_off (B.on.held.disj.1 _ List.mem_cons_self) (o := v.off) (k := 16) (by have := v.off_le; unfold segBytes; omega)
      (by rwa [hrdi] at hq)
  ⟨P.onStk hr, fun d q hq ↦ P.acc.seg.seg d q (hw q hq), SegOn.thaw (B.step.g ▸ P.acc.seg.frozen) O fun q hq ↦
    hq.elim (fun hq ↦ .inl (hw q hq)) fun ⟨b, hb, hin⟩ ↦
      .inr ⟨b, by rw [SegVec.blocks_split v h1]; exact List.mem_append_left _ (List.mem_append_right _ hb), hin⟩, hfit⟩

/-- **What the cache's insert takes** from the body. -/
theorem Body0.cacheIn (P : c.Pre) (B : Body0 c σ1 h1 s1 tb1 st) {m1 : MachineData} (hr : rspOf m1 = c.R - 80#64)
    (hrdi : reg m1 .rdi = c.sa + 192#64) (O : SegOn c.rt c.T σ1 c.sa h1 s1 c.pg c.pgt c.ga c.n c.gh tb1 m1) :
    TableIn c.E σ1 c.T 16 cachePools h1.cx.ctrl h1.cx.t.mask m1 :=
  have hw : ∀ q, InRange (reg m1 .rdi) 32 q → InRange c.sa segBytes q := fun q hq ↦
    inRange_of_off (o := 192) (k := 32) (B.on.held.disj.1 _ List.mem_cons_self) (by decide) (by rw [hrdi] at hq; exact hq)
  { stk := P.onStk hr
    hdr d q hq := P.acc.seg.seg d q (hw q hq)
    pools d q := fun ⟨r, hr, hq⟩ ↦ P.acc.seg.pools d q ⟨r, by simp [walkRo, segPoolRegions, hr], hq⟩
    empty hm := P.acc.seg.empty _ (B.step.empty _ (by simp [emptyCtrls, hm]))
    thaw := SegOn.thaw (B.step.g ▸ P.acc.seg.frozen) O fun q hq ↦
      hq.elim (fun hq ↦ .inl (hw q hq)) fun ⟨b, hb, hin⟩ ↦ .inr ⟨b, by simp [SegHdrs.blocks, hb], hin⟩ }

/-- **A run writing only the call's stack** from a body state is a step on the machine. -/
theorem Body0.write (P : c.Pre) (B : Body0 c σ1 h1 s1 tb1 st) {st' : MachineData}
    {X : BitVec 64 → Prop} (hX : ∀ p, X p → scratchRet c.m0 c.S p) (hk : Kept st.dmem st'.dmem)
    (hw : SameOutside st.dmem st'.dmem X) :
    SegStep c.rt (c.T + 8) σ1 c.sa h1 s1 c.pg c.pgt c.ga c.n c.gh tb1 X σ1 h1 s1 tb1 st st' :=
  SegStep.of_writes B.on.rt.2.1 B.on.rt.2.2.1 B.on.rt.2.2.2.2.1 B.on.held.live hk hw
    (fun _ hp ↦ .inr hp) (fun p hp ↦ (B.stack1 P (hX p hp)).2.1)
    (fun l hl i hi hp ↦ P.call.rt.2.2.2.2.2 l hl i hi (hX _ hp))
    (B.on.held.agree hk fun p hp ↦ hw p fun hx ↦ B.notFoot P (hX p hx) hp) rfl
    fun p hp ↦ (B.stack1 P (hX p hp)).1

/-- **A step writing below the pushes keeps the pushes and the return address**, the bytes of the
call's stack from 48 below the entry's RSP. -/
theorem Body0.keeps (P : c.Pre) (B : Body0 c σ1 h1 s1 tb1 st) {S1 : Nat} {W : BitVec 64 → Prop}
    {σ2 : RtState} {h2 : SegHdrs} {s2 : SegMem GPow} {tb2 : Option GPowHdr} {st2 : MachineData}
    (hs : SegStep c.rt S1 σ1 c.sa h1 s1 c.pg c.pgt c.ga c.n c.gh tb1 W σ2 h2 s2 tb2 st st2)
    (hW : ∀ p, W p → c.Low p) {p : BitVec 64} (hp : scratchRet c.m0 c.S p)
    (hp48 : c.R.toNat - 48 ≤ p.toNat) : st2.dmem.get? p = st.dmem.get? p := by
  have hc := B.then P hs fun q hq ↦ (hW q hq).1
  have hnw := P.W0_noWrap
  have hoff2 : OffTable tb2 [(c.W0, c.S + 8)] :=
    OffTable.of_step hc hnw (by omega) P.W0_mapped (fun q hq ↦ (P.stack0 hq).2.1)
      (fun q hq ↦ (P.stack0 hq).2.2) P.W0_off
  obtain ⟨hm, hno, hbl⟩ := B.stack1 P hp
  have hfoot := B.notFoot P hp
  refine hs.frame.2.2.2.1 p ?_
  rintro (ho | (hsw | hT | hw) | hG | hun)
  · exact hno ho
  · rcases hsw with hin | hin | hin
    · exact hfoot (.inl ⟨_, List.mem_cons_self, hin⟩)
    · exact hbl hin
    · obtain ⟨r, hr, hin'⟩ := ownCells_page B.on.held hin
      exact hfoot (.inl ⟨r, hr, hin'⟩)
  · exact not_tableMem hs.held.table hnw hoff2 hp hT
  · have := (hW p hw).2
    omega
  · exact hbl hG
  · exact not_isNone_of_isSome hm hun

/-- A byte at `R - o + i` of the pushes or the return address. -/
theorem Ctx.Pre.push_byte (P : c.Pre) {o i : Nat} (ho : o ≤ 48) (hi : i < 8) (h8 : i < o + 8) :
    scratchRet c.m0 c.S (c.R - BitVec.ofNat 64 o + BitVec.ofNat 64 i) ∧
      c.R.toNat - 48 ≤ (c.R - BitVec.ofNat 64 o + BitVec.ofNat 64 i).toNat := by
  have hT := P.T80; have hS80 : c.S = c.T + 80 := rfl
  have htop := P.top
  have e : (c.R - BitVec.ofNat 64 o + BitVec.ofNat 64 i).toNat = c.R.toNat - o + i := by
    rw [toNat_add_of_lt (by rw [P.sub_toNat (by omega)]; omega), P.sub_toNat (by omega)]
  rw [P.scratchRet_iff, e]
  omega

/-- **A step from the body back to the body's RSP**, writing below the pushes, is a body state. -/
theorem Body0.next (P : c.Pre) (B : Body0 c σ1 h1 s1 tb1 st) {W : BitVec 64 → Prop}
    {σ2 : RtState} {h2 : SegHdrs} {s2 : SegMem GPow} {tb2 : Option GPowHdr} {st2 : MachineData}
    (hs : SegStep c.rt (c.T + 8) σ1 c.sa h1 s1 c.pg c.pgt c.ga c.n c.gh tb1 W σ2 h2 s2 tb2 st st2)
    (hW : ∀ p, W p → c.Low p) (hrsp : rspOf st2 = c.R - 72#64)
    (hout : reg st2 .r14 = c.out) (hdf : st2.df = false) (hown : s2.seg.own = s1.seg.own) :
    Body0 c σ2 h2 s2 tb2 st2 := by
  have O := P.call.toSegOn
  have hro : ∀ p, W p → ¬ RoByte p := fun p hp hr ↦ by
    obtain ⟨x, hin, -, hca, -⟩ := O.ro hr
    have hsr : scratchRet c.m0 c.S p := by
      have := (hW p hp).1
      rw [P.scratch_iff] at this
      rw [P.scratchRet_iff]
      omega
    exact not_inRange_of_apart' hca.1 P.W0_noWrap hca.2.1 hin hsr
  refine ⟨hrsp, hout, hdf, fun y hy ↦ ?_, fun i hi ↦ ?_, B.then P hs fun q hq ↦ (hW q hq).1,
    B.on.of_step hs (by rw [hrsp, B.rsp]) hdf hro, hown.trans B.own⟩
  · have hy' : 8 ≤ y.1 ∧ y.1 ≤ 48 := by
      simp only [pushed, List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    refine WordAt.of_agree (B.saves y hy) fun i hi ↦ ?_
    obtain ⟨h1, h2⟩ := P.push_byte (o := y.1) (i := i) hy'.2 hi (by omega)
    exact B.keeps P hs hW h1 h2
  · have hsr : scratchRet c.m0 c.S (c.R + BitVec.ofNat 64 i) ∧
        c.R.toNat - 48 ≤ (c.R + BitVec.ofNat 64 i).toNat := by
      have htop := P.top
      have e : (c.R + BitVec.ofNat 64 i).toNat = c.R.toNat + i := toNat_add_of_lt (by omega)
      rw [P.scratchRet_iff, e]
      omega
    exact (B.keeps P hs hW hsr.1 hsr.2).trans (B.retA i hi)

/-- **A call from the body**: its return address pushed, nothing else written, it is on the
machine with `T` bytes of stack. -/
theorem Body0.callPre (P : c.Pre) (B : Body0 c σ1 h1 s1 tb1 st) {st1 : MachineData}
    (hr : rspOf st1 = c.R - 80#64) (hdf : st1.df = false) (hk : Kept st.dmem st1.dmem)
    (hw : SameOutside st.dmem st1.dmem (InRange (c.R - 80#64) 8)) :
    SegCallPre c.rt c.T σ1 c.sa h1 s1 c.pg c.pgt c.ga c.n c.gh tb1 st1 := by
  have e : rspOf st - BitVec.ofNat 64 8 = c.R - 80#64 := by
    rw [B.rsp]
    apply BitVec.eq_of_toNat_eq
    have h72 := P.sub_toNat (o := 72) (by decide)
    have h80 := P.sub_toNat (o := 80) (by decide)
    have := P.T80; have hS80 : c.S = c.T + 80 := rfl
    rw [toNat_sub_of_le (S := 8) (by rw [h72]; omega), h72, h80]
    omega
  refine ⟨B.on.descend (j := 8) (by rw [hr, ← e]) hdf hk (by rw [e]; exact hw), ?_⟩
  have hal := P.call.align
  have h80 := P.sub_toNat (o := 80) (by decide)
  rw [hr]
  show (c.R - BitVec.ofNat 64 80).toNat % 16 = 8
  rw [h80]
  have := P.T80; have hS80 : c.S = c.T + 80 := rfl
  have hal' : c.R.toNat % 16 = 8 := hal
  have := P.T80'
  omega

/-- **A call from the body, returned**: its return address pushed and nothing else written at
the call, the callee's `SegCallPost` with `T` bytes of stack, back at the body's RSP: a body state
of the machine the callee left (`Body0`), the callee's result, the callee-saved registers kept. -/
theorem Body0.ofCall (P : c.Pre) (B : Body0 c σ1 h1 s1 tb1 st) {st1 st2 : MachineData}
    {s2 : SegMem GPow} {ret : SegHdrs → MachineData → Prop}
    (hr1 : rspOf st1 = c.R - 80#64) (hk1 : Kept st.dmem st1.dmem)
    (hw1 : SameOutside st.dmem st1.dmem (InRange (c.R - 80#64) 8))
    (hout : reg st1 .r14 = c.out)
    (hpost : SegCallPost c.rt c.T σ1 c.sa h1 s1 c.pg c.pgt c.ga c.n c.gh tb1 s2 (fun _ ↦ False)
      ret st1 st2)
    (hr2 : rspOf st2 = c.R - 72#64) (hown : s2.seg.own = s1.seg.own) :
    ∃ σ2 h2 tb2, Body0 c σ2 h2 s2 tb2 st2 ∧ ret h2 st2 ∧ ∀ r, calleeSaved r = true → st2.regs.get64 r = st1.regs.get64 r := by
  obtain ⟨σ2, h2, tb2, hsv, hdf2, hs2, hret⟩ := SegStep.of_post hpost
  have hT := P.T80; have hS80 : c.S = c.T + 80 := rfl
  have htop := P.top
  have h80 := P.sub_toNat (o := 80) (by decide)
  have h72 := P.sub_toNat (o := 72) (by decide)
  have hR80 : ∀ p, InRange (c.R - 80#64) 8 p ↔ c.R.toNat - 80 ≤ p.toNat ∧ p.toNat < c.R.toNat - 72 :=
    fun p ↦ by
      rw [ProverX64V3Clmul.Execute.SegWalk.inRange_toNat (by unfold NoWrap; rw [h80]; omega), h80]
      omega
  have hX : ∀ p, InRange (c.R - 80#64) 8 p → scratchRet c.m0 c.S p := fun p hp ↦ by
    rw [hR80] at hp; rw [P.scratchRet_iff]; omega
  have hs1 := B.write P hX hk1 hw1
  -- The callee's stack lies in the body's.
  have hst1 : ∀ p, scratchRet st (c.T + 8) p → scratchRet c.m0 c.S p := fun p hp ↦ by
    rw [ProverX64V3Clmul.KeccakGkr.scratchRet_iff (by rw [B.rsp, h72]; omega)
      (by rw [B.rsp, h72]; omega), B.rsp, h72] at hp
    rw [P.scratchRet_iff]; omega
  have hs := SegStep.trans B.on.rt.2.2.1 B.on.held.live hs1 hs2 rfl fun p hp _ ↦ B.stack1 P (hst1 p hp)
  have hW : ∀ p, (InRange (c.R - 80#64) 8 p ∨ (scratch st1 c.T p ∨ False)) → c.Low p := by
    rintro p (hp | hp | hp)
    · rw [hR80] at hp
      refine ⟨?_, by omega⟩
      rw [P.scratch_iff]; omega
    · rw [ProverX64V3Clmul.KeccakGkr.scratch_iff (by rw [hr1, h80]; omega), hr1, h80] at hp
      refine ⟨?_, by omega⟩
      rw [P.scratch_iff]; omega
    · exact hp.elim
  exact ⟨σ2, h2, tb2, B.next P hs hW hr2 ((hsv .r14 rfl).trans hout) hdf2 hown, hret, hsv⟩

/-! ## The walks' environment at a body state -/

/-- **The frame, the segment and the result at a body state.** -/
theorem Body0.base (P : c.Pre) (B : Body0 c σ1 h1 s1 tb1 st) : Base c.E c.F c.sa c.out st.dmem := by
  have O := P.call.toSegOn
  have hT := P.T80; have hS80 : c.S = c.T + 80 := rfl
  have htop := P.top
  have hF := P.F_toNat
  have hW0 := P.W0_toNat
  have hFin : ∀ i < frameBytes, scratchRet c.m0 c.S (c.F + BitVec.ofNat 64 i) := fun i hi ↦ by
    rw [P.scratchRet_iff, toNat_add_of_lt (by rw [hF]; unfold frameBytes at hi; omega), hF]
    unfold frameBytes at hi; omega
  -- The frame lies in the call's stack.
  have hfw : ∀ {a : BitVec 64} {k : Nat}, Apart c.W0 (c.S + 8) a k → Apart c.F frameBytes a k :=
    fun h ↦ by unfold Apart at *; unfold frameBytes; rw [hW0] at h; rw [hF]; omega
  have hsS : (c.sa, segBytes) ∈ segRegions c.sa c.ga c.pgt c.n c.pg c.h c.gh c.s.mem.g :=
    List.mem_cons_self
  obtain ⟨-, hnwo, -, -, hapo⟩ := P.outOk
  exact ⟨fun i hi ↦ (B.stack1 P (hFin i hi)).1, by unfold NoWrap frameBytes; rw [hF]; omega,
    B.on.held.mapped _ List.mem_cons_self, B.on.held.disj.1 _ List.mem_cons_self,
    fun i hi ↦ let h := P.out0 (ProverX64V3Clmul.Hints.inRange_off0 hi); B.step.frame.kept_at h.1 h.2.1 h.2.2, hnwo, hfw (apart_symm' (O.stack _ hsS)),
    hfw (apart_symm' hapo), apart_symm' (P.outSeg _ hsS), P.ownE⟩

/-- RSP at a body state, the frame's offset `8`. -/
theorem Body0.rspF (P : c.Pre) (B : Body0 c σ1 h1 s1 tb1 st) : rspOf st = c.F + 8#64 := by
  rw [B.rsp]
  apply BitVec.eq_of_toNat_eq
  have hF := P.F_toNat
  have h72 := P.sub_toNat (o := 72) (by decide)
  have := P.T80; have hS80 : c.S = c.T + 80 := rfl
  rw [h72, toNat_add_of_lt (i := 8) (by rw [hF]; omega), hF]
  omega

/-- **The body's state**, the frame, the segment and the result, describes a body state. -/
theorem Body.match_plain (P : c.Pre) (B : Body c σ1 h1 s1 tb1 st) (rt0 : BitVec 64) :
    Match (henv c.F c.sa c.out st [] [] (fun _ ↦ 0) rt0) plainS st ∧
      (henv c.F c.sa c.out st [] [] (fun _ ↦ 0) rt0).WFRo :=
  ⟨match_body (sizes := []) (k := []) (al := []) trivial trivial (B.rspF P) B.sa B.out trivial,
    henv_wf (B.base P) (fun _ h ↦ by cases h) fun _ hi ↦ absurd hi (Nat.not_lt_zero _)⟩

end

end ProverX64V3Clmul.Execute.SegWalk.HeapBase

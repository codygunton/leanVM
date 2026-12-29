module

public import ProverX64V3Clmul.Execute.SegWalk.Arith.Mid
public import ProverX64V3Clmul.Execute.SegWalk.Arith.Rows
public import ProverX64V3Clmul.Execute.SegWalk.Glue
public import ProverX64V3Clmul.Execute.SegWalk.FrameAddress.Exit
public import ProverX64V3Clmul.Execute.SegWalk.FrameAddress.Call
public import ProverX64V3Clmul.Execute.SegWalk.Swap
public import ProverX64V3Clmul.Execute.SegWalk.OnStep

/-!
# `walk::<Segment>`'s `Xor`/`Mul` handler (x86-64): `Mid` from the frame's writes alone

Up to `back`'s stores (`aa`, `ab` at `32`, `24`, `ac` at `96`), the handler writes only its frame:
`cells` its `48` and the tag at `112`, `XOR`'s path the three cells. `mid_of_frame`: memory
changed since the entry only in those ranges (`frontW`) gives `Mid` at the entry's machine, the
segment's machine untouched (`SegStep` of the frame's writes, the rows, `SegOn` and `FrameOk`
where memory agrees). `frame_range` turns a range of the frame at `R + o` into numbers.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Arith

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegWalk.FrameAddress (frame_sub)
open ProverAsm.Model.Execute (maxCells)
open ProverAsm.Model.Segments (SegMem)
open ProverAsm.Model.Hints (GPow babyTable)

@[expose] public section

/-- The frame's ranges `(off, len)` from `R` the handler writes before `back`'s segment work:
`ab`, `aa` (`24`, `32`), `ac` (`48`, `96`), the tag (`112`). -/
def frontW : List (Nat × Nat) := [(24, 16), (48, 8), (96, 8), (112, 1)]

end

public section

variable [Host] {c : OpCtx}

/-- **A range of the frame at `R + o`**: it does not wrap, its address is `R + o` as a number,
and its bytes are the frame's. -/
theorem frame_range (H : HFrame c.toHCtx) {o k : Nat} (hk : 0 < k) (hok : o + k ≤ 2800) :
    NoWrap (c.R + BitVec.ofNat 64 o) k ∧ (c.R + BitVec.ofNat 64 o).toNat = c.R.toNat + o ∧
      ∀ p, InRange (c.R + BitVec.ofNat 64 o) k p → InRange (frameReg c.R).1 (frameReg c.R).2 p := by
  have h := frame_sub H (j := o + 8) (n := k) (by omega) (by unfold frameRegBytes; omega) hk
  rw [Nat.add_sub_cancel] at h
  have h8 : 8 ≤ c.R.toNat := by
    have := H.on.rt.1.1
    rw [H.rsp] at this
    omega
  exact ⟨h.1, by rw [h.2.1]; omega, h.2.2⟩

/-- A byte of the frame's range `(o, k)` as numbers. -/
theorem frame_in (H : HFrame c.toHCtx) {o k : Nat} (hk : 0 < k) (hok : o + k ≤ 2800)
    {p : BitVec 64} (hp : InRange (c.R + BitVec.ofNat 64 o) k p) :
    c.R.toNat + o ≤ p.toNat ∧ p.toNat < c.R.toNat + o + k := by
  obtain ⟨hnw, he, -⟩ := frame_range H hk hok
  have := (ProverX64V3Clmul.Runtime.inRange_iff hnw).1 hp
  rw [he] at this
  exact this

omit [Host] in
/-- `frontW`'s ranges are `fw`'s. -/
theorem frontW_fw {p : BitVec 64} (h : ∃ q ∈ frontW, InRange (c.R + BitVec.ofNat 64 q.1) q.2 p) :
    fw c p := by
  obtain ⟨q, hq, hp⟩ := h
  simp only [frontW, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact .inr ⟨(24, 24), by simp, (by
      unfold InRange at hp ⊢; dsimp only at hp ⊢; omega)⟩
  · exact .inr ⟨(48, 8), by simp, hp⟩
  · exact .inr ⟨(96, 8), by simp, hp⟩
  · exact .inr ⟨(112, 1), by simp, hp⟩

/-- A byte of `frontW`'s ranges as numbers: from `R + 24` to `R + 113`. -/
theorem frontW_in (H : HFrame c.toHCtx) {p : BitVec 64}
    (h : ∃ q ∈ frontW, InRange (c.R + BitVec.ofNat 64 q.1) q.2 p) :
    c.R.toNat + 24 ≤ p.toNat ∧ p.toNat < c.R.toNat + 113 := by
  obtain ⟨q, hq, hp⟩ := h
  simp only [frontW, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl <;>
    · have := frame_in H (by decide) (by decide) hp
      omega

/-- `frontW`'s ranges are the frame's. -/
theorem frontW_frame (H : HFrame c.toHCtx) {p : BitVec 64}
    (h : ∃ q ∈ frontW, InRange (c.R + BitVec.ofNat 64 q.1) q.2 p) :
    InRange (frameReg c.R).1 (frameReg c.R).2 p := by
  obtain ⟨q, hq, hp⟩ := h
  simp only [frontW, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl <;> exact (frame_range H (by decide) (by decide)).2.2 p hp

/-- A word of the frame at `R + o` outside `frontW`'s bytes, kept. -/
theorem word_kept (H : HFrame c.toHCtx) {d d' : DataMem}
    {X : BitVec 64 → Prop} (hs : SameOutside d d' X)
    (hX : ∀ p, X p → ∃ q ∈ frontW, InRange (c.R + BitVec.ofNat 64 q.1) q.2 p)
    {o n v : Nat} (hn : 0 < n) (hon : o + n ≤ 2800) (hsep : o + n ≤ 24 ∨ 113 ≤ o)
    (hw : WordAt d (c.R + BitVec.ofNat 64 o) n v) : WordAt d' (c.R + BitVec.ofNat 64 o) n v :=
  hw.of_agree fun i hi ↦ hs _ fun hx ↦ by
    have h1 := frontW_in H (hX _ hx)
    have h2 := frame_in H hn hon (inRange_off0 (b := c.R + BitVec.ofNat 64 o) hi)
    omega

end

public section

variable [Host] {c : OpCtx} {isXor : Bool} {ac : Nat}

/-- **`Mid` from the frame's writes alone**: memory changed since the handler's entry only in
`frontW`'s ranges, RSP `R`, the direction flag clear, `ac` below `MAX_CELLS` at `48` and `96`,
the tag at `112`, R15 the entry's: the segment's machine still `c.s`. -/
theorem mid_of_frame (H : OpPre c) (hF : ArithFrame c) {m : MachineData}
    {X : BitVec 64 → Prop} (hrsp : rspOf m = c.R) (hdf : m.df = false)
    (hr15 : reg m .r15 = reg c.m0 .r15) (hk : Kept c.m0.dmem m.dmem)
    (hs : SameOutside c.m0.dmem m.dmem X)
    (hX : ∀ p, X p → ∃ q ∈ frontW, InRange (c.R + BitVec.ofNat 64 q.1) q.2 p)
    (hac : ac < maxCells) (hacW : WordAt m.dmem (c.R + 96#64) 8 ac)
    (hacW48 : WordAt m.dmem (c.R + 48#64) 8 ac)
    (htag : WordAt m.dmem (c.R + 112#64) 1 (tagOf isXor)) :
    Mid c isXor ac c.s m := by
  have HF := H.toHFrame
  have hsF : SameOutside c.m0.dmem m.dmem (InRange (frameReg c.R).1 (frameReg c.R).2) :=
    fun p hp ↦ hs p fun hx ↦ hp (frontW_frame HF (hX p hx))
  have hOn : SegOn c.rt (c.S + 8) c.σ c.sa c.h c.s c.pg c.pgt c.ga c.n c.gh c.tb m :=
    SegOn.of_frame H.on H.frame (by rw [hrsp, H.rsp]) hdf hk hsF
  have hstep : SegStep c.rt (c.S + 8) c.σ c.sa c.h c.s c.pg c.pgt c.ga c.n c.gh c.tb c.W
      c.σ c.h c.s c.tb c.m0 m :=
    SegStep.of_writes (X := InRange (frameReg c.R).1 (frameReg c.R).2) H.on.rt.2.1 H.on.rt.2.2.1
      H.on.rt.2.2.2.2.1 H.on.held.live hk hsF (fun p hp ↦ .inr (.inr hp))
      (fun p hp ↦ H.frame.notOwned p ⟨_, List.mem_singleton_self _, hp⟩)
      (fun l hl i hi hp ↦ H.frame.got l hl i hi hp)
      (H.on.held.agree hk fun p hp ↦ hsF p (foot_not_frame H.on.held H.frame hp)) rfl
      fun p hp ↦ mapped_byte H.frame.mapped hp
  have hrows : RowsAt c.σ m.dmem c.R c.s.seg c.rs := by
    refine H.rows.agree (fun p hp ↦ hs p fun hx ↦ ?_) fun b hb ↦ (H.rows.live b hb).1
    have hin := frontW_in HF (hX p hx)
    rcases hp with hp | ⟨b, hb, hpb⟩
    · have := frame_in HF (o := 1152) (k := 304) (by decide) (by decide) (rowsArea_wide hp)
      omega
    · exact ProverX64V3Clmul.KeccakGkr.not_inRange_of_apart' (H.rows.live b hb).2.2 H.frame.noWrap
        (H.rows.frame b hb) hpb (frontW_frame HF (hX p hx))
  have hFr : FrameOk c.σ m.dmem c.R c.sa c.h c.s c.pg c.pgt c.ga c.n c.gh c.tb :=
    { H.frame with mapped := fun i hi ↦ hk _ (H.frame.mapped i hi) }
  have h0 : ∀ {n v : Nat}, WordAt c.m0.dmem c.R n v → 0 < n → n ≤ 24 →
      WordAt m.dmem c.R n v := fun hw hn hn' ↦ by
    have e : c.R = c.R + BitVec.ofNat 64 0 := (BitVec.add_zero _).symm
    rw [e] at hw ⊢
    exact word_kept HF hs hX hn (by omega) (.inl (by omega)) hw
  exact {
    rsp := hrsp
    df := hdf
    keep := fun p _ hfw ↦ hs p fun hx ↦ hfw (frontW_fw (hX p hx))
    r15 := hr15
    step := ⟨c.σ, c.h, c.tb, hstep, hrows, hOn, hFr, H.lookupsOff,
      ⟨H.rowsSeg, H.rowsEmpty, H.rowsTable, H.rowsStack⟩⟩
    entry := ⟨H.rsp, H.on.rt.2.2.1, H.on.held.live⟩
    own := rfl
    ownPaged := H.ownPaged
    align := H.align
    segW := h0 H.locals.seg (by decide) (by decide)
    pendW := word_kept HF hs hX (o := 176) (by decide) (by decide) (by decide) hF.1
    fixW := word_kept HF hs hX (o := 488) (by decide) (by decide) (by decide) hF.2.1
    acLt := hac
    acW := hacW
    acW48 := hacW48
    tag := htag }

end

/-! ## The rows across a step -/

public section

variable [Kraken.Labels] {rt : Runtime} {S : Nat} {σ σ' : RtState} {sa : BitVec 64}
  {h h' : SegHdrs} {s s' : SegMem GPow} {pg : Nat → BitVec 64} {pgt ga : BitVec 64} {n : Nat}
  {gh : GPowHdr} {tb tb' : Option GPowHdr} {W : BitVec 64 → Prop} {m m' : MachineData}

omit [Kraken.Labels] in
/-- The rows' area is the frame's. -/
theorem rowsArea_frame {R p : BitVec 64} (hp : rowsArea R p) :
    InRange (frameReg R).1 (frameReg R).2 p := by
  have hp := rowsArea_wide hp
  unfold InRange at hp
  show (p - (R - 8#64)).toNat < frameRegBytes
  have e : p - (R - 8#64) = (p - (R + 1152#64)) + 1160#64 := by
    show p - (R - (8 : BitVec 64)) = (p - (R + (1152 : BitVec 64))) + (1160 : BitVec 64)
    ring
  rw [e, BitVec.toNat_add,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  unfold frameRegBytes
  omega

/-- **A byte a step does not write**: data memory, not the runtime's, in none of the machine's
regions, `TABLE` or its blocks, nor in `W`. -/
theorem _root_.ProverX64V3Clmul.Execute.SegWalk.SegStep.byte_kept (hs : SegStep rt S σ sa h s pg pgt ga n gh tb W σ' h' s' tb' m m')
    (H : SegHeld σ m.dmem sa h s pg pgt ga n gh tb) {p : BitVec 64}
    (hm : (m.dmem.get? p).isSome) (hno : ¬ σ.own p)
    (hR : ∀ r ∈ segRegions sa ga pgt n pg h gh s.mem.g, ¬ InRange r.1 r.2 p)
    (htab : ¬ InRange (addrOf tableLabel) tableBytes p)
    (htb : ∀ x, tb = some x → ¬ InRegions (x.blocks babyTable) p) (hW : ¬ W p) :
    m'.dmem.get? p = m.dmem.get? p := by
  refine hs.frame.2.2.2.1 p ?_
  rintro (h1 | ((hw | hw | hw) | ht | hw) | ⟨q, hq, hpq⟩ | hn)
  · exact hno h1
  · exact hR _ List.mem_cons_self hw
  · obtain ⟨q, hq, hpq⟩ := hw
    exact hR q (mem_segRegions hq) hpq
  · obtain ⟨r, hr, hpr⟩ := ownCells_page H hw
    exact hR r hr hpr
  · rcases ht with ht | ⟨x, hx, hpx⟩
    · exact htab ht
    · cases htb0 : tb with
      | some x0 =>
        have e : tb' = tb := hs.table (by simp [htb0])
        rw [e, htb0] at hx
        cases hx
        exact htb _ htb0 hpx
      | none =>
        obtain ⟨b, hb, hpb⟩ := hpx
        have hbn : b ∈ tableNew tb tb' := by rw [htb0, hx]; exact hb
        rcases (handed_byte (hs.tableHanded b hbn) hpb).1 with h1 | h1 | ⟨q, hq, hpq⟩
        · exact hno h1
        · exact ProverX64V3Clmul.KeccakGkr.not_isNone_of_isSome hm h1
        · exact hR q (mem_segRegions hq) hpq
  · exact hW hw
  · exact hR q (mem_segRegions hq) hpq
  · exact ProverX64V3Clmul.KeccakGkr.not_isNone_of_isSome hm hn

end

public section

variable [Host] {c : OpCtx} {S : Nat} {σ σ' : RtState} {h h' : SegHdrs} {s s' : SegMem GPow}
  {tb tb' : Option GPowHdr} {W : BitVec 64 → Prop} {m m' : MachineData}

/-- **The rows' bytes across a step of the machine**: no block of the rows' is written, the rows apart
from the machine (`RowsOff`), the step's own writes `W` missing them. -/
theorem rowBytes_of_step
    (hs : SegStep c.rt S σ c.sa h s c.pg c.pgt c.ga c.n c.gh tb W σ' h' s' tb' m m')
    (H : SegHeld σ m.dmem c.sa h s c.pg c.pgt c.ga c.n c.gh tb) (hla : LiveApart σ m.dmem)
    (hr : RowsAt σ m.dmem c.R s.seg c.rs) (ho : RowsOff c h s tb)
    (hW : ∀ p, W p → ¬ InRegions (rowBlocks c.rs) p) :
    ∀ p, InRegions (rowBlocks c.rs) p → m'.dmem.get? p = m.dmem.get? p := by
  have hnwR : ∀ b ∈ rowBlocks c.rs, NoWrap b.1 b.2 := fun b hb ↦ (hr.live b hb).2.2
  have hnwTb : ∀ x, tb = some x → ∀ q ∈ x.blocks babyTable, NoWrap q.1 q.2 := fun x hx q hq ↦ by
    have ht := H.table
    rw [hx] at ht
    exact ht.2.2.2.2.2.2.2.2.1.1 q (List.mem_cons_of_mem _ hq)
  -- A row block's bytes: not written.
  have rowByte : ∀ b ∈ rowBlocks c.rs, ∀ p, InRange b.1 b.2 p → m'.dmem.get? p = m.dmem.get? p :=
    fun b hb p hp ↦ hs.byte_kept H (mapped_byte (hr.live b hb).2.1 hp)
      (not_own_of_live hla (hr.live b hb).1 hp)
      (fun r hr' hpr ↦ ProverX64V3Clmul.KeccakGkr.not_inRange_of_apart' (hnwR b hb) (H.disj.1 r hr')
        (ho.seg b hb r hr') hp hpr)
      (ProverX64V3Clmul.KeccakGkr.not_inRange_of_apart' (hnwR b hb) H.table.2.1 (ho.table b hb).1 hp)
      (fun x hx ⟨q, hq, hpq⟩ ↦ ProverX64V3Clmul.KeccakGkr.not_inRange_of_apart' (hnwR b hb)
        (hnwTb x hx q hq) ((ho.table b hb).2 x hx q hq) hp hpq)
      fun hw ↦ hW p hw ⟨b, hb, hp⟩
  exact fun p ⟨b, hb, hp⟩ ↦ rowByte b hb p hp

/-- **The rows across a step of the machine**: the rows' tables in place at `m` and apart from the
machine (`RowsOff`), the frame apart from it (`FrameOk`), a step whose own writes `W` miss the
rows' area and blocks, the rows' counts kept: the rows' tables in place at `m'`, apart from the
machine after. -/
theorem rows_of_step (hs : SegStep c.rt S σ c.sa h s c.pg c.pgt c.ga c.n c.gh tb W σ' h' s' tb' m m')
    (H : SegHeld σ m.dmem c.sa h s c.pg c.pgt c.ga c.n c.gh tb) (hla : LiveApart σ m.dmem)
    (hF : FrameOk σ m.dmem c.R c.sa h s c.pg c.pgt c.ga c.n c.gh tb)
    (hr : RowsAt σ m.dmem c.R s.seg c.rs) (ho : RowsOff c h s tb)
    (hrows : s'.seg.rows = s.seg.rows)
    (hW : ∀ p, W p → ¬ rowsArea c.R p ∧ ¬ InRegions (rowBlocks c.rs) p) :
    RowsAt σ' m'.dmem c.R s'.seg c.rs ∧ RowsOff c h' s' tb' := by
  have hnwR : ∀ b ∈ rowBlocks c.rs, NoWrap b.1 b.2 := fun b hb ↦ (hr.live b hb).2.2
  have hnwB : ∀ q ∈ h.blocks, NoWrap q.1 q.2 := fun q hq ↦ H.disj.1 q (mem_segRegions hq)
  have hnwTb : ∀ x, tb = some x → ∀ q ∈ x.blocks babyTable, NoWrap q.1 q.2 := fun x hx q hq ↦ by
    have ht := H.table
    rw [hx] at ht
    exact ht.2.2.2.2.2.2.2.2.1.1 q (List.mem_cons_of_mem _ hq)
  -- A row block's bytes: not written.
  have rowByte : ∀ b ∈ rowBlocks c.rs, ∀ p, InRange b.1 b.2 p → m'.dmem.get? p = m.dmem.get? p :=
    fun b hb p hp ↦ rowBytes_of_step hs H hla hr ho (fun p h ↦ (hW p h).2) p ⟨b, hb, hp⟩
  -- A byte of the rows' area, the frame's: not written.
  have areaByte : ∀ p, rowsArea c.R p → m'.dmem.get? p = m.dmem.get? p := fun p hp ↦ by
    have hpF := rowsArea_frame hp
    exact hs.byte_kept H (mapped_byte hF.mapped hpF)
      (hF.notOwned p ⟨_, List.mem_singleton_self _, hpF⟩)
      (fun r hr' hpr ↦ ProverX64V3Clmul.KeccakGkr.not_inRange_of_apart' hF.noWrap (H.disj.1 r hr')
        (hF.seg r hr') hpF hpr)
      (ProverX64V3Clmul.KeccakGkr.not_inRange_of_apart' hF.noWrap H.table.2.1
        (hF.table _ (List.mem_singleton_self _)).1 hpF)
      (fun x hx ⟨q, hq, hpq⟩ ↦ ProverX64V3Clmul.KeccakGkr.not_inRange_of_apart' hF.noWrap
        (hnwTb x hx q hq) ((hF.table _ (List.mem_singleton_self _)).2 x hx q hq) hpF hpq)
      fun hw ↦ (hW p hw).1 hp
  -- A row block is not the old tables'.
  have notOld : ∀ b ∈ rowBlocks c.rs, b ∉ h.blocks := fun b hb hbh ↦ by
    have := apart_self_pos (ho.seg b hb b (mem_segRegions hbh))
    have := rowBlocks_pos hb
    omega
  -- A row block is solid against a fresh block.
  have solid : ∀ b ∈ rowBlocks c.rs, Solid σ m.dmem h.blocks b := fun b hb ↦
    ⟨hnwR b hb, rowBlocks_pos hb,
      fun p hp ↦ ⟨not_own_of_live hla (hr.live b hb).1 hp, mapped_byte (hr.live b hb).2.1 hp⟩,
      fun q hq ↦ ho.seg b hb q (mem_segRegions hq)⟩
  have fresh : ∀ {G : BitVec 64 → Prop} {q : Region}, (∀ p, G p → InRegions h.blocks p) →
      Handed (S) σ σ' G m m' q.1 q.2 → FreshIn σ m.dmem h.blocks q := fun hG hd p hp ↦ by
    rcases (handed_byte hd hp).1 with h1 | h1 | h1
    · exact .inl h1
    · exact .inr (.inl h1)
    · exact .inr (.inr (hG p h1))
  have hra := hr.agree (σ' := σ') (d' := m'.dmem)
    (fun p hp ↦ hp.elim (areaByte p) fun ⟨b, hb, hpb⟩ ↦ rowByte b hb p hpb)
    fun b hb ↦ (hs.live b).2 (.inl ⟨(hr.live b hb).1, notOld b hb⟩)
  refine ⟨⟨hra.tables, fun t ht ↦ (hra.counts t ht).trans (by rw [hrows]), hra.live, hra.disj,
    hra.frame⟩, ⟨fun b hb r hr' ↦ ?_, fun b hb e he ↦ ho.empty b hb e (hs.empty e he),
    fun b hb ↦ ⟨(ho.table b hb).1, fun x hx q hq ↦ ?_⟩, ho.stack⟩⟩
  · rw [hs.g] at hr'
    by_cases hq : r ∈ h'.blocks
    · rcases hs.handed r hq with h0 | hd
      · exact ho.seg b hb r (mem_segRegions h0)
      · exact (solid b hb).apart_fresh hnwB hd.2.1 (hs.held.pos r hq) (fresh (fun _ h ↦ h) hd)
    · refine ho.seg b hb r ?_
      simp only [segRegions, List.mem_cons, List.mem_append] at hr' ⊢
      tauto
  · cases htb0 : tb with
    | some x0 =>
      have e : tb' = tb := hs.table (by simp [htb0])
      rw [e] at hx
      exact (ho.table b hb).2 x hx q hq
    | none =>
      have hqn : q ∈ tableNew tb tb' := by rw [htb0, hx]; exact hq
      have hd := hs.tableHanded q hqn
      have hTB := hs.held.table
      rw [hx] at hTB
      exact (solid b hb).apart_fresh hnwB hd.2.1 (tableBlocks_pos hTB.2.2.2.2.2.1 q hq)
        (fresh (fun _ h ↦ h) hd)

end

/-! ## `Mid` across a piece's step -/

public section

variable [Host] {c : OpCtx} {isXor : Bool} {ac : Nat} {s s' : SegMem GPow} {m m' : MachineData}
  {σ1 σ2 : RtState} {h1 h2 : SegHdrs} {tb1 tb2 : Option GPowHdr} {W : BitVec 64 → Prop}

/-- **`Mid` across a piece's step**: `Mid` at `m` (its `step`'s witnesses `σ1`, `h1`, `tb1` and
facts given), a step of the machine from `m` to `m'` whose own writes `W` are the callees' stack
or frame bytes off the rows' area, none read-only; the model's step keeping the segment's own
ranges and the rows' counts; RSP `R`, the direction flag clear, R15, the frame's bytes outside
`fw` and `Mid`'s words kept: `Mid` at `m'`. -/
theorem Mid.of_step (M : Mid c isXor ac s m)
    (hs0 : SegStep c.rt (c.S + 8) c.σ c.sa c.h c.s c.pg c.pgt c.ga c.n c.gh c.tb c.W
      σ1 h1 s tb1 c.m0 m)
    (hra : RowsAt σ1 m.dmem c.R s.seg c.rs)
    (hOn : SegOn c.rt (c.S + 8) σ1 c.sa h1 s c.pg c.pgt c.ga c.n c.gh tb1 m)
    (hF : FrameOk σ1 m.dmem c.R c.sa h1 s c.pg c.pgt c.ga c.n c.gh tb1)
    (hlk : ∀ l ∈ lookupLabels, OffTable tb1 [(addrOf l, 16)]) (hro : RowsOff c h1 s tb1)
    (hs : SegStep c.rt (c.S + 8) σ1 c.sa h1 s c.pg c.pgt c.ga c.n c.gh tb1 W σ2 h2 s' tb2 m m')
    (hW : ∀ p, W p → scratchRet c.m0 (c.S + 8) p ∨
      (InRange (frameReg c.R).1 (frameReg c.R).2 p ∧ ¬ rowsArea c.R p))
    (hWro : ∀ p, W p → ¬ RoByte p)
    (hown : s'.seg.own = s.seg.own) (hrows : s'.seg.rows = s.seg.rows)
    (hrsp : rspOf m' = c.R) (hdf : m'.df = false) (hr15 : reg m' .r15 = reg m .r15)
    (hkeep : ∀ p, InRange (frameReg c.R).1 (frameReg c.R).2 p → ¬ fw c p →
      m'.dmem.get? p = m.dmem.get? p)
    (hacW : WordAt m'.dmem (c.R + 96#64) 8 ac) (hacW48 : WordAt m'.dmem (c.R + 48#64) 8 ac)
    (htag : WordAt m'.dmem (c.R + 112#64) 1 (tagOf isXor))
    (hsegW : WordAt m'.dmem c.R 8 c.sa.toNat)
    (hpendW : WordAt m'.dmem (c.R + 176#64) 8 (c.sa + 48#64).toNat)
    (hfixW : WordAt m'.dmem (c.R + 488#64) 8 (c.sa + 24#64).toNat) :
    Mid c isXor ac s' m' := by
  obtain ⟨hR0, hla0, hbl0⟩ := M.entry
  have hrspm : rspOf m = c.R := M.rsp
  -- The step from the handler's entry.
  have hst : SegStep c.rt (c.S + 8) c.σ c.sa c.h c.s c.pg c.pgt c.ga c.n c.gh c.tb c.W
      σ2 h2 s' tb2 c.m0 m' := by
    refine (SegStep.trans hla0 hbl0 hs0 hs M.own fun p h1 h2 ↦ ?_).mono fun p hp ↦ ?_
    · exact absurd (by unfold scratchRet at h1 ⊢; rw [hrspm, ← hR0]; exact h1) h2
    · rcases hp with hp | hp
      · exact hp
      · rcases hW p hp with h | ⟨h, -⟩
        · exact .inl h
        · exact .inr h
  -- The rows' blocks and area miss `W`.
  have hstk : ∀ b ∈ rowBlocks c.rs, Apart b.1 b.2 (rspOf c.m0 - BitVec.ofNat 64 (c.S + 8))
      (c.S + 8 + 8) := fun b hb ↦ by
    have e : rspOf c.m0 - BitVec.ofNat 64 (c.S + 8) = c.R - 8#64 - BitVec.ofNat 64 c.S := by
      rw [hR0, BitVec.ofNat_add]
      ring
    rw [e]
    exact hro.stack b hb
  have hstkNW : NoWrap (rspOf c.m0 - BitVec.ofNat 64 (c.S + 8)) (c.S + 8 + 8) := by
    have := ProverX64V3Clmul.Execute.SegWalk.stack_noWrap hOn.rt.1
    rwa [hrspm, ← hR0] at this
  have hW' : ∀ p, W p → ¬ rowsArea c.R p ∧ ¬ InRegions (rowBlocks c.rs) p := fun p hp ↦ by
    rcases hW p hp with h | ⟨h, hna⟩
    · refine ⟨fun ha ↦ ?_, fun ⟨b, hb, hpb⟩ ↦ ProverX64V3Clmul.KeccakGkr.not_inRange_of_apart'
        (hra.live b hb).2.2 hstkNW (hstk b hb) hpb h⟩
      -- The callees' stack lies below `R + 8`, the rows' area from `R + 1152`.
      have hS := hOn.rt.1.1
      rw [hrspm] at hS
      have e1 : (rspOf c.m0 - BitVec.ofNat 64 (c.S + 8)).toNat = c.R.toNat - (c.S + 8) := by
        rw [hR0]; exact ProverX64V3Clmul.KeccakGkr.toNat_sub_of_le (by omega)
      have h1 := (ProverX64V3Clmul.Runtime.inRange_iff hstkNW).1 h
      rw [e1] at h1
      have hnwF : NoWrap (frameReg c.R).1 (frameReg c.R).2 := hF.noWrap
      have e8 : (c.R - 8#64).toNat = c.R.toNat - 8 :=
        ProverX64V3Clmul.KeccakGkr.toNat_sub_of_le (S := 8) (by omega)
      unfold NoWrap frameReg frameRegBytes at hnwF
      dsimp only at hnwF
      rw [e8] at hnwF
      have e2 : (c.R + 1152#64).toNat = c.R.toNat + 1152 := by
        rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      have h2 := (ProverX64V3Clmul.Runtime.inRange_iff (by rw [e2]; omega)).1 (rowsArea_wide ha)
      rw [e2] at h2
      omega
    · exact ⟨hna, fun ⟨b, hb, hpb⟩ ↦ ProverX64V3Clmul.KeccakGkr.not_inRange_of_apart'
        (hra.live b hb).2.2 hF.noWrap (hra.frame b hb) hpb h⟩
  obtain ⟨hra', hro'⟩ := rows_of_step hs hOn.held hOn.rt.2.2.1 hF hra hro hrows hW'
  obtain ⟨hF', hlk'⟩ := FrameOk.of_step hOn hF hlk hs
  have hOn' : SegOn c.rt (c.S + 8) σ2 c.sa h2 s' c.pg c.pgt c.ga c.n c.gh tb2 m' :=
    SegOn.of_step hOn hs (by rw [hrsp, hrspm]) hdf hWro
  exact {
    rsp := hrsp
    df := hdf
    keep := fun p hp hfw ↦ (hkeep p hp hfw).trans (M.keep p hp hfw)
    r15 := hr15.trans M.r15
    step := ⟨σ2, h2, tb2, hst, hra', hOn', hF', hlk', hro'⟩
    entry := M.entry
    own := hown.trans M.own
    ownPaged := M.ownPaged
    align := M.align
    segW := hsegW
    pendW := hpendW
    fixW := hfixW
    acLt := M.acLt
    acW := hacW
    acW48 := hacW48
    tag := htag }

/-- **The program's sites between the pieces**: in memory that agrees with `Mid`'s machine outside
what the handler writes (`c.W`: the callees' stack, the frame), as at `ExecError::new`'s call
after the error's arguments are stored. The entry's `SitesFoot` across `Mid`'s step. -/
theorem Mid.sitesAt (H : OpPre c) (M : Mid c isXor ac s m) {d : DataMem}
    (hd : ∀ p, ¬ c.W p → d.get? p = m.dmem.get? p) : SitesAt d (BitVec.ofNat 64 c.prog) :=
  have ⟨_, hP⟩ := H.sites
  have ⟨_, _, _, hs, _⟩ := M.step
  hP.sitesAt_step hP.w hs fun p hp ↦ hd p (hP.w p hp)

end

end ProverX64V3Clmul.Execute.SegWalk.Arith

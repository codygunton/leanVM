module

public import ProverX64V3Clmul.Execute.SegWalk.Keccak.Placed.State
public import ProverX64V3Clmul.Execute.SegWalk.OnRt

/-!
# `walk::<Segment>`'s `KECCAK` handler (x86-64): the placed write's own writes

Between its calls the placed write writes only its frame (in `fw`, off the rows' tables) and the
temporary blocks `T` (`OwnW`). `PAt.of_writes`: `PAt` across such writes.

- `PAt.hframe`: the handler's frame at the state's machine (`HFrame` of `zAt`);
- `PAt.L_not_own`: no byte of `keccak_steps`' 24 bytes, its block or `T` is the runtime's;
- `PAt.T_not_foot`: no byte of `T` is the machine's.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Keccak.Placed

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open LeanVM LeanVM.Parameters LeanVM.Semantics
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverAsm.Model.Segments (SegMem)
open ProverAsm.Model.Hints (GPow babyTable)
open ProverX64V3Clmul.Execute.WalkMem (lanesBytes)
open ProverX64V3Clmul.Execute.SegWalk.Arith (RowsOff)
open ProverX64V3Clmul.Execute.SegWalk.Loop (LanesStep)
open ProverX64V3Clmul.KeccakGkr (not_inRange_of_apart' isNone_of_kept not_isNone_of_isSome)

@[expose] public section

/-- **The handler's own writes in the placed write**: frame bytes among its writes (`fw`), off
the rows' tables, or bytes of the temporary blocks `T`. -/
def OwnW (c : OpCtx) (T : List Region) (p : BitVec 64) : Prop :=
  (InRange (frameReg c.R).1 (frameReg c.R).2 p ∧ fw c p ∧ ¬ rowsArea c.R p) ∨ InRegions T p

/-- **The handler's context at the state's machine** `m`: `c`'s with the runtime `σ1`, the tables
`h1`, the machine `s`, `TABLE` `tb1`. -/
abbrev zAt (c : OpCtx) (σ1 : RtState) (h1 : SegHdrs) (s : SegMem GPow) (tb1 : Option GPowHdr)
    (m : MachineData) : HCtx :=
  { c.toHCtx with σ := σ1, h := h1, s := s, tb := tb1, m0 := m }

end

public section

variable [Host] {c : OpCtx} {la : BitVec 64} {hk hk' : VecHdr} {ks : Array KeccakState}
  {lanes : KeccakState} {T : List Region} {σ1 : RtState} {h1 : SegHdrs}
  {s : SegMem GPow} {tb1 : Option GPowHdr} {m m' : MachineData}

/-- **The handler's frame at the state's machine.** -/
theorem PAt.hframe (M : PAt c la hk ks lanes σ1 h1 s tb1 hk' T m) :
    HFrame (zAt c σ1 h1 s tb1 m) :=
  ⟨M.rsp, M.on, M.align, M.frame, M.lookups, ownPaged_of_own M.ownPaged M.own⟩

/-- **No byte of `keccak_steps`' 24 bytes, its block or `T` is the runtime's.** -/
theorem PAt.L_not_own (M : PAt c la hk ks lanes σ1 h1 s tb1 hk' T m) {b : Region}
    (hb : b ∈ (la, 24) :: hk'.block lanesBytes ++ T) {p : BitVec 64} (hp : InRange b.1 b.2 p) :
    ¬ σ1.own p :=
  M.off.notOwned p ⟨b, hb, hp⟩

omit [Host] in
/-- A block of `T` is among `PAt`'s regions. -/
theorem mem_L_of_T {b : Region} (hb : b ∈ T) : b ∈ (la, 24) :: hk'.block lanesBytes ++ T :=
  List.mem_append_right _ hb

/-- **No byte of `T` is the machine's** (`Foot`). -/
theorem PAt.T_not_foot (M : PAt c la hk ks lanes σ1 h1 s tb1 hk' T m) {p : BitVec 64}
    (hp : InRegions T p) : ¬ Foot c.sa h1 s c.pg c.pgt c.ga c.n c.gh tb1 p := by
  obtain ⟨b, hb, hpb⟩ := hp
  have hbL := mem_L_of_T (la := la) (hk' := hk') hb
  have hnw := (M.mapped b hbL).2.1
  rintro (⟨r, hr, hpr⟩ | (hin | ⟨x, hx, q, hq, hpq⟩) | ⟨e, he, hin⟩)
  · exact not_inRange_of_apart' hnw (M.on.held.disj.1 r hr) (M.off.seg b hbL r hr) hpb hpr
  · exact not_inRange_of_apart' hnw M.on.held.table.2.1 (M.off.table b hbL).1 hpb hin
  · have ht := M.on.held.table
    rw [hx] at ht
    exact not_inRange_of_apart' hnw (ht.2.2.2.2.2.2.2.2.1.1 q (List.mem_cons_of_mem _ hq))
      ((M.off.table b hbL).2 x hx q hq) hpb hpq
  · exact not_inRange_of_apart' hnw (M.on.held.empty e he).1 (M.off.empty b hbL e he) hpb hin

/-- **A byte of `T` is none of the frame's.** -/
theorem PAt.T_not_frame (M : PAt c la hk ks lanes σ1 h1 s tb1 hk' T m) {p : BitVec 64}
    (hT : InRegions T p) (hf : InRange (frameReg c.R).1 (frameReg c.R).2 p) : False := by
  obtain ⟨t, ht, hpt⟩ := hT
  have htL := mem_L_of_T (la := la) (hk' := hk') ht
  exact not_inRange_of_apart' (M.mapped t htL).2.1 M.frame.noWrap (M.off.frame t htL) hpt hf

/-- **A byte of `keccak_steps`' 24 bytes or its block is none of the handler's own writes.** -/
theorem PAt.lanes_not_ownW (M : PAt c la hk ks lanes σ1 h1 s tb1 hk' T m) {b : Region}
    (hb : b ∈ (la, 24) :: hk'.block lanesBytes) {p : BitVec 64} (hp : InRange b.1 b.2 p) :
    ¬ OwnW c T p := by
  have hbL : b ∈ (la, 24) :: hk'.block lanesBytes ++ T := List.mem_append_left _ hb
  have hnw := (M.mapped b hbL).2.1
  rintro (⟨hf, -, -⟩ | ⟨t, ht, hpt⟩)
  · exact not_inRange_of_apart' hnw M.frame.noWrap (M.off.frame b hbL) hp hf
  · have htL := mem_L_of_T (la := la) (hk' := hk') ht
    exact not_inRange_of_apart' (M.mapped t htL).2.1 hnw
      (M.tempsApart t ht b (List.mem_append_left _ hb)) hpt hp

/-- **A byte of the rows' tables is none of the handler's own writes.** -/
theorem PAt.rows_not_ownW (M : PAt c la hk ks lanes σ1 h1 s tb1 hk' T m) {p : BitVec 64}
    (hp : rowsArea c.R p ∨ InRegions (rowBlocks c.rs) p) : ¬ OwnW c T p := by
  rintro (⟨hf, -, hna⟩ | ⟨t, ht, hpt⟩)
  · rcases hp with hp | ⟨b, hb, hpb⟩
    · exact hna hp
    · exact not_inRange_of_apart' (M.rows.live b hb).2.2 M.frame.noWrap (M.rows.frame b hb) hpb hf
  · have htL := mem_L_of_T (la := la) (hk' := hk') ht
    rcases hp with hp | ⟨b, hb, hpb⟩
    · exact M.T_not_frame ⟨t, ht, hpt⟩ (Arith.rowsArea_frame hp)
    · exact not_inRange_of_apart' (M.mapped t htL).2.1 (M.rows.live b hb).2.2
        (M.tempsApart t ht b (List.mem_append_right _ hb)) hpt hpb

/-- **The placed write's state across its own writes**: `PAt` at `m`, memory changed only in `X`,
the handler's own writes (`OwnW`); RSP `R`, the direction flag clear, R15 and the segment's word
kept: `PAt` at `m'`. -/
theorem PAt.of_writes (M : PAt c la hk ks lanes σ1 h1 s tb1 hk' T m)
    (hkd : Kept m.dmem m'.dmem) {X : BitVec 64 → Prop} (hw : SameOutside m.dmem m'.dmem X)
    (hX : ∀ p, X p → OwnW c T p) (hrsp : rspOf m' = c.R) (hdf : m'.df = false)
    (hr15 : reg m' .r15 = reg m .r15) (hsegW : WordAt m'.dmem c.R 8 c.sa.toNat) :
    PAt c la hk ks lanes σ1 h1 s tb1 hk' T m' := by
  have HF := M.hframe
  have hla1 := M.on.rt.2.2.1
  have hXown : ∀ p, X p → ¬ σ1.own p := fun p hp ↦ by
    rcases hX p hp with ⟨hf, -⟩ | ⟨b, hb, hpb⟩
    · exact M.frame.notOwned p ⟨_, List.mem_singleton_self _, hf⟩
    · exact M.L_not_own (mem_L_of_T hb) hpb
  have hXgot : ∀ l ∈ runtimeSyms, ∀ i < 8, ¬ X (gotAddr l + BitVec.ofNat 64 i) := by
    intro l hl i hi hp
    rcases hX _ hp with ⟨hf, -⟩ | ⟨b, hb, hpb⟩
    · exact M.frame.got l hl i hi hf
    · exact M.on.rt.2.2.2.2.1.2.1 b (M.live b (List.mem_append_right _ hb)).1 l hl i hi hpb
  have Ffr : ProverX64V3Clmul.KeccakGkr.Frame c.rt σ1 σ1 X (fun _ ↦ False) m m' :=
    Frame.of_safe M.on.rt.2.1 hla1 M.on.rt.2.2.2.2.1 hkd hw hXown hXgot
  -- Memory kept where `X` is not.
  have hkeepX : ∀ p, ¬ OwnW c T p → m'.dmem.get? p = m.dmem.get? p := fun p hp ↦
    hw p fun hx ↦ hp (hX p hx)
  have footKept : ∀ p, Foot c.sa h1 s c.pg c.pgt c.ga c.n c.gh tb1 p →
      m'.dmem.get? p = m.dmem.get? p := fun p hp ↦ hkeepX p fun h ↦ by
    rcases h with ⟨hf, -⟩ | hT
    · exact foot_not_frame M.on.held M.frame hp hf
    · exact M.T_not_foot hT hp
  have hH' := M.on.held.agree hkd footKept
  -- The step from the entry, then the writes.
  have hstep : OpStep c.rt (c.S + 8) c.σ c.sa c.h c.s c.pg c.pgt c.ga c.n c.gh c.tb
      (fun p ↦ c.W p ∨ InRange la 24 p) (rowBlocks c.rs ++ hk.block lanesBytes) σ1 h1 s tb1
      (rowBlocks c.rs ++ hk'.block lanesBytes ++ T) c.m0 m' := by
    refine { M.step with
      frame := ProverX64V3Clmul.Execute.SegWalk.Frame.mono_src
        (ProverX64V3Clmul.KeccakGkr.Frame.trans M.step.frame Ffr) (fun p hp ↦ ?_)
        (fun p hp ↦ hp.elim .inl False.elim)
      held := hH'
      handed := fun b hb ↦ (M.step.handed b hb).imp_right fun hd ↦
        handed_later hd (fun i hi ↦ hkd _ (hd.1 i hi)) fun p hp ↦ not_own_of_live M.on.rt.2.2.1
          ((M.step.live b).2 (.inr (List.mem_append_left _ hb))) hp
      tableHanded := fun b hb ↦ handed_later (M.step.tableHanded b hb) (fun i hi ↦ hkd _ ((M.step.tableHanded b hb).1 i hi)) fun p hp ↦
        not_own_of_live M.on.rt.2.2.1
          ((M.step.live b).2 (.inr (List.mem_append_right _ hb))) hp
      hole := M.step.hole.trans (HoleKept.of_sameOutside hw fun p hp ↦ by
        rcases hX p hp with ⟨hf, -⟩ | ⟨b, hb, hpb⟩
        · exact mapped_byte M.frame.mapped hf
        · exact mapped_byte (M.mapped b (mem_L_of_T hb)).1 hpb) }
    rcases hp with hp | hp
    · exact .inl hp
    rcases hX p hp with ⟨hf, -⟩ | ⟨b, hb, hpb⟩
    · exact .inl (.inr (.inr (.inl (.inl (.inr hf)))))
    · -- a byte of a temporary block, handed since the entry
      have hbr : b ∈ c.h.blocks ++ (rowBlocks c.rs ++ hk.block lanesBytes) ∨
          Handed (c.S + 8) c.σ σ1
            (fun p ↦ InRegions c.h.blocks p ∨ InRegions (rowBlocks c.rs ++ hk.block lanesBytes) p)
            c.m0 m b.1 b.2 :=
        M.step.handed b (List.mem_append_right _ (List.mem_append_right _ hb))
      rcases hbr with hbr | hd
      · rcases List.mem_append.1 hbr with hbr | hbr
        · exact .inl (.inl (.inr (.inl ⟨b, hbr, hpb⟩)))
        · exact .inl (.inr (.inr (.inr ⟨b, hbr, hpb⟩)))
      · rcases (handed_byte hd hpb).1 with h | h | h | h
        · exact .inr (.inl h)
        · exact .inr (.inr h)
        · exact .inl (.inl (.inr (.inl h)))
        · exact .inl (.inr (.inr (.inr h)))
  have hrt' : RtPre c.rt (c.S + 8) σ1 m' :=
    ProverX64V3Clmul.KeccakGkr.RtPre.at_frame (j := 0) M.on.rt Ffr (fun _ h ↦ h.elim)
      (by rw [hrsp, M.rsp]; exact (BitVec.sub_zero _).symm)
  have hOn' : SegOn c.rt (c.S + 8) σ1 c.sa h1 s c.pg c.pgt c.ga c.n c.gh tb1 m' :=
    SegOn.of_rt M.on hrt' (by rw [hrsp, M.rsp]) hdf hH' fun p hp ↦ by
      obtain ⟨x, hx, -, hca, -⟩ := M.on.ro hp
      refine ⟨fun ho ↦ hca.2.2 _ hx (by rwa [ProverX64V3Clmul.Execute.SegWalk.base_off]),
        hkeepX p fun h ↦ ?_⟩
      rcases h with ⟨hf, -⟩ | hT
      · exact W_ro HF (p := p) (.inr hf) hp
      · exact M.tempsRo p hp hT
  exact {
    rsp := hrsp
    df := hdf
    keep := fun p hp hfw ↦ (hkeepX p fun h ↦ h.elim (fun h ↦ hfw h.2.1) fun hT ↦
      (M.T_not_frame hT hp)).trans (M.keep p hp hfw)
    r15 := hr15.trans M.r15
    step := hstep
    rows := M.rows.agree (fun p hp ↦ hkeepX p (M.rows_not_ownW hp)) fun b hb ↦ (M.rows.live b hb).1
    on := hOn'
    frame := { M.frame with mapped := ProverX64V3Clmul.Execute.SegWalk.Mapped.kept M.frame.mapped hkd }
    lookups := M.lookups
    rowsOff := M.rowsOff
    lanes := lanesStep_agree M.lanes fun p hp ↦ by
      rcases hp with hp | ⟨b, hb, hpb⟩
      · exact hkeepX p (M.lanes_not_ownW List.mem_cons_self hp)
      · exact hkeepX p (M.lanes_not_ownW (List.mem_cons_of_mem _ hb) hpb)
    live := fun b hb ↦ ⟨(M.live b hb).1,
      ProverX64V3Clmul.Execute.SegWalk.Mapped.kept (M.live b hb).2.1 hkd, (M.live b hb).2.2⟩
    laMapped := ⟨ProverX64V3Clmul.Execute.SegWalk.Mapped.kept M.laMapped.1 hkd, M.laMapped.2⟩
    off := M.off
    lanesRows := M.lanesRows
    tempsApart := M.tempsApart
    tempsDisj := M.tempsDisj
    tempsPos := M.tempsPos
    tempsRo := M.tempsRo
    rbLive := M.rbLive
    entry := M.entry
    own := M.own
    ranges := M.ranges
    ownPaged := M.ownPaged
    rowsEq := M.rowsEq
    align := M.align
    segW := hsegW
    rowsKept := fun p hp ↦ (hkeepX p (M.rows_not_ownW (.inr hp))).trans (M.rowsKept p hp) }

/-- **A temporary block is the run's**: it is live and off the segment's machine. -/
theorem PAt.has_temp {ρ : RunCfg} {k : Nat} (hp : Under ρ k (RowKit.pctx c σ1 h1 s tb1 m)) (M : PAt c la hk ks lanes σ1 h1 s tb1 hk' T m)
    {b : Region} (hb : b ∈ T) : Has ρ m.dmem b.1 b.2 :=
  hp.hin.has_off hp.ok M.step.frame.2.1 M.step.frame.2.2.1 M.on.held rfl (M.live b (List.mem_append_right _ hb)).1 fun _ hq hf ↦ M.T_not_foot ⟨b, hb, hq⟩ hf

/-- **What `free` of a temporary block takes at a call** (`m1`, RSP `R - 8`): the block is live, off the callee's stack and not frozen; the run keeps the
memory data. -/
theorem PAt.free_in {ρ : RunCfg} {k : Nat} (hp : KOn ρ k c la) (hR : ReadsOff c.toHCtx ((la, 24) :: rowBlocks c.rs ++ hk.block lanesBytes)) (hrm : SegWalk.Room ρ s 1 1)
    (M : PAt c la hk ks lanes σ1 h1 s tb1 hk' T m) {m1 : MachineData} (SC : SegOn c.rt c.S σ1 c.sa h1 s c.pg c.pgt c.ga c.n c.gh tb1 m1)
    (hr1 : rspOf m1 = c.R - 8#64) {b : BitVec 64} {n : Nat} (hb : (b, n) ∈ T) :
    (b, n) ∈ σ1.live ∧ (∀ i < n, ¬ scratchRet m1 c.S (b + BitVec.ofNat 64 i)) ∧ (∀ a, InRange b n a → ¬ ρ.Frozen m1.dmem a) ∧
      ∀ {σ2 : RtState} {m2 : MachineData}, RtPostRel c.rt c.S σ1 σ2 (InRange b n) (InRange b n) m1 m2 → Kept m1.dmem m2.dmem := by
  have hbL : (b, n) ∈ (la, 24) :: hk'.block lanesBytes ++ T := List.mem_append_right _ hb
  have hlive := (M.live _ (List.mem_append_right _ hb)).1
  refine ⟨hlive, fun i hi hs ↦ ?_, fun a ha ↦ (M.under hp hR hrm).hin.not_frozen_off SC.held rfl fun hf ↦ M.T_not_foot ⟨_, hb, ha⟩ hf,
    fun h ↦ hp.full.kept (hp.hin.rt ▸ SC.rt.2.1) (hp.hin.rt ▸ h.2.1) h.2.2.1 (fun _ hq ↦ ⟨_, hlive, hq⟩) h.1.2⟩
  have hoff := M.off.stack _ hbL
  have hnwS := stack_noWrap SC.rt.1
  unfold scratchRet at hs
  rw [hr1] at hs hnwS
  exact ProverX64V3Clmul.KeccakGkr.not_inRange_of_apart' (M.mapped _ hbL).2.1 hnwS (by dsimp only at hoff ⊢; unfold Apart at hoff ⊢; omega) (inRange_off0 hi) hs

end

end ProverX64V3Clmul.Execute.SegWalk.Keccak.Placed

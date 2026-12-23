module

public import ProverX64V3Clmul.Execute.WalkMem.RowChunkProof
public import ProverX64V3Clmul.Execute.WalkMem.ErrCall
public import ProverX64V3Clmul.Execute.WalkMem.Run

/-!
# The lanes' push on `keccak_steps` and the loop's state (x86-64)

`KECCAK`'s handler pushes the lanes on the `Vec<Lanes>` at `la` (`keccak_steps.push`,
`execute.rs:1436`): if the `Vec` is full it first calls `grow_one`, which may move its block; then
it writes the lanes to the element at `200 len` and the length `len + 1`. The run changes the
`Vec`'s header (`la`'s 24 bytes) and its block, so `MemWalkKit.Held` changes through `held_lanes`
(`LanesPushed`), and the loop's blocks change: the old block `Ob` (`s.hk`'s) leaves, the new one
`N` (`hk'`'s) comes, an old one or fresh.

- `Held.lanesW_off`: a byte of the `Vec`'s header or block (`LanesW`) is none of what `Held`
  reads besides them, nor a fixed local.
- `On.of_lanes`: the loop after such a run (`On.of_rowBlocks`'s argument, for the `Vec<Lanes>`):
  the runtime's new state, the steps `ks'`, the header `hk'`, a `Step`, the locals kept.
- `LanesAt`: the state at the push (directive 4217) from the loop's state, after `grow_one` or
  not (`On.lanesAt_room`, `On.lanesAt_grow`); `On.of_lanesAt`: the loop after the push's writes.
-/

namespace ProverX64V3Clmul.Execute.WalkMem

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverAsm.Statement.RawVec (GrowOnePostFor RawVecAt)
open ProverX64V3Clmul.KeccakGkr (toNat_sub_of_le toNat_add_of_lt not_isNone_of_isSome isNone_of_kept)
open ProverX64V3Clmul.Hints (TableMem inRange_off0 tableLabel tableBytes)
open ProverX64V3Clmul.Execute.SegWalk (mapped_byte)
open ProverX64V3Clmul.Execute.SegRun (runBytes walkResBytes)
open ProverAsm.Model.Hints (babyTable)
open LeanVM.Semantics (KeccakState)

@[expose] public section

/-- **The bytes the lanes' push writes**: the `Vec<Lanes>`'s header and its block. -/
def LanesW (c : Ctx) (s : LS) (p : BitVec 64) : Prop :=
  InRange c.la 24 p ∨ InRegions (s.hk.block lanesBytes) p

end

public section

variable [Host] {c : Ctx} {s : LS} {d : DataMem}

/-- **A byte the lanes' push writes** is in none of the `Mem`'s regions, the result's, the `Run`'s,
the `RowSet`'s, the other blocks, `fp`'s or `next_free`'s slot, the fixed locals, and none of what
`Held` reads in no region. -/
theorem Held.lanesW_off (H : Held c s d) {p : BitVec 64} (hp : LanesW c s p) :
    ¬ InRegions ((c.ma, memBytes) :: s.hm.blocks s.mem) p ∧ ¬ InRange c.res walkResBytes p ∧
      ¬ InRange c.ra runBytes p ∧ ¬ InRange c.rows 192 p ∧
      ¬ InRegions (s.hs.block 40 ++ s.hc.block 4 ++ rowSetBlocks s.rh) p ∧
      ¬ InRange (c.slot 92) 4 p ∧ ¬ InRange (c.slot 956) 4 p ∧ ¬ slotBytes c p ∧
      ¬ c.K.reads p ∧ ¬ TableMem s.tb p ∧ ¬ (∃ q ∈ roData, InRange q.1 q.2 p) ∧
      ¬ (s.hm.t.mask = 0 ∧ InRange s.hm.ctrl 16 p) := by
  have hLa : (c.la, 24) ∈ c.fixedRegs := by simp [Ctx.fixedRegs]
  have hsym : ∀ {a b : Region}, Apart a.1 a.2 b.1 b.2 → Apart b.1 b.2 a.1 a.2 := fun h ↦ h.symm
  have : Std.Symm (fun x y : Region ↦ Apart x.1 x.2 y.1 y.2) := ⟨fun _ _ h ↦ hsym h⟩
  obtain ⟨hnwR, hpw⟩ := H.disj
  obtain ⟨hpF, hpB, -⟩ := List.pairwise_append.mp hpw
  have hnwF : ∀ {r : Region}, r ∈ c.fixedRegs → NoWrap r.1 r.2 := fun hr ↦
    hnwR _ (List.mem_append_left _ hr)
  have hnwB : ∀ {r : Region}, r ∈ s.blocks → NoWrap r.1 r.2 := fun hr ↦
    hnwR _ (List.mem_append_right _ hr)
  -- The blocks besides the `Vec`'s, apart from the `Vec`'s.
  set A : List Region := s.hm.blocks s.mem ++ s.hs.block 40 ++ s.hc.block 4 ++ rowSetBlocks s.rh
  have hAB : ∀ {y : Region}, y ∈ A → y ∈ s.blocks := fun hy ↦ by
    unfold LS.blocks; exact List.mem_append_left _ hy
  have hAK : ∀ y ∈ A, ∀ b ∈ s.hk.block lanesBytes, Apart y.1 y.2 b.1 b.2 := by
    have hpB' := hpB
    unfold LS.blocks at hpB'
    exact (List.pairwise_append.mp hpB').2.2
  -- `p` is in the header or in the block, a region of the loop's.
  obtain ⟨x, hxR, hpx⟩ : ∃ x ∈ s.regions c, InRange x.1 x.2 p := by
    rcases hp with hp | ⟨b, hb, hpb⟩
    · exact ⟨_, List.mem_append_left _ hLa, hp⟩
    · exact ⟨b, List.mem_append_right _ (LS.mem_blocks.2.2.2.2 hb), hpb⟩
  -- No fixed region but the header holds `p`.
  have hfix : ∀ r ∈ c.fixedRegs, r ≠ (c.la, 24) → ¬ InRange r.1 r.2 p := by
    intro r hr hne hpr
    rcases hp with hp | ⟨b, hb, hpb⟩
    · exact not_inRange_of_apart (hpF.forall hr hLa hne) (hnwF hr) (hnwF hLa) hpr hp
    · exact H.fixed_not_block hr hpr ⟨b, LS.mem_blocks.2.2.2.2 hb, hpb⟩
  -- No other block holds `p`.
  have hblk : ∀ y ∈ A, ¬ InRange y.1 y.2 p := by
    intro y hy hpy
    rcases hp with hp | ⟨b, hb, hpb⟩
    · exact H.fixed_not_block hLa hp ⟨y, hAB hy, hpy⟩
    · exact not_inRange_of_apart (hAK y hy b hb) (hnwB (hAB hy))
        (hnwB (LS.mem_blocks.2.2.2.2 hb)) hpy hpb
  have hFr : c.frameReg ∈ c.fixedRegs := List.mem_cons_self
  have hnF : ¬ InRange (c.R - 8#64) frameBytes p :=
    hfix c.frameReg hFr fun h ↦ absurd (congrArg Prod.snd h) (by decide : ¬ (walkFrame + 8 = 24))
  have hnwFr : NoWrap (c.R - 8#64) frameBytes := hnwF hFr
  have hR := H.region_not_reads hxR hpx
  refine ⟨?_, hfix (c.res, walkResBytes) (by simp [Ctx.fixedRegs])
      (fun h ↦ absurd (congrArg Prod.snd h) (by decide : ¬ (walkResBytes = 24))),
    hfix (c.ra, runBytes) (by simp [Ctx.fixedRegs])
      (fun h ↦ absurd (congrArg Prod.snd h) (by decide : ¬ (runBytes = 24))),
    fun h ↦ hnF (rows_frame (c := c) hnwFr h).1, ?_,
    fun h ↦ hnF (c.slot_in_frame (o := 92) (n := 4) (by decide) h),
    fun h ↦ hnF (c.slot_in_frame (o := 956) (n := 4) (by decide) h),
    fun h ↦ hnF (local_inFrame (hl := false) hnwFr (.inl h)), hR.1, hR.2.1, hR.2.2.1, hR.2.2.2⟩
  · rintro ⟨y, hy, hpy⟩
    rcases List.mem_cons.mp hy with rfl | hy
    · exact hfix (c.ma, memBytes) (by simp [Ctx.fixedRegs])
        (fun h ↦ absurd (congrArg Prod.snd h) (by decide : ¬ (memBytes = 24))) hpy
    · exact hblk y (by simp only [A, List.mem_append]; exact .inl (.inl (.inl hy))) hpy
  · rintro ⟨y, hy, hpy⟩
    refine hblk y ?_ hpy
    simp only [A, List.mem_append] at hy ⊢
    rcases hy with (hy | hy) | hy
    · exact .inl (.inl (.inr hy))
    · exact .inl (.inr hy)
    · exact .inr hy

/-- **The loop after a run that pushes the lanes** (see the module's docstring): the run from `m`
a runtime frame whose writes are the callees' stack, the handler's spills, the `Vec`'s header and
the new block, the old block `Ob` given; the lanes pushed (`LanesPushed`) to the header `hk'` and
the steps `ks'`; the old block leaves the live blocks, the new one comes, an old one or fresh,
mapped, apart from the callees' stack. Then the loop holds `s` with the runtime at `σ'`, the steps
`ks'` and the header `hk'`, a `Step` from `m` handing nothing out, the handler's locals kept. -/
theorem On.of_lanes {L : Nat} {m m' : MachineData} (h : On c s L m) {σ' : RtState}
    {W : BitVec 64 → Prop} {hk' : VecHdr} {ks' : Array KeccakState}
    (hF : KeccakGkr.Frame c.rt s.σ σ' W (InRegions (s.hk.block lanesBytes)) m m')
    (hW : ∀ p, W p → InRange (c.R - BitVec.ofNat 64 (c.S + 8)) (c.S + 8) p ∨ OpScratch c s p ∨
      InRange c.la 24 p ∨ InRegions (hk'.block lanesBytes) p)
    (hrsp : rspOf m' = c.R) (hdf : m'.df = false)
    (hlp : LanesPushed m.dmem m'.dmem c.la s.hk hk' s.ks ks')
    (hls : LiveSwap s.σ σ' (s.hk.block lanesBytes) (hk'.block lanesBytes))
    (hfresh : ∀ b ∈ hk'.block lanesBytes, b ∈ s.hk.block lanesBytes ∨ ∀ i < b.2,
      s.σ.own (b.1 + BitVec.ofNat 64 i) ∨ (m.dmem.get? (b.1 + BitVec.ofNat 64 i)).isNone ∨
        InRegions (s.hk.block lanesBytes) (b.1 + BitVec.ofNat 64 i))
    (hNm : ∀ b ∈ hk'.block lanesBytes, Mapped m'.dmem b.1 b.2 ∧ NoWrap b.1 b.2 ∧ 0 < b.2)
    (hNS : ∀ b ∈ hk'.block lanesBytes,
      Apart b.1 b.2 (c.R - BitVec.ofNat 64 (c.S + 8)) (c.S + 8)) :
    On c { s with σ := σ', ks := ks', hk := hk' } L m' ∧
      Step c s { s with σ := σ', ks := ks', hk := hk' } [] m m' ∧ KeepsLocals c false m m' := by
  set Ob := s.hk.block lanesBytes
  set N := hk'.block lanesBytes
  set KB : List Region := s.hm.blocks s.mem ++ s.hs.block 40 ++ s.hc.block 4 ++ rowSetBlocks s.rh
  have hB : s.blocks.Perm (Ob ++ KB) := by unfold LS.blocks; exact List.perm_append_comm
  have hB' : ({ s with σ := σ', ks := ks', hk := hk' } : LS).blocks.Perm (N ++ KB) := by
    unfold LS.blocks; exact List.perm_append_comm
  have hNd : N.Pairwise fun a b ↦ Apart a.1 a.2 b.1 b.2 := VecHdr.block_pairwise
  have H := h.held
  obtain ⟨hk, hinv', hla', hso, hown, hgs'⟩ := id hF
  have hr : rspOf m' = rspOf m := hrsp.trans h.rsp.symm
  obtain ⟨hnwS, hN1⟩ := h.stack_noWrap
  obtain ⟨hS, hRtop⟩ := h.stackN
  have hsym : ∀ {a b : Region}, Apart a.1 a.2 b.1 b.2 → Apart b.1 b.2 a.1 a.2 := fun h ↦ h.symm
  have hLaF : (c.la, 24) ∈ c.fixedRegs := by simp [Ctx.fixedRegs]
  have hMaF : (c.ma, memBytes) ∈ c.fixedRegs := by simp [Ctx.fixedRegs]
  -- The regions: the fixed ones, the leaving block `Ob`, the new `N`, the kept `KB`.
  have hRP : (s.regions c).Perm (c.fixedRegs ++ (Ob ++ KB)) := hB.append_left c.fixedRegs
  obtain ⟨hpF, hpOK, hcF⟩ := List.pairwise_append.1 ((hRP.pairwise_iff hsym).1 H.disj.2)
  obtain ⟨-, hpK, hcOK⟩ := List.pairwise_append.1 hpOK
  have memOld : ∀ {r : Region}, r ∈ c.fixedRegs ∨ r ∈ Ob ∨ r ∈ KB → r ∈ s.regions c :=
    fun hr ↦ hRP.mem_iff.2 (by simpa only [List.mem_append] using hr)
  have memNew : ∀ r, r ∈ ({ s with σ := σ', ks := ks', hk := hk' } : LS).regions c ↔
      r ∈ c.fixedRegs ∨ r ∈ N ∨ r ∈ KB := fun r ↦
    ((hB'.append_left c.fixedRegs).mem_iff).trans (by simp only [List.mem_append])
  have hKBb : ∀ {r : Region}, r ∈ KB → r ∈ s.blocks := fun hr ↦ hB.mem_iff.2 (List.mem_append_right _ hr)
  have hObb : ∀ {r : Region}, r ∈ Ob → r ∈ s.blocks := fun hr ↦ hB.mem_iff.2 (List.mem_append_left _ hr)
  have hnwR : ∀ {r : Region}, r ∈ s.regions c → NoWrap r.1 r.2 := fun hr ↦ H.disj.1 _ hr
  have hFrF : c.frameReg ∈ c.fixedRegs := List.mem_cons_self
  have hnwF : NoWrap (c.R - 8#64) frameBytes := h.frame_noWrap
  have hnwLa : NoWrap c.la 24 := h.fixed_noWrap hLaF
  -- `Ob` apart from the kept regions.
  have apOK : ∀ a ∈ Ob, ∀ r, r ∈ c.fixedRegs ∨ r ∈ KB → Apart a.1 a.2 r.1 r.2 := by
    intro a ha r hr
    rcases hr with hr | hr
    · exact (hcF r hr a (List.mem_append_left _ ha)).symm
    · exact hcOK a ha r hr
  have hKnotOb : ∀ {r : Region}, r ∈ KB → r ∉ Ob := fun {r} hr hro ↦ by
    have := apOK r hro r (.inr hr)
    have := H.pos r (hKBb hr)
    unfold Apart at *
    omega
  -- The kept regions are safe: no byte the runtime's, unmapped or `Ob`'s.
  have safeK : ∀ r, r ∈ c.fixedRegs ∨ r ∈ KB → Safe s.σ m.dmem (InRegions Ob) r := by
    intro r hr
    have hrR : r ∈ s.regions c := memOld (hr.elim .inl (fun h ↦ .inr (.inr h)))
    have hpm : 0 < r.2 ∧ Mapped m.dmem r.1 r.2 := by
      rcases hr with hr | hr
      · exact ⟨c.fixedRegs_pos r hr, H.mapped r hr⟩
      · exact ⟨H.pos r (hKBb hr), (H.live r (hKBb hr)).2.1⟩
    refine ⟨hnwR hrR, hpm.1, fun q hq ↦ ⟨mapped_byte hpm.2 hq, H.notOwned q ⟨r, hrR, hq⟩,
      fun ⟨a, ha, hqa⟩ ↦ not_inRange_of_apart (apOK a ha r hr) (hnwR (memOld (.inr (.inl ha))))
        (hnwR hrR) hqa hq⟩⟩
  -- A safe byte is in no new block.
  have hNfresh : ∀ q, (m.dmem.get? q).isSome → ¬ s.σ.own q → ¬ InRegions Ob q → ¬ InRegions N q := by
    rintro q hm ho hO ⟨b, hb, hqb⟩
    rcases hfresh b hb with hbO | hf
    · exact hO ⟨b, hbO, hqb⟩
    · rcases of_byte (P := fun q ↦ s.σ.own q ∨ (m.dmem.get? q).isNone ∨ InRegions Ob q) hf hqb with
        h' | h' | h'
      · exact ho h'
      · exact not_isNone_of_isSome hm h'
      · exact hO h'
  -- A new block is apart from a safe region.
  have apSafe : ∀ b ∈ N, ∀ r : Region, Safe s.σ m.dmem (InRegions Ob) r →
      (∀ a ∈ Ob, Apart a.1 a.2 r.1 r.2) → Apart b.1 b.2 r.1 r.2 := by
    intro b hb r hr hO
    rcases hfresh b hb with hbO | hf
    · exact hO b hbO
    · exact apart_of_fresh hf (hNm b hb).2.2 hr
  have apNK : ∀ b ∈ N, ∀ r, r ∈ c.fixedRegs ∨ r ∈ KB → Apart b.1 b.2 r.1 r.2 :=
    fun b hb r hr ↦ apSafe b hb r (safeK r hr) fun a ha ↦ apOK a ha r hr
  -- **What the run keeps**: a safe byte off the callees' stack, the spills and the header.
  have keep : ∀ p, (m.dmem.get? p).isSome → ¬ s.σ.own p → ¬ InRegions Ob p →
      ¬ InRange (c.R - BitVec.ofNat 64 (c.S + 8)) (c.S + 8) p → ¬ OpScratch c s p →
      ¬ InRange c.la 24 p → m'.dmem.get? p = m.dmem.get? p ∧ ¬ σ'.own p := by
    intro p hm ho hO hst hop hla
    refine ⟨hso p fun h' ↦ ?_, fun h' ↦ ?_⟩
    · rcases h' with h' | h' | h' | h'
      · exact ho h'
      · rcases hW p h' with h'' | h'' | h'' | h''
        · exact hst h''
        · exact hop h''
        · exact hla h''
        · exact hNfresh p hm ho hO h''
      · exact hO h'
      · exact not_isNone_of_isSome hm h'
    · rcases hown p h' with h'' | h'' | h''
      · exact ho h''
      · exact not_isNone_of_isSome hm h''
      · exact hO h''
  -- The runtime takes no safe byte.
  have notOwn' : ∀ p, (m.dmem.get? p).isSome → ¬ s.σ.own p → ¬ InRegions Ob p → ¬ σ'.own p :=
    fun p hm ho hO h' ↦ by
      rcases hown p h' with h'' | h'' | h''
      · exact ho h''
      · exact not_isNone_of_isSome hm h''
      · exact hO h''
  -- A region apart from the loop's regions and the callees' stack, of safe bytes, is kept.
  have keepR : ∀ {a : BitVec 64} {n : Nat}, NoWrap a n →
      (∀ p, InRange a n p → (m.dmem.get? p).isSome ∧ ¬ s.σ.own p) →
      (∀ r ∈ s.regions c, Apart a n r.1 r.2) →
      Apart a n (c.R - BitVec.ofNat 64 (c.S + 8)) (c.S + 8) →
      ∀ p, InRange a n p → m'.dmem.get? p = m.dmem.get? p ∧ ¬ σ'.own p := by
    intro a n hnw hb hap hst p hp
    have hF0 : ¬ InRange (c.R - 8#64) frameBytes p :=
      not_inRange_of_apart (hap _ (memOld (.inl hFrF))) hnw hnwF hp
    exact keep p (hb p hp).1 (hb p hp).2
      (fun ⟨r, hr, hpr⟩ ↦ not_inRange_of_apart (hap r (memOld (.inr (.inl hr)))) hnw
        (hnwR (memOld (.inr (.inl hr)))) hp hpr)
      (not_inRange_of_apart hst hnw hnwS hp) (fun hop ↦ hF0 hop.1)
      (not_inRange_of_apart (hap _ (memOld (.inl hLaF))) hnw hnwLa hp)
  -- What `Held` reads off the push's bytes is kept.
  have agR : ∀ p, HeldReads c s p → (LanesW c s p → False) → m'.dmem.get? p = m.dmem.get? p := by
    intro p hp hw
    obtain ⟨hm, ho, hst⟩ := h.heldReads_safe hp
    exact (keep p hm ho (fun hO ↦ hw (.inr hO)) hst (fun hop ↦ hop.2.1 hp)
      (fun hla ↦ hw (.inl hla))).1
  have off := fun {p : BitVec 64} (h : LanesW c s p) ↦ H.lanesW_off h
  -- The `Mem`'s region, and a block's byte off the push's, are kept.
  have keepM : ∀ p, InRange c.ma memBytes p → m'.dmem.get? p = m.dmem.get? p ∧ ¬ σ'.own p := by
    intro p hp
    obtain ⟨hm, ho, -⟩ := (safeK _ (.inl hMaF)).2.2 p hp
    have hnwM : NoWrap c.ma memBytes := h.fixed_noWrap hMaF
    exact keep p hm ho (fun ⟨b, hb, hpb⟩ ↦ H.fixed_not_block hMaF hp ⟨b, hObb hb, hpb⟩)
      (not_inRange_of_apart (H.stack.1 (c.ma, memBytes)
        (List.mem_append_right _ (by simp [Ctx.fixedRegs]))) hnwM hnwS hp)
      (fun hop ↦ not_inRange_of_apart (h.fixed_apart (i := 2) (j := 0) (by decide) rfl rfl) hnwM hnwF
        hp hop.1)
      (not_inRange_of_apart (h.fixed_apart (i := 2) (j := 4) (by decide) rfl rfl) hnwM hnwLa hp)
  have keepB : ∀ p, InRegions s.blocks p → ¬ LanesW c s p →
      m'.dmem.get? p = m.dmem.get? p ∧ ¬ σ'.own p := by
    rintro p ⟨b, hb, hpb⟩ hw
    have hbR : b ∈ s.regions c := List.mem_append_right _ hb
    have hF0 : ¬ InRange (c.R - 8#64) frameBytes p := fun hf ↦ H.frame_not_block hf ⟨b, hb, hpb⟩
    exact keep p (mapped_byte (H.live b hb).2.1 hpb) (H.notOwned p ⟨b, hbR, hpb⟩)
      (fun ⟨a, ha, hpa⟩ ↦ hw (.inr ⟨a, ha, hpa⟩))
      (not_inRange_of_apart (H.stack.1 b (List.mem_append_left _ hb)) (hnwR hbR) hnwS hpb)
      (fun hop ↦ hF0 hop.1) (fun hla ↦ H.fixed_not_block hLaF hla ⟨b, hb, hpb⟩)
  -- The handler's locals are kept.
  have keepL : ∀ p, slotBytes c p ∨ iterBytes c p → m'.dmem.get? p = m.dmem.get? p := by
    intro p hp
    obtain ⟨hf, hst, -⟩ := h.local_facts hp
    obtain ⟨hm, ho⟩ := H.frame_mapped hf
    exact (keep p hm ho (fun ⟨b, hb, hpb⟩ ↦ H.frame_not_block hf ⟨b, hObb hb, hpb⟩) hst
      (fun hop ↦ hop.2.2 (hp.elim .inl (fun h ↦ .inr h)))
      (not_inRange_of_apart (h.fixed_apart (i := 0) (j := 4) (by decide) rfl rfl) hnwF hnwLa hf)).1
  -- **The objects.**
  have hrows : ∀ p, InRange c.rows 192 p → m'.dmem.get? p = m.dmem.get? p := fun p hp ↦
    agR p (.inr (.inr (.inl hp))) fun hw ↦ (off hw).2.2.2.1 hp
  have hrb : ∀ p, InRegions (rowSetBlocks s.rh) p → m'.dmem.get? p = m.dmem.get? p := by
    rintro p ⟨y, hy, hpy⟩
    exact agR p (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨y, LS.mem_blocks.2.2.2.1 hy, hpy⟩)))))))
      fun hw ↦ (off hw).2.2.2.2.1 ⟨y, by simp [hy], hpy⟩
  have hheld := c.K.held_lanes _ _ _ _ _ _ _ _ _ _ H.held hlp
    (fun i hi ↦ hrows _ (inRange_off0 hi)) hrb
  have hvec : VecHdrAt m'.dmem c.la hk' ks'.size := by
    rcases hlp with ⟨rfl, rfl, hag⟩ | ⟨-, -, -, hv, -⟩
    · exact Hints.VecHdrAt.of_agree H.lanes fun p hp ↦ hag p (.inl hp)
    · exact hv
  have hMemR : ∀ p, InRegions ((c.ma, memBytes) :: s.hm.blocks s.mem) p →
      m'.dmem.get? p = m.dmem.get? p := by
    rintro p ⟨r, hr, hp⟩
    rcases List.mem_cons.mp hr with rfl | hr
    · exact (keepM p hp).1
    · exact (keepB p ⟨r, LS.mem_blocks.1 hr, hp⟩ fun hw ↦ (off hw).1 ⟨r, List.mem_cons_of_mem _ hr, hp⟩).1
  have hM : MemFullAt m'.dmem c.ma s.hm s.mem := by
    refine MemFullAt.of_agree H.mem (fun hm0 ↦ ?_)
      (ProverX64V3Clmul.Execute.SegWalk.AgreeAt.of_inRange fun p hp ↦
        (hMemR p ⟨_, List.mem_cons_self, hp⟩))
      (fun r hr ↦ ProverX64V3Clmul.Execute.SegWalk.AgreeAt.of_inRange fun p hp ↦
        (hMemR p ⟨r, List.mem_cons_of_mem _ hr, hp⟩))
      (fun hm0 ↦ ProverX64V3Clmul.Execute.SegWalk.AgreeAt.of_inRange fun p hp ↦
        (agR p (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (by rw [hm0]; exact hp)))))))))
          fun hw ↦ (off hw).2.2.2.2.2.2.2.2.2.2.2 ⟨hm0, hp⟩))
    have hmask := H.mem.mem.links.hdr.mask
    rw [show c.ma + 696#64 + 8#64 = c.ma + 704#64 by rw [BitVec.add_assoc, ← BitVec.ofNat_add],
      hm0] at hmask
    exact (H.empty.1 s.hm.ctrl H.mem.mem.links.hdr.ptr hmask).2.1
  have hreads : ∀ p, c.K.reads p → m'.dmem.get? p = m.dmem.get? p := fun p hp ↦
    agR p (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl hp)))))))))) fun hw ↦
      (off hw).2.2.2.2.2.2.2.2.1 hp
  have hro : ∀ p, (∃ q ∈ roData, InRange q.1 q.2 p) → m'.dmem.get? p = m.dmem.get? p := fun p hp ↦
    agR p (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl hp))))))))))))
      fun hw ↦ (off hw).2.2.2.2.2.2.2.2.2.2.1 hp
  have herr : ∀ p, InRegions errConstRegions p → m'.dmem.get? p = m.dmem.get? p := fun p hp ↦
    agR p (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr hp))))))))))))
      fun hw ↦ by
        rcases hw with hw | ⟨b, hb, hpb⟩
        · exact H.err_off (List.mem_append_left _ hLaF) hw hp
        · exact H.err_off (List.mem_append_right _ (LS.mem_blocks.2.2.2.2 hb)) hpb hp
  have hother : ∀ p, InRegions (s.hs.block 40 ++ s.hc.block 4 ++ rowSetBlocks s.rh) p →
      m'.dmem.get? p = m.dmem.get? p := fun p hp ↦ by
    obtain ⟨y, hy, hpy⟩ := hp
    have hyB : y ∈ s.blocks := by
      simp only [List.mem_append] at hy
      rcases hy with (hy | hy) | hy
      · exact LS.mem_blocks.2.1 hy
      · exact LS.mem_blocks.2.2.1 hy
      · exact LS.mem_blocks.2.2.2.1 hy
    exact agR p (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨y, hyB, hpy⟩))))))) fun hw ↦
      (off hw).2.2.2.2.1 ⟨y, hy, hpy⟩
  have htaken : TakenAt c s m'.dmem := takenAt_of_agree H.taken fun p hp ↦ by
    rcases hp with ⟨y, hy, hpy⟩ | ⟨y, hy, hpy⟩ | hp
    · exact hother p ⟨y, by simp [hy], hpy⟩
    · exact hother p ⟨y, by simp [hy], hpy⟩
    · exact hreads p hp
  -- The safe regions: `TABLE`, its blocks, the constants, the read-only data, the empty group.
  have hOR : ∀ {a : Region}, a ∈ Ob → a ∈ s.regions c := fun ha ↦ memOld (.inr (.inl ha))
  have notOb : ∀ {a : BitVec 64} {n : Nat}, NoWrap a n → (∀ r ∈ s.regions c, Apart r.1 r.2 a n) →
      ∀ p, InRange a n p → ¬ InRegions Ob p := fun hnw hap p hp ⟨r, hr, hpr⟩ ↦
    not_inRange_of_apart (hap r (hOR hr)) (hnwR (hOR hr)) hnw hpr hp
  have hsafeT : Safe s.σ m.dmem (InRegions Ob) (addrOf tableLabel, tableBytes) :=
    ⟨H.table.2.1, by dsimp only; decide, fun q hq ↦ ⟨mapped_byte H.table.1 hq,
      H.table.2.2.1 q ⟨_, List.mem_cons_self, hq⟩,
      notOb H.table.2.1 (fun r hr ↦ (H.offTable r hr).1) q hq⟩⟩
  have tbFacts : ∀ x, s.tb = some x → ∀ b ∈ x.blocks babyTable,
      b ∈ s.σ.live ∧ Mapped m.dmem b.1 b.2 ∧ NoWrap b.1 b.2 := by
    intro x hx b hb
    have ht := H.table
    unfold Hints.DlogTableAt at ht
    rw [hx] at ht
    exact ht.2.2.2.2.2.2.2.1 b hb
  -- `TABLE`'s blocks, if built, stay live: none is `Ob`'s, which is not empty.
  have tbLive : ∀ x, s.tb = some x → ∀ b ∈ x.blocks babyTable, b ∈ σ'.live := by
    intro x hx b hb
    refine (hls b).2 (.inl ⟨(tbFacts x hx b hb).1, fun hbO ↦ ?_⟩)
    have h1 := (H.offTable b (hOR hbO)).2 x hx b hb
    have h2 := H.pos b (hObb hbO)
    unfold Apart at h1
    omega
  have liveAp : ∀ a ∈ σ'.live, ∀ b ∈ σ'.live, a ≠ b → Apart a.1 a.2 b.1 b.2 :=
    haveI : Std.Symm (fun x y : BitVec 64 × Nat ↦ Apart x.1 x.2 y.1 y.2) := ⟨fun _ _ h ↦ Or.symm h⟩
    fun a ha b hb hne ↦ hla'.2.1.forall ha hb hne
  obtain ⟨hcs0, hvt0, hvo0, hcot⟩ := h.consts
  have constFacts : ∀ q ∈ constRegs, NoWrap q.1 q.2 ∧ 0 < q.2 ∧
      (∀ p, InRange q.1 q.2 p → (m.dmem.get? p).isSome ∧ ¬ s.σ.own p) ∧
      (∀ r ∈ s.regions c, Apart q.1 q.2 r.1 r.2) ∧
      Apart q.1 q.2 (c.R - BitVec.ofNat 64 (c.S + 8)) (c.S + 8) := by
    intro q hq
    have hst : ∀ {a : BitVec 64} {n : Nat},
        Apart a n (rspOf m - BitVec.ofNat 64 (c.S + 8)) (c.S + 8 + 8) →
        Apart a n (c.R - BitVec.ofNat 64 (c.S + 8)) (c.S + 8) := fun hap ↦ by
      rw [h.rsp] at hap; unfold Apart at hap ⊢; omega
    simp only [constRegs, List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil,
      or_false] at hq
    rcases hq with ⟨l, hl, rfl⟩ | rfl | rfl
    · obtain ⟨hb, -, hnw, hap, hown⟩ := hcs0.1 l hl
      exact ⟨hnw, Nat.succ_pos _, fun p hp ↦ ⟨mapped_byte (fun i hi ↦ by
          rw [hb i (by simpa [Field.Inv.spillBytes] using hi)]; rfl) hp,
        of_byte (P := fun p ↦ ¬ s.σ.own p) hown hp⟩, fun r hr ↦ (H.consts r hr).1 l hl, hst hap⟩
    · obtain ⟨hnw, hap, hown⟩ := hcs0.2.2
      exact ⟨hnw, Nat.succ_pos _, fun p hp ↦ ⟨mapped_byte (SegWalk.frob_mapped hcs0.2.1) hp,
        of_byte (P := fun p ↦ ¬ s.σ.own p) hown hp⟩, fun r hr ↦ (H.consts r hr).2, hst hap⟩
    · obtain ⟨hnw, hap, hown⟩ := hvo0
      exact ⟨hnw, Nat.succ_pos _, fun p hp ↦ ⟨mapped_byte hvt0.1.1 hp,
        of_byte (P := fun p ↦ ¬ s.σ.own p) hown hp⟩, fun r hr ↦ H.vtable r hr, hst hap⟩
  have hsafeC : ∀ q ∈ constRegs, Safe s.σ m.dmem (InRegions Ob) q := fun q hq ↦
    let f := constFacts q hq
    ⟨f.1, f.2.1, fun p hp ↦ ⟨(f.2.2.1 p hp).1, (f.2.2.1 p hp).2,
      notOb f.1 (fun r hr ↦ (f.2.2.2.1 r hr).symm) p hp⟩⟩
  have hapC : ∀ q ∈ constRegs, ∀ a ∈ Ob, Apart a.1 a.2 q.1 q.2 := fun q hq a ha ↦
    ((constFacts q hq).2.2.2.1 a (hOR ha)).symm
  have keepC : ∀ q ∈ constRegs, ∀ p, InRange q.1 q.2 p →
      m'.dmem.get? p = m.dmem.get? p ∧ ¬ σ'.own p := fun q hq ↦
    let f := constFacts q hq
    keepR f.1 f.2.2.1 f.2.2.2.1 f.2.2.2.2
  have hLk : ∀ l ∈ Hints.lookupLabels, ((addrOf l, 16) : Region) ∈ constRegs := fun l hl ↦ by
    simp only [constRegs, List.mem_append, List.mem_map]; exact .inl ⟨l, hl, rfl⟩
  have hFr : ((addrOf Field.Inv.frobLabel, 6144) : Region) ∈ constRegs := by simp [constRegs]
  have hVt : ((addrOf Hints.vtableLabel + 32#64, 8) : Region) ∈ constRegs := by simp [constRegs]
  have hsafeRo : ∀ q ∈ roData, Safe s.σ m.dmem (InRegions Ob) q := by
    intro q hq
    obtain ⟨hm, hnwq, hno⟩ := H.roOk q hq
    exact ⟨hnwq, roData_pos q hq, fun p hp ↦ ⟨mapped_byte hm hp,
      of_byte (P := fun q ↦ ¬ s.σ.own q) hno hp, notOb hnwq (fun r hr ↦ H.ro r hr q hq) p hp⟩⟩
  have hsafeErr : ∀ q ∈ errConstRegions, Safe s.σ m.dmem (InRegions Ob) q := by
    intro q hq
    obtain ⟨hnwq, hno, hap, -⟩ := H.errConsts.2 q hq
    exact ⟨hnwq, errConstRegions_pos q hq, fun p hp ↦ ⟨mapped_byte (errBytesAt_mapped H.errConsts.1 hq) hp,
      of_byte (P := fun q ↦ ¬ s.σ.own q) hno hp, notOb hnwq hap p hp⟩⟩
  -- The new block, live in the runtime's new state, none of its bytes its.
  have hNlive : ∀ b ∈ N, b ∈ σ'.live := fun b hb ↦ (hls b).2 (.inr hb)
  have hNown : ∀ b ∈ N, ∀ p, InRange b.1 b.2 p → ¬ σ'.own p := fun b hb p hp ↦ by
    obtain ⟨i, hi, rfl⟩ := inRange_byte hp
    exact hla'.1 b (hNlive b hb) i hi
  have hKlive : ∀ b ∈ KB, b ∈ σ'.live := fun b hb ↦
    (hls b).2 (.inl ⟨(H.live b (hKBb hb)).1, hKnotOb hb⟩)
  -- `Held` after the run.
  have hemp : EmptyGroupOk σ' m'.dmem c.ma
      (({ s with σ := σ', ks := ks', hk := hk' } : LS).regions c) := fun ctrl h1 h2 ↦ by
    have hc : ctrl = s.hm.ctrl := BitVec.eq_of_toNat_eq (wordAt_unique h1 hM.mem.links.hdr.ptr)
    have e : c.ma + 696#64 + 8#64 = c.ma + 704#64 := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    have hmask := hM.mem.links.hdr.mask
    rw [e] at hmask
    have hm0 : s.hm.t.mask = 0 := (wordAt_unique h2 hmask).symm
    have hmask0 := H.mem.mem.links.hdr.mask
    rw [e, hm0] at hmask0
    obtain ⟨hnw, hbt, hown0, hgot, hap⟩ := H.empty.1 s.hm.ctrl H.mem.mem.links.hdr.ptr hmask0
    subst hc
    have hin : ∀ i < 16, InRange s.hm.ctrl 16 (s.hm.ctrl + BitVec.ofNat 64 i) :=
      fun i hi ↦ inRange_off0 hi
    have hsafeE : Safe s.σ m.dmem (InRegions Ob) (s.hm.ctrl, 16) :=
      ⟨hnw, by dsimp only; decide, fun q hq ↦ ⟨mapped_byte (fun i hi ↦ by rw [hbt i (by simpa using hi)]; rfl) hq,
        hown0 q ⟨_, List.mem_cons_self, hq⟩,
        notOb hnw (fun r hr ↦ (hap r hr).symm) q hq⟩⟩
    refine ⟨hnw, ProverX64V3Clmul.Hints.BytesAt.of_agree hbt fun i hi ↦
      agR _ (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (by
        rw [hm0]; exact hin i (by simpa using hi)))))))))) fun hw ↦
      (off hw).2.2.2.2.2.2.2.2.2.2.2 ⟨hm0, hin i (by simpa using hi)⟩,
      fun q hq ↦ ?_, hgot, fun r hr ↦ ?_⟩
    · obtain ⟨r, hr, hq⟩ := hq
      rw [List.mem_singleton.1 hr] at hq
      obtain ⟨a1, a2, a3⟩ := hsafeE.2.2 q hq
      exact notOwn' q a1 a2 a3
    · rcases (memNew r).1 hr with hr | hr | hr
      · exact hap r (memOld (.inl hr))
      · exact (apSafe r hr _ hsafeE fun a ha ↦ (hap a (hOR ha)).symm).symm
      · exact hap r (memOld (.inr (.inr hr)))
  have htab0 : Hints.DlogTableAt s.σ m'.dmem s.tb := by
    have hrT : ∀ p, TableMem s.tb p → HeldReads c s p := fun p hp ↦
      .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl hp))))))))))
    exact ProverX64V3Clmul.Hints.DlogTableAt.of_agree H.table hk fun p hp ↦
      agR p (hrT p hp) fun hw ↦ (off hw).2.2.2.2.2.2.2.2.2.1 hp
  have hheld' : Held c { s with σ := σ', ks := ks', hk := hk' } m'.dmem := by
    refine
      { mem := hM
        fp := wordAt_of_agree0 H.fp (le_refl _) fun p hp ↦ agR p (.inl hp) fun hw ↦
          (off hw).2.2.2.2.2.1 hp
        nextFree := wordAt_of_agree0 H.nextFree (le_refl _) fun p hp ↦
          agR p (.inr (.inl hp)) fun hw ↦ (off hw).2.2.2.2.2.2.1 hp
        taken := htaken
        rows := rowSetAt_of_agree H.rows fun p hp ↦ hp.elim (hrows p) (hrb p)
        lanes := hvec
        held := hheld
        places := runTaken_of_agree H.places fun p hp ↦
          agR p (.inr (.inr (.inr (.inr (.inl hp))))) fun hw ↦ (off hw).2.2.1 hp
        shared := c.K.shared_frame _ _ _ _ _ _ H.shared hreads
        prog := wordAt_of_agree0 H.prog (le_refl _) fun p hp ↦ hMemR p ⟨(c.ma, memBytes),
          List.mem_cons_self, Hints.inRange_sub (o := 728) (N := 8) (M := memBytes) (by decide) hp⟩
        table := DlogTableAt.of_rt htab0
          (fun p ⟨r, hr, hp⟩ ↦ by
            rw [List.mem_singleton.1 hr] at hp
            let f := hsafeT.2.2 p hp; exact notOwn' p f.1 f.2.1 f.2.2)
          fun x hx b hb ↦ tbLive x hx b hb
        live := fun b hb ↦ by
          rcases List.mem_append.1 (hB'.mem_iff.1 hb) with hb | hb
          · exact ⟨hNlive b hb, (hNm b hb).1, (hNm b hb).2.1⟩
          · exact ⟨hKlive b hb, fun i hi ↦ hk _ ((H.live b (hKBb hb)).2.1 i hi),
              (H.live b (hKBb hb)).2.2⟩
        mapped := fun r hr i hi ↦ hk _ (H.mapped r hr i hi)
        disj := ⟨fun r hr ↦ ((memNew r).1 hr).elim (fun hr ↦ hnwR (memOld (.inl hr)))
            fun hr ↦ hr.elim (fun hr ↦ (hNm r hr).2.1) fun hr ↦ hnwR (memOld (.inr (.inr hr))),
          ((hB'.append_left c.fixedRegs).pairwise_iff hsym).2 (List.pairwise_append.2 ⟨hpF,
            List.pairwise_append.2 ⟨hNd, hpK, fun a ha b hb ↦ apNK a ha b (.inr hb)⟩,
            fun a ha b hb ↦ (List.mem_append.1 hb).elim (fun hb ↦ (apNK b hb a (.inl ha)).symm)
              fun hb ↦ hcF a ha b (List.mem_append_right _ hb)⟩)⟩
        notOwned := fun p ⟨r, hr, hp⟩ ↦ by
          rcases (memNew r).1 hr with hr | hr | hr
          · obtain ⟨a1, a2, a3⟩ := (safeK r (.inl hr)).2.2 p hp
            exact notOwn' p a1 a2 a3
          · exact hNown r hr p hp
          · obtain ⟨a1, a2, a3⟩ := (safeK r (.inr hr)).2.2 p hp
            exact notOwn' p a1 a2 a3
        got := fun r hr ↦ by
          rcases (memNew r).1 hr with hr | hr | hr
          · exact H.got r (memOld (.inl hr))
          · rcases hfresh r hr with hrO | hf
            · exact H.got r (hOR hrO)
            · intro l hl i hi hin
              obtain ⟨hw, -, hno⟩ := h.rt.2.2.2.2.1.1 l hl
              exact hNfresh _ (hw.1 i hi) (hno i hi)
                (fun ⟨a, ha, hqa⟩ ↦ H.got a (hOR ha) l hl i hi hqa) ⟨r, hr, hin⟩
          · exact H.got r (memOld (.inr (.inr hr)))
        offTable := fun r hr ↦ by
          rcases (memNew r).1 hr with hr | hr | hr
          · exact H.offTable r (memOld (.inl hr))
          · refine ⟨apSafe r hr _ hsafeT fun a ha ↦ (H.offTable a (hOR ha)).1, fun x hx b hb ↦ ?_⟩
            rcases hfresh r hr with hrO | hf
            · exact (H.offTable r (hOR hrO)).2 x hx b hb
            · -- A fresh block is not one of `TABLE`'s, so the live blocks' apartness holds.
              obtain ⟨hlive, hmb, hnwb⟩ := tbFacts x hx b hb
              by_cases hrb : r = b
              · subst hrb
                have h0 := (hNm r hr).2.2
                exfalso
                rcases hf 0 h0 with h' | h' | ⟨a, ha, hpa⟩
                · exact h.rt.2.2.1.1 r hlive 0 h0 h'
                · exact not_isNone_of_isSome (hmb 0 h0) h'
                · exact not_inRange_of_apart ((H.offTable a (hOR ha)).2 x hx r hb) (hnwR (hOR ha))
                    hnwb hpa (inRange_off0 h0)
              · exact liveAp r (hNlive r hr) b (tbLive x hx b hb) hrb
          · exact H.offTable r (memOld (.inr (.inr hr)))
        consts := fun r hr ↦ by
          rcases (memNew r).1 hr with hr | hr | hr
          · exact H.consts r (memOld (.inl hr))
          · exact ⟨fun l hl ↦ (apSafe r hr _ (hsafeC _ (hLk l hl)) (hapC _ (hLk l hl))).symm,
              (apSafe r hr _ (hsafeC _ hFr) (hapC _ hFr)).symm⟩
          · exact H.consts r (memOld (.inr (.inr hr)))
        vtable := fun r hr ↦ by
          rcases (memNew r).1 hr with hr | hr | hr
          · exact H.vtable r (memOld (.inl hr))
          · exact (apSafe r hr _ (hsafeC _ hVt) (hapC _ hVt)).symm
          · exact H.vtable r (memOld (.inr (.inr hr)))
        ro := fun r hr q hq ↦ by
          rcases (memNew r).1 hr with hr | hr | hr
          · exact H.ro r (memOld (.inl hr)) q hq
          · exact apSafe r hr q (hsafeRo q hq) fun a ha ↦ H.ro a (hOR ha) q hq
          · exact H.ro r (memOld (.inr (.inr hr))) q hq
        reads := fun p ⟨r, hr, hp⟩ hrd ↦ by
          rcases (memNew r).1 hr with hr | hr | hr
          · exact H.reads p ⟨r, memOld (.inl hr), hp⟩ hrd
          · obtain ⟨hno, hm, -⟩ := H.readsOk p hrd
            exact hNfresh p hm hno (fun ⟨a, ha, hpa⟩ ↦ H.reads p ⟨a, hOR ha, hpa⟩ hrd) ⟨r, hr, hp⟩
          · exact H.reads p ⟨r, memOld (.inr (.inr hr)), hp⟩ hrd
        readsOk := fun p hp ↦ by
          obtain ⟨hno, hm, hT, hst⟩ := H.readsOk p hp
          exact ⟨notOwn' p hm hno fun ⟨a, ha, hpa⟩ ↦ H.reads p ⟨a, hOR ha, hpa⟩ hp, hk _ hm, hT, hst⟩
        jt := fun k hp ↦ jtAt_of_agree (H.jt k hp) hk hro
        wconsts := walkConsts_of_agree H.wconsts hro
        roTable := H.roTable
        constsTable := H.constsTable
        memLiveOff := fun b hb p hpb hpm ↦ by
          rcases (hls b).1 hb with ⟨hb, -⟩ | hb
          · exact H.memLiveOff b hb p hpb hpm
          · obtain ⟨a1, a2, a3⟩ := (safeK _ (.inl hMaF)).2.2 p hpm
            exact hNfresh p a1 a2 a3 ⟨b, hb, hpb⟩
        roOk := fun q hq ↦ ⟨fun i hi ↦ hk _ ((H.roOk q hq).1 i hi), (H.roOk q hq).2.1,
          fun i hi ↦ let f := (hsafeRo q hq).2.2 _ (inRange_off0 hi); notOwn' _ f.1 f.2.1 f.2.2⟩
        pos := fun b hb ↦ by
          rcases List.mem_append.1 (hB'.mem_iff.1 hb) with hb | hb
          · exact (hNm b hb).2.2
          · exact H.pos b (hKBb hb)
        empty := ⟨hemp, H.empty.2⟩
        stack := ⟨fun r hr ↦ by
          rcases List.mem_append.1 hr with hr | hr
          · rcases List.mem_append.1 (hB'.mem_iff.1 hr) with hr | hr
            · exact hNS r hr
            · exact H.stack.1 r (List.mem_append_left _ (hKBb hr))
          · exact H.stack.1 r (List.mem_append_right _ hr), H.stack.2.1, H.stack.2.2⟩
        errConsts := ⟨errBytesAt_of_agree H.errConsts.1 herr, fun q hq ↦ ⟨(H.errConsts.2 q hq).1,
          fun i hi ↦ let f := (hsafeErr q hq).2.2 _ (inRange_off0 hi); notOwn' _ f.1 f.2.1 f.2.2,
          fun r hr ↦ by
            rcases (memNew r).1 hr with hr | hr | hr
            · exact (H.errConsts.2 q hq).2.2.1 r (memOld (.inl hr))
            · exact apSafe r hr q (hsafeErr q hq) fun a ha ↦ (H.errConsts.2 q hq).2.2.1 a (hOR ha)
            · exact (H.errConsts.2 q hq).2.2.1 r (memOld (.inr (.inr hr))),
          (H.errConsts.2 q hq).2.2.2.1, (H.errConsts.2 q hq).2.2.2.2⟩⟩ }
  -- **The loop's state.**
  have hG : ∀ p, InRegions Ob p → ¬ scratchRet m (c.S + 8) p := by
    rintro p ⟨b, hbm, hpb⟩ hsc
    rcases h.scratch_split hsc with h1 | h1
    · have hbs := hObb hbm
      exact not_inRange_of_apart (H.stack.1 b (List.mem_append_left _ hbs)) (H.live b hbs).2.2 hnwS
        hpb h1
    · exact H.frame_not_block h1 ⟨b, hObb hbm, hpb⟩
  have hon : On c { s with σ := σ', ks := ks', hk := hk' } L m' := by
    refine ⟨hrsp, h.align, hdf, ProverX64V3Clmul.KeccakGkr.RtPre.of_frame h.rt hF hr (le_refl _) hG,
      ⟨?_, ?_, ?_, hcot⟩, ?_, hheld', h.slots.of_agree fun p hp ↦ keepL p (.inl hp)⟩
    · obtain ⟨hl, hf, hfa⟩ := Hints.HintsConsts.of_agree (m' := m') (n' := c.S + 8) hcs0
        (fun p hp ↦ by
          rcases hp with ⟨l, hl, hp⟩ | hp
          · exact (keepC _ (hLk l hl) p hp).1
          · exact (keepC _ hFr p hp).1)
        h.rt.1.1 (by rw [hr]; exact h.rt.1.1) (by rw [hr]) (by rw [hr])
      exact ⟨fun l hlm ↦ ⟨(hl l hlm).1, (hl l hlm).2.1, (hl l hlm).2.2.1, (hl l hlm).2.2.2.1,
        fun i hi ↦ (keepC _ (hLk l hlm) _ (inRange_off0 hi)).2⟩, hf,
        ⟨hfa.1, hfa.2.1, fun i hi ↦ (keepC _ hFr _ (inRange_off0 hi)).2⟩⟩
    · exact ⟨hvt0.1.of_agree fun i hi ↦ (keepC _ hVt _ (inRange_off0 hi)).1, hvt0.2⟩
    · exact ⟨hvo0.1, by rw [hr]; exact hvo0.2.1, fun i hi ↦ (keepC _ hVt _ (inRange_off0 hi)).2⟩
    · unfold Hints.TableOffStack Hints.TableBlocksOffStack; rw [hr]; exact h.tableOff
  -- **The step.**
  have htn : Hints.tableNew s.tb s.tb = [] := by cases s.tb <;> rfl
  have hstep : Step c s { s with σ := σ', ks := ks', hk := hk' } [] m m' := by
    refine ⟨frame_mono_fresh hF (fun p hp ↦ ?_) fun p hp ↦ ?_, fun b ↦ ?_, fun b hb ↦ ?_,
      fun _ ↦ rfl, rfl, rfl, rfl, rfl⟩
    · rcases hW p hp with h1 | h1 | h1 | ⟨b, hb, hpb⟩
      · exact .inr (.inl (.inr (.inr h1)))
      · exact .inr (.inl (.inl ⟨_, hFrF, h1.1⟩))
      · exact .inr (.inl (.inl ⟨_, hLaF, h1⟩))
      · rcases hfresh b hb with hbO | hf
        · exact .inr (.inr (.inl ⟨b, hObb hbO, hpb⟩))
        · rcases of_byte (P := fun q ↦ s.σ.own q ∨ (m.dmem.get? q).isNone ∨ InRegions Ob q) hf
            hpb with h' | h' | ⟨a, ha, hpa⟩
          · exact .inl h'
          · exact .inr (.inr (.inr h'))
          · exact .inr (.inr (.inl ⟨a, hObb ha, hpa⟩))
    · obtain ⟨a, ha, hpa⟩ := hp
      exact ⟨a, hObb ha, hpa⟩
    · simp only [htn, List.append_nil]
      rw [hls b]
      constructor
      · rintro (⟨hl, hnO⟩ | hN)
        · by_cases hbs : b ∈ s.blocks
          · rcases List.mem_append.1 (hB.mem_iff.1 hbs) with h' | h'
            · exact absurd h' hnO
            · exact .inr (hB'.mem_iff.2 (List.mem_append_right _ h'))
          · exact .inl ⟨hl, hbs⟩
        · exact .inr (hB'.mem_iff.2 (List.mem_append_left _ hN))
      · rintro (⟨hl, hbs⟩ | hb')
        · exact .inl ⟨hl, fun hbO ↦ hbs (hObb hbO)⟩
        · rcases List.mem_append.1 (hB'.mem_iff.1 hb') with h' | h'
          · exact .inr h'
          · exact .inl ⟨(H.live b (hKBb h')).1, hKnotOb h'⟩
    · simp only [htn, List.append_nil] at hb
      rcases List.mem_append.1 (hB'.mem_iff.1 hb) with hb | hb
      · rcases hfresh b hb with hbO | hf
        · exact .inl (hObb hbO)
        · refine .inr ⟨(hNm b hb).1, (hNm b hb).2.1, fun i hi ↦ ⟨?_, hNown b hb _ (inRange_off0 hi),
            fun hsc ↦ ?_⟩⟩
          · rcases hf i hi with h' | h' | ⟨a, ha, hpa⟩
            · exact .inl h'
            · exact .inr (.inl h')
            · exact .inr (.inr ⟨a, hObb ha, hpa⟩)
          · rcases h.scratch_split hsc with h1 | h1
            · exact not_inRange_of_apart (hNS b hb) (hNm b hb).2.1 hnwS (inRange_off0 hi) h1
            · obtain ⟨hm, ho⟩ := H.frame_mapped h1
              exact hNfresh _ hm ho (fun ⟨a, ha, hpa⟩ ↦ H.frame_not_block h1 ⟨a, hObb ha, hpa⟩)
                ⟨b, hb, inRange_off0 hi⟩
      · exact .inl (hKBb hb)
  exact ⟨hon, hstep, fun p hp ↦ keepL p (by
    rcases hp with hp | hp | ⟨h0, -⟩
    · exact .inl hp
    · exact .inr hp
    · exact absurd h0 (by decide))⟩


/-! ## At the push -/

/-- **At the lanes' push** (directive 4217), from the loop's state `s` at `m`, at `M` with the
runtime at `σ'` and the `Vec<Lanes>`'s header `hk'`: the run from `m` a runtime frame writing the
callees' stack, the handler's spills and the header's first 16 bytes, the old block given; the
old block swapped for `hk'`'s, an old one or fresh, apart from the callees' stack; `hk'` at `la`
with the length `len` (the steps' count), room for one more; its first `len` elements the old
block's; the frame from `R` kept; RSP `R`, the direction flag clear. -/
structure LanesAt (c : Ctx) (s : LS) (m M : MachineData) (σ' : RtState) (hk' : VecHdr) : Prop where
  frame : KeccakGkr.Frame c.rt s.σ σ' (fun p ↦ InRange (c.R - BitVec.ofNat 64 (c.S + 8)) (c.S + 8) p ∨
    OpScratch c s p ∨ InRange c.la 16 p) (InRegions (s.hk.block lanesBytes)) m M
  live : LiveSwap s.σ σ' (s.hk.block lanesBytes) (hk'.block lanesBytes)
  fresh : ∀ b ∈ hk'.block lanesBytes, b ∈ s.hk.block lanesBytes ∨ ∀ i < b.2,
    s.σ.own (b.1 + BitVec.ofNat 64 i) ∨ (m.dmem.get? (b.1 + BitVec.ofNat 64 i)).isNone ∨
      InRegions (s.hk.block lanesBytes) (b.1 + BitVec.ofNat 64 i)
  stack : ∀ b ∈ hk'.block lanesBytes, Apart b.1 b.2 (c.R - BitVec.ofNat 64 (c.S + 8)) (c.S + 8)
  hdr : VecHdrAt M.dmem c.la hk' s.ks.size
  room : s.ks.size < hk'.cap.toNat
  bytes : ∀ i < lanesBytes * s.ks.size,
    M.dmem.get? (hk'.ptr + BitVec.ofNat 64 i) = m.dmem.get? (s.hk.ptr + BitVec.ofNat 64 i)
  above : ∀ p, InRange c.R walkFrame p → M.dmem.get? p = m.dmem.get? p
  rsp : rspOf M = c.R
  df : M.df = false

/-- **The new block at the push**: `hk'`'s one block, live, mapped at `M`, not wrapping, apart from
the fixed regions. -/
theorem On.lanesAt_block {L : Nat} {m M : MachineData} (h : On c s L m) {σ' : RtState}
    {hk' : VecHdr} (hA : LanesAt c s m M σ' hk') :
    hk'.block lanesBytes = [(hk'.ptr, lanesBytes * hk'.cap.toNat)] ∧
      (hk'.ptr, lanesBytes * hk'.cap.toNat) ∈ σ'.live ∧
      Mapped M.dmem hk'.ptr (lanesBytes * hk'.cap.toNat) ∧
      NoWrap hk'.ptr (lanesBytes * hk'.cap.toNat) ∧
      ∀ r ∈ c.fixedRegs, Apart hk'.ptr (lanesBytes * hk'.cap.toNat) r.1 r.2 := by
  have H := h.held
  have hroom := hA.room
  have hc0 : hk'.cap ≠ 0 := fun h0 ↦ by rw [h0] at hroom; simp at hroom
  have hB : hk'.block lanesBytes = [(hk'.ptr, lanesBytes * hk'.cap.toNat)] := VecHdr.block_of_ne hc0
  have hb : (hk'.ptr, lanesBytes * hk'.cap.toNat) ∈ hk'.block lanesBytes := by
    rw [hB]; exact List.mem_singleton_self _
  have hlive := (hA.live _).2 (.inr hb)
  obtain ⟨hmap, hnw, -, -⟩ := hA.frame.2.2.1.2.2 _ hlive
  have hpos : 0 < lanesBytes * hk'.cap.toNat := Nat.mul_pos (by decide) (by omega)
  refine ⟨hB, hlive, hmap, hnw, fun r hr ↦ ?_⟩
  rcases hA.fresh _ hb with hbO | hf
  · exact ((List.pairwise_append.mp H.disj.2).2.2 r hr _ (LS.mem_blocks.2.2.2.2 hbO)).symm
  · exact apart_of_fresh hf hpos ⟨h.fixed_noWrap hr, c.fixedRegs_pos r hr, fun q hq ↦
      ⟨mapped_byte (H.mapped r hr) hq, H.notOwned q ⟨r, List.mem_append_left _ hr, hq⟩,
        fun hO ↦ H.fixed_not_block hr hq
          (inRegions_mono (fun b hb ↦ LS.mem_blocks.2.2.2.2 hb) hO)⟩⟩

/-- **At the push with room** (no `grow_one`): the loop's own state. -/
theorem On.lanesAt_room {L : Nat} {m : MachineData} (h : On c s L m)
    (hroom : s.ks.size < s.hk.cap.toNat) : LanesAt c s m m s.σ s.hk := by
  have H := h.held
  refine ⟨KeccakGkr.Frame.refl h.rt, fun b ↦ ⟨fun hb ↦ ?_, fun hb ↦ ?_⟩, fun b hb ↦ .inl hb,
    fun b hb ↦ H.stack.1 b (List.mem_append_left _ (LS.mem_blocks.2.2.2.2 hb)), H.lanes, hroom,
    fun _ _ ↦ rfl, fun _ _ ↦ rfl, h.rsp, h.df⟩
  · by_cases hbO : b ∈ s.hk.block lanesBytes
    · exact .inr hbO
    · exact .inl ⟨hb, hbO⟩
  · rcases hb with ⟨hb, -⟩ | hbO
    · exact hb
    · exact (H.live b (LS.mem_blocks.2.2.2.2 hbO)).1

/-- **At the push after `grow_one`**: from the loop's state at `m`, the handler's spills to the
call `m1` (none above `R`), RDI the `Vec<Lanes>`, the `Vec` full; `grow_one`'s return `M`
(`GrowOnePostFor`, 200-byte elements aligned to `8`) with RSP `R`. -/
theorem On.lanesAt_grow {L : Nat} {m m1 M : MachineData} (h : On c s L m)
    (hsl : SpillLeaf c s m m1) (hab1 : ∀ p, InRange c.R walkFrame p → m1.dmem.get? p = m.dmem.get? p)
    (hce : CallEntry c m1) (hrdi : reg m1 .rdi = c.la) (hfull : s.ks.size = s.hk.cap.toNat)
    (hpost : GrowOnePostFor lanesBytes 8 c.rt c.S s.σ s.hk m1 M) (hrsp : rspOf M = c.R) :
    ∃ σ' hk', LanesAt c s m M σ' hk' := by
  have H := h.held
  obtain ⟨hnwS, hN1⟩ := h.stack_noWrap
  have hLaF : (c.la, 24) ∈ c.fixedRegs := by simp [Ctx.fixedRegs]
  have hnwLa : NoWrap c.la 24 := h.fixed_noWrap hLaF
  have hnwF : NoWrap (c.R - 8#64) frameBytes := h.frame_noWrap
  obtain ⟨W1, F1, hW1⟩ := h.spill_frame
    (KeccakGkr.Frame.refl (W := fun _ ↦ False) (G := fun _ ↦ False) h.rt) (fun _ h ↦ h.elim) hsl
  obtain ⟨σ2, h', hrt2, hraw, hcap, -, -, -, hbytes, hlive2, hmoved, hno2, hdisj2, hdf2⟩ := hpost
  have F2 := frame_gift_writes (KeccakGkr.Frame.of_post hrt2)
    (G' := InRegions (s.hk.block lanesBytes)) (W' := InRange c.la 16) fun p hp ↦
      hp.elim (fun hq ↦ .inr ⟨by rw [← hrdi]; exact hq,
        hno2 p ⟨_, List.mem_singleton_self _, hq⟩⟩) .inl
  have F : KeccakGkr.Frame c.rt s.σ σ2 (fun p ↦ InRange (c.R - BitVec.ofNat 64 (c.S + 8)) (c.S + 8) p ∨
      OpScratch c s p ∨ InRange c.la 16 p) (InRegions (s.hk.block lanesBytes)) m M :=
    (F1.trans F2).mono (fun p hp ↦ by
        rcases hp with hp | hp | hp
        · exact .inr (.inl (hW1 p hp))
        · exact .inl (scratch_callee' hce.1 hp)
        · exact .inr (.inr hp))
      fun p hp ↦ hp.elim False.elim id
  rw [hrdi] at hraw hdisj2
  have h2c : 2 * s.hk.cap.toNat ≤ h'.cap.toNat := hcap ▸ le_max_left _ _
  have h4c : 4 ≤ h'.cap.toNat := hcap ▸ le_max_right _ _
  -- The length's word, kept.
  have hlen : WordAt M.dmem (c.la + 16#64) 8 s.ks.size := wordAt_keep H.lanes.2.2.1 fun p hp ↦ by
    have hpla : InRange c.la 24 p := Hints.inRange_sub (o := 16) (N := 8) (by decide) hp
    have hpn := (inRange_off_iff (o := 16) (N := 8) hnwLa (by decide)).1 hp
    refine F.get_eq (H.notOwned p ⟨_, List.mem_append_left _ hLaF, hpla⟩) (fun hw ↦ ?_)
      (fun hO ↦ H.fixed_not_block hLaF hpla (inRegions_mono (fun b hb ↦ LS.mem_blocks.2.2.2.2 hb) hO))
      (mapped_byte (H.mapped _ hLaF) hpla)
    rcases hw with hw | hw | hw
    · exact not_inRange_of_apart (H.stack.1 (c.la, 24)
        (List.mem_append_right _ (by simp [Ctx.fixedRegs]))) hnwLa hnwS hpla hw
    · exact not_inRange_of_apart (h.fixed_apart (i := 4) (j := 0) (by decide) rfl rfl) hnwLa hnwF
        hpla hw.1
    · have := (inRange_nw_iff (M := 16) (by unfold NoWrap at hnwLa ⊢; omega)).1 hw
      omega
  refine ⟨σ2, h', F, fun b ↦ ?_, fun b hb ↦ ?_, fun b hb ↦ ?_, ⟨hraw.1, hraw.2, hlen, by omega⟩,
    by omega, fun i hi ↦ ?_, fun p hp ↦ ?_, hrsp, hdf2⟩
  · rw [hlive2, List.mem_append, mem_foldl_erase_block (by decide) h.rt.2.2.1.2.1]
    exact Or.comm
  · rcases hmoved with he | hd
    · exact .inl (he ▸ hb)
    · refine .inr fun i hi ↦ ?_
      rcases ((hd b hb).2.2 i hi).1 with h1 | h1 | h1
      · exact .inl h1
      · exact .inr (.inl (isNone_of_kept F1.1 h1))
      · exact .inr (.inr h1)
  · have hst := (List.pairwise_cons.1 (List.pairwise_cons.1 hdisj2.2).2).1 b hb
    unfold stackRegion at hst
    have e8 : rspOf m1 - BitVec.ofNat 64 c.S = c.R - BitVec.ofNat 64 (c.S + 8) := by
      rw [hce.1, BitVec.ofNat_add]; abel
    rw [e8] at hst
    exact hst.symm
  · -- The old block's bytes, moved.
    have hi' : i < lanesBytes * s.hk.cap.toNat := by rw [← hfull]; exact hi
    have hlenB : i < (bytesOf m1.dmem s.hk.ptr (lanesBytes * s.hk.cap.toNat)).length := by
      simpa [bytesOf] using hi'
    rw [hbytes i hlenB]
    have hc0 : s.hk.cap ≠ 0 := fun h0 ↦ by simp [h0] at hi'
    have hbO : (s.hk.ptr, lanesBytes * s.hk.cap.toNat) ∈ s.hk.block lanesBytes := by
      rw [VecHdr.block_of_ne hc0]; exact List.mem_singleton_self _
    have hbB := LS.mem_blocks.2.2.2.2 hbO
    have hq : InRange s.hk.ptr (lanesBytes * s.hk.cap.toNat) (s.hk.ptr + BitVec.ofNat 64 i) :=
      inRange_off0 hi'
    have hm := mapped_byte (H.live _ hbB).2.1 hq
    have hk1 : m1.dmem.get? (s.hk.ptr + BitVec.ofNat 64 i) = m.dmem.get? (s.hk.ptr + BitVec.ofNat 64 i) :=
      F1.get_eq (H.notOwned _ ⟨_, List.mem_append_right _ hbB, hq⟩)
        (fun hw ↦ H.frame_not_block (hW1 _ hw).1 ⟨_, hbB, hq⟩) id hm
    simp only [bytesOf, List.getElem_map, List.getElem_range]
    rw [hk1]
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 hm
    rw [hv]
    rfl
  · -- The frame from `R`: the spills wrote none of it, `grow_one` none.
    obtain ⟨hf, hnS⟩ := h.above_R hp
    obtain ⟨hm, ho⟩ := H.frame_mapped hf
    refine ((KeccakGkr.Frame.of_post hrt2).get_eq ho (fun hw ↦ hnS (scratch_callee' hce.1 hw))
      (fun hg ↦ ?_) (F1.1 p hm)).trans (hab1 p hp)
    rcases hg with hg | ⟨b, hb, hpb⟩
    · rw [hrdi] at hg
      exact not_inRange_of_apart (h.fixed_apart (i := 0) (j := 4) (by decide) rfl rfl) hnwF hnwLa hf
        (inRange_mono (N := 24) (by decide) hg)
    · exact H.frame_not_block hf ⟨b, LS.mem_blocks.2.2.2.2 hb, hpb⟩

/-- **The loop after the lanes' push**: from the push's state (`LanesAt`), the push's writes to
`m'` (the length `len + 1` at `la + 16`, the lanes `lanes` in the element `len`, nothing else),
RSP `R`: the loop holds `s` with the runtime at `σ'`, the lanes pushed on the steps and the header
`hk'`, a `Step` from `m`, the locals kept. -/
theorem On.of_lanesAt {L : Nat} {m M m' : MachineData} (h : On c s L m) {σ' : RtState}
    {hk' : VecHdr} (hA : LanesAt c s m M σ' hk') {lanes : KeccakState}
    (hkM : Kept M.dmem m'.dmem) (hrsp' : rspOf m' = c.R) (hdf' : m'.df = false)
    (hdiff : ∀ p, m'.dmem.get? p ≠ M.dmem.get? p → InRange (c.la + 16#64) 8 p ∨
      InRange (hk'.ptr + BitVec.ofNat 64 (lanesBytes * s.ks.size)) lanesBytes p)
    (hlen : WordAt m'.dmem (c.la + 16#64) 8 (s.ks.size + 1))
    (hel : ∀ i (hi : i < 25), WordAt m'.dmem
      (hk'.ptr + BitVec.ofNat 64 (lanesBytes * s.ks.size + 8 * i)) 8 lanes[i].toNat) :
    On c { s with σ := σ', ks := s.ks.push lanes, hk := hk' } L m' ∧
      Step c s { s with σ := σ', ks := s.ks.push lanes, hk := hk' } [] m m' ∧
      KeepsLocals c false m m' := by
  have H := h.held
  have hLaF : (c.la, 24) ∈ c.fixedRegs := by simp [Ctx.fixedRegs]
  have hnwLa : NoWrap c.la 24 := h.fixed_noWrap hLaF
  obtain ⟨hB, hlive, hmapB, hnwB, hapB⟩ := h.lanesAt_block hA
  have hroom := hA.room
  have hbN : (hk'.ptr, lanesBytes * hk'.cap.toNat) ∈ hk'.block lanesBytes := by
    rw [hB]; exact List.mem_singleton_self _
  have hapLa : Apart hk'.ptr (lanesBytes * hk'.cap.toNat) c.la 24 := hapB _ hLaF
  -- The element is in the block, apart from the header.
  have helB : ∀ {p}, InRange (hk'.ptr + BitVec.ofNat 64 (lanesBytes * s.ks.size)) lanesBytes p →
      InRange hk'.ptr (lanesBytes * hk'.cap.toNat) p := fun hp ↦
    Hints.inRange_sub (by have : lanesBytes = 200 := rfl; rw [this]; omega) hp
  have hlaB : ∀ {p}, InRange (c.la + 16#64) 8 p → InRange c.la 24 p := fun hp ↦
    Hints.inRange_sub (o := 16) (N := 8) (by decide) hp
  have hlaNB : ∀ {p}, InRange c.la 24 p → ¬ InRange hk'.ptr (lanesBytes * hk'.cap.toNat) p :=
    fun hp hq ↦ not_inRange_of_apart hapLa hnwB hnwLa hq hp
  -- The push's writes: a runtime frame with nothing given.
  obtain ⟨-, hinvM, hlaM, -, hownM, hgsM⟩ := hA.frame
  have hnoLa : ∀ p, InRange c.la 24 p → ¬ σ'.own p := fun p hp ho ↦ by
    rcases hownM p ho with h1 | h1 | h1
    · exact H.notOwned p ⟨_, List.mem_append_left _ hLaF, hp⟩ h1
    · exact not_isNone_of_isSome (mapped_byte (H.mapped _ hLaF) hp) h1
    · exact H.fixed_not_block hLaF hp (inRegions_mono (fun b hb ↦ LS.mem_blocks.2.2.2.2 hb) h1)
  have hnoB : ∀ p, InRange hk'.ptr (lanesBytes * hk'.cap.toNat) p → ¬ σ'.own p := fun p hp ↦ by
    obtain ⟨i, hi, rfl⟩ := inRange_byte hp
    exact hlaM.1 _ hlive i hi
  have Fp : KeccakGkr.Frame c.rt σ' σ' (fun p ↦ m'.dmem.get? p ≠ M.dmem.get? p) (fun _ ↦ False) M m' :=
    frame_of_safe hinvM hlaM hgsM hkM (fun p hp ↦ not_not.1 hp)
      (fun p hp ↦ (hdiff p hp).elim (fun h1 ↦ hnoLa p (hlaB h1)) fun h1 ↦ hnoB p (helB h1))
      fun l hl i hi hp ↦ (hdiff _ hp).elim
        (fun h1 ↦ H.got _ (List.mem_append_left _ hLaF) l hl i hi (hlaB h1))
        fun h1 ↦ hgsM.2.1 _ hlive l hl i hi (helB h1)
  have F := (hA.frame.trans Fp).mono (W' := fun p ↦
      InRange (c.R - BitVec.ofNat 64 (c.S + 8)) (c.S + 8) p ∨ OpScratch c s p ∨
        InRange c.la 24 p ∨ InRegions (hk'.block lanesBytes) p)
    (fun p hp ↦ by
      rcases hp with (hp | hp | hp) | hp
      · exact .inl hp
      · exact .inr (.inl hp)
      · exact .inr (.inr (.inl (inRange_mono (by decide) hp)))
      · rcases hdiff p hp with h1 | h1
        · exact .inr (.inr (.inl (hlaB h1)))
        · exact .inr (.inr (.inr ⟨_, hbN, helB h1⟩)))
    (G' := InRegions (s.hk.block lanesBytes)) fun p hp ↦ hp.elim id False.elim
  -- A byte of the header's first 16 or of the old elements is kept by the push.
  have keepP : ∀ p, ¬ InRange (c.la + 16#64) 8 p →
      ¬ InRange (hk'.ptr + BitVec.ofNat 64 (lanesBytes * s.ks.size)) lanesBytes p →
      m'.dmem.get? p = M.dmem.get? p := fun p h1 h2 ↦ by
    by_contra hne
    exact (hdiff p hne).elim h1 h2
  have hnwLa16 : ∀ {p : BitVec 64}, InRange (c.la + 16#64) 8 p →
      c.la.toNat + 16 ≤ p.toNat ∧ p.toNat < c.la.toNat + 16 + 8 := fun h1 ↦
    (inRange_off_iff (o := 16) (N := 8) hnwLa (by decide)).1 h1
  have hhdr : VecHdrAt m'.dmem c.la hk' (s.ks.push lanes).size := by
    rw [Array.size_push]
    refine ⟨wordAt_keep hA.hdr.1 fun p hp ↦ keepP p ?_ ?_,
      wordAt_keep hA.hdr.2.1 fun p hp ↦ keepP p ?_ ?_, hlen, by omega⟩
    · have := (inRange_off_iff (a := c.la) (o := 0) (N := 8) hnwLa (by decide)).1
        (by rwa [show c.la + BitVec.ofNat 64 0 = c.la from BitVec.add_zero _])
      intro h1
      have := hnwLa16 h1
      omega
    · intro h1
      exact hlaNB (inRange_mono (by decide) hp) (helB h1)
    · have := (inRange_off_iff (a := c.la) (o := 8) (N := 8) hnwLa (by decide)).1 hp
      intro h1
      have := hnwLa16 h1
      omega
    · intro h1
      exact hlaNB (Hints.inRange_sub (o := 8) (N := 8) (by decide) hp) (helB h1)
  -- The old elements, moved and kept.
  have hold : ∀ i < lanesBytes * s.ks.size,
      m'.dmem.get? (hk'.ptr + BitVec.ofNat 64 i) = m.dmem.get? (s.hk.ptr + BitVec.ofNat 64 i) := by
    intro i hi
    have hq : InRange hk'.ptr (lanesBytes * hk'.cap.toNat) (hk'.ptr + BitVec.ofNat 64 i) :=
      inRange_off0 (by have : lanesBytes = 200 := rfl; rw [this] at hi ⊢; omega)
    refine (keepP _ (fun h1 ↦ hlaNB (hlaB h1) hq) fun h1 ↦ ?_).trans (hA.bytes i hi)
    have hn := (inRange_off_iff (o := lanesBytes * s.ks.size) (N := lanesBytes) hnwB
      (by have : lanesBytes = 200 := rfl; rw [this]; omega)).1 h1
    have hq' := (inRange_nw_iff hnwB).1 hq
    have e : (hk'.ptr + BitVec.ofNat 64 i).toNat = hk'.ptr.toNat + i :=
      toNat_add_of_lt (by unfold NoWrap at hnwB; have : lanesBytes = 200 := rfl; rw [this] at hi hnwB; omega)
    omega
  have hlp : LanesPushed m.dmem m'.dmem c.la s.hk hk' s.ks (s.ks.push lanes) :=
    .inr ⟨lanes, rfl, H.lanes, hhdr, hel, hold⟩
  have hNm : ∀ b ∈ hk'.block lanesBytes, Mapped m'.dmem b.1 b.2 ∧ NoWrap b.1 b.2 ∧ 0 < b.2 := by
    intro b hb
    rw [hB, List.mem_singleton] at hb
    subst hb
    exact ⟨fun i hi ↦ hkM _ (hmapB i hi), hnwB, Nat.mul_pos (by decide) (by omega)⟩
  exact h.of_lanes F (fun p hp ↦ hp) hrsp' hdf' hlp hA.live hA.fresh hNm hA.stack

end

end ProverX64V3Clmul.Execute.WalkMem

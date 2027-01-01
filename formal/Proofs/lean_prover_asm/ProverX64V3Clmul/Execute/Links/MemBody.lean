module

public import ProverX64V3Clmul.Execute.Links.MemGlue

/-!
# `Mem::link` (x86-64): the run in its body

`MCtx` is the call: its runtime, its callees' stack `S` (`S + 64` for the call: the seven pushes and
a callee's return address), the machine at the entry `m0`. The frame is the 72 bytes at `F`, 64
below the entry's RSP `R`; the body runs at RSP `F + 8`.

`MB c σ h x d`: at memory `d`, the run so far is one on the `Mem` taken as a whole (`SwapRun`), to
`x` in the headers `h`, the pushes and the return address in place, stated at the entry's RSP
(`MCtx.up`).

- `MB.next`: a run that keeps the pushes extends the run; `MB.writes`: the body's own writes;
- `MB.base`, `MB.off`: the frame, the `Mem` and a part of a block for the walks;
- `MB.geo`, `MB.links`: the links held (`LH`); `MB.push`: a run on the links' blocks (`LStep`) that
  leaves no empty entry is one on the `Mem` with the new links.
-/

namespace ProverX64V3Clmul.Execute.Links

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier

open ProverAsm.Runtime.HashTable (foldHash32 enc32 linksPoolLabel)

open ProverX64V3Clmul.Execute.WalkMem ProverX64V3Clmul.Execute.WalkMem.Swap

open ProverX64V3Clmul.Execute.SegRun (linkBucket pageCells cellAddr cellBytes CellAt)

open ProverX64V3Clmul.Execute.SegWalk (AgreeAt AgreeAt.of_inRange inRange_of_off not_both_off)

open ProverX64V3Clmul.Hints (inRange_off0 GPowHdr)

open ProverX64V3Clmul.KeccakGkr (Frame toNat_add_of_lt not_inRange_of_apart'
  not_isNone_of_isSome scratchRet_iff scratch_iff)

open ProverAsm.Model.Execute (Mem Cell)

open ProverAsm.Model.Hints (GPow)

@[expose] public section

/-- **The call.** -/
structure MCtx where
  rt : Runtime
  S : Nat
  σ : RtState
  hm : MemHdrs
  x : Mem GPow
  tb : Option GPowHdr
  m0 : MachineData

namespace MCtx

variable (c : MCtx)

/-- The `Mem`. -/
abbrev ma : BitVec 64 := reg c.m0 .rdi

/-- The entry's RSP. -/
abbrev R : BitVec 64 := rspOf c.m0

/-- The frame. -/
abbrev F : BitVec 64 := c.R - BitVec.ofNat 64 64

/-- The run of a copy `L` of the push. -/
abbrev lctx (L : Lay) : LCtx := ⟨c.rt, c.S, c.F, c.ma, L⟩

/-- The entry's machine with memory `d`. -/
def up (d : DataMem) : MachineData := { c.m0 with dmem := d }

/-- Below the pushes: the callees' stack and a callee's return address. -/
def Low (p : BitVec 64) : Prop := InRange (c.F - BitVec.ofNat 64 c.S) (c.S + 8) p

/-- What the call writes of the `Mem`'s bytes: neither the program nor the conflict's site. -/
def Wm (p : BitVec 64) : Prop := InRange c.ma 728 p ∨ InRange (c.ma + 736#64) 8 p

/-- The saved registers, by their offsets in the frame. -/
def saved : List (Nat × Reg64) :=
  [(16, .rbx), (24, .r12), (32, .r13), (40, .r14), (48, .r15), (56, .rbp)]

/-- **The call's precondition.** -/
def Pre [Kraken.Labels] : Prop :=
  MemCallPre c.rt (c.S + 64) c.σ c.ma c.hm c.x c.tb c.m0 ∧
    LinkPoolsOk c.σ c.m0 (c.S + 64) (memRegions c.ma c.hm c.x) c.tb

end MCtx

/-- The `Mem`'s blocks but the links'. -/
def restRegs (h : MemHdrs) (x : Mem GPow) : List Region :=
  h.pt.block 8 ++ pageRegs h.pg x.pages ++ h.rd.block 4 ++ h.gh.blocks x.g

/-- **In the body, at memory `d`.** -/
structure MB [Kraken.Labels] (c : MCtx) (σ1 : RtState) (h1 : MemHdrs) (x1 : Mem GPow) (d : DataMem) :
    Prop where
  run : SwapRun c.rt (c.S + 64) c.σ σ1 c.ma c.hm c.x c.Wm (c.hm.blocks c.x) (h1.blocks x1) [] c.m0
    (c.up d)
  on : MemCallPre0 c.rt (c.S + 64) σ1 c.ma h1 x1 c.tb (c.up d)
  emp : h1.t.mask = 0 → c.hm.t.mask = 0 ∧ h1.ctrl = c.hm.ctrl
  saves : ∀ y ∈ MCtx.saved, WordAt d (c.F + BitVec.ofNat 64 y.1) 8 (reg c.m0 y.2).toNat
  retA : ∀ i < 8, d.get? (c.R + BitVec.ofNat 64 i) = c.m0.dmem.get? (c.R + BitVec.ofNat 64 i)

end

public section

variable [Kraken.Labels] {c : MCtx}

omit [Kraken.Labels] in
/-- The frame is the 64 bytes below the entry's RSP. -/
theorem MCtx.R_eq (c : MCtx) : c.R = c.F + 64#64 := (BitVec.sub_add_cancel _ _).symm

namespace MCtx.Pre

variable (P : c.Pre)

include P

theorem call : MemCallPre c.rt (c.S + 64) c.σ c.ma c.hm c.x c.tb c.m0 := P.1

theorem on : MemCallPre0 c.rt (c.S + 64) c.σ c.ma c.hm c.x c.tb c.m0 := P.1.pre0

theorem S_le : c.S + 64 ≤ c.R.toNat := P.call.rt.1.1

theorem top : c.R.toNat + 8 ≤ 2 ^ 64 := P.call.rt.1.2.1

theorem F_toNat : c.F.toNat = c.R.toNat - 64 :=
  ProverX64V3Clmul.KeccakGkr.toNat_sub_of_le (by have := P.S_le; omega)

/-- A byte below the pushes, as numbers. -/
theorem low_iff {p : BitVec 64} :
    c.Low p ↔ c.R.toNat - 64 - c.S ≤ p.toNat ∧ p.toNat < c.R.toNat - 56 := by
  have := P.S_le; have := P.top; have hF := P.F_toNat
  have hb : (c.F - BitVec.ofNat 64 c.S).toNat = c.R.toNat - 64 - c.S := by
    rw [ProverX64V3Clmul.KeccakGkr.toNat_sub_of_le (by omega), hF]
  rw [MCtx.Low, SegWalk.inRange_toNat (by unfold NoWrap; rw [hb]; omega), hb]
  omega

theorem stack_iff {p : BitVec 64} : scratchRet c.m0 (c.S + 64) p ↔
    c.R.toNat - 64 - c.S ≤ p.toNat ∧ p.toNat < c.R.toNat + 8 := by
  refine (scratchRet_iff P.S_le P.top).trans ?_
  show c.R.toNat - _ ≤ _ ∧ _ < c.R.toNat + 8 ↔ _
  omega

theorem scr_iff {p : BitVec 64} : scratch c.m0 (c.S + 64) p ↔
    c.R.toNat - 64 - c.S ≤ p.toNat ∧ p.toNat < c.R.toNat := by
  rw [scratch_iff P.S_le]
  show c.R.toNat - _ ≤ _ ∧ _ < c.R.toNat ↔ _
  omega

theorem low_stack {p : BitVec 64} (h : c.Low p) : scratchRet c.m0 (c.S + 64) p := by
  rw [P.low_iff] at h; rw [P.stack_iff]; omega

theorem low_scratch {p : BitVec 64} (h : c.Low p) : scratch c.m0 (c.S + 64) p := by
  rw [P.low_iff] at h; rw [P.scr_iff]; omega

/-- A byte of the frame's 72. -/
theorem frame_stack {i : Nat} (hi : i < frameBytes) :
    scratchRet c.m0 (c.S + 64) (c.F + BitVec.ofNat 64 i) := by
  have := P.S_le; have := P.top; have hF := P.F_toNat
  unfold frameBytes at hi
  rw [P.stack_iff, toNat_add_of_lt (by omega), hF]; omega

theorem ret_low {p : BitVec 64} (h : InRange c.F 8 p) : c.Low p := by
  have := P.S_le; have := P.top; have hF := P.F_toNat
  rw [SegWalk.inRange_toNat (by unfold NoWrap; omega), hF] at h
  rw [P.low_iff]; omega

end MCtx.Pre

variable {σ1 : RtState} {h1 : MemHdrs} {x1 : Mem GPow} {d : DataMem}

/-- **A byte of the call's stack**: data memory, none of the runtime's, none of the `Mem`'s. -/
theorem MB.stk (B : MB c σ1 h1 x1 d) {p : BitVec 64} (hp : scratchRet c.m0 (c.S + 64) p) :
    (d.get? p).isSome ∧ ¬ σ1.own p ∧ ¬ InRegions (memRegions c.ma h1 x1) p :=
  ⟨SegWalk.mapped_byte (d := d) B.on.rt.1.2.2 hp, B.on.rt.2.2.2.1 p hp, fun ⟨_, hr, hpr⟩ ↦
    (B.on.region_ok hr hpr).2.1 hp⟩

/-- **A byte nothing of the call may take**: at the entry data memory, not the runtime's, not in the
`Mem`'s blocks, off the stack. It is so still, and off the `Mem`'s bytes it keeps its value. -/
theorem MB.solid (B : MB c σ1 h1 x1 d) {p : BitVec 64} (h1' : ¬ c.σ.own p)
    (h2' : (c.m0.dmem.get? p).isSome) (h3 : ¬ InRegions (c.hm.blocks c.x) p)
    (h4 : ¬ scratchRet c.m0 (c.S + 64) p) : (d.get? p).isSome ∧ ¬ σ1.own p ∧
      ¬ InRegions (h1.blocks x1) p ∧
      (¬ InRange c.ma memBytes p → d.get? p = c.m0.dmem.get? p) := by
  refine ⟨B.run.rt.1.2 _ (fun h ↦ h.elim h1' h3) h2', fun ho ↦ ?_, fun hb ↦ ?_, fun hm ↦
    B.run.same ⟨h1', h4, h2'⟩ (fun hw ↦ hm (B.run.wm p hw)) h3⟩
  · rcases B.run.own ho with h | h | h
    · exact h1' h
    · exact not_isNone_of_isSome h2' h
    · exact h3 h
  · rcases B.run.src p hb with h | h | h
    · exact h1' h
    · exact not_isNone_of_isSome h2' h
    · exact h3 h

/-- **A run that keeps the pushes extends the run.** -/
theorem MB.next (P : c.Pre) (B : MB c σ1 h1 x1 d) {Wm2 : BitVec 64 → Prop} {old new keep : List Region}
    {σ2 : RtState} {h2 : MemHdrs} {x2 : Mem GPow} {d2 : DataMem}
    (R2 : SwapRun c.rt (c.S + 64) σ1 σ2 c.ma h1 x1 Wm2 old new keep (c.up d) (c.up d2))
    (hW : ∀ p, Wm2 p → c.Wm p) (hfull : MemFull0 d2 c.ma h2 x2)
    (hperm : (h2.blocks x2).Perm (new ++ keep))
    (hE : h2.t.mask = 0 → h1.t.mask = 0 ∧ h2.ctrl = h1.ctrl)
    (hkeep : ∀ p, scratchRet c.m0 (c.S + 64) p → ¬ c.Low p → d2.get? p = d.get? p) :
    MB c σ2 h2 x2 d2 := by
  have hT := P.S_le
  have htop := P.top
  have hF := P.F_toNat
  refine ⟨SwapRun.trans P.on B.run B.on R2 hW rfl hperm, R2.pre0 B.on hfull hperm hE rfl, fun h0 ↦ ?_,
    fun y hy ↦ ?_, fun i hi ↦ ?_⟩
  · obtain ⟨h0', hc⟩ := hE h0
    obtain ⟨h0'', hc'⟩ := B.emp h0'
    exact ⟨h0'', hc.trans hc'⟩
  · have hy' : 16 ≤ y.1 ∧ y.1 ≤ 56 := by
      simp only [MCtx.saved, List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    refine WordAt.of_agree (B.saves y hy) fun i hi ↦ ?_
    have e : (c.F + BitVec.ofNat 64 y.1 + BitVec.ofNat 64 i).toNat = c.R.toNat - 64 + y.1 + i := by
      rw [toNat_add_of_lt (by rw [toNat_add_of_lt (by omega)]; omega), toNat_add_of_lt (by omega), hF]
    exact hkeep _ (by rw [P.stack_iff, e]; omega) (by rw [P.low_iff, e]; omega)
  · have e : (c.R + BitVec.ofNat 64 i).toNat = c.R.toNat + i := toNat_add_of_lt (by omega)
    exact (hkeep _ (by rw [P.stack_iff, e]; omega) (by rw [P.low_iff, e]; omega)).trans (B.retA i hi)

/-- **The frame and the `Mem`**, for the walks. -/
theorem MB.base (P : c.Pre) (B : MB c σ1 h1 x1 d) : Base c.F c.ma 768 d := by
  have hT := P.S_le
  have htop := P.top
  have hF := P.F_toNat
  have hst : (rspOf (c.up d) - BitVec.ofNat 64 (c.S + 64)).toNat = c.R.toNat - (c.S + 64) :=
    ProverX64V3Clmul.KeccakGkr.toNat_sub_of_le (r := c.R) hT
  refine ⟨fun i hi ↦ (B.stk (P.frame_stack hi)).1, by unfold NoWrap frameBytes; omega, B.on.mapped,
    B.on.noWrap, ?_⟩
  have := B.on.stack _ List.mem_cons_self
  unfold Apart at this ⊢
  unfold frameBytes
  rw [hst] at this
  dsimp only [memBytes] at this
  omega

/-- **A part of one of the `Mem`'s blocks**, for the walks. -/
theorem MB.off (P : c.Pre) (B : MB c σ1 h1 x1 d) {r : Region} (hr : r ∈ h1.blocks x1) {o k : Nat}
    (hle : o + k ≤ r.2) (hk : 0 < k) : Off c.F c.ma 768 d (r.1 + BitVec.ofNat 64 o) k := by
  have hT := P.S_le
  have htop := P.top
  have hF := P.F_toNat
  have hr' : r ∈ memRegions c.ma h1 x1 := List.mem_cons_of_mem _ hr
  have hst : (rspOf (c.up d) - BitVec.ofNat 64 (c.S + 64)).toNat = c.R.toNat - (c.S + 64) :=
    ProverX64V3Clmul.KeccakGkr.toNat_sub_of_le (r := c.R) hT
  refine Off.sub (n := r.2) ⟨(B.on.live r hr).2.1, (B.on.live r hr).2.2, ?_,
    (List.pairwise_cons.1 B.on.disj.2).1 r hr⟩ hle hk
  have := B.on.stack r hr'
  unfold Apart at this ⊢
  unfold frameBytes
  rw [hst] at this
  omega

/-! ## The links -/

omit [Kraken.Labels] in
/-- The `Mem`'s blocks, the links' first. -/
theorem blocks_lb (h : MemHdrs) (x : Mem GPow) :
    (h.blocks x).Perm ((HashTable.block 32 h.ctrl h.t.mask ++ h.lv) ++ restRegs h x) := by
  refine List.perm_iff_count.2 fun a ↦ ?_
  simp only [MemHdrs.blocks, restRegs, List.count_append]
  omega

/-- **`link`'s pools at the entry**: read-only data apart from the `Mem` and off the stack. -/
theorem MCtx.Pre.pools (P : c.Pre) {q : BitVec 64} (hq : q = addrOf memLinkPoolLabel ∨
    q = addrOf linksPoolLabel) : NoWrap q 16 ∧ q.toNat % 16 = 0 ∧
      Apart q 16 (c.R - BitVec.ofNat 64 (c.S + 64)) (c.S + 64 + 8) ∧ Apart c.ma memBytes q 16 ∧
      ∀ p, InRange q 16 p → ¬ c.σ.own p ∧ (c.m0.dmem.get? p).isSome ∧
        ¬ InRegions (c.hm.blocks c.x) p ∧ ¬ scratchRet c.m0 (c.S + 64) p ∧
          ¬ InRange c.ma memBytes p := by
  obtain ⟨hpa, -, hca⟩ := P.2
  obtain ⟨hr, hb, hal⟩ : (q, 16) ∈ HashTable.poolRegions memLinkPools ∧ Mapped c.m0.dmem q 16 ∧
      q.toNat % 16 = 0 := by
    rcases hq with rfl | rfl
    · have := hpa (memLinkPoolLabel, SegWalk.poolBytes) (by simp [memLinkPools])
      exact ⟨show _ ∈ [(addrOf memLinkPoolLabel, 16), (addrOf linksPoolLabel, 16)] by simp,
        fun i hi ↦ Option.isSome_iff_exists.2 ⟨_, this.1 i (by simpa [SegWalk.poolBytes] using hi)⟩,
        this.2⟩
    · have := hpa (linksPoolLabel, List.replicate 16 HashTable.ctrlDeleted) (by simp [memLinkPools])
      exact ⟨show _ ∈ [(addrOf memLinkPoolLabel, 16), (addrOf linksPoolLabel, 16)] by simp,
        fun i hi ↦ Option.isSome_iff_exists.2 ⟨_, this.1 i (by simpa using hi)⟩, this.2⟩
  obtain ⟨⟨hnw, hst, hown⟩, hap⟩ := hca _ hr
  refine ⟨hnw, hal, hst, apart_symm (hap _ List.mem_cons_self), fun p hp ↦ ⟨?_,
    SegWalk.mapped_byte hb hp, fun ⟨b, hb', hpb⟩ ↦ ?_,
    not_in_of_apart hnw P.on.stack_noWrap hst hp,
    not_in_of_apart hnw P.on.noWrap (hap _ List.mem_cons_self) hp⟩⟩
  · have := hown _ hp
    rwa [add_sub_toNat'] at this
  · exact not_in_of_apart hnw (P.on.disj.1 b (List.mem_cons_of_mem _ hb'))
      (hap b (List.mem_cons_of_mem _ hb')) hp hpb

omit [Kraken.Labels] in
/-- The callees' stack with the frame is the call's stack. -/
theorem MCtx.stk_eq (c : MCtx) (L : Lay) :
    (c.lctx L).stk = (c.R - BitVec.ofNat 64 (c.S + 64), c.S + 64 + 8) := by
  rw [BitVec.ofNat_add]
  refine Prod.ext ?_ (by simp only [LCtx.stk, frameBytes])
  show c.R - BitVec.ofNat 64 64 - BitVec.ofNat 64 c.S = c.R - (BitVec.ofNat 64 c.S + BitVec.ofNat 64 64)
  ring

/-- **The run's fixed regions.** -/
theorem MCtx.Pre.geo (P : c.Pre) {L : Lay} (hsz : L.sz = 768) (ho : L.o + 32 ≤ L.sz)
    (hpl : L.pool = memLinkPoolLabel) : (c.lctx L).Geo := by
  have hT := P.S_le
  have htop := P.top
  have hF := P.F_toNat
  have hstk := c.stk_eq L
  refine ⟨by show c.S ≤ c.F.toNat; omega, by show c.F.toNat % 16 = 8; have : c.R.toNat % 16 = 8 := P.1.align; omega, by show c.F.toNat + frameBytes ≤ _; unfold frameBytes; omega,
    by show NoWrap c.ma L.sz; rw [hsz]; exact P.on.noWrap, ho, ?_, fun q hq ↦ ?_,
    by show GotApart c.ma L.sz; rw [hsz]; exact P.on.got _ List.mem_cons_self, fun l hl i hi hp ↦ ?_⟩
  · rw [hstk]; show Apart _ _ c.ma L.sz
    rw [hsz]; exact apart_symm (P.on.stack _ List.mem_cons_self)
  · have hq' : q = addrOf memLinkPoolLabel ∨ q = addrOf linksPoolLabel := by
      rw [← hpl]; exact hq
    obtain ⟨h1, h2, h3, h4, -⟩ := P.pools hq'
    rw [hstk]
    exact ⟨h1, h2, apart_symm h3, by show Apart c.ma L.sz q 16; rw [hsz]; exact h4⟩
  · rw [hstk] at hp
    exact P.on.rt.2.2.2.2.2 l hl i hi hp

/-- **The `Mem`'s links are held.** -/
theorem MB.links (P : c.Pre) (B : MB c σ1 h1 x1 d) {L : Lay} (hsz : L.sz = 768) (ho : L.o = 696)
    (hpl : L.pool = memLinkPoolLabel) :
    ∃ g mp lvh, LH (c.lctx L) σ1 d h1.ctrl g mp lvh ∧ segT g = h1.t ∧ linksOf mp = x1.links ∧
      h1.lv = gBlocks g lvh := by
  have O := B.on
  obtain ⟨lvh, hlv, hvh⟩ := O.full.linkVecs
  obtain ⟨g, mp, ht, hg, hmp⟩ := LTab.of_links O.full.mem.links O.full.linksGen
    fun i hi hf ↦ (hvh i hi hf).1
  have hlv' : h1.lv = gBlocks g lvh := by rw [hlv, ← hg]; rfl
  have hmask : g.mask = h1.t.mask := by rw [← hg]; rfl
  have hlb : lb h1.ctrl g lvh = HashTable.block 32 h1.ctrl h1.t.mask ++ h1.lv := by
    rw [lb, hmask, ← hlv']
  have hbl : ∀ b ∈ lb h1.ctrl g lvh, b ∈ h1.blocks x1 := fun b hb ↦
    (blocks_lb h1 x1).mem_iff.2 (List.mem_append_left _ (hlb ▸ hb))
  have hstk := c.stk_eq L
  have hpool : ∀ {q}, q = addrOf memLinkPoolLabel ∨ q = addrOf linksPoolLabel → ∀ p,
      InRange q 16 p → Clear σ1 d (lb h1.ctrl g lvh) p ∧ d.get? p = c.m0.dmem.get? p := fun hq p hp ↦ by
    obtain ⟨-, -, -, -, h⟩ := P.pools hq
    obtain ⟨a1, a2, a3, a4, a5⟩ := h p hp
    obtain ⟨e1, e2, e3, e4⟩ := B.solid a1 a2 a3 a4
    exact ⟨⟨e1, e2, fun ⟨b, hb, h'⟩ ↦ e3 ⟨b, hbl b hb, h'⟩⟩, e4 a5⟩
  have hpb : BytesAt d (addrOf memLinkPoolLabel) SegWalk.poolBytes := fun i hi ↦ by
    rw [(hpool (.inl rfl) _ (inRange_off0 (by simpa [SegWalk.poolBytes] using hi))).2]
    exact (P.2.1 (memLinkPoolLabel, SegWalk.poolBytes) (by simp [memLinkPools])).1 i hi
  have hlpb : BytesAt d (addrOf linksPoolLabel) (List.replicate 16 HashTable.ctrlDeleted) :=
    fun i hi ↦ by
      rw [(hpool (.inr rfl) _ (inRange_off0 (by simpa using hi))).2]
      exact (P.2.1 (linksPoolLabel, List.replicate 16 HashTable.ctrlDeleted)
        (by simp [memLinkPools])).1 i hi
  refine ⟨g, mp, lvh, ⟨?_, O.rt.2.1, O.rt.2.2.1, O.rt.2.2.2.2.1, fun b hb ↦ (O.live b (hbl b hb)).1,
    ?_, fun p hp ↦ ?_, ?_, hlpb, fun h0 ↦ ?_⟩, hg, hmp, hlv'⟩
  · show LTab d (c.ma + BitVec.ofNat 64 L.o) _ g mp lvh
    rw [ho]; exact ht
  · have hd := (blocks_lb h1 x1).pairwise (List.pairwise_cons.1 O.disj.2).2 fun h ↦ apart_symm h
    rw [hlb]
    exact (List.pairwise_append.1 hd).1
  · rcases hp with hp | hp | hp | hp
    · rw [hstk] at hp
      obtain ⟨a1, a2, a3⟩ := B.stk hp
      exact ⟨a1, a2, fun ⟨b, hb, h'⟩ ↦ a3 ⟨b, List.mem_cons_of_mem _ (hbl b hb), h'⟩⟩
    · have hp' : InRange c.ma memBytes p := by
        have h : InRange c.ma L.sz p := hp
        rwa [hsz] at h
      obtain ⟨a1, -, a3⟩ := O.region_ok List.mem_cons_self hp'
      refine ⟨a3, a1, fun ⟨b, hb, h'⟩ ↦ ?_⟩
      exact not_inRange_of_apart' O.noWrap (O.live b (hbl b hb)).2.2
        ((List.pairwise_cons.1 O.disj.2).1 b (hbl b hb)) hp' h'
    · have hp' : InRange (addrOf memLinkPoolLabel) 16 p := by
        have h : InRange (addrOf L.pool) 16 p := hp
        rwa [hpl] at h
      exact (hpool (.inl rfl) p hp').1
    · exact (hpool (.inr rfl) p hp).1
  · show BytesAt d (addrOf L.pool) SegWalk.poolBytes
    rw [hpl]; exact hpb
  · -- The static group: off the `Mem` and the stack; the pools' bytes are not all ones.
    have h0' : h1.t.mask = 0 := hmask ▸ h0
    obtain ⟨hcn, hcb, -, -, hcr⟩ := O.emptyGroup h0'
    have hcal := ht.tab.align
    have same : ∀ {q p : BitVec 64}, NoWrap q 16 → q.toNat % 16 = 0 → InRange q 16 p →
        InRange h1.ctrl 16 p → q = h1.ctrl := fun h1 h2 h3 h4 ↦ by
      rw [ProverX64V3Clmul.Runtime.inRange_iff h1] at h3
      rw [ProverX64V3Clmul.Runtime.inRange_iff hcn] at h4
      exact BitVec.eq_of_toNat_eq (by omega)
    have hc0 : d.get? (h1.ctrl + BitVec.ofNat 64 0) = some 0xFF := hcb 0 (by simp)
    refine ⟨hcn, fun p hp hs ↦ ?_⟩
    rcases hs with hs | hs | hs | hs
    · rw [hstk] at hs
      exact (O.empty_ok h0' hp).2.1 hs
    · have hs' : InRange c.ma memBytes p := by
        have h : InRange c.ma L.sz p := hs
        rwa [hsz] at h
      exact not_inRange_of_apart' hcn O.noWrap (hcr _ List.mem_cons_self) hp hs'
    · have hs' : InRange (addrOf memLinkPoolLabel) 16 p := by
        have h : InRange (addrOf L.pool) 16 p := hs
        rwa [hpl] at h
      obtain ⟨hn, ha, -⟩ := P.pools (.inl rfl)
      have e := same hn ha hs' hp
      have : d.get? (addrOf memLinkPoolLabel + BitVec.ofNat 64 0) = some SegWalk.poolBytes[0] :=
        hpb 0 (by decide)
      rw [e, hc0] at this
      exact absurd (Option.some.inj this) (by decide)
    · obtain ⟨hn, ha, -⟩ := P.pools (.inr rfl)
      have e := same hn ha hs hp
      have : d.get? (addrOf linksPoolLabel + BitVec.ofNat 64 0) = some HashTable.ctrlDeleted :=
        hlpb 0 (by decide)
      rw [e, hc0] at this
      exact absurd (Option.some.inj this) (by decide)

/-- **A run on the links' blocks is one on the `Mem`**, no entry left empty and the table no longer
hashbrown's empty one. -/
theorem MB.push (P : c.Pre) (B : MB c σ1 h1 x1 d) {L : Lay} (hsz : L.sz = 768) (ho : L.o = 696)
    {g g' : LinkG} {mp mp' : UInt32 → Option (List Nat)}
    {lvh lvh' : Nat → VecHdr} {ctrl' : BitVec 64} {σ2 : RtState} {m m' : MachineData}
    (hd : m.dmem = d) (H0 : LH (c.lctx L) σ1 d h1.ctrl g mp lvh) (hg : segT g = h1.t)
    (hlv : h1.lv = gBlocks g lvh)
    (hs : LStep (c.lctx L) σ1 (lb h1.ctrl g lvh) σ2 (lb ctrl' g' lvh') m m')
    (H1 : LH (c.lctx L) σ2 m'.dmem ctrl' g' mp' lvh')
    (hne : ∀ i ≤ g'.mask, g'.Full i → g'.val i ≠ []) (hm' : g'.mask ≠ 0) :
    MB c σ2 { h1 with ctrl := ctrl', t := segT g', lv := gBlocks g' lvh' }
      { x1 with links := linksOf mp' } m'.dmem := by
  subst hd
  have O := B.on
  have hmask : g.mask = h1.t.mask := by rw [← hg]; rfl
  have hlb : lb h1.ctrl g lvh = HashTable.block 32 h1.ctrl h1.t.mask ++ h1.lv := by
    rw [lb, hmask, ← hlv]
  have hperm : (h1.blocks x1).Perm (lb h1.ctrl g lvh ++ restRegs h1 x1) := by
    rw [hlb]; exact blocks_lb h1 x1
  have hpw := hperm.pairwise (List.pairwise_cons.1 O.disj.2).2 fun h ↦ apart_symm h
  have hlbB : ∀ {b}, b ∈ lb h1.ctrl g lvh → b ∈ h1.blocks x1 := fun hb ↦
    hperm.mem_iff.2 (List.mem_append_left _ hb)
  have hreB : ∀ {b}, b ∈ restRegs h1 x1 → b ∈ h1.blocks x1 := fun hb ↦
    hperm.mem_iff.2 (List.mem_append_right _ hb)
  have hhd : (c.lctx L).hdr = c.ma + 696#64 := by
    show c.ma + BitVec.ofNat 64 L.o = _
    rw [ho]
  have hnwM := O.noWrap
  have h696 : ∀ {p}, InRange (c.ma + 696#64) 32 p → InRange c.ma memBytes p := fun hp ↦
    inRange_of_off (o := 696) hnwM (by decide) hp
  have hwlow : ∀ {p}, (c.lctx L).Wr p → c.Low p ∨ InRange (c.ma + 696#64) 32 p := fun hp ↦
    hp.imp (fun h ↦ h) fun h ↦ hhd ▸ h
  -- The `Mem`'s bytes but the links' header, and its other blocks, are kept.
  have hself : ∀ p, InRange c.ma memBytes p → ¬ InRange (c.ma + 696#64) 32 p →
      m'.dmem.get? p = m.dmem.get? p := fun p hp hn ↦ by
    refine hs.get (H0.off p (.inr (.inl ?_))) fun hw ↦ ?_
    · show InRange c.ma L.sz p
      rw [hsz]; exact hp
    · exact (hwlow hw).elim (fun h ↦ (O.region_ok List.mem_cons_self hp).2.1 (P.low_stack h)) hn
  have hrest : ∀ b ∈ restRegs h1 x1, AgreeAt m.dmem m'.dmem b.1 b.2 := fun b hb ↦
    AgreeAt.of_inRange fun p hp ↦ by
      have hbr : b ∈ memRegions c.ma h1 x1 := List.mem_cons_of_mem _ (hreB hb)
      obtain ⟨a1, a2, a3⟩ := O.region_ok hbr hp
      refine hs.get ⟨a3, a1, fun ⟨r, hr, h'⟩ ↦ not_inRange_of_apart' (O.live r (hlbB hr)).2.2
        (O.live b (hreB hb)).2.2 ((List.pairwise_append.1 hpw).2.2 r hr b hb) h' hp⟩ fun hw ↦ ?_
      exact (hwlow hw).elim (fun h ↦ a2 (P.low_stack h)) fun h ↦ not_inRange_of_apart' hnwM
        (O.live b (hreB hb)).2.2 ((List.pairwise_cons.1 O.disj.2).1 b (hreB hb)) (h696 h) hp
  have R2 : SwapRun c.rt (c.S + 64) σ1 σ2 c.ma h1 x1 (InRange (c.ma + 696#64) 32) (lb h1.ctrl g lvh)
      (lb ctrl' g' lvh') (restRegs h1 x1) (c.up m.dmem) (c.up m'.dmem) := {
    df := P.call.df
    rt := ⟨⟨fun _ _ ↦ rfl, hs.frame.1⟩, hs.frame.2.1, hs.frame.2.2.1, fun p hp ↦
      hs.frame.2.2.2.1 p fun h ↦ hp (by
        rcases h with h | h | h | h
        · exact .inl h
        · exact (hwlow h).elim (fun h ↦ .inr (.inl (P.low_scratch h))) fun h ↦
            .inr (.inr (.inl (.inl h)))
        · exact .inr (.inr (.inl (.inr h)))
        · exact .inr (.inr (.inr h))), fun p hp ↦
      (hs.frame.2.2.2.2.1 p hp).imp_right (Or.imp_right .inr), hs.frame.2.2.2.2.2⟩
    wm := fun p hp ↦ h696 hp
    site := fun i hi ↦ struct_not_in (o := 696) (k := 32) hnwM (by unfold memBytes; omega) (by decide)
      (.inr (by omega))
    wmOwn := fun p hp ↦ (H1.off p (.inr (.inl (by
      show InRange c.ma L.sz p
      rw [hsz]; exact h696 hp)))).2.1
    perm := hperm
    swap := hs.live
    src := hs.src
    pos := fun b hb ↦ (H1.blk hb).2.2.1
    apart := H1.disj }
  have ht1 : LTab m'.dmem (c.ma + 696#64) ctrl' g' mp' lvh' := hhd ▸ H1.tab
  have hfull : MemFull0 m'.dmem c.ma { h1 with ctrl := ctrl', t := segT g', lv := gBlocks g' lvh' }
      { x1 with links := linksOf mp' } := by
    have hr : ∀ {b}, b ∈ h1.pt.block 8 ∨ b ∈ pageRegs h1.pg x1.pages ∨ b ∈ h1.rd.block 4 ∨
        b ∈ h1.gh.blocks x1.g → AgreeAt m.dmem m'.dmem b.1 b.2 := fun hb ↦
      hrest _ (by simp only [restRegs, List.mem_append]; tauto)
    refine O.full.update (cells' := x1.cells) (AgreeAt.of_inRange fun p hp ↦ ?_)
      (AgreeAt.of_inRange fun p hp ↦ ?_) (fun b hb ↦ hr (.inl hb))
      (fun b hb ↦ hr (.inr (.inr (.inl hb)))) (fun b hb ↦ hr (.inr (.inr (.inr hb)))) (fun k hk ↦ ?_)
      O.full.fresh (ht1.links hne) ht1.gen ⟨lvh', rfl, fun i hi hf ↦ ⟨ht1.hdr i hi hf, ?_⟩⟩
    · have hp0 : InRange (c.ma + BitVec.ofNat 64 0) 696 p := by
        rwa [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
      exact hself p (inRange_mono hp (by decide)) (not_both_off (o := 0) (k := 696) (o' := 696)
        (k' := 32) hnwM (by decide) (by decide) (.inl le_rfl) hp0)
    · exact hself p (inRange_of_off (o := 728) hnwM (by decide) hp) (not_both_off (o := 728) (k := 40)
        (o' := 696) (k' := 32) hnwM (by decide) (by decide) (.inr le_rfl) hp)
    · have hj : k / pageCells < x1.pages := by
        rw [Nat.div_lt_iff_lt_mul (by decide), Nat.mul_comm]; exact hk
      have hmod := Nat.mod_lt k (show 0 < pageCells by decide)
      refine SegWalk.CellAt.agree (O.full.mem.pages.cell k hk)
        ((hr (b := (h1.pg (k / pageCells), pageBytes)) (.inr (.inl
          (List.mem_map.2 ⟨_, List.mem_range.2 hj, rfl⟩)))).sub (o := cellBytes * (k % pageCells)) ?_)
      show cellBytes * (k % pageCells) + 32 ≤ cellBytes * pageCells
      unfold cellBytes
      omega
    · by_cases hc0 : (lvh' i).cap = 0
      · rw [hc0]; decide
      · have hb : ((lvh' i).ptr, 4 * (lvh' i).cap.toNat) ∈ (lvh' i).block 4 := by
          simp only [VecHdr.block, hc0, ↓reduceIte, List.mem_singleton]
        exact (H1.blk (List.mem_append_right _ (mem_gBlocks.2 ⟨i, hi, hf, hb⟩))).2.2.2
  refine B.next P R2 (fun p hp ↦ .inl (inRange_of_off (o := 696) (n := 728) (by
      unfold NoWrap memBytes at hnwM; unfold NoWrap; omega) (by decide) hp)) hfull ?_
    (fun h0 ↦ absurd h0 hm') fun p hp hl ↦ ?_
  · have := blocks_lb { h1 with ctrl := ctrl', t := segT g', lv := gBlocks g' lvh' }
      { x1 with links := linksOf mp' }
    exact this
  · refine hs.get (H0.off p (.inl (by rw [c.stk_eq L]; exact hp))) fun hw ↦ ?_
    exact (hwlow hw).elim hl fun h ↦ (B.stk hp).2.2 ⟨_, List.mem_cons_self, h696 h⟩

end

end ProverX64V3Clmul.Execute.Links

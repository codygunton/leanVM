module

public import ProverX64V3Clmul.Execute.SegWalk.GLog.Env
public import ProverX64V3Clmul.Execute.SegWalk.GLog.Index
public import ProverX64V3Clmul.Execute.SegWalk.GLog.HomeSlot
public import ProverX64V3Clmul.Execute.SegWalk.Arith.Put.Kit

/-!
# `walk::<Segment>`'s inlined `g_log_below` (x86-64): the shared index in a walk's environment

The copies probe the shared `GPow`'s index (region `2`, the index at its `24`: the slots' pointer
at `32`, the slot count at `40`, the tags' pointer at `56` and their length at `64`), as
`HomeSlot`'s terms with `g = 2`, `o = 40`, `o' = 64`, the tag byte or the slot in region `3`.

- `HCore.gWords`: the words the walks know (`GWords`), from a handler's precondition;
- `genv_idx`: the index's words in a walk's environment;
- `genv_tag`: a walk at the tag byte of slot `q` (`sTag`): well formed, matching, the byte;
- `genv_slot`: a walk at slot `q` (`sSlot`): well formed, matching, its key and exponent.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.GLog

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegWalk.Arith.Put (mapped_sub noWrap_sub apart_sub)
open ProverAsm.Model.Hints (Index)

public section

variable [Kraken.Labels] {z : HCtx} {m : MachineData}

/-- **The words the walks know**, from a handler's precondition: the segment and the cache's
address among its locals, the `GPow`'s in the segment. -/
theorem _root_.ProverX64V3Clmul.Execute.SegWalk.HCore.gWords (H : HCore z) :
    GWords z z.m0.dmem :=
  ⟨H.locals.seg, H.locals.cache, H.on.held.full.g⟩

omit [Kraken.Labels] in
/-- A word of the index at `24` of the `GPow`, by its offset from the `GPow`. -/
theorem ga_idx (a : BitVec 64) (k : Nat) :
    a + BitVec.ofNat 64 indexOff + BitVec.ofNat 64 k = a + BitVec.ofNat 64 (24 + k) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]

/-- RSP `R`, in a walk's environment. -/
theorem genv_rsp {m : MachineData} {ex : List Region} {ret : BitVec 64} :
    (Sym.ptr 0 8).eval (genv z m ex ret) = z.R := by
  rw [show (Sym.ptr 0 8).eval (genv z m ex ret) = z.R - 8#64 + BitVec.ofNat 64 8 from
    LoopEnv.env_ptr (show (gRegs z)[0]? = some (z.R - 8#64, frameRegBytes) from rfl) 8]
  exact BitVec.sub_add_cancel _ _

/-- The `GPow`, in a walk's environment. -/
theorem genv_gpow {m : MachineData} {ex : List Region} {ret : BitVec 64} :
    (Sym.ptr 2 0).eval (genv z m ex ret) = z.ga := by
  rw [show (Sym.ptr 2 0).eval (genv z m ex ret) = z.ga + BitVec.ofNat 64 0 from
    LoopEnv.env_ptr (show (gRegs z)[2]? = some (z.ga, gpowBytes) from rfl) 0]
  exact BitVec.add_zero _

/-- **The index's words** in a walk's environment: the slots' pointer (`32`), the slot count
(`40`), the tags' pointer (`56`) and length (`64`). -/
theorem genv_idx {ex : List Region} {ret : BitVec 64} {ih : IndexHdr} {t : Index}
    (hi : IndexAt m.dmem (z.ga + BitVec.ofNat 64 indexOff) ih t) :
    (genv z m ex ret).load 2 32 8 = ih.slots ∧
      (genv z m ex ret).load 2 40 8 = BitVec.ofNat 64 t.slots.size ∧
      (genv z m ex ret).load 2 56 8 = ih.tags ∧
      (genv z m ex ret).load 2 64 8 = BitVec.ofNat 64 t.slots.size := by
  have hb : (genv z m ex ret).base 2 = z.ga := genv_base2
  have h32 := hi.1.2.1
  have h40 := hi.1.2.2.1
  have h56 := hi.2.1.2.1
  have h64 := hi.2.1.2.2.1
  rw [ga_idx] at h32 h40
  rw [ga_idx, ga_idx] at h56 h64
  refine ⟨?_, LoopEnv.load_of_wordAt hb h40, ?_, LoopEnv.load_of_wordAt hb h64⟩
  · rw [LoopEnv.load_of_wordAt hb h32, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  · rw [LoopEnv.load_of_wordAt hb h56, BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-- A region of the segment's machine past the segment and the `GPow` (the page pointers, the
pages, the segment's blocks, the `GPow`'s): apart from the fixed regions. -/
theorem tail_fixed (H : HFrame z) {b : Region}
    (hb : b ∈ (z.pgt, 8 * z.n) :: pageRegs z.pg z.n ++ z.h.blocks ++ z.gh.blocks z.s.mem.g) :
    ∀ r ∈ gRegs z, Apart b.1 b.2 r.1 r.2 := by
  have hd := H.on.held.disj.2
  unfold segRegions at hd
  have hS := (List.pairwise_cons.mp hd).1 b (List.mem_cons_of_mem _ hb)
  have hG := (List.pairwise_cons.mp (List.pairwise_cons.mp hd).2).1 b hb
  have hF := H.frame.seg b (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hb))
  intro r hr
  simp only [gRegs, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl
  · exact hF.symm
  · exact hS.symm
  · exact hG.symm

/-- A block of the `GPow`'s: apart from the fixed regions. -/
theorem gblock_fixed (H : HFrame z) {b : Region} (hb : b ∈ z.gh.blocks z.s.mem.g) :
    ∀ r ∈ gRegs z, Apart b.1 b.2 r.1 r.2 :=
  tail_fixed H (by simp [hb])

/-- A block of the segment's: apart from the fixed regions. -/
theorem hblock_fixed (H : HFrame z) {b : Region} (hb : b ∈ z.h.blocks) :
    ∀ r ∈ gRegs z, Apart b.1 b.2 r.1 r.2 :=
  tail_fixed H (by simp [hb])

omit [Kraken.Labels] in
/-- **A sub-region** of a region `b` of memory apart from the fixed regions, `n` bytes at `o`: a
walk's own region, apart from the fixed ones. -/
theorem sub_ok (hd : m.dmem = z.m0.dmem) {b : Region} (hm : Mapped z.m0.dmem b.1 b.2)
    (hnw : NoWrap b.1 b.2) (hfix : ∀ r ∈ gRegs z, Apart b.1 b.2 r.1 r.2) {o n : Nat}
    (hle : o + n ≤ b.2) (hn : 0 < n) :
    ∀ e ∈ [(b.1 + BitVec.ofNat 64 o, n)], (Mapped m.dmem e.1 e.2 ∧ NoWrap e.1 e.2) ∧
      ∀ r ∈ gRegs z, Apart e.1 e.2 r.1 r.2 := by
  intro e he
  simp only [List.mem_singleton] at he
  subst he
  exact ⟨⟨hd ▸ mapped_sub hm hle, noWrap_sub hnw hle hn⟩,
    fun r hr ↦ apart_sub hnw hle hn (hfix r hr)⟩

/-- **A sub-region of a `GPow`'s block**, `n` bytes at `o`: a walk's own region, apart from the
fixed ones. -/
theorem gsub_ok (H : HFrame z) (hd : m.dmem = z.m0.dmem) {b : Region}
    (hb : b ∈ z.gh.blocks z.s.mem.g) {o n : Nat} (hle : o + n ≤ b.2) (hn : 0 < n) :
    ∀ e ∈ [(b.1 + BitVec.ofNat 64 o, n)], (Mapped m.dmem e.1 e.2 ∧ NoWrap e.1 e.2) ∧
      ∀ r ∈ gRegs z, Apart e.1 e.2 r.1 r.2 :=
  have hl := H.on.held.gLive b hb
  sub_ok hd hl.2.1 hl.2.2 (gblock_fixed H hb) hle hn

/-- **At the tag byte of slot `q`** (`sTag t i`, `t` the tags, `i` `q`, RAX the `GPow`): region
`3` the byte, read-only; the environment is well formed, the machine matches, the byte is the
index's. -/
theorem genv_tag (H : HFrame z) (hd : m.dmem = z.m0.dmem) (hr : rspOf m = z.R)
    (hw : GWords z m.dmem) {t i : Reg64} {q : Nat} (hq : q < z.s.mem.g.index.slots.size)
    (ht : reg m t = z.gh.index.tags) (hi : reg m i = BitVec.ofNat 64 q) (hax : reg m .rax = z.ga)
    (ret : BitVec 64) :
    let env := genv z m [(z.gh.index.tags + BitVec.ofNat 64 q, 1)] ret
    env.WFRo ∧ Match env (sTag t i) m ∧
      env.load 3 0 1 = BitVec.ofNat 64 (z.s.mem.g.index.tags[q]!).toNat := by
  intro env
  have hco := H.on.held.co
  have hb : (z.gh.index.tags, z.s.mem.g.index.slots.size) ∈ z.gh.blocks z.s.mem.g := by
    simp [GPowHdr.blocks, IndexHdr.blocks]
  have hok := gsub_ok H hd hb (o := q) (n := 1) (by simpa using hq) Nat.one_pos
  have hb3 : env.base 3 = z.gh.index.tags + BitVec.ofNat 64 q :=
    genv_base_ex (j := 0) (show [(z.gh.index.tags + BitVec.ofNat 64 q, 1)][0]? = some _ from rfl)
  refine ⟨genv_wf H (fun p hp ↦ hd ▸ hp) (fun e he ↦ (hok e he).1) (fun e he ↦ (hok e he).2),
    genv_match hr hw (fun p hp ↦ ?_) (fun p hp ↦ ?_), ?_⟩
  · simp only [raxG, List.mem_singleton] at hp
    subst hp
    rw [show (Sym.ptr 2 0).eval env = z.ga + BitVec.ofNat 64 0 from
      LoopEnv.env_ptr (show (gRegs z)[2]? = some (z.ga, gpowBytes) from rfl) 0,
      show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
    exact hax
  · simp only [List.mem_singleton] at hp
    subst hp
    show BinOp.apply .add .W64 (env.regs t) (env.regs i) = env.base 3 + BitVec.ofInt 64 0
    rw [show env.regs t = reg m t from rfl, show env.regs i = reg m i from rfl, ht, hi, hb3,
      show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
    simp only [BinOp.apply, low_W64, ext_W64]
  · refine ProverX64V3Clmul.Hints.FindProof.load1_of_get? ?_
    rw [hb3, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero,
      show env.mem0 = m.dmem from rfl, hd]
    exact hco.tag q hq

/-- **At slot `q`** (`sSlot p i`, `p` the slots, `i` `q`, RAX the `GPow`): region `3` the slot's 16
bytes, read-only; the environment is well formed, the machine matches, the slot's key is the
index's and its exponent's word is at `slots + 16 q + 8`. -/
theorem genv_slot (H : HFrame z) (hd : m.dmem = z.m0.dmem) (hr : rspOf m = z.R)
    (hw : GWords z m.dmem) {p i : Reg64} {q : Nat} (hq : q < z.s.mem.g.index.slots.size)
    (hp : reg m p = z.gh.index.slots) (hi : reg m i = BitVec.ofNat 64 q) (hax : reg m .rax = z.ga)
    (ret : BitVec 64) :
    let env := genv z m [(z.gh.index.slots + BitVec.ofNat 64 (16 * q), 16)] ret
    env.WFRo ∧ Match env (sSlot p i) m ∧
      env.load 3 0 8 = (z.s.mem.g.index.slots[q]!).1.lane.toBitVec ∧
      WordAt m.dmem (z.gh.index.slots + BitVec.ofNat 64 (16 * q) + 8#64) 4
        (z.s.mem.g.index.slots[q]!).2 := by
  intro env
  have hco := H.on.held.co
  have hb : (z.gh.index.slots, 16 * z.s.mem.g.index.slots.size) ∈ z.gh.blocks z.s.mem.g := by
    simp [GPowHdr.blocks, IndexHdr.blocks]
  have hok := gsub_ok H hd hb (o := 16 * q) (n := 16) (by simp only; omega) (by decide)
  have hb3 : env.base 3 = z.gh.index.slots + BitVec.ofNat 64 (16 * q) :=
    genv_base_ex (j := 0)
      (show [(z.gh.index.slots + BitVec.ofNat 64 (16 * q), 16)][0]? = some _ from rfl)
  have hn : z.s.mem.g.index.slots.size ≤ 2 ^ 60 := hco.n_le
  refine ⟨genv_wf H (fun p hp ↦ hd ▸ hp) (fun e he ↦ (hok e he).1) (fun e he ↦ (hok e he).2),
    genv_match hr hw (fun p hp ↦ ?_) (fun p' hp' ↦ ?_), ?_, hd ▸ hco.exp q hq⟩
  · simp only [raxG, List.mem_singleton] at hp
    subst hp
    rw [show (Sym.ptr 2 0).eval env = z.ga + BitVec.ofNat 64 0 from
      LoopEnv.env_ptr (show (gRegs z)[2]? = some (z.ga, gpowBytes) from rfl) 0,
      show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
    exact hax
  · simp only [List.mem_singleton] at hp'
    subst hp'
    show BinOp.apply .add .W64 (env.regs p) (BinOp.apply .shl .W64 (env.regs i)
      (BitVec.ofNat 64 4)) = env.base 3 + BitVec.ofInt 64 0
    rw [show env.regs p = reg m p from rfl, show env.regs i = reg m i from rfl, hp, hi, hb3,
      show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
    simp only [BinOp.apply, ext_W64, shiftCount, shiftMask, low, Width.bits, BitVec.setWidth_eq]
    rw [show ((BitVec.ofNat 64 4).setWidth 8).toNat &&& 63 = 4 from rfl,
      ProverX64V3Clmul.Hints.FindProof.shl4_ofNat (by omega)]
  · have hw' := ProverX64V3Clmul.Hints.wordAt_of_kword (hco.key q hq)
    rw [LoopEnv.load_of_wordAt (o := 0) hb3 (by
      rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, show env.mem0 = m.dmem from rfl,
        hd]; exact hw'), BitVec.ofNat_toNat, BitVec.setWidth_eq]
    rfl

end

end ProverX64V3Clmul.Execute.SegWalk.GLog

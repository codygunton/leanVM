module

public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.LinksCut
public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.MemLinks
public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.HeadA
public import ProverX64V3Clmul.Execute.Links.Extend
public import ProverX64V3Clmul.Execute.Links.Insert

/-!
# `merge`'s links in `segments::run` (x86-64): inside an item

From the item's machine `m1` (memory's links' blocks `B1`, the call's others `rest`) every write lies in the links'
blocks, their header and the callees' stack (`Links.LStep`):

- `Sofar.lstep`: the call's state after such a run;
- `LkS`: what holds at `m1`; `LkIn`: the machine `m` inside the item, memory's links held (`Links.LH`);
- `LkIn.frame`: the frame's words are `m1`'s; `LkIn.facts`: what the templates ask;
- `LkIn.rest_get`: the function's other blocks are as at `m1`; `LkIn.stepW`: `.LCPI485_2`;
- `LkIn.grp`, `LkIn.bkt`, `LkIn.byte`: the windows of the links' table;
- `LkIn.move`, `LkIn.stk`: a leaf without writes, a leaf at a call.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Merge

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime

open ProverAsm.Statement.TranscriptTier

open ProverX64V3Clmul.Hints (GPowHdr DlogTableAt TableMem TableStep tableNew inRange_off0)

open ProverX64V3Clmul.KeccakGkr (not_isNone_of_isSome)

open ProverAsm.Commit.X64 (not_inRange_of_apart')

open ProverX64V3Clmul.Execute.ExecOnce (segRunFrame)

open ProverX64V3Clmul.Execute.WalkMem (walkFrame memBytes)

open ProverX64V3Clmul.Execute.Links

@[expose] public section

/-- **At the item's machine `m1`**: the call's state, the links' blocks `B1` apart from the function's others
`rest`; output `j` in the outputs' block at `ob`, its address at the frame's word `176`. -/
structure LkS [Host] (c : Ctx) (σ1 : RtState) (B1 rest : List Region) (tb : Option GPowHdr) (it ob : BitVec 64)
    (L j : Nat) (m1 : MachineData) : Prop where
  geo : (linkL c).Geo
  sofar : Sofar c σ1 (B1 ++ rest) tb m1.dmem
  env : RunEnv c σ1 tb m1.dmem
  tb0 : DlogTableAt c.σ0 c.m0.dmem c.tb0
  ne : ∀ b ∈ rest, b ∉ B1
  saved : Saved c m1.dmem
  slots : HeadSlots c it m1.dmem
  h176 : WordAt m1.dmem (c.R + 176#64) 8 (slot ob j).toNat
  out : (ob, outBytes * L) ∈ rest
  lt : j < L

/-- **Inside the item**, at machine `m`: a run on the links' blocks from `m1`, the links held; the iterator's
registers are `m1`'s. While the table is the empty one its static group is a window (`emp`). -/
structure LkIn [Host] (c : Ctx) (σ1 : RtState) (B1 : List Region) (o : BitVec 64) (m1 : MachineData) (σ : RtState)
    (ctrl : BitVec 64) (g : LinkG) (mp : UInt32 → Option (List Nat)) (lvh : Nat → VecHdr) (m : MachineData) :
    Prop where
  df : m.df = false
  step : LStep (linkL c) σ1 B1 σ (lb ctrl g lvh) m1 m
  lh : LH (linkL c) σ m.dmem ctrl g mp lvh
  emp : g.mask = 0 → WinOk c m.dmem o ctrl 16
  r12 : m.regs.get64 .r12 = m1.regs.get64 .r12
  rbx : m.regs.get64 .rbx = m1.regs.get64 .rbx
  r15 : m.regs.get64 .r15 = m1.regs.get64 .r15

end

public section

variable [Host] {c : Ctx} {σ σ' σ1 : RtState} {B B' B1 rest : List Region} {tb : Option GPowHdr}
  {m m' m1 : MachineData}

/-- What a run on the links writes besides their blocks: a call's stack and the `Mem`. -/
theorem linkWr_cases (hL : Layout c) {p : BitVec 64} (hp : (linkL c).Wr p) :
    c.callStk p ∨ InRange c.ma memBytes p :=
  hp.imp_right fun hp ↦ SegWalk.inRange_of_off (o := 696) (k := 32)
    (hL.objs_noWrap (c.ma, memBytes) (by simp [objRegions])) (show 696 + 32 ≤ memBytes by decide) hp

/-- **The call's state after a run on the links' blocks** `B`, now `B'`. -/
theorem Sofar.lstep (hL : Layout c) (h : Sofar c σ (B ++ rest) tb m.dmem) (henv : RunEnv c σ tb m.dmem)
    (htb0 : DlogTableAt c.σ0 c.m0.dmem c.tb0) (hrest : ∀ b ∈ rest, b ∉ B)
    (hs : LStep (linkL c) σ B σ' B' m m') (hd : B'.Pairwise fun a b ↦ Apart a.1 a.2 b.1 b.2) :
    Sofar c σ' (rest ++ B') tb m'.dmem := by
  have hma : ((c.ma, memBytes) : Region) ∈ objRegions c := by simp [objRegions]
  have hBl : ∀ b ∈ B, b ∈ B ++ rest := fun _ ↦ List.mem_append_left _
  have hT : ∀ p, TableMem tb p → m'.dmem.get? p = m.dmem.get? p ∧ ¬ σ'.own p := fun p hp ↦ by
    obtain ⟨h1, h2, h3⟩ := table_off_blocks h henv hBl hp
    refine ⟨hs.get ⟨h2, h1, h3⟩ fun hw ↦ ?_, fun ho ↦ ?_⟩
    · rcases linkWr_cases hL hw with hw | hw
      · exact henv.table_off h hp (scratchRet_of_scratch (c.call_scratch hw))
      · exact (h.wOk p (.inr ⟨_, List.mem_append_left _ hma, hw⟩)).2.1 hp
    · rcases hs.frame.2.2.2.2.1 p ho with h' | h' | h'
      · exact h1 h'
      · exact not_isNone_of_isSome h2 h'
      · exact h3 h'
  have hnew : tableNew tb tb = [] := by cases tb <;> rfl
  have hB'l : ∀ b ∈ B', b ∈ σ'.live := fun b hb ↦ (hs.live b).2 (.inr hb)
  have hla' := hs.frame.2.2.1
  have hstk := h.rtPre.2.2.2.1
  refine Sofar.swapT (S' := c.S + segRunFrame) (G := fun p ↦ (linkL c).Wr p ∨ InRegions B p)
    (m := c.virt m.dmem) (m' := c.virt m'.dmem) (nb := B') hL h rfl (fun _ ↦ id) (fun _ ↦ id) (fun p hp ↦ ?_)
    htb0 hrest (fun _ ↦ rfl) ?_ h.tabReads
    ⟨⟨fun _ _ ↦ rfl, hs.frame.1⟩, hs.frame.2.1, hs.frame.2.2.1, fun p hp ↦ hs.frame.2.2.2.1 p fun h' ↦ hp ?_,
      fun p hp ↦ (hs.frame.2.2.2.2.1 p hp).imp_right (Or.imp_right .inr), hs.frame.2.2.2.2.2⟩
    hs.frame.2.2.2.2.1 (fun p h1 h2 ↦ hs.hole p h1 h2) ?_ (fun b hb ↦ ?_) ?_
  · rcases hp with hp | ⟨b, hb, hp⟩
    · refine .inl ((linkWr_cases hL hp).imp c.call_scratch fun hp ↦ ⟨_, List.mem_append_left _ hma, hp⟩)
    · exact .inl (.inr ⟨b, List.mem_append_right _ (hBl b hb), hp⟩)
  · obtain ⟨ht, -, -⟩ := henv.table
    refine DlogTableAt.swap (DlogTableAt.of_agree ht fun p hp ↦ (hT p hp).1) (fun p hp ↦ ?_) fun g hg x hx ↦ ?_
    · obtain ⟨r, hr, hpr⟩ := hp
      rw [List.mem_singleton] at hr
      subst hr
      exact (hT p (.inl hpr)).2
    · have hxl := tableBlocks_live (hg ▸ ht) x hx
      refine (hs.live x).2 (.inl ⟨hxl.1, fun hxB ↦ ?_⟩)
      exact not_apart_self (h.apart.2.2 x hxl.1).2.2.2.2.1
        (((h.fresh x (hBl x hxB)).2.2.1 x (List.mem_singleton_self _)).2 g hg x hx)
  · rcases h' with h' | h' | h' | h'
    · exact .inl h'
    · exact .inr (.inr (.inl (.inl h')))
    · exact .inr (.inr (.inl (.inr h')))
    · exact .inr (.inr (.inr h'))
  · rw [hnew, List.append_nil]
    exact ⟨fun b hb ↦ (hla'.2.2 b (hB'l b hb)).2.1, hd⟩
  · rw [hnew, List.append_nil] at hb
    obtain ⟨h1, h2, -⟩ := hla'.2.2 b (hB'l b hb)
    refine .inr ⟨h1, h2, fun i hi ↦ ⟨hs.src _ ⟨b, hb, inRange_off0 hi⟩, hla'.1 b (hB'l b hb) i hi, fun hsc ↦ ?_⟩⟩
    rcases hs.src _ ⟨b, hb, inRange_off0 hi⟩ with h' | h' | ⟨b0, hb0, h'⟩
    · exact hstk _ hsc h'
    · exact not_isNone_of_isSome (h.stack_mapped hsc) h'
    · have hl0 := h.live_of_lv (hBl b0 hb0)
      exact not_inRange_of_apart' (h.stackLive b0 hl0) (h.apart.2.2 b0 hl0).2.1 h.stack_noWrap h' hsc
  · rw [hnew, List.append_nil]
    exact hs.live

section

variable {o ob it ctrl : BitVec 64} {L j : Nat} {g : LinkG} {mp : UInt32 → Option (List Nat)}
  {lvh : Nat → VecHdr}

/-- **The frame's words** inside the item are `m1`'s. -/
theorem LkIn.frame (hL : Layout c) (hS : LkS c σ1 B1 rest tb it ob L j m1)
    (h : LkIn c σ1 B1 o m1 σ ctrl g mp lvh m) {u : Nat} (hu : u < 2448) :
    m.dmem.get? (c.R + BitVec.ofNat 64 u) = m1.dmem.get? (c.R + BitVec.ofNat 64 u) := by
  have hso := hS.sofar
  have hin : InRange c.R 2448 (c.R + BitVec.ofNat 64 u) := inRange_off0 hu
  have hst := hso.frame_stack (hso.frame_hi hin)
  refine h.step.get ⟨hso.stack_mapped hst, hso.rtPre.2.2.2.1 _ hst, fun ⟨b, hb, hb'⟩ ↦ ?_⟩ fun hw ↦ ?_
  · have hl := hso.live_of_lv (List.mem_append_left _ hb)
    exact not_inRange_of_apart' (hso.stackLive b hl) (hso.apart.2.2 b hl).2.1 hso.stack_noWrap hb' hst
  · rcases linkWr_cases hL hw with hw | hw
    · exact hso.not_callStk hin hw
    · exact not_inRange_of_apart' (hso.objsOff (c.ma, memBytes) (by simp [objRegions]))
        (hL.objs_noWrap (c.ma, memBytes) (by simp [objRegions])) hso.stack_noWrap hw hst

/-- A word of the frame. -/
theorem LkIn.word (hL : Layout c) (hS : LkS c σ1 B1 rest tb it ob L j m1)
    (h : LkIn c σ1 B1 o m1 σ ctrl g mp lvh m) {u k v : Nat}
    (hw : WordAt m1.dmem (c.R + BitVec.ofNat 64 u) k v) (hu : u + k ≤ 2448) :
    WordAt m.dmem (c.R + BitVec.ofNat 64 u) k v := hw.of_agree fun i hi ↦ by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact h.frame hL hS (by omega)

/-- **The call's state inside the item.** -/
theorem LkIn.sofar (hL : Layout c) (hS : LkS c σ1 B1 rest tb it ob L j m1)
    (h : LkIn c σ1 B1 o m1 σ ctrl g mp lvh m) : Sofar c σ (rest ++ lb ctrl g lvh) tb m.dmem :=
  Sofar.lstep hL hS.sofar hS.env hS.tb0 hS.ne h.step h.lh.disj

/-- The table's mask is a word. -/
theorem LkIn.mask_lt (h : LkIn c σ1 B1 o m1 σ ctrl g mp lvh m) : g.mask < 2 ^ 64 := wordAt8_lt h.lh.tab.tab.mask

/-- **What the templates ask of the machine**, inside the item. -/
theorem LkIn.facts (hL : Layout c) (hS : LkS c σ1 B1 rest tb it ob L j m1) {i : Nat} {st : MachineState}
    (hat : c.At i st) (h : LkIn c σ1 B1 o m1 σ ctrl g mp lvh st.data) :
    LkFacts c i σ (rest ++ lb ctrl g lvh) tb it (slot ob j) ctrl g.mask st := by
  have hso := h.sofar hL hS
  have hob : (ob, outBytes * L) ∈ rest ++ lb ctrl g lvh := List.mem_append_left _ hS.out
  have h584 : outBytes * j + 584 ≤ outBytes * L := by
    have := hS.lt
    unfold outBytes
    omega
  have hm : ((stepLabel, [0, 0, 0, 0, 0, 0, 0, 0, 255, 255, 255, 255, 255, 255, 255, 255]) :
      Label × List UInt8) ∈ ProverX64V3Clmul.Execute.ExecOnce.runRoData :=
    List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
  obtain ⟨hA, -, hal⟩ := hS.env.runRo _ hm
  exact ⟨⟨hat, h.df, saved_of_frame (fun hw hu _ ↦ h.word hL hS hw hu) hS.saved, hso⟩,
    slots_of_frame (fun hw hu _ ↦ h.word hL hS hw hu) hS.slots, h.word hL hS (u := 176) hS.h176 (by decide),
    win_obj hL hso hob h584, fun i hi ↦ (h.lh.off _ (.inr (.inl (inRange_off0 hi)))).1, h.lh.tab.tab.ptr, by
      have := h.lh.tab.tab.mask
      rwa [LCtx.hdr, BitVec.add_assoc] at this,
    win_got hso hob h584, win_ro hso hob h584 (by decide) hA.2.1 fun q hin ↦ .inl ⟨(addrOf stepLabel, 16),
      List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨_, hm, rfl⟩)), hin⟩, hal⟩

/-- **`.LCPI485_2`'s second word**: `-1`. -/
theorem LkIn.stepW (hL : Layout c) (hS : LkS c σ1 B1 rest tb it ob L j m1)
    (h : LkIn c σ1 B1 o m1 σ ctrl g mp lvh m) :
    WordAt m.dmem (addrOf stepLabel + BitVec.ofNat 64 8) 8 18446744073709551615 := by
  have hm : ((stepLabel, [0, 0, 0, 0, 0, 0, 0, 0, 255, 255, 255, 255, 255, 255, 255, 255]) :
      Label × List UInt8) ∈ ProverX64V3Clmul.Execute.ExecOnce.runRoData :=
    List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
  obtain ⟨-, hby, -⟩ := hS.env.runRo _ hm
  have hso := h.sofar hL hS
  have key : ∀ i < 8, ∀ hi : 8 + i < [(0 : UInt8), 0, 0, 0, 0, 0, 0, 0, 255, 255, 255, 255, 255, 255, 255, 255].length,
      [(0 : UInt8), 0, 0, 0, 0, 0, 0, 0, 255, 255, 255, 255, 255, 255, 255, 255][8 + i] =
        UInt8.ofNat (18446744073709551615 / 256 ^ i) := by decide +kernel
  refine wordAt_of_digits (by decide) fun i hi ↦ ?_
  have hro : RoByte c (addrOf stepLabel + BitVec.ofNat 64 (8 + i)) := .inl ⟨(addrOf stepLabel, 16),
    List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨_, hm, rfl⟩)), inRange_off0 (by omega)⟩
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, (hso.image _ hro).2.2, ← (hS.sofar.image _ hro).2.2,
    hby (8 + i) (by simp; omega)]
  exact congrArg some (key i hi _)

/-- **A block of the function's others** is apart from the links'. -/
theorem LkIn.apart_rest (hS : LkS c σ1 B1 rest tb it ob L j m1) (h : LkIn c σ1 B1 o m1 σ ctrl g mp lvh m)
    {b b' : Region} (hb : b ∈ rest) (hb' : b' ∈ lb ctrl g lvh) : b' ≠ b := fun e ↦ by
  subst e
  have hso := hS.sofar
  have hlo := hso.live_of_lv (List.mem_append_right B1 hb)
  obtain ⟨hmo, hno, -, -, hpo, -⟩ := hso.apart.2.2 _ hlo
  have h0 : InRange b'.1 b'.2 (b'.1 + BitVec.ofNat 64 0) := inRange_off0 hpo
  rcases h.step.src _ ⟨_, hb', h0⟩ with h' | h' | ⟨r, hr, h'⟩
  · exact hso.apart.1 _ hlo 0 hpo h'
  · exact not_isNone_of_isSome (hmo 0 hpo) h'
  · have hlr := hso.live_of_lv (List.mem_append_left rest hr)
    exact not_inRange_of_apart' (apart_of_ne hso.apart.2.1 hlo hlr fun e' ↦ hS.ne _ hb (e' ▸ hr)) hno
      (hso.apart.2.2 _ hlr).2.1 h0 h'

/-- **The bytes of the function's other blocks** are `m1`'s. -/
theorem LkIn.rest_get (hL : Layout c) (hS : LkS c σ1 B1 rest tb it ob L j m1)
    (h : LkIn c σ1 B1 o m1 σ ctrl g mp lvh m) {b : Region} (hb : b ∈ rest) {p : BitVec 64} (hp : InRange b.1 b.2 p) :
    m.dmem.get? p = m1.dmem.get? p := by
  have hso := hS.sofar
  have hl := hso.live_of_lv (List.mem_append_right B1 hb)
  obtain ⟨hm, hn, -⟩ := hso.apart.2.2 _ hl
  obtain ⟨i, hi, rfl⟩ := ProverAsm.Commit.X64.InRange.exists hp
  refine h.step.get ⟨hm i hi, hso.apart.1 _ hl i hi, fun ⟨r, hr, h'⟩ ↦ ?_⟩ fun hw ↦ ?_
  · have hlr := hso.live_of_lv (List.mem_append_left rest hr)
    exact not_inRange_of_apart' (apart_of_ne hso.apart.2.1 hl hlr fun e' ↦ hS.ne _ hb (e' ▸ hr)) hn
      (hso.apart.2.2 _ hlr).2.1 hp h'
  · rcases linkWr_cases hL hw with hw | hw
    · exact (hso.live_safe hl hp).2 (scratchRet_of_scratch (c.call_scratch hw))
    · exact not_inRange_of_apart' (hso.objsLive (c.ma, memBytes) (by simp [objRegions]) _ hl)
        (hL.objs_noWrap (c.ma, memBytes) (by simp [objRegions])) hn hw hp

/-- **A window of a links' block**, writable. -/
theorem LkIn.win (hL : Layout c) (hS : LkS c σ1 B1 rest tb it ob L j m1)
    (h : LkIn c σ1 B1 o m1 σ ctrl g mp lvh m) {b : BitVec 64} {N : Nat} (hb : (b, N) ∈ lb ctrl g lvh) {x sz : Nat}
    (hsz : 0 < sz) (hx : x + sz ≤ N) : WinL c m.dmem (slot ob j) (b + BitVec.ofNat 64 x) sz := by
  have h584 : outBytes * j + 584 ≤ outBytes * L := by
    have := hS.lt
    unfold outBytes
    omega
  exact win_live hL (h.sofar hL hS) (List.mem_append_right _ hb) (List.mem_append_left _ hS.out)
    (h.apart_rest hS hS.out hb) h584 hsz hx

/-- **A group** of the links' table. -/
theorem LkIn.grp (hL : Layout c) (hS : LkS c σ1 B1 rest tb it ob L j m1)
    (h : LkIn c σ1 B1 (slot ob j) m1 σ ctrl g mp lvh m) {pos : Nat} (hp : pos ≤ g.mask) :
    WinOk c m.dmem (slot ob j) (ctrl + BitVec.ofNat 64 pos) 16 := by
  by_cases h0 : g.mask = 0
  · obtain rfl : pos = 0 := by omega
    rw [show ctrl + BitVec.ofNat 64 0 = ctrl from BitVec.add_zero _]
    exact h.emp h0
  · rw [ctrl_off ctrl g.mask pos]
    exact (h.win hL hS (LH.mem_tblk h0) (by decide) (by omega)).win.ok

/-- **A bucket** of the links' table, writable. -/
theorem LkIn.bkt (hL : Layout c) (hS : LkS c σ1 B1 rest tb it ob L j m1)
    (h : LkIn c σ1 B1 o m1 σ ctrl g mp lvh m) (h0 : g.mask ≠ 0) {x : Nat} (hx : x ≤ g.mask) :
    WinL c m.dmem (slot ob j) (linkBucket ctrl x) 32 := by
  rw [bucket_base ctrl hx]
  exact h.win hL hS (LH.mem_tblk h0) (by decide) (by omega)

/-- **A control byte** of the links' table, writable. -/
theorem LkIn.byte (hL : Layout c) (hS : LkS c σ1 B1 rest tb it ob L j m1)
    (h : LkIn c σ1 B1 o m1 σ ctrl g mp lvh m) (h0 : g.mask ≠ 0) {x : Nat} (hx : x < g.mask + 17) :
    WinL c m.dmem (slot ob j) (ctrl + BitVec.ofNat 64 x) 1 := by
  rw [ctrl_off ctrl g.mask x]
  exact h.win hL hS (LH.mem_tblk h0) (by decide) (by omega)

/-- A control byte is apart from a bucket. -/
theorem LkIn.byte_bkt (h : LkIn c σ1 B1 o m1 σ ctrl g mp lvh m) (h0 : g.mask ≠ 0) {x y : Nat} (hx : x < g.mask + 17)
    (hy : y ≤ g.mask) : Apart (ctrl + BitVec.ofNat 64 x) 1 (linkBucket ctrl y) 32 := by
  have hn := (h.lh.blk (LH.mem_tblk (ctrl := ctrl) (lvh := lvh) h0)).2.1
  rw [ctrl_off ctrl g.mask x, bucket_base ctrl hy]
  exact apart_offs hn (by simp only [tblk]; omega) (by simp only [tblk]; omega) (by decide) (by decide)
    (.inr (by omega))

/-- Two control bytes are apart. -/
theorem LkIn.byte_byte (h : LkIn c σ1 B1 o m1 σ ctrl g mp lvh m) (h0 : g.mask ≠ 0) {x y : Nat} (hx : x < g.mask + 17)
    (hy : y < g.mask + 17) (hne : x ≠ y) : Apart (ctrl + BitVec.ofNat 64 x) 1 (ctrl + BitVec.ofNat 64 y) 1 := by
  have hn := (h.lh.blk (LH.mem_tblk (ctrl := ctrl) (lvh := lvh) h0)).2.1
  rw [ctrl_off ctrl g.mask x, ctrl_off ctrl g.mask y]
  exact apart_offs hn (by simp only [tblk]; omega) (by simp only [tblk]; omega) (by decide) (by decide) (by omega)

/-- **The item's machine** itself. -/
theorem LkIn.start (hS : LkS c σ (lb ctrl g lvh) rest tb it ob L j m) (hdf : m.df = false)
    (H : LH (linkL c) σ m.dmem ctrl g mp lvh) (he : g.mask = 0 → WinOk c m.dmem o ctrl 16) :
    LkIn c σ (lb ctrl g lvh) o m σ ctrl g mp lvh m :=
  ⟨hdf, (H.keep hS.geo (fun _ ↦ id) fun _ _ ↦ rfl).1, H, he, rfl, rfl, rfl⟩

/-- **A leaf without writes.** -/
theorem LkIn.move (h : LkIn c σ1 B1 o m1 σ ctrl g mp lvh m) (hd : m'.dmem = m.dmem) (hdf : m'.df = m.df)
    (h12 : m'.regs.get64 .r12 = m.regs.get64 .r12) (hbx : m'.regs.get64 .rbx = m.regs.get64 .rbx)
    (h15 : m'.regs.get64 .r15 = m.regs.get64 .r15) : LkIn c σ1 B1 o m1 σ ctrl g mp lvh m' where
  df := hdf.trans h.df
  step := ⟨by
      have hf := h.step.frame
      unfold KeccakGkr.Frame at hf ⊢
      rw [hd]
      exact hf, h.step.live, h.step.src, fun p h1 h2 ↦ by rw [hd]; exact h.step.hole p h1 h2⟩
  lh := by rw [hd]; exact h.lh
  emp h0 := by rw [hd]; exact h.emp h0
  r12 := h12.trans h.r12
  rbx := hbx.trans h.rbx
  r15 := h15.trans h.r15

/-- **After a further run on the links' blocks**, which keeps the iterator's registers. -/
theorem LkIn.next (hS : LkS c σ1 B1 rest tb it ob L j m1) {ctrl' : BitVec 64} {g' : LinkG}
    {mp' : UInt32 → Option (List Nat)} {lvh' : Nat → VecHdr} (h : LkIn c σ1 B1 o m1 σ ctrl g mp lvh m)
    (hs : LStep (linkL c) σ (lb ctrl g lvh) σ' (lb ctrl' g' lvh') m m')
    (H : LH (linkL c) σ' m'.dmem ctrl' g' mp' lvh') (he : g'.mask = 0 → WinOk c m'.dmem o ctrl' 16)
    (hdf : m'.df = false) (h12 : m'.regs.get64 .r12 = m.regs.get64 .r12)
    (hbx : m'.regs.get64 .rbx = m.regs.get64 .rbx) (h15 : m'.regs.get64 .r15 = m.regs.get64 .r15) :
    LkIn c σ1 B1 o m1 σ' ctrl' g' mp' lvh' m' :=
  ⟨hdf, LStep.trans hS.sofar.apart (fun _ hb ↦ hS.sofar.live_of_lv (List.mem_append_left _ hb)) h.step hs, H, he,
    h12.trans h.r12, hbx.trans h.rbx, h15.trans h.r15⟩

/-- **A leaf at a call**: the return address written. -/
theorem LkIn.stk (hS : LkS c σ1 B1 rest tb it ob L j m1) (h : LkIn c σ1 B1 o m1 σ ctrl g mp lvh m)
    (hk : Kept m.dmem m'.dmem) (hw : SameOutside m.dmem m'.dmem (InRange (c.R - 8#64) 8)) (hdf : m'.df = m.df)
    (h12 : m'.regs.get64 .r12 = m.regs.get64 .r12) (hbx : m'.regs.get64 .rbx = m.regs.get64 .rbx)
    (h15 : m'.regs.get64 .r15 = m.regs.get64 .r15) : LkIn c σ1 B1 o m1 σ ctrl g mp lvh m' := by
  obtain ⟨hs, H⟩ := h.lh.keep hS.geo hk fun p hp ↦ hw p fun h' ↦ hp (ret_wr hS.geo h')
  exact h.next hS hs H (fun h0 ↦ (h.emp h0).kept hk) (hdf.trans h.df) h12 hbx h15

end

end

end ProverX64V3Clmul.Execute.SegRun.Top.Merge

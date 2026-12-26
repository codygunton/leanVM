module

public import ProverX64V3Clmul.Execute.SegWalk.Callee.Over.Call
public import ProverX64V3Clmul.Execute.SegWalk.Callee.Over.Vals
public import ProverX64V3Clmul.Execute.SegWalk.Callee.Over.SeedProbe
public import ProverX64V3Clmul.Execute.SegWalk.Held

/-!
# `Segment::over` (x86-64): the body's states

- `Fix`: what a run on `c = x` reads and does not write, at its entry: the segment's scalars, the
  seeds' table, the pages, `over`'s constants; the overlay held.
- `Run`: from the entry, the overlay's table now `g` at `ctrl`, the same map (`OStep`, `OH`), the
  `abandoned` byte.
- `Fr`: the registers and saved words every body state has; `Body`: the registers up to the new
  cell's copy; `CellFr`: the new cell's words in the frame, its fourth in XMM0.
- `Run.frame`, `Fr.frame`, `Body.frame`: what a leaf that writes only the frame's first 128 bytes
  keeps.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Callee.Over

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverAsm.Model.Segments (foldHash SegMem)
open ProverAsm.Model.Execute (Cell)
open ProverAsm.Model.Hints (GPow)
open ProverX64V3Clmul.Execute.SegRun
open ProverX64V3Clmul.Execute.SegWalk (AgreeAt AgreeAt.of_inRange base_off apart_of_bytes not_both_off
  GenTableAt encSeed SeedCell)
open ProverX64V3Clmul.KeccakGkr (not_inRange_of_apart' not_isNone_of_isSome toNat_add_of_lt)
open ProverX64V3Clmul.Hints (inRange_off0 apart_symm)

@[expose] public section

/-- **What a run reads and does not write**, at its entry `m0`: the segment `s`'s scalars, its
seeds' table `t` at `sc`, its `n` pages, `pg i` at `pgt`, the two constants; and the overlay held. -/
structure Fix [Kraken.Labels] (c : OCtx) (m0 : MachineData) (σ0 : RtState) (ctrl0 : BitVec 64) (g0 : OverG)
    (s : SegMem GPow) (x : Nat) (sc : BitVec 64) (t : ProverAsm.Model.Segments.RawTable Cell)
    (pg : Nat → BitVec 64) (pgt : BitVec 64) (n : Nat) : Prop where
  G : c.Geo
  h0 : OH c σ0 m0.dmem ctrl0 g0 s.seg.overlay
  al : c.F.toNat % 16 = 8
  xlt : x < 2 ^ 32
  xcore : ∀ p, c.X p → ¬ InRange c.stk.1 c.stk.2 p ∧ ¬ InRange c.a 272 p
  next0 : WordAt m0.dmem (c.a + BitVec.ofNat 64 240) 4 s.seg.next.1
  next1 : WordAt m0.dmem (c.a + BitVec.ofNat 64 244) 4 s.seg.next.2
  parLo : WordAt m0.dmem (c.a + BitVec.ofNat 64 256) 4 s.seg.parLo
  ab : WordAt m0.dmem (c.a + BitVec.ofNat 64 264) 1 (if s.seg.abandoned then 1 else 0)
  pagesP : WordAt m0.dmem (c.a + BitVec.ofNat 64 72) 8 pgt.toNat
  pagesN : WordAt m0.dmem (c.a + BitVec.ofNat 64 80) 8 n
  pageCount : s.mem.pages = n
  seeds : CellTableAt m0.dmem (c.a + 88#64) sc t (seedMap s.seg.seeds)
  seedsGen : GenTableAt 40 encSeed foldHash id m0.dmem (c.a + 88#64) sc t SeedCell
  grpX : ∀ pos ≤ t.mask, NoWrap (sc + BitVec.ofNat 64 pos) 16 ∧
    ∀ p, InRange (sc + BitVec.ofNat 64 pos) 16 p → c.X p
  bktX : ∀ i ≤ t.mask, (t.ctrl i).toNat < 0x80 → NoWrap (seedBucket sc i) 40 ∧
    ∀ p, InRange (seedBucket sc i) 40 p → c.X p
  slotX : ∀ i < n, WordAt m0.dmem (pgt + BitVec.ofNat 64 (8 * i)) 8 (pg i).toNat ∧
    NoWrap (pgt + BitVec.ofNat 64 (8 * i)) 8 ∧
    ∀ p, InRange (pgt + BitVec.ofNat 64 (8 * i)) 8 p → c.X p
  cellX : x / 65536 < n → ProverAsm.Model.Segments.inRange s.seg.next x = false → s.foreign x = false →
    CellAt m0.dmem (pg (x / 65536) + BitVec.ofNat 64 (32 * (x % 65536))) (s.mem.cells x) ∧
    NoWrap (pg (x / 65536) + BitVec.ofNat 64 (32 * (x % 65536))) 32 ∧
    ∀ p, InRange (pg (x / 65536) + BitVec.ofNat 64 (32 * (x % 65536))) 32 p → c.X p
  zero : CellAt m0.dmem (addrOf unwrittenLabel) .unwritten ∧ NoWrap (addrOf unwrittenLabel) 32 ∧
    ∀ p, InRange (addrOf unwrittenLabel) 32 p → c.X p
  pool : WordAt m0.dmem (addrOf poolLabel + BitVec.ofNat 64 8) 8 18446744073709551615 ∧
    (addrOf poolLabel).toNat % 16 = 0 ∧ NoWrap (addrOf poolLabel) 16 ∧
    ∀ p, InRange (addrOf poolLabel) 16 p → c.X p

/-- **A run from the entry `m0`**: the overlay's table `g` at `ctrl`, holding `mp`; the `abandoned`
byte `ab`. -/
structure Run [Kraken.Labels] (c : OCtx) (m0 : MachineData) (σ0 : RtState) (ctrl0 : BitVec 64) (g0 : OverG)
    (mp : Nat → Option OverV) (ab : Bool) (σ : RtState) (ctrl : BitVec 64) (g : OverG)
    (m : MachineData) : Prop where
  step : OStep c σ0 (ob ctrl0 g0) σ (ob ctrl g) m0 m
  held : OH c σ m.dmem ctrl g mp
  ab : WordAt m.dmem (c.a + BitVec.ofNat 64 264) 1 (if ab then 1 else 0)
  emp : g.mask = 0 → ctrl = ctrl0 ∧ g0.mask = 0

/-- The callee-saved registers' words in the frame. -/
def Sv (F : BitVec 64) (m0 : MachineData) (d : DataMem) : Prop :=
  ∀ q ∈ saves, WordAt d (F + BitVec.ofNat 64 q.1) 8 (reg m0 q.2).toNat

/-- **What every body state has.** -/
structure Fr (c : OCtx) (m0 : MachineData) (x : Nat) (m : MachineData) : Prop where
  rsp : rspOf m = c.F + 8#64
  rdi : reg m .rdi = c.a
  rsi : (reg m .rsi).toNat % 2 ^ 32 = x
  r14 : (reg m .r14).toNat = (ProverAsm.Model.Segments.h2 (foldHash x)).toNat
  df : m.df = false
  sv : Sv c.F m0 m.dmem

/-- **The body's registers** up to the new cell's copy. -/
structure Body (c : OCtx) (m0 : MachineData) (s : SegMem GPow) (x : Nat) (pgt : BitVec 64) (n : Nat)
    (m : MachineData) : Prop where
  fr : Fr c m0 x m
  rbx : reg m .rbx = BitVec.ofNat 64 x
  r15 : reg m .r15 = BitVec.ofNat 64 (foldHash x)
  r11 : reg m .r11 = pgt
  r13 : reg m .r13 = BitVec.ofNat 64 n
  rbp : low .W8 (reg m .rbp) = bit (ProverAsm.Model.Segments.inRange s.seg.next x)
  r12 : low .W8 (reg m .r12) = bit (s.foreign x)
  mm3 : ProverX64V3Clmul.Pool.Fixups.H2At (m.zmms.get512 .mm3)
    (ProverAsm.Model.Segments.h2 (foldHash x)).toNat

/-- **The new cell**: its lanes in the frame from `o`, its count and state in XMM0's first lane. -/
structure CellFr (F : BitVec 64) (o : Nat) (cell : Cell) (m : MachineData) : Prop where
  c0 : WordAt m.dmem (F + BitVec.ofNat 64 o) 8 cell.word.c0.lane.toNat
  c1 : WordAt m.dmem (F + BitVec.ofNat 64 (o + 8)) 8 cell.word.c1.lane.toNat
  c2 : WordAt m.dmem (F + BitVec.ofNat 64 (o + 16)) 8 cell.word.c2.lane.toNat
  count : (lane64 (m.zmms.get512 .mm0) 0).toNat % 2 ^ 32 = cell.count
  state : (lane64 (m.zmms.get512 .mm0) 0).toNat / 2 ^ 32 % 256 = stateCode cell.state

end

public section

/-! ## Ranges -/

theorem inRange_add {b p : BitVec 64} {o n : Nat} (h1 : b.toNat + o ≤ p.toNat)
    (h2 : p.toNat < b.toNat + o + n) : InRange (b + BitVec.ofNat 64 o) n p := by
  unfold InRange
  rw [BitVec.toNat_sub, toNat_add_of_lt (by omega)]
  omega

theorem inRange_of_le {b p : BitVec 64} {n : Nat} (h1 : b.toNat ≤ p.toNat) (h2 : p.toNat < b.toNat + n) :
    InRange b n p := by
  unfold InRange
  rw [BitVec.toNat_sub]
  omega

/-- A word at a smaller range's byte. -/
theorem word_move {d d' : DataMem} {a a' : BitVec 64} {n v : Nat} (h : WordAt d a n v)
    (hm : ∀ i < n, d'.get? (a' + BitVec.ofNat 64 i) = d.get? (a + BitVec.ofNat 64 i)) :
    WordAt d' a' n v :=
  wordAt_of_digits (ProverX64V3Clmul.Pool.Fixups.wordAt_lt h) fun i hi ↦ (hm i hi).trans (h.byte hi)

/-- **A word written**: the newest write covering its `n` bytes. -/
theorem word_of_write [Kraken.Labels] {env : Env} {S : SState} {m : MachineData}
    (hm : Match env S m) {r o n : Nat} {b : BitVec 64} {sz : Nat}
    (hb : env.regions[r]? = some (b, sz)) (hle : o + n ≤ sz) {v : Sym}
    (hw : ∀ i < n, findWrite r (o + i) S.mem = some (v, i)) {x : Nat}
    (hx : (v.eval env).toNat = x) (hlt : x < 256 ^ n) :
    WordAt m.dmem (b + BitVec.ofNat 64 o) n x :=
  wordAt_of_digits hlt fun i hi ↦ by
    have := hm.bytesAt_write hb hle hw i (by simpa using hi)
    simp only [List.getElem_map, List.getElem_range] at this
    rw [this, ProverX64V3Clmul.Hints.byteOf_eq', hx]

/-- The walks of the frame's first 128 bytes. -/
theorem frame_writes [Kraken.Labels] {env : Env} {S : SState} {m : MachineData} (hm : Match env S m)
    (hwf : env.WFRo) {F : BitVec 64} (hb0 : env.regions[0]? = some (F, 184)) {mem : List Write}
    (hmem : S.mem = mem) (hall : mem.all (fun w ↦ w.r == 0 && decide (w.off + w.n ≤ 128)) = true) :
    SameOutside env.mem0 m.dmem (InRange F 128) := by
  intro p hn
  refine hm.get?_mem0_ro hwf fun ⟨w, hw, b, sz, hb, h1, h2⟩ ↦ hn ?_
  rw [hmem] at hw
  have hw' := List.all_eq_true.1 hall w hw
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hw'
  rw [hw'.1, hb0, Option.some.injEq, Prod.mk.injEq] at hb
  obtain ⟨rfl, -⟩ := hb
  exact inRange_of_le (by omega) (by omega)

section lemmas

variable [Kraken.Labels] {c : OCtx} {m0 m m' : MachineData} {σ0 σ : RtState} {ctrl0 ctrl : BitVec 64}
  {g0 g : OverG} {s : SegMem GPow} {x : Nat} {sc : BitVec 64}
  {t : ProverAsm.Model.Segments.RawTable Cell} {pg : Nat → BitVec 64} {pgt : BitVec 64} {n : Nat}
  {mp mp0 : Nat → Option OverV} {ab : Bool}

/-- A byte of the frame below the return address is one the run writes. -/
theorem stk_of (G : c.Geo) {p : BitVec 64} {e : Nat} (h1 : c.F.toNat ≤ p.toNat)
    (h2 : p.toNat < c.F.toNat + e) (he : e ≤ 176) : InRange c.stk.1 (c.S + 176) p := by
  have h0 := G.S_le
  refine inRange_of_le ?_ ?_ <;> simp only [OCtx.stk] <;>
    rw [ProverX64V3Clmul.KeccakGkr.toNat_sub_of_le h0] <;> omega

theorem frame_stk (G : c.Geo) {p : BitVec 64} (h : InRange c.F 128 p) :
    InRange c.stk.1 (c.S + 176) p := by
  have hnw : NoWrap c.F 128 := by have := G.top; unfold NoWrap; omega
  rw [ProverX64V3Clmul.Runtime.inRange_iff hnw] at h
  exact stk_of G h.1 h.2 (by decide)

/-- The frame is off the segment. -/
theorem frame_seg (G : c.Geo) {p : BitVec 64} (h1 : InRange c.stk.1 (c.S + 176) p)
    (h2 : InRange c.a 272 p) : False :=
  not_inRange_of_apart' (OH.stkNw G) G.selfNw G.stkSelf
    (inRange_mono h1 (by simp only [OCtx.stk]; omega)) h2

/-- **A run goes on** with writes in the frame's first 128 bytes. -/
theorem Run.frame (R : Run c m0 σ0 ctrl0 g0 mp ab σ ctrl g m) (G : c.Geo)
    (h0 : OH c σ0 m0.dmem ctrl0 g0 mp0) (hk : Kept m.dmem m'.dmem)
    (hs : SameOutside m.dmem m'.dmem (InRange c.F 128)) :
    Run c m0 σ0 ctrl0 g0 mp ab σ ctrl g m' := by
  obtain ⟨h1, h2⟩ := R.held.keep (m' := m') G hk fun p hp ↦ hs p fun h ↦ hp (.inl (frame_stk G h))
  refine ⟨R.step.trans h0.la h0.live h1, h2, R.ab.of_agree fun i hi ↦ hs _ fun h ↦ ?_, R.emp⟩
  exact frame_seg G (frame_stk G h) (inRange_part (o := 264) (k := 1) G.selfNw (by decide) (inRange_off0 hi))

omit [Kraken.Labels] in
theorem Sv.frame {F : BitVec 64} (hF : F.toNat + 184 ≤ 2 ^ 64) {d d' : DataMem} (h : Sv F m0 d)
    (hs : SameOutside d d' (InRange F 128)) : Sv F m0 d' := fun q hq ↦ by
  refine (h q hq).of_agree fun i hi ↦ hs _ fun h' ↦ ?_
  have hq' : 128 ≤ q.1 ∧ q.1 ≤ 168 := by
    simp only [saves, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  rw [ProverX64V3Clmul.Runtime.inRange_iff (show F.toNat + 128 ≤ 2 ^ 64 by omega), BitVec.add_assoc, ← BitVec.ofNat_add,
    toNat_add_of_lt (by omega)] at h'
  omega

/-- A segment's word a run does not write. -/
theorem Run.segW (R : Run c m0 σ0 ctrl0 g0 mp ab σ ctrl g m) (G : c.Geo)
    (h0 : OH c σ0 m0.dmem ctrl0 g0 mp0) {o k v : Nat} (hw : WordAt m0.dmem (c.a + BitVec.ofNat 64 o) k v)
    (h1 : o + k ≤ 272) (h2 : o + k ≤ 120 ∨ 152 ≤ o) (h3 : o + k ≤ 264 ∨ 265 ≤ o) :
    WordAt m.dmem (c.a + BitVec.ofNat 64 o) k v := by
  refine hw.of_agree fun i hi ↦ ?_
  have hp := inRange_off0 (b := c.a + BitVec.ofNat 64 o) hi
  have hpa := inRange_part G.selfNw h1 hp
  refine R.step.get (h0.off _ (.inl (.inr (.inl hpa)))) ?_
  rintro (h | h | h)
  · exact frame_seg G h hpa
  · exact not_both_off (o' := 120) (k' := 32) G.selfNw h1 (by decide) (by omega) hp h
  · exact not_both_off (o' := 264) (k' := 1) G.selfNw h1 (by decide) (by omega) hp h

variable (Φ : Fix c m0 σ0 ctrl0 g0 s x sc t pg pgt n)
  (R : Run c m0 σ0 ctrl0 g0 s.seg.overlay ab σ ctrl g m)
include Φ R

/-- The other bytes are the entry's. -/
theorem Fix.same {p : BitVec 64} (hp : c.X p) : m.dmem.get? p = m0.dmem.get? p :=
  R.step.get (Φ.h0.off p (.inr hp)) (Φ.G.xoff p hp)

/-- A word among them. -/
theorem Fix.word {b : BitVec 64} {k v : Nat} (hw : WordAt m0.dmem b k v)
    (hX : ∀ p, InRange b k p → c.X p) : WordAt m.dmem b k v :=
  hw.of_agree fun _ hi ↦ Φ.same R (hX _ (inRange_off0 hi))

/-- A cell among them. -/
theorem Fix.cell {b : BitVec 64} {cell : Cell} (hw : CellAt m0.dmem b cell) (hnw : NoWrap b 32)
    (hX : ∀ p, InRange b 32 p → c.X p) : CellAt m.dmem b cell := by
  have h : ∀ {o k v}, o + k ≤ 32 → WordAt m0.dmem (b + BitVec.ofNat 64 o) k v →
      WordAt m.dmem (b + BitVec.ofNat 64 o) k v := fun ho hw ↦
    Φ.word R hw fun p hp ↦ hX p (inRange_part hnw ho hp)
  have h00 : b + BitVec.ofNat 64 0 = b := BitVec.add_zero b
  exact ⟨h00 ▸ h (o := 0) (by decide) (h00.symm ▸ hw.c0), h (o := 8) (by decide) hw.c1,
    h (o := 16) (by decide) hw.c2, h (o := 24) (by decide) hw.count, h (o := 28) (by decide) hw.state⟩

/-- A region of them is a further region of the walks. -/
theorem Fix.off {b : BitVec 64} {k : Nat} (hnw : NoWrap b k) (hk : 0 < k)
    (hX : ∀ p, InRange b k p → c.X p) : Off c.F c.a m.dmem b k :=
  ⟨fun _ hi ↦ (R.held.off _ (.inr (hX _ (inRange_off0 hi)))).1, hnw,
    apart_of_bytes (x := (c.F, 184)) (b := (b, k)) Φ.G.top hnw (Nat.succ_pos 183) hk fun q h1 h2 ↦
      (Φ.xcore q (hX q h2)).1 (OH.frame_stat Φ.G h1),
    apart_of_bytes (x := (c.a, 272)) (b := (b, k)) Φ.G.selfNw hnw (Nat.succ_pos 271) hk fun q h1 h2 ↦
      (Φ.xcore q (hX q h2)).2 h1⟩

omit Φ R

/-! ## Leaves -/

variable {rs : List (BitVec 64 × Nat)} {ro : List Nat} {ret : BitVec 64} {S : SState}
  {ks : List Reg64} {vr : List (RegMm × List Sym)} {rv : List (Reg64 × Sym)} {mem : List Write}

omit [Kraken.Labels] in
theorem oenv_base0 {F sa : BitVec 64} {vars : Nat → BitVec 64} : (oenv F sa m rs ro vars ret).base 0 = F := by
  simp [Env.base, Env.ofMachine]

omit [Kraken.Labels] in
theorem oenv_base1 {F sa : BitVec 64} {vars : Nat → BitVec 64} : (oenv F sa m rs ro vars ret).base 1 = sa := by
  simp [Env.base, Env.ofMachine]

/-- What a leaf that writes only the frame's first 128 bytes keeps. -/
theorem leaf_mem {F sa : BitVec 64} (hwf : (oenv F sa m rs ro (fun _ ↦ 0) ret).WFRo)
    (hm : Match (oenv F sa m rs ro (fun _ ↦ 0) ret) S m') (hmem : S.mem = mem)
    (hall : mem.all (fun w ↦ w.r == 0 && decide (w.off + w.n ≤ 128)) = true) :
    Kept m.dmem m'.dmem ∧ SameOutside m.dmem m'.dmem (InRange F 128) :=
  ⟨hm.kept_ro hwf, frame_writes hm hwf rfl hmem hall⟩

/-- **`Fr` after such a leaf.** -/
theorem Fr.leaf (B : Fr c m0 x m) (G : c.Geo)
    (O : OkAt (oenv c.F c.a m rs ro (fun _ ↦ 0) ret) true 8 ks vr rv mem S m')
    (h1 : .rsi ∈ ks) (h2 : .r14 ∈ ks) (hs : SameOutside m.dmem m'.dmem (InRange c.F 128)) :
    Fr c m0 x m' :=
  ⟨by rw [O.rsp, oenv_base0]; rfl, (O.rdi rfl).trans oenv_base1, by rw [O.ks _ h1]; exact B.rsi,
    by rw [O.ks _ h2]; exact B.r14, O.hm.df.trans B.df, B.sv.frame G.top hs⟩

/-- **`Body` after such a leaf** that keeps its registers. -/
theorem Body.leaf (B : Body c m0 s x pgt n m) (G : c.Geo)
    (O : OkAt (oenv c.F c.a m rs ro (fun _ ↦ 0) ret) true 8 ks vr rv mem S m') (hk : bodyK ⊆ ks)
    (h3 : (.mm3, xL .mm3) ∈ vr) (hs : SameOutside m.dmem m'.dmem (InRange c.F 128)) :
    Body c m0 s x pgt n m' :=
  have k : ∀ r ∈ bodyK, reg m' r = reg m r := fun r hr ↦ O.ks r (hk hr)
  ⟨B.fr.leaf G O (hk (by simp [bodyK])) (hk (by simp [bodyK])) hs, (k _ (by simp [bodyK])).trans B.rbx,
    (k _ (by simp [bodyK])).trans B.r15, (k _ (by simp [bodyK])).trans B.r11,
    (k _ (by simp [bodyK])).trans B.r13, by rw [k _ (by simp [bodyK])]; exact B.rbp,
    by rw [k _ (by simp [bodyK])]; exact B.r12,
    fun q hq ↦ (vbyte_congr (lanes_of_xL (O.vr _ h3)) hq).trans (B.mm3 q hq)⟩

omit [Kraken.Labels] in
/-- `Fr` where only registers changed. -/
theorem Fr.same (B : Fr c m0 x m) (h : SameOn ks m m') (h1 : .rsi ∈ ks) (h2 : .r14 ∈ ks) :
    Fr c m0 x m' := by
  obtain ⟨hd, hr, hdi, hk, -, -, hdf⟩ := h
  exact ⟨hr.trans B.rsp, hdi.trans B.rdi, by rw [hk _ h1]; exact B.rsi, by rw [hk _ h2]; exact B.r14,
    hdf.trans B.df, hd ▸ B.sv⟩

omit [Kraken.Labels] in
/-- `Body` where only registers it does not name changed. -/
theorem Body.same (B : Body c m0 s x pgt n m) (h : SameOn ks m m') (hk : bodyK ⊆ ks) :
    Body c m0 s x pgt n m' := by
  have k : ∀ r ∈ bodyK, reg m' r = reg m r := fun r hr ↦ h.2.2.2.1 r (hk hr)
  exact ⟨B.fr.same h (hk (by simp [bodyK])) (hk (by simp [bodyK])), (k _ (by simp [bodyK])).trans B.rbx,
    (k _ (by simp [bodyK])).trans B.r15, (k _ (by simp [bodyK])).trans B.r11,
    (k _ (by simp [bodyK])).trans B.r13, by rw [k _ (by simp [bodyK])]; exact B.rbp,
    by rw [k _ (by simp [bodyK])]; exact B.r12,
    fun q hq ↦ (vbyte_congr h.2.2.2.2.2.1 hq).trans (B.mm3 q hq)⟩

/-- A run where memory did not change. -/
theorem Run.same (R : Run c m0 σ0 ctrl0 g0 mp ab σ ctrl g m) (G : c.Geo)
    (h0 : OH c σ0 m0.dmem ctrl0 g0 mp0) (h : m'.dmem = m.dmem) : Run c m0 σ0 ctrl0 g0 mp ab σ ctrl g m' :=
  R.frame G h0 (fun p hp ↦ h ▸ hp) fun p _ ↦ by rw [h]

/-- The frame and the segment, in a run. -/
theorem Run.base (R : Run c m0 σ0 ctrl0 g0 mp ab σ ctrl g m) (G : c.Geo) : Base c.F c.a m.dmem :=
  R.held.base G

end lemmas

end

end ProverX64V3Clmul.Execute.SegWalk.Callee.Over

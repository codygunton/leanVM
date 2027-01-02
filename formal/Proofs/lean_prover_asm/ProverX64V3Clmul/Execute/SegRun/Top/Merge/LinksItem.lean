module

public import ProverX64V3Clmul.Execute.SegRun.Top.Fences
public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.LinksTurn
public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.InWalk
public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.LoopB
public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.ProbeVal
import all ProverX64V3Clmul.Execute.SegRun.Top.Merge.LinksWalks

/-!
# `merge`'s links in `segments::run` (x86-64): an item, from its bucket

- `LoopP.links_own`, `LoopP.links_skip`: memory's links after one more item;
- `LoopP.Probe` (`2882`): an item of the segment's own, its hash in the registers; `LoopP.Moved` (`2968`): the item's
  links moved;
- `LoopP.Item.step`: the item's `Vec` to the frame, then the key's test (`2848` to `2882` or `2968`);
- `LoopP.Moved.step`: the item's `Vec` freed, back to the head (`2968` to `2822`).
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Merge

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime

open ProverAsm.Statement.TranscriptTier

open ProverAsm.Model.Execute (Mem)

open ProverAsm.Model.Hints (GPow)

open ProverAsm.Model.Segments (RawTable inRange)

open ProverAsm.Runtime.HashTable (foldHash32)

open ProverX64V3Clmul.Hints (GPowHdr)

open ProverX64V3Clmul.Execute.ExecOnce.MemDrop (lview tblk)

open ProverX64V3Clmul.Execute.SegRun

open ProverX64V3Clmul.Execute.SegRun.Args (foldK eval_mulK)

open ProverX64V3Clmul.Execute.SegRun.Worker (of_mem_fullList)

open ProverX64V3Clmul.Execute.SegmentsRun

open ProverX64V3Clmul.Execute.Links (word_of_write)

open ProverX64V3Clmul.Execute.WalkMem (walkFrame)

open ProverX64V3Clmul.Execute.SegWalk (AgreeAt)

open ProverX64V3Clmul.Execute.SegWalk.Arith.Back.Get (load_of eq64 ult32)

@[expose] public section

/-- The item's key, `x` its bucket. -/
def itemKey (T : RawTable (List Nat)) (x : Nat) : UInt32 := UInt32.ofNat (T.key x)

/-- **A leaf of the item's walk** (`2848`): the item's length, capacity and pointer to the frame, the count kept. -/
def ItemW (S : SState) : Prop :=
  writesWithin S limF = true ∧ S.reg .rsp = some (.ptr 0 8) ∧ S.reg .r12 = some (.var 70) ∧
    S.reg .rbx = some (.var 71) ∧ S.reg .r15 = some (.var 72) ∧
    ∀ i < 8, findWrite 0 (96 + i) S.mem = none ∧ findWrite 0 (176 + i) S.mem = some (.load 16 24 8, i) ∧
      findWrite 0 (296 + i) S.mem = some (.load 16 8 8, i) ∧ findWrite 0 (304 + i) S.mem = some (.load 16 16 8, i)

instance (S : SState) : Decidable (ItemW S) := inferInstanceAs (Decidable (_ ∧ _))

/-- **A leaf to the probe**: the key's hash in the registers and at the frame's word `648`. -/
def ItemO (S : SState) : Prop :=
  ItemW S ∧ (∀ p ∈ ([(.rax, .var 90), (.rcx, .var 91), (.rdx, .lit 0), (.rbp, foldS (.load 16 0 4)),
      (.rsi, .bin .and .W64 (foldS (.load 16 0 4)) (.var 91)), (.r14, .load 16 0 4)] : List (Reg64 × Sym)),
      S.reg p.1 = some p.2) ∧
    S.vreg .mm0 = some [h2S (.load 16 0 4), h2S (.load 16 0 4)] ∧
    ∀ i < 8, findWrite 0 (656 + i) S.mem = some (.bin .shr .W64 (.bin .mul .W64 foldK (.load 16 0 4)) (.lit 57), i)

instance (S : SState) : Decidable (ItemO S) := inferInstanceAs (Decidable (_ ∧ _))

/-- The key is above `a`; the key is not below `b`. -/
def gtS (a : Nat) : SBool :=
  .and (.not (.cmp .ult .W32 (.load 0 a 4) (.load 16 0 4))) (.not (.cmp .eq .W32 (.load 0 a 4) (.load 16 0 4)))
def ltS (b : Nat) : SBool := .cmp .ult .W32 (.load 16 0 4) (.load 0 b 4)

namespace LoopP

variable [Host] (P : LoopP)

/-- **The item's words in the frame**: its `Vec`'s capacity (`288`), pointer (`296`) and length (`168`). -/
structure Vecs (x : Nat) (d : DataMem) : Prop where
  cap : WordAt d (P.c.R + 288#64) 8 (P.lvh x).cap.toNat
  ptr : WordAt d (P.c.R + 296#64) 8 (P.lvh x).ptr.toNat
  len : WordAt d (P.c.R + 168#64) 8 (P.T.val x).length

/-- **At `2882`**: item `v`, bucket `x`, is the segment's own; its key's hash in the registers. -/
structure Probe [ObPin] (d0 : DataMem) (v G j0 x : Nat) (st : MachineState) : Prop where
  at' : P.At d0 2882 v v (v + 1) st
  scan : LScan P.T P.ctrl (gh st.data []) G j0 (v + 1)
  item : (lview P.T).fullList[v]? = some x
  vecs : P.Vecs x st.data.dmem
  own : ownOf P.seg (P.T.key x) = true
  keyLt : P.T.key x < 2 ^ 32
  h2W : WordAt st.data.dmem (P.c.R + 648#64) 8 (HashTable.h2 (foldHash32 (itemKey P.T x))).toNat
  tab : ∀ (ctrl : BitVec 64) (m : Nat), WordAt st.data.dmem (P.c.ma + BitVec.ofNat 64 696) 8 ctrl.toNat →
    WordAt st.data.dmem (P.c.ma + BitVec.ofNat 64 704) 8 m → st.data.regs.get64 .rax = ctrl ∧
      st.data.regs.get64 .rcx = BitVec.ofNat 64 m ∧
      st.data.regs.get64 .rsi = BitVec.ofNat 64 (foldHash32 (itemKey P.T x) &&& m)
  rdx : st.data.regs.get64 .rdx = 0#64
  rbp : st.data.regs.get64 .rbp = BitVec.ofNat 64 (foldHash32 (itemKey P.T x))
  r14 : st.data.regs.get64 .r14 = BitVec.ofNat 64 (itemKey P.T x).toNat
  mm0 : ∃ a, Vec2 (st.data.zmms.get512 .mm0) a a ∧ H2W a (itemKey P.T x).toNat

/-- **At `2968`**: item `v`'s links moved, its `Vec` not freed yet. -/
structure Moved [ObPin] (d0 : DataMem) (v G j0 x : Nat) (st : MachineState) : Prop where
  at' : P.At d0 2968 v (v + 1) (v + 1) st
  scan : LScan P.T P.ctrl (gh st.data []) G j0 (v + 1)
  item : (lview P.T).fullList[v]? = some x
  vecs : P.Vecs x st.data.dmem

end LoopP

end

public section

theorem wItem_skip : ItemW wItem.S1 ∧ ItemW wItem.S2 := by decide +kernel

theorem wItem_own : ItemO wItem.S3 := by decide +kernel

theorem wFreeV_leaf : LeafQ wFreeV.S0 [] ∧ LeafC wFreeV.S1 [(.rdi, .load 0 304 8)] := by decide +kernel

theorem wFreedV_leaf : LeafQ wFreedV.S0 [] := by decide +kernel

section

variable [Host] {E : Env}

omit [Host] in
/-- The low half of a small word. -/
theorem low32 {a : Nat} : low .W32 (BitVec.ofNat 64 a) = BitVec.ofNat 32 a := by
  apply BitVec.eq_of_toNat_eq
  show ((BitVec.ofNat 64 a).setWidth 32).toNat = _
  rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  show a % 2 ^ 64 % 2 ^ 32 = a % 2 ^ 32
  omega

/-- `gtS`, `ltS` on two `u32`s. -/
theorem eval_gtS {o a k : Nat} (ha : (Sym.load 0 o 4).eval E = BitVec.ofNat 64 a)
    (hk : (Sym.load 16 0 4).eval E = BitVec.ofNat 64 k) (la : a < 2 ^ 32) (lk : k < 2 ^ 32) :
    (gtS o).eval E = decide (k < a) := by
  show (!CmpOp.apply .ult .W32 ((Sym.load 0 o 4).eval E) ((Sym.load 16 0 4).eval E) &&
    !CmpOp.apply .eq .W32 ((Sym.load 0 o 4).eval E) ((Sym.load 16 0 4).eval E)) = _
  rw [ha, hk, ult32 low32 low32 la lk, eq32_apply la lk, Bool.eq_iff_iff]
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq]
  omega

theorem eval_ltS {o b k : Nat} (hb : (Sym.load 0 o 4).eval E = BitVec.ofNat 64 b)
    (hk : (Sym.load 16 0 4).eval E = BitVec.ofNat 64 k) (lb : b < 2 ^ 32) (lk : k < 2 ^ 32) :
    (ltS o).eval E = decide (k < b) := by
  show CmpOp.apply .ult .W32 ((Sym.load 16 0 4).eval E) ((Sym.load 0 o 4).eval E) = _
  rw [hb, hk, ult32 low32 low32 lk lb]

/-- The key's `h2`, as the code computes it. -/
theorem eval_h2 {s : Sym} {x : Nat} (hs : s.eval E = BitVec.ofNat 64 x) (hx : x < 2 ^ 32) :
    ((Sym.bin .shr .W64 (.bin .mul .W64 foldK s) (.lit 57)).eval E).toNat =
      (ProverAsm.Model.Segments.h2 (ProverAsm.Model.Segments.foldHash x)).toNat := by
  rw [ProverX64V3Clmul.Pool.Fixups.h2_eq hx]
  show (BinOp.apply .shr .W64 ((Sym.bin .mul .W64 foldK s).eval E) (BitVec.ofNat 64 57)).toNat = _
  rw [eval_mulK E hs hx]
  simp only [BinOp.apply, low_W64, ext_W64]
  rw [show shiftCount .W64 (BitVec.ofNat 64 57) = 57 from rfl, ProverX64V3Clmul.Pool.Fixups.toNat_ushiftRight',
    BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow, Nat.mod_mod]

end

variable [Host] {P : LoopP} {i u v k G j0 x : Nat} {st st' : MachineState} {d0 d d' : DataMem}
  {R : MachineState → Prop}

omit [Host] in
/-- An item is a full bucket. -/
theorem item_full {T : RawTable (List Nat)} (h : (lview T).fullList[v]? = some x) :
    x ≤ T.mask ∧ (T.ctrl x).toNat < 0x80 := of_mem_fullList (List.mem_of_getElem? h)

omit [Host] in
/-- One more item. -/
theorem take_item {T : RawTable (List Nat)} (h : (lview T).fullList[v]? = some x) :
    (lview T).fullList.take (v + 1) = (lview T).fullList.take v ++ [x] := by
  rw [List.take_add_one, h]
  rfl

/-- **Memory's links after an item of the segment's own.** -/
theorem LoopP.links_own (hP : P.Ok d0) (hx : (lview P.T).fullList[v]? = some x) (ho : ownOf P.seg (P.T.key x) = true) :
    P.links (v + 1) = fun c ↦ if c = P.T.key x then P.links v c ++ P.T.val x else P.links v c := by
  unfold LoopP.links
  rw [take_item hx, linksTo_concat (hP.tab.fresh hx)]
  funext c
  simp only [ho, true_and]

/-- **And after one that is not.** -/
theorem LoopP.links_skip (hP : P.Ok d0) (hx : (lview P.T).fullList[v]? = some x)
    (ho : ownOf P.seg (P.T.key x) = false) : P.links (v + 1) = P.links v := by
  unfold LoopP.links
  rw [take_item hx, linksTo_concat (hP.tab.fresh hx)]
  funext c
  rw [ho]
  exact ite_eq_right fun h ↦ absurd h.1 (by decide)

/-- **The item's block is live** while its `Vec` is not freed. -/
theorem LoopP.St.item_blk [ObPin] {bl : List Region} {σ : RtState} {tb : Option GPowHdr} {mo : Mem GPow}
    (h : P.St i bl σ tb (P.left v) mo st) (hx : (lview P.T).fullList[v]? = some x) (hc : (P.lvh x).cap ≠ 0) :
    ((P.lvh x).ptr, 4 * (P.lvh x).cap.toNat) ∈ P.left v ∧
      ((P.lvh x).ptr, 4 * (P.lvh x).cap.toNat) ∈ σ.live := by
  have h1 : ((P.lvh x).ptr, 4 * (P.lvh x).cap.toNat) ∈ P.left v := by
    refine List.mem_append_right _ ?_
    rw [leftBlocks_succ hx]
    refine List.mem_append_left _ ?_
    simp only [VecHdr.block, hc, ↓reduceIte, List.mem_singleton]
  exact ⟨h1, h.env.base.sofar.live_of_lv (List.mem_append_right _ (List.mem_append_right _ h1))⟩

/-- **The item** (`2848`): the probe next if its key is the segment's own (`kP`), else its `Vec`'s free (`kM`). -/
theorem LoopP.Item.step [ObPin] (hp : PlacedBut 3626 code P.c.k) (hL : Layout P.c) (hK : KitImage P.c) (hP : P.Ok d0)
    (h : P.Item d0 v G j0 x st) (kP : ∀ st', P.Probe d0 v G j0 x st' → Eventually (step1 Host.exe) R st')
    (kM : ∀ st', P.Moved d0 v G j0 x st' → Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  obtain ⟨bl, σ, tb, hS, hsame, hW, h88⟩ := id h.at'
  obtain ⟨it, mctrl, m, hm64, F⟩ := hS.facts hL
  have hsc := h.scan
  have hj : P.j < P.gs.length := (List.getElem?_eq_some_iff.mp hS.outs.gj').1
  obtain ⟨hx1, hx2⟩ := item_full h.item
  obtain ⟨hw, hkey, hvec⟩ := (hS.move hP hsame).bucket_win hL hP.tab hS.outs.blocks.1 hj hP.mask hx1 hx2
  obtain ⟨hA, K⟩ := at_lk1 hL hm64 F [(46, linkBucket P.ctrl x), (73, st.data.regs.get64 .rax)] (C := cItem) rfl
    (by lkregs) (fun p hp ↦ absurd hp List.not_mem_nil) (fun E hE ↦ by
      show E.vars 73 = _
      rw [hE]
      exact (lkG_e (by decide)).trans h.rax) hw.win.ok (fun _ ↦ hw) (fun q hq ↦ absurd hq List.not_mem_nil)
  set g := lkG P.c it st.data.dmem (slot P.ob P.j) mctrl m
    (gh st.data [(46, linkBucket P.ctrl x), (73, st.data.regs.get64 .rax)])
  have g46 : g 46 = linkBucket P.ctrl x := lkG_e (by decide)
  have g70 : g 70 = st.data.regs.get64 .r12 := lkG_e (by decide)
  have g71 : g 71 = st.data.regs.get64 .rbx := lkG_e (by decide)
  have g72 : g 72 = st.data.regs.get64 .r15 := lkG_e (by decide)
  have g90 : g 90 = mctrl := lkG_90
  have g91 : g 91 = BitVec.ofNat 64 m := lkG_91
  set E := cItem.envAt P.c.k g st.data with hE
  have hb16 : E.base 16 = linkBucket P.ctrl x := (K.base (r := 16) (n := 32) rfl).trans g46
  -- the bucket's words
  have wc : WordAt st.data.dmem (linkBucket P.ctrl x + BitVec.ofNat 64 8) 8 (P.lvh x).cap.toNat := hvec.1
  have wp : WordAt st.data.dmem (linkBucket P.ctrl x + BitVec.ofNat 64 16) 8 (P.lvh x).ptr.toNat := by
    have := hvec.2.1
    rwa [BitVec.add_assoc] at this
  have wl : WordAt st.data.dmem (linkBucket P.ctrl x + BitVec.ofNat 64 24) 8 (P.T.val x).length := by
    have := hvec.2.2.1
    rwa [BitVec.add_assoc] at this
  have vc : (Sym.load 16 8 8).eval E = BitVec.ofNat 64 (P.lvh x).cap.toNat := load_of (env := E) hb16 wc
  have vp : (Sym.load 16 16 8).eval E = BitVec.ofNat 64 (P.lvh x).ptr.toNat := load_of (env := E) hb16 wp
  have vl : (Sym.load 16 24 8).eval E = BitVec.ofNat 64 (P.T.val x).length := load_of (env := E) hb16 wl
  have hk32 : P.T.key x < 2 ^ 32 := word4_lt hkey
  have vk : (Sym.load 16 0 4).eval E = BitVec.ofNat 64 (P.T.key x) := load_of (env := E) hb16 (by
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
    exact hkey)
  have c1 : (gtS 528).eval E = decide (P.T.key x < P.seg.own.1.1) :=
    eval_gtS (frame_loadK (o := 520) K.b0 hW.lo1) vk (word4_lt hW.lo1) hk32
  have c2 : (gtS 696).eval E = decide (P.T.key x < P.seg.own.2.1) :=
    eval_gtS (frame_loadK (o := 688) K.b0 hW.lo2) vk (word4_lt hW.lo2) hk32
  have c3 : (ltS 920).eval E = decide (P.T.key x < P.seg.own.1.2) :=
    eval_ltS (frame_loadK (o := 912) K.b0 hW.hi1) vk (word4_lt hW.hi1) hk32
  have c4 : (ltS 688).eval E = decide (P.T.key x < P.seg.own.2.2) :=
    eval_ltS (frame_loadK (o := 680) K.b0 hW.hi2) vk (word4_lt hW.hi2) hk32
  have hown : ownOf P.seg (P.T.key x) = true ↔
      (P.seg.own.1.1 ≤ P.T.key x ∧ P.T.key x < P.seg.own.1.2) ∨
        (P.seg.own.2.1 ≤ P.T.key x ∧ P.T.key x < P.seg.own.2.2) := by
    unfold ownOf inRange
    simp only [Bool.or_eq_true, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq]
  have h0 : E.regions[0]? = some (P.c.R - 8#64, 2456) := K.region rfl
  -- a word of the bucket in the frame
  have put : ∀ {S : SState} {st' : MachineState} {o : Nat} {y : Sym} {n : Nat}, Match E S st'.data → o + 8 + 8 ≤ 2456 →
      (∀ i < 8, findWrite 0 (o + 8 + i) S.mem = some (y, i)) → (y.eval E).toNat = n → n < 2 ^ 64 →
      WordAt st'.data.dmem (P.c.R + BitVec.ofNat 64 o) 8 n := fun {S st' o y n} hm ho hf hy hn ↦ by
    have h := word_of_write hm (o := o + 8) (n := 8) h0 ho hf hy hn
    rwa [frame_add] at h
  -- a leaf of the walk
  have leaf : ∀ {S : SState} {st' : MachineState} {i' : Nat}, Match E S st'.data → ItemW S →
      st'.pc = Host.addrOf (P.c.k + i') → P.At d0 i' v v (v + 1) st' ∧
        LScan P.T P.ctrl (gh st'.data []) G j0 (v + 1) ∧ P.Vecs x st'.data.dmem := fun {S st' i'} hm hS hpc ↦ by
    obtain ⟨hw, hrsp, h12, hbx, h15, hf⟩ := hS
    obtain ⟨hk, hs⟩ := K.frameWr hm hw
    have tn : ∀ {y : Sym} {n : Nat}, y.eval E = BitVec.ofNat 64 n → n < 2 ^ 64 → (y.eval E).toNat = n :=
      fun h1 h2 ↦ by rw [h1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h2]
    refine ⟨h.at'.wr hL hK ⟨hpc, K.rsp hm hrsp⟩ hm.df hk hs (WordAt.of_agree h88 fun u hu ↦ ?_), hsc.congr
        ((hm.regs _ _ h12).trans g70)
        ((hm.regs _ _ hbx).trans g71) ((hm.regs _ _ h15).trans g72), ?_, ?_, ?_⟩
    · have h1 := hm.mem 0 _ _ h0 (96 + u) (by omega)
      unfold memByte at h1
      rw [(hf u hu).1, BitVec.ofNat_add, ← BitVec.add_assoc, show (96 : Nat) = 88 + 8 from rfl, frame_add] at h1
      exact h1
    · exact put (o := 288) hm (by decide) (fun i hi ↦ (hf i hi).2.2.1) (tn vc (wordAt8_lt wc)) (wordAt8_lt wc)
    · exact put (o := 296) hm (by decide) (fun i hi ↦ (hf i hi).2.2.2) (tn vp (wordAt8_lt wp)) (wordAt8_lt wp)
    · exact put (o := 168) hm (by decide) (fun i hi ↦ (hf i hi).2.1) (tn vl (wordAt8_lt wl)) (wordAt8_lt wl)
  -- an item that is not the segment's own
  have skip : ∀ {S : SState} {st' : MachineState}, ItemW S → Match E S st'.data →
      st'.pc = Host.addrOf (P.c.k + 2968) → ¬ ownOf P.seg (P.T.key x) = true →
      Eventually (step1 Host.exe) R st' := fun {S st'} hS hm hpc ho ↦ by
    obtain ⟨⟨bl', σ', tb', h1, h2, h3, h4⟩, h5, h6⟩ := leaf hm hS hpc
    have e : P.mem (v + 1) = P.mem v := by
      unfold LoopP.mem
      rw [LoopP.links_skip hP h.item (Bool.eq_false_iff.mpr ho)]
    exact kM st' ⟨⟨bl', σ', tb', e ▸ h1, h2, h3, h4⟩, h5, h.item, h6⟩
  -- one that is
  have own : ∀ {S : SState} {st' : MachineState}, ItemO S → Match E S st'.data →
      st'.pc = Host.addrOf (P.c.k + 2882) → ownOf P.seg (P.T.key x) = true →
      Eventually (step1 Host.exe) R st' := fun {S st'} hS hm hpc ho ↦ by
    obtain ⟨hSw, hr, hv0, h656⟩ := hS
    obtain ⟨h1, h2, h3⟩ := leaf hm hSw hpc
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at hr
    obtain ⟨rax, rcx, rdx, rbp, rsi, r14⟩ := hr
    have ek : (itemKey P.T x).toNat = P.T.key x := by
      unfold itemKey
      rw [UInt32.toNat_ofNat', Nat.mod_eq_of_lt hk32]
    have eh : foldHash32 (itemKey P.T x) = ProverAsm.Model.Segments.foldHash (P.T.key x) := by
      show ProverAsm.Model.Segments.foldHash (itemKey P.T x).toNat = _
      rw [ek]
    have hkeep : ∀ q, InRange P.c.ma 768 q → st'.data.dmem.get? q = st.data.dmem.get? q := fun q hq ↦ by
      obtain ⟨hk, hs⟩ := K.frameWr hm hSw.1
      have hso := hS.env.base.sofar
      have hr : ((P.c.ma, 768) : Region) ∈ objRegions P.c := by simp [objRegions, WalkMem.memBytes]
      have hsf := hso.obj_safe hL hr hq
      exact hs q fun hw ↦ hsf.2 (scratchRet_of_scratch (hw.elim (inWords_scratch hso loopW_below)
        fun hw ↦ P.c.call_scratch (hso.ret_callStk hw)))
    have back : ∀ {o n : Nat}, WordAt st'.data.dmem (P.c.ma + BitVec.ofNat 64 o) 8 n → o + 8 ≤ 768 →
        WordAt st.data.dmem (P.c.ma + BitVec.ofNat 64 o) 8 n := fun hw ho ↦ WordAt.of_agree hw fun u hu ↦
      (hkeep _ (ProverX64V3Clmul.Hints.inRange_off (by omega))).symm
    refine kP st' ⟨h1, h2, h.item, h3, ho, hk32, ?_, fun ctrl m' w1 w2 ↦ ?_, (hm.regs _ _ rdx).trans rfl, ?_, ?_,
      ⟨_, Vec2.of_match hm hv0, ?_⟩⟩
    · refine put (o := 648) hm (by decide) h656 ((eval_h2 vk hk32).trans ?_)
        (Nat.lt_trans (UInt8.toNat_lt _) (by decide))
      rw [eh]
      rfl
    · obtain rfl : ctrl = mctrl := BitVec.eq_of_toNat_eq ((back w1 (by decide)).2.symm.trans F.ctrlW.2)
      obtain rfl : m' = m := (back w2 (by decide)).2.symm.trans F.maskW.2
      refine ⟨(hm.regs _ _ rax).trans g90, (hm.regs _ _ rcx).trans g91, (hm.regs _ _ rsi).trans ?_⟩
      show BinOp.apply .and .W64 ((foldS (.load 16 0 4)).eval E) (g 91) = _
      rw [eval_foldS vk hk32, g91, eh]
      simp only [BinOp.apply, low_W64, ext_W64]
      apply BitVec.eq_of_toNat_eq
      have hf : ProverAsm.Model.Segments.foldHash (P.T.key x) < 2 ^ 64 :=
        ProverAsm.Model.Segments.RawTable.foldHash_lt _
      rw [BitVec.toNat_and, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hf,
        Nat.mod_eq_of_lt hm64, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt Nat.and_le_left hf)]
    · exact (hm.regs _ _ rbp).trans ((eval_foldS vk hk32).trans (by rw [eh]))
    · exact (hm.regs _ _ r14).trans (vk.trans (by rw [ek]))
    · rw [ek]
      exact h2S_bytes vk hk32
  have nn : ∀ {b : SBool} {v : Bool}, (SBool.not b).eval E = v → b.eval E = !v := fun {b v} h ↦ by
    rw [← h]
    exact (Bool.not_not _).symm
  refine At2.walkB hp hA wItem ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩
    ⟨fun st' ⟨hm, hc, hpc⟩ ↦ ?_, fun st' ⟨hm, hc, hpc⟩ ↦ ?_, fun st' ⟨hm, hc, hpc⟩ ↦ ?_, fun st' ⟨hm, hc, hpc⟩ ↦ ?_,
      fun st' ⟨hm, hc, hpc⟩ ↦ ?_, fun st' ⟨hm, hc, hpc⟩ ↦ ?_, fun st' ⟨hm, hc, hpc⟩ ↦ ?_,
      fun st' ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  · -- a capacity of `usize::MAX`: no block is that large
    have h1 : CmpOp.apply .eq .W64 ((Sym.load 16 8 8).eval E) (BitVec.ofNat 64 18446744073709551615) = true := hc.1
    rw [vc, eq64 (wordAt8_lt wc) (by norm_num), decide_eq_true_eq] at h1
    have hne : (P.lvh x).cap ≠ 0 := fun e ↦ by
      rw [e] at h1
      exact absurd h1 (by decide)
    have h2 := (hS.env.base.sofar.apart.2.2 _ (hS.item_blk h.item hne).2).2.2.2.1
    dsimp only at h2
    omega
  · have e1 := of_decide_eq_true (c2.symm.trans hc.1)
    have e2 := of_decide_eq_true (c1.symm.trans hc.2.1)
    exact skip wItem_skip.1 hm hpc fun ho ↦ by
      have := hown.mp ho
      omega
  · have e1 : ¬ P.T.key x < P.seg.own.2.2 := of_decide_eq_false (c4.symm.trans (nn hc.1))
    have e2 := of_decide_eq_true (c1.symm.trans hc.2.2.1)
    exact skip wItem_skip.2 hm hpc fun ho ↦ by
      have := hown.mp ho
      omega
  · have e1 : P.T.key x < P.seg.own.2.2 := of_decide_eq_true (c4.symm.trans (nn hc.1))
    have e2 := of_decide_eq_false (c2.symm.trans hc.2.1)
    exact own wItem_own hm hpc (hown.mpr (.inr ⟨by omega, e1⟩))
  · have e1 := of_decide_eq_true (c3.symm.trans hc.1)
    have e2 := of_decide_eq_false (c1.symm.trans hc.2.1)
    exact own wItem_own hm hpc (hown.mpr (.inl ⟨by omega, e1⟩))
  · have e1 := of_decide_eq_true (c2.symm.trans hc.1)
    have e2 := of_decide_eq_false (c3.symm.trans hc.2.1)
    exact skip wItem_skip.1 hm hpc fun ho ↦ by
      have := hown.mp ho
      omega
  · have e1 : ¬ P.T.key x < P.seg.own.2.2 := of_decide_eq_false (c4.symm.trans (nn hc.1))
    have e2 := of_decide_eq_false (c3.symm.trans hc.2.2.1)
    exact skip wItem_skip.2 hm hpc fun ho ↦ by
      have := hown.mp ho
      omega
  · have e1 : P.T.key x < P.seg.own.2.2 := of_decide_eq_true (c4.symm.trans (nn hc.1))
    have e2 := of_decide_eq_false (c2.symm.trans hc.2.1)
    exact own wItem_own hm hpc (hown.mpr (.inr ⟨by omega, e1⟩))

/-- **The item's `Vec` freed** (`2968` to `2822`): the head, one more item done. -/
theorem LoopP.Moved.step [ObPin] (hp : PlacedBut 3626 code P.c.k) (hL : Layout P.c) (hK : KitImage P.c)
    (hfree : FreeSpec P.c.rt (P.c.S + walkFrame)) (hP : P.Ok d0) (h : P.Moved d0 v G j0 x st)
    (kH : ∀ st', P.Head d0 (v + 1) G j0 st' → Eventually (step1 Host.exe) R st') : Eventually
        (step1 Host.exe) R st := by
  obtain ⟨bl, σ, tb, hS, hsame, hW, h88⟩ := id h.at'
  obtain ⟨it, mctrl, m, hm64, F⟩ := hS.facts hL
  have hsc := h.scan
  have hlc := wordAt8_lt h.vecs.cap
  obtain ⟨hA, K⟩ := at_lk0 hL hm64 F [] (C := iterT 2968) (ret := 2974) rfl (by lkregs)
  set g := lkG P.c it st.data.dmem (slot P.ob P.j) mctrl m (gh st.data [])
  have g70 : g 70 = st.data.regs.get64 .r12 := lkG_e (by decide)
  have g71 : g 71 = st.data.regs.get64 .rbx := lkG_e (by decide)
  have g72 : g 72 = st.data.regs.get64 .r15 := lkG_e (by decide)
  set E := (iterT 2968).envAt P.c.k g st.data with hE
  have vc : (Sym.load 0 296 8).eval E = BitVec.ofNat 64 (P.lvh x).cap.toNat := frame_load (o := 288) K.b0 h.vecs.cap
  refine At2.walkB hp hA wFreeV ⟨trivial, rfl, trivial⟩ ⟨fun st' ⟨hm, hc, hpc⟩ ↦ ?_, fun st1 ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  · -- no block
    have h1 : CmpOp.apply .eq .W64 ((Sym.load 0 296 8).eval E) (BitVec.ofNat 64 0) = true := hc.1
    rw [vc, eq64 hlc (by norm_num), decide_eq_true_eq] at h1
    have hl : P.left v = P.left (v + 1) := by
      unfold LoopP.left
      rw [leftBlocks_succ h.item]
      have : (P.lvh x).cap = 0 := BitVec.eq_of_toNat_eq h1
      simp only [VecHdr.block, this, ↓reduceIte, List.nil_append]
    obtain ⟨hmem, hrsp, h12, hbx, h15, -⟩ := wFreeV_leaf.1
    have hd : st'.data.dmem = st.data.dmem := hm.dmem_eq_ro K.wf hmem
    obtain ⟨bl', σ', tb', h1', h2, h3, h4⟩ := h.at'.wr hL hK (i' := 2822) (k' := v + 1) ⟨hpc, K.rsp hm hrsp⟩ hm.df
      (fun _ hq ↦ by rw [hd]; exact hq) (fun _ _ ↦ by rw [hd]) (by rw [hd]; exact h88)
    rw [hl] at h1' h2
    exact kH st' ⟨⟨bl', σ', tb', h1', h2, h3, h4⟩, hsc.congr ((hm.regs _ _ h12).trans g70)
      ((hm.regs _ _ hbx).trans g71) ((hm.regs _ _ h15).trans g72)⟩
  · -- `free`
    have h1 : CmpOp.apply .eq .W64 ((Sym.load 0 296 8).eval E) (BitVec.ofNat 64 0) = false := hc.1
    rw [vc, eq64 hlc (by norm_num), decide_eq_false_iff_not] at h1
    have hne : (P.lvh x).cap ≠ 0 := fun e ↦ h1 (by rw [e]; rfl)
    have hl : P.left v = [tblk P.ctrl P.T.mask] ++
        ((P.lvh x).ptr, 4 * (P.lvh x).cap.toNat) :: leftBlocks P.T P.lvh (v + 1) := by
      rw [P.left_eq hP.mask, leftBlocks_succ h.item]
      simp only [VecHdr.block, hne, ↓reduceIte, List.cons_append, List.nil_append]
    obtain ⟨hmem, hrsp, h12, hbx, h15, hr⟩ := wFreeV_leaf.2
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at hr
    obtain ⟨hk, hs⟩ := K.retWrite hm hmem
    obtain ⟨h2, hfr1, hlv1⟩ := hS.atCall hL hK hk hs
    rw [hl] at h2
    refine h2.free hL hK hfree rfl (hm.df.trans hS.env.base.df) (K.rspCall hm hrsp)
      ((hm.regs .rdi _ hr).trans ((frame_load (o := 296) K.b0 h.vecs.ptr).trans
        (ProverX64V3Clmul.Trace.ofNat_toNat' _))) hpc.1 hpc.2 fun σ' st2 h3 hfr2 hlv2 hsv ↦ ?_
    have el : [tblk P.ctrl P.T.mask] ++ leftBlocks P.T P.lvh (v + 1) = P.left (v + 1) := (P.left_eq hP.mask
        (v + 1)).symm
    rw [el] at h3 hlv2
    have fa : ∀ {o k : Nat}, o + k ≤ 2448 → AgreeAt st.data.dmem st2.data.dmem (P.c.R + BitVec.ofNat 64 o) k :=
      fun ho u hu ↦ by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add]
        exact (hfr2 _ (by omega)).trans (hfr1 _ (by omega))
    have hsub : ∀ r ∈ P.left (v + 1), r ∈ P.left v := fun r hr ↦ by
      rw [hl]
      rw [← el] at hr
      exact (List.mem_append.mp hr).elim (List.mem_append_left _) fun h ↦
        List.mem_append_right _ (List.mem_cons_of_mem _ h)
    have h4 : P.At d0 2974 (v + 1) (v + 1) (v + 1) st2 := ⟨bl, σ', tb, h3, fun q ⟨r, hr, hq⟩ ↦
      (hlv2 q ⟨r, hr, hq⟩).trans ((hlv1 r (List.mem_append_right _ (List.mem_append_right _ (hsub r hr))) q hq).trans
        (hsame q ⟨r, hsub r hr, hq⟩)), hW.agree fun ho _ ↦ fa ho, WordAt.of_agree h88 (fa (o := 88) (by decide))⟩
    have e12 : st2.data.regs.get64 .r12 = st.data.regs.get64 .r12 := (hsv .r12 rfl).trans ((hm.regs _ _ h12).trans g70)
    have ebx : st2.data.regs.get64 .rbx = st.data.regs.get64 .rbx := (hsv .rbx rfl).trans ((hm.regs _ _ hbx).trans g71)
    have e15 : st2.data.regs.get64 .r15 = st.data.regs.get64 .r15 := (hsv .r15 rfl).trans ((hm.regs _ _ h15).trans g72)
    obtain ⟨it2, mctrl2, m2, hm2, F2⟩ := h3.facts hL
    obtain ⟨hA2, K2⟩ := at_lk0 hL hm2 F2 [] (C := iterT 2974) (ret := 3022) rfl (by lkregs)
    set g2 := lkG P.c it2 st2.data.dmem (slot P.ob P.j) mctrl2 m2 (gh st2.data [])
    have f70 : g2 70 = st2.data.regs.get64 .r12 := lkG_e (by decide)
    have f71 : g2 71 = st2.data.regs.get64 .rbx := lkG_e (by decide)
    have f72 : g2 72 = st2.data.regs.get64 .r15 := lkG_e (by decide)
    refine At2.walkB hp hA2 wFreedV ⟨trivial, trivial⟩ ⟨fun st3 ⟨hm3, _, hpc3⟩ ↦ ?_, trivial⟩
    obtain ⟨hmem3, hrsp3, h12', hbx', h15', -⟩ := wFreedV_leaf
    have hd : st3.data.dmem = st2.data.dmem := hm3.dmem_eq_ro K2.wf hmem3
    obtain ⟨-, -, -, -, -, -, h88'⟩ := id h4
    exact kH st3 ⟨h4.wr hL hK ⟨hpc3, K2.rsp hm3 hrsp3⟩ hm3.df (fun _ hq ↦ by rw [hd]; exact hq)
      (fun _ _ ↦ by rw [hd]) (by rw [hd]; exact h88'),
      hsc.congr (((hm3.regs _ _ h12').trans f70).trans e12)
        (((hm3.regs _ _ hbx').trans f71).trans ebx)
        (((hm3.regs _ _ h15').trans f72).trans e15)⟩

end

end ProverX64V3Clmul.Execute.SegRun.Top.Merge

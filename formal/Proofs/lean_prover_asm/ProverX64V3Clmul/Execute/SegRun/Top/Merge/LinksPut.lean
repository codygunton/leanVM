module

public import ProverX64V3Clmul.Execute.SegRun.Top.Fences
public import ProverX64V3Clmul.Execute.Links.Insert
public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.LinksSlot
public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.LinksWalkS

/-!
# `merge`'s links in `segments::run` (x86-64): the insert's writes

`or_default()` on a key that memory's links do not hold (`2928` to `2949`): the slot's control byte and its mirror, the
bucket with the key and an empty `Vec`, `growth_left` and `items`.

- `LX.InsW.wrote`: a leaf's writes are an insert's (`Links.Wrote`), for either template of `2928`;
- `LX.InsW.step`: the key's bucket, its `Vec` empty (`LX.Hit`).
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Merge

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime

open ProverAsm.Statement.TranscriptTier

open ProverAsm.Runtime.HashTable (foldHash32)

open ProverAsm.Runtime.HashTable.RawTable (mirrorPos)

open ProverX64V3Clmul.Execute.SegmentsRun

open ProverX64V3Clmul.Execute.Links

open ProverX64V3Clmul.Execute.SegWalk.Arith.Back.Get (load_of)

public section

section

variable [Host] {E : Env}

/-- The old byte's low bit: `1` for `EMPTY`, `0` for `DELETED`. -/
theorem eval_lowBitL {b : UInt8} (h : E.vars 83 = BitVec.ofNat 64 b.toNat)
    (hb : b = HashTable.ctrlEmpty ∨ b = HashTable.ctrlDeleted) :
    lowBitL.eval E = BitVec.ofNat 64 (if b = HashTable.ctrlEmpty then 1 else 0) := by
  simp only [lowBitL, Sym.eval, h]
  rcases hb with rfl | rfl <;> decide

omit [Host] in
/-- A word less a small one. -/
theorem sub_toNat {x y : Nat} (hx : x < 2 ^ 64) (h : y ≤ x) :
    (BinOp.apply .sub .W64 (BitVec.ofNat 64 x) (BitVec.ofNat 64 y)).toNat = x - y := by
  rw [sub_apply64, BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

end

variable [Host] {X : LX} {s : LG} {I : Nat} {st st' : MachineState} {R : MachineState → Prop}

/-- **A leaf's writes are an insert's**: the bucket at region `rb`, the mirror at `rm`. -/
theorem LX.InsW.wrote (hL : Layout X.c) (hX : X.S) {l : List Nat} {vp : BitVec 64} {cap : Nat} (hW : X.W l vp cap)
    (h : X.InsW s I st) {C : Cut2} {rs : List (Nat × Nat)} {g : Nat → BitVec 64} (K : Cur X.c C rs X.o g st.data)
    (g80 : g 80 = BitVec.ofNat 64 X.key.toNat) (g83 : g 83 = BitVec.ofNat 64 (s.g.ctrl I).toNat) {S : SState}
    {rb rm : Nat} (hS : PutLeaf S rb rm) (hm : Match (C.envAt X.c.k g st.data) S st'.data)
    (r16 : (C.envAt X.c.k g st.data).regions[16]? = some (s.ctrl + BitVec.ofNat 64 I, 1))
    (rM : (C.envAt X.c.k g st.data).regions[rm]? = some (s.ctrl + BitVec.ofNat 64 (mirrorPos s.g.mask I), 1))
    (rB : (C.envAt X.c.k g st.data).regions[rb]? = some (linkBucket s.ctrl I, 32)) :
    Wrote (linkL X.c) s.ctrl s.g X.key I st.data.dmem st'.data.dmem := by
  obtain ⟨-, hlim, hgr, hit, hk, hv0, hv1, hv2, hc, hcm⟩ := hS
  set E := C.envAt X.c.k g st.data with hE
  have hI := h.ins.inn
  obtain ⟨hle, hnf, -⟩ := hI.lh.tab.rep.findInsertSlot_spec h.slot
  have r3 : E.regions[3]? = some (X.c.ma, 768) := K.region rfl
  have hG := hI.growthW
  have hIt : WordAt st.data.dmem (X.c.ma + BitVec.ofNat 64 720) 8 s.g.items := by
    have := hI.lh.tab.tab.items
    rwa [LCtx.hdr, BitVec.add_assoc] at this
  have hroom := h.ins.room
  have hItl : s.g.items + 1 < 2 ^ 64 := by
    have h1 := HashTable.RawTable.count_none_le hI.lh.tab.rep
    have h2 := HashTable.RawTable.capOf_lt s.g.mask
    have h3 := (hI.lh.blk (LH.mem_tblk (ctrl := s.ctrl) (lvh := s.lvh) h.ins.mask_ne)).2.1
    simp only [tblk, NoWrap] at h3
    omega
  -- the control byte written
  have hby : Sym.byteOf ((Sym.un .trunc .W8 (.load 0 656 8)).eval E) 0 = HashTable.h2 (foldHash32 X.key) := by
    have hw : (Sym.load 0 656 8).eval E = BitVec.ofNat 64 (HashTable.h2 (foldHash32 X.key)).toNat :=
      frame_load (o := 648) K.b0 (hI.word hL hX (u := 648) hW.h2W (by decide))
    have hlt := UInt8.toNat_lt (HashTable.h2 (foldHash32 X.key))
    show Sym.byteOf (UnOp.apply .trunc .W8 ((Sym.load 0 656 8).eval E)) 0 = _
    rw [hw, byteOf_trunc8, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans hlt (by decide)),
      Nat.mod_eq_of_lt hlt, UInt8.ofNat_toNat]
  have byte : ∀ {r : Nat} {b : BitVec 64}, E.regions[r]? = some (b, 1) →
      findWrite r 0 S.mem = some (.un .trunc .W8 (.load 0 656 8), 0) →
      st'.data.dmem.get? b = some (HashTable.h2 (foldHash32 X.key)) := fun {r b} hb hw ↦ by
    have h1 := hm.mem r b 1 hb 0 (by decide)
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, memByte, hw] at h1
    rw [h1]
    exact congrArg some hby
  refine ⟨hm.kept_ro K.wf, fun p h1 h2 h3 h4 ↦ hm.sameOutside_within K.wf hlim p ?_, byte r16 hc, byte rM hcm, ?_, ?_,
    ?_, ?_, ?_, ?_, by simp⟩
  · rintro ⟨q, hq, b, sz, hb, l1, l2⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    have one : ∀ {a : BitVec 64}, b = a → b.toNat + 0 ≤ p.toNat → p.toNat < b.toNat + 1 → p = a := fun e l1 l2 ↦ by
      subst e
      exact BitVec.eq_of_toNat_eq (by omega)
    rcases hq with rfl | rfl | rfl | rfl
    · obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj (hb.symm.trans r3))
      refine h1 ?_
      rw [LCtx.hdr, BitVec.add_assoc]
      exact inRange_add (o := 712) (n := 16) l1 l2
    · obtain ⟨e, -⟩ := Prod.mk.inj (Option.some.inj (hb.symm.trans r16))
      exact h3 (one e l1 l2)
    · obtain ⟨e, -⟩ := Prod.mk.inj (Option.some.inj (hb.symm.trans rM))
      exact h4 (one e l1 l2)
    · obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj (hb.symm.trans rB))
      refine h2 ?_
      have := inRange_add (o := 0) (n := 32) l1 l2
      rwa [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at this
  · -- `growth_left`
    rw [LCtx.hdr, BitVec.add_assoc]
    have hw : (Sym.load 3 712 8).eval E = BitVec.ofNat 64 s.g.growth := load_of (env := E) K.b3 hG
    have hb := eval_lowBitL (E := E) g83 ((hI.lh.tab.rep.shape.ctrlOk I hle).imp_right (·.resolve_right hnf))
    refine word_of_write hm (o := 712) (n := 8) r3 (by decide) hgr ?_ ?_
    · show (BinOp.apply .sub .W64 ((Sym.load 3 712 8).eval E) (lowBitL.eval E)).toNat = _
      rw [hw, hb, sub_toNat (wordAt8_lt hG) (by split <;> omega)]
      split <;> omega
    · have := wordAt8_lt hG
      split <;> omega
  · -- `items`
    rw [LCtx.hdr, BitVec.add_assoc]
    have hw : (Sym.load 3 720 8).eval E = BitVec.ofNat 64 s.g.items := load_of (env := E) K.b3 hIt
    have hs : (Sym.load 15 8 8).eval E = BitVec.ofNat 64 18446744073709551615 :=
      load_of (env := E) K.b15 (hI.stepW hL hX)
    refine word_of_write hm (o := 720) (n := 8) r3 (by decide) hit ?_ (by omega)
    show (BinOp.apply .sub .W64 ((Sym.load 3 720 8).eval E) ((Sym.load 15 8 8).eval E)).toNat = _
    rw [hw, hs, sub_apply64, BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega
  · -- the key
    have hw := word_of_write hm (o := 0) (n := 4) rB (by decide) hk (x := X.key.toNat) (by
      show (UnOp.apply .trunc .W32 (g 80)).toNat = _
      have := UInt32.toNat_lt X.key
      rw [trunc32_toNat, g80, BitVec.toNat_ofNat]
      omega) (UInt32.toNat_lt X.key)
    rwa [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at hw
  · -- the empty `Vec`: its capacity, pointer and length
    exact word_of_write hm (o := 8) (n := 8) rB (by decide) hv0 rfl (by decide)
  · rw [BitVec.add_assoc]
    exact word_of_write hm (o := 16) (n := 8) rB (by decide) hv1 rfl (by decide)
  · rw [BitVec.add_assoc]
    exact word_of_write hm (o := 24) (n := 8) rB (by decide) hv2 rfl (by decide)

omit [Host] in
/-- The slot's bucket's end, as the code's two forms compute it. -/
theorem eval_slotEnd [Host] {E : Env} {I : Nat} (h : E.vars 79 = BitVec.ofNat 64 I) :
    slotEnd.eval E = linkBucket (E.vars 90) I + BitVec.ofInt 64 32 ∧
    (Sym.bin .add .W64 mlCtrl (.un .neg .W64 (.bin .shl .W64 (.var 79) (.lit 5)))).eval E =
      linkBucket (E.vars 90) I + BitVec.ofInt 64 32 := by
  have h1 : slotEnd.eval E = linkBucket (E.vars 90) I + BitVec.ofInt 64 32 := eval_bktL (s := .var 79) h
  refine ⟨h1, Eq.trans ?_ h1⟩
  have key : ∀ a y : BitVec 64, BinOp.apply .add .W64 a
      (UnOp.apply .neg .W64 y) = BinOp.apply .sub .W64 a y := fun a y ↦ by
    rw [ProverX64V3Clmul.Trace.add_apply, sub_apply64]
    simp only [UnOp.apply, low_W64, ext_W64]
    exact (BitVec.sub_eq_add_neg _ _).symm
  exact key _ _

/-- **The insert's writes** (`2928`): the key's bucket, its `Vec` empty; the map stays the same as links. -/
theorem LX.InsW.step (hp : PlacedBut 3626 code X.c.k) (hL : Layout X.c) (hX : X.S) {l : List Nat} {vp : BitVec 64} {cap : Nat}
    (hW : X.W l vp cap) (h : X.InsW s I st) {f : Nat → List Nat} (hf : X.MapOk f s.mp)
    (kH : ∀ s' st', X.Hit s' I st' → X.MapOk f s'.mp → R st') : Eventually (step1 Host.exe) R st := by
  have hI := h.ins.inn
  obtain ⟨hle, hnf, -⟩ := hI.lh.tab.rep.findInsertSlot_spec h.slot
  have h0 := h.ins.mask_ne
  obtain ⟨m1, m2⟩ := mirror_le s.g I
  have hax := h.ins.rax
  have hcx := h.ins.rcx
  have wI := hI.byte hL hX h0 (x := I) (by omega)
  have wM := hI.byte hL hX h0 (x := mirrorPos s.g.mask I) (by omega)
  have wB := hI.bkt hL hX h0 hle
  set l0 : List (Nat × BitVec 64) := [(46, s.ctrl + BitVec.ofNat 64 I),
    (47, s.ctrl + BitVec.ofNat 64 (mirrorPos s.g.mask I)), (48, linkBucket s.ctrl I),
    (78, st.data.regs.get64 .rbp), (79, st.data.regs.get64 .rdx), (83, st.data.regs.get64 .rsi)] with hl0
  set g := lkG X.c X.it st.data.dmem X.o s.ctrl s.g.mask (gh st.data l0) with hg
  have g46 : g 46 = s.ctrl + BitVec.ofNat 64 I := lkG_e (by decide)
  have g47 : g 47 = s.ctrl + BitVec.ofNat 64 (mirrorPos s.g.mask I) := lkG_e (by decide)
  have g48 : g 48 = linkBucket s.ctrl I := lkG_e (by decide)
  have g79 : g 79 = BitVec.ofNat 64 I := (lkG_e (by decide)).trans h.rdx
  have g80 : g 80 = BitVec.ofNat 64 X.key.toNat := (lkG_e (by decide)).trans h.ins.r14
  have g83 : g 83 = BitVec.ofNat 64 (s.g.ctrl I).toNat := (lkG_e (by decide)).trans h.rsi
  have g90 : g 90 = s.ctrl := lkG_90
  have g91 : g 91 = BitVec.ofNat 64 s.g.mask := lkG_91
  have hbg : BaseG X.c X.it g := baseG_baseGhosts X.c X.it _
  -- the addresses the templates name
  have aI : ∀ E : Env, E.vars = g → (Sym.bin .add .W64 mlCtrl (.var 79)).eval E =
      s.ctrl + BitVec.ofNat 64 I + BitVec.ofInt 64 0 := fun E hE ↦ by
    show BinOp.apply .add .W64 (E.vars 90) (E.vars 79) = _
    rw [hE, g79, g90, ProverX64V3Clmul.Trace.add_apply]
    exact (BitVec.add_zero _).symm
  have aM : ∀ E : Env, E.vars = g → (Sym.bin .add .W64 mlCtrl mirror).eval E =
      s.ctrl + BitVec.ofNat 64 (mirrorPos s.g.mask I) + BitVec.ofInt 64 (-16) := fun E hE ↦ by
    show BinOp.apply .add .W64 (E.vars 90) (BinOp.apply .and .W64 (BinOp.apply .add .W64 (E.vars 79)
      (BitVec.ofNat 64 18446744073709551600)) (E.vars 91)) = _
    rw [hE, g79, g90, g91]
    simp only [BinOp.apply, low_W64, ext_W64]
    rw [mirror_eval hI.lh.tab.rep.shape hI.mask_lt I, BitVec.add_assoc]
    obtain ⟨q, hq⟩ : ∃ q, mirrorPos s.g.mask I = q + 16 := ⟨mirrorPos s.g.mask I - 16, by omega⟩
    rw [hq, Nat.add_sub_cancel, BitVec.ofNat_add, BitVec.add_assoc (BitVec.ofNat 64 q),
      show BitVec.ofNat 64 16 + BitVec.ofInt 64 (-16) = 0#64 by decide, BitVec.add_zero]
  have aB := fun (E : Env) (hE : E.vars = g) ↦ eval_slotEnd (E := E) (I := I) (by rw [hE]; exact g79)
  have hregs : ∀ p ∈ ((.rdx, .var 79) :: (.rsi, .var 83) :: insRegs : List (Reg64 × Sym)), ∃ k, p.2 = .var k ∧
      g k = st.data.regs.get64 p.1 := by lkregs
  -- a leaf's end, for either template
  have fin : ∀ {C : Cut2} {rs : List (Nat × Nat)} {S : SState} {rb rm : Nat} {st' : MachineState},
      Cur X.c C rs X.o g st.data → PutLeaf S rb rm → Match (C.envAt X.c.k g st.data) S st'.data →
      (C.envAt X.c.k g st.data).regions[16]? = some (s.ctrl + BitVec.ofNat 64 I, 1) →
      (C.envAt X.c.k g st.data).regions[rm]? = some (s.ctrl + BitVec.ofNat 64 (mirrorPos s.g.mask I), 1) →
      (C.envAt X.c.k g st.data).regions[rb]? = some (linkBucket s.ctrl I, 32) →
      st'.pc = Host.addrOf (X.c.k + 2949) → R st' := fun {C rs S rb rm st'} K hS hm r16 rM rB hpc ↦ by
    have hw := h.wrote hL hX hW K g80 g83 hS hm r16 rM rB
    obtain ⟨hs, H⟩ := hw.held hI.lh hX.geo h.ins.none h.ins.room h.slot
    obtain ⟨⟨hrsp, h12, hbx, h15, hr⟩, -⟩ := hS
    have hc2 : (HashTable.h2 (foldHash32 X.key)).toNat < 0x80 := HashTable.RawTable.h2_lt (foldHash32_lt _)
    refine kH ⟨s.σ, s.ctrl, s.g.setSlot I X.key [] (HashTable.h2 (foldHash32 X.key)),
      fun k' ↦ if k' = X.key then some [] else s.mp k', fun j ↦ if j = I then ⟨0, 4⟩ else s.lvh j⟩ st'
      ⟨⟨hpc, K.rsp hm hrsp⟩, hI.next hX hs H (fun e ↦ absurd e h0) (hm.df.trans hI.df)
        ((hm.regs _ _ h12).trans (show g 70 = _ from lkG_e (by decide))) ((hm.regs _ _ hbx).trans
            (show g 71 = _ from lkG_e (by decide)))
        ((hm.regs _ _ h15).trans (show g 72 = _ from lkG_e (by decide))), hle, ?_, ?_, ?_⟩ ⟨?_, fun k l hk hl ↦ ?_⟩
    · show ((s.g.setSlot I X.key [] (HashTable.h2 (foldHash32 X.key))).ctrl I).toNat < 0x80
      rw [setSlot_ctrl_self]
      exact hc2
    · show (if I = I then X.key else s.g.key I) = X.key
      rw [ite_eq_left rfl]
    · refine (hm.regs .r13 _ (hr (.r13, bktL (.var 79)) (by simp))).trans ((eval_bktL (s := .var 79)
        (E := C.envAt X.c.k g st.data)
        g79).trans ?_)
      rw [show (C.envAt X.c.k g st.data).vars 90 = s.ctrl from g90]
    · show linksOf (fun k' ↦ if k' = X.key then some [] else s.mp k') = f
      rw [linksOf_set, ← hf.1]
      funext k
      split
      · rename_i e
        rw [e, linksOf_none h.ins.none]
      · rfl
    · refine hf.2 k l hk ?_
      have h' : (if k = X.key then some [] else s.mp k) = some l := hl
      rwa [ite_eq_right hk] at h'
  by_cases hMI : mirrorPos s.g.mask I = I
  · -- the slot is its own mirror
    have hR := lk_regions (o := X.o) (i := 2928) hbg (regs := (.rdx, .var 79) :: (.rsi, .var 83) :: insRegs)
      (rs := [(46, 1), (48, 32)]) (al := cInsWriteS.aliases.drop 1) (ro := []) (bnds := []) (vregs := []) (labs := [])
      (dirty := []) (ret := 0) lkG_45 lkG_95 lkG_96
    have hb16 : (cInsWriteS.envAt X.c.k g st.data).regions[16]? = some (g 46, 1) :=
      show (cInsWriteS.regions g)[16]? = _ from (congrArg (·[16]?) hR).trans rfl
    have hb17 : (cInsWriteS.envAt X.c.k g st.data).regions[17]? = some (g 48, 32) :=
      show (cInsWriteS.regions g)[17]? = _ from (congrArg (·[17]?) hR).trans rfl
    have hA := (at_lk hL hI.mask_lt (hI.facts hL hX h.ins.at') (gh st.data l0) (C := cInsWriteS)
      (P := fun _ _ ↦ True) rfl (fun q hq ↦ by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl <;> simp)
      (fun p hp ↦ by
        obtain ⟨k, hk, h'⟩ := hregs p hp
        rw [hk]
        exact h'.symm)
      (fun q hq ↦ by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl | rfl | rfl
        · exact (aI _ rfl).trans (congrArg (· + BitVec.ofInt 64 0) ((Env.base_eq hb16).trans g46).symm)
        · refine (aM _ rfl).trans (congrArg (· + BitVec.ofInt 64 (-16)) (Eq.trans ?_
            ((Env.base_eq hb16).trans g46).symm))
          rw [hMI]
        · exact (aB _ rfl).1.trans (congrArg (· + BitVec.ofInt 64 32) (((Env.base_eq hb17).trans g48).trans
            (congrArg (linkBucket · I) g90.symm)).symm)
        · exact (aB _ rfl).2.trans (congrArg (· + BitVec.ofInt 64 32) (((Env.base_eq hb17).trans g48).trans
            (congrArg (linkBucket · I) g90.symm)).symm))
      (fun q hq ↦ absurd hq List.not_mem_nil) (fun q hq ↦ absurd hq List.not_mem_nil)
      (fun q hq ↦ absurd hq List.not_mem_nil)
      (fun x q hq ↦ by
        match x, hq with
        | 0, hq => obtain rfl := Option.some.inj hq; exact ⟨wI.win.ok, fun _ ↦ wI⟩
        | 1, hq => obtain rfl := Option.some.inj hq; exact ⟨wB.win.ok, fun _ ↦ wB⟩)
      (fun x x' q q' hne hq hq' _ ↦ by
        have ap := hI.byte_bkt h0 (x := I) (by omega) hle
        match x, x', hq, hq' with
        | 0, 0, _, _ => exact absurd rfl hne
        | 0, 1, hq, hq' =>
          obtain rfl := Option.some.inj hq; obtain rfl := Option.some.inj hq'; exact ap
        | 1, 0, hq, hq' =>
          obtain rfl := Option.some.inj hq; obtain rfl := Option.some.inj hq'; exact apart_swap ap
        | 1, 1, _, _ => exact absurd rfl hne) trivial).2
    refine At2.walkB hp hA wInsWriteS ⟨trivial, trivial⟩ ⟨fun st' ⟨hm, _, hpc⟩ ↦ .done _ ?_, trivial⟩
    exact fin ⟨hA.wf, hR⟩ wInsWrite_put.2 hm (hb16.trans (by rw [g46])) (hb16.trans (by rw [g46, hMI]))
      (hb17.trans (by rw [g48])) hpc
  · have hR := lk_regions (o := X.o) (i := 2928) hbg (regs := (.rdx, .var 79) :: (.rsi, .var 83) :: insRegs)
      (rs := [(46, 1), (47, 1), (48, 32)]) (al := cInsWrite.aliases.drop 1) (ro := []) (bnds := []) (vregs := [])
      (labs := []) (dirty := []) (ret := 0) lkG_45 lkG_95 lkG_96
    have hb16 : (cInsWrite.envAt X.c.k g st.data).regions[16]? = some (g 46, 1) :=
      show (cInsWrite.regions g)[16]? = _ from (congrArg (·[16]?) hR).trans rfl
    have hb17 : (cInsWrite.envAt X.c.k g st.data).regions[17]? = some (g 47, 1) :=
      show (cInsWrite.regions g)[17]? = _ from (congrArg (·[17]?) hR).trans rfl
    have hb18 : (cInsWrite.envAt X.c.k g st.data).regions[18]? = some (g 48, 32) :=
      show (cInsWrite.regions g)[18]? = _ from (congrArg (·[18]?) hR).trans rfl
    have hA := (at_lk hL hI.mask_lt (hI.facts hL hX h.ins.at') (gh st.data l0) (C := cInsWrite)
      (P := fun _ _ ↦ True) rfl (fun q hq ↦ by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl | rfl <;> simp)
      (fun p hp ↦ by
        obtain ⟨k, hk, h'⟩ := hregs p hp
        rw [hk]
        exact h'.symm)
      (fun q hq ↦ by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl | rfl | rfl
        · exact (aI _ rfl).trans (congrArg (· + BitVec.ofInt 64 0) ((Env.base_eq hb16).trans g46).symm)
        · exact (aM _ rfl).trans (congrArg (· + BitVec.ofInt 64 (-16)) ((Env.base_eq hb17).trans g47).symm)
        · exact (aB _ rfl).1.trans (congrArg (· + BitVec.ofInt 64 32) (((Env.base_eq hb18).trans g48).trans
            (congrArg (linkBucket · I) g90.symm)).symm)
        · exact (aB _ rfl).2.trans (congrArg (· + BitVec.ofInt 64 32) (((Env.base_eq hb18).trans g48).trans
            (congrArg (linkBucket · I) g90.symm)).symm))
      (fun q hq ↦ absurd hq List.not_mem_nil) (fun q hq ↦ absurd hq List.not_mem_nil)
      (fun q hq ↦ absurd hq List.not_mem_nil)
      (fun x q hq ↦ by
        match x, hq with
        | 0, hq => obtain rfl := Option.some.inj hq; exact ⟨wI.win.ok, fun _ ↦ wI⟩
        | 1, hq => obtain rfl := Option.some.inj hq; exact ⟨wM.win.ok, fun _ ↦ wM⟩
        | 2, hq => obtain rfl := Option.some.inj hq; exact ⟨wB.win.ok, fun _ ↦ wB⟩)
      (fun x x' q q' hne hq hq' _ ↦ by
        have a1 := hI.byte_bkt h0 (x := I) (by omega) hle
        have a2 := hI.byte_bkt h0 (x := mirrorPos s.g.mask I) (by omega) hle
        have a3 := hI.byte_byte h0 (x := I) (y := mirrorPos s.g.mask I) (by omega) (by omega) (Ne.symm hMI)
        match x, x', hq, hq' with
        | 0, 0, _, _ => exact absurd rfl hne
        | 1, 1, _, _ => exact absurd rfl hne
        | 2, 2, _, _ => exact absurd rfl hne
        | 0, 1, hq, hq' => obtain rfl := Option.some.inj hq; obtain rfl := Option.some.inj hq'; exact a3
        | 1, 0, hq, hq' => obtain rfl := Option.some.inj hq; obtain rfl := Option.some.inj hq'; exact apart_swap a3
        | 0, 2, hq, hq' => obtain rfl := Option.some.inj hq; obtain rfl := Option.some.inj hq'; exact a1
        | 2, 0, hq, hq' => obtain rfl := Option.some.inj hq; obtain rfl := Option.some.inj hq'; exact apart_swap a1
        | 1, 2, hq, hq' => obtain rfl := Option.some.inj hq; obtain rfl := Option.some.inj hq'; exact a2
        | 2, 1, hq, hq' => obtain rfl := Option.some.inj hq; obtain rfl := Option.some.inj hq'; exact apart_swap a2)
      trivial).2
    refine At2.walkB hp hA wInsWrite ⟨trivial, trivial⟩ ⟨fun st' ⟨hm, _, hpc⟩ ↦ .done _ ?_, trivial⟩
    exact fin ⟨hA.wf, hR⟩ wInsWrite_put.1 hm (hb16.trans (by rw [g46])) (hb17.trans (by rw [g47]))
      (hb18.trans (by rw [g48])) hpc

end

end ProverX64V3Clmul.Execute.SegRun.Top.Merge

module

public import ProverX64V3Clmul.Execute.SegDrop.Spec
public import ProverX64V3Clmul.Execute.SegDrop.OutBlocks
public import ProverX64V3Clmul.Execute.ExecOnce.DropFree
public import ProverX64V3Clmul.DropGlue.Run.Glue

/-!
# `drop_glue::<(Run, Segment, Vec<Lanes>)>` (x86-64): the run

It gives back `outD b`, in this order: the streams' and the counts' `Vec`s, the `RowSet`'s blocks (by
`drop_glue::<RowSet>`), the segment's (by `drop_glue::<Segment>`), the steps' `Vec`. The run's profile is
`None` (`-1`), so its free is never reached.

- `OF`: the header words the drop reads, the `RowSet` and the segment at their places;
- `Ox`: a call of the drop after its prologue; `OI`: the run's invariant;
- `Ox.vec`, `Ox.rows`, `Ox.prof`, `Ox.seg`, `Ox.fin`: its steps; `out_spec`: the drop in `Run`'s form.
-/

namespace ProverX64V3Clmul.Execute.SegDrop

set_option linter.unusedSectionVars false

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Runtime ProverX64V3Clmul.Calib ProverX64V3Clmul.KeccakGkr
open ProverX64V3Clmul.Shim.Drop (Fr Pre Post Tail Pushed Blk frm within_add Within wf_of_list Cover Done
  ret_done free_done notin_of_pfx)
open ProverX64V3Clmul.Execute.ExecuteRunVec2
open ProverX64V3Clmul.Execute.SegWalk (SegHdrs)
open ProverX64V3Clmul.Execute.WalkMem (RowsHdr RowSetAt)
open ProverX64V3Clmul.Execute.ExecOnce (rowSetDrop rowSet_free rowSet_ok rowSet_reads)
open ProverX64V3Clmul.Execute.ExecOnce.MemDrop (mF mF_ok got within_self eq0 vblock_ne vblock_zero)
open ProverX64V3Clmul.DropGlue (cF cF_ok GlueX glue_callee AgreeOn rowSet_congr RowSetDropSpecH RowSetOk
  rowSetFree rowSetReads)

@[expose] public section

/-- The headers of an out's blocks: its run's streams' and counts' `Vec`s and `RowSet`, its segment's
tables, its Keccak steps' `Vec`. -/
structure OutB where
  hs : VecHdr
  hc : VecHdr
  rh : List RowsHdr
  sg : SegHdrs
  hl : VecHdr

/-- **The blocks the drop gives back, in the order it frees them.** -/
def outD (b : OutB) : List Region :=
  b.hs.block 40 ++ b.hc.block 4 ++ rowSetDrop b.rh ++ segD b.sg ++ b.hl.block 200

/-- **The out at `a` as its drop reads it.** -/
structure OF (b : OutB) (a : BitVec 64) (d : DataMem) : Prop where
  streams : ∃ n, VecHdrAt d (a + BitVec.ofNat 64 0) b.hs n
  counts : ∃ n, VecHdrAt d (a + BitVec.ofNat 64 24) b.hc n
  rows : RowSetAt d (a + BitVec.ofNat 64 48) b.rh
  prof : WordAt d (a + BitVec.ofNat 64 240) 8 (2 ^ 64 - 1)
  seg : SF b.sg (a + BitVec.ofNat 64 288) d
  lanes : ∃ n, VecHdrAt d (a + BitVec.ofNat 64 560) b.hl n

/-- The bytes of an out. -/
abbrev outSz : Nat := 584

/-- The environment of the blocks after the push: the frame, the out, `free`'s GOT slot. -/
abbrev OE [Kraken.Labels] (m0 m : MachineData) (a : BitVec 64) (ret : BitVec 64 := 0) : Env :=
  Env.ofMachine m [frm oF m0, (a, outSz), got] (fun _ ↦ 0) ret

/-- **A call of the drop**, after its push (at `mp`). -/
structure Ox [Host] (k : Nat) (rt : Runtime) (S Sf : Nat) (σ : RtState) (b : OutB)
    (m0 mp : MachineData) : Prop where
  V : Pre oF rt S σ [(reg m0 .rdi, outSz)] (outD b) m0
  P : Pushed oF rt S σ m0 mp
  pos : ∀ x ∈ outD b, 0 < x.2
  hp : Placed code k
  hdk : DfKept
  hfree : FreeSpec rt Sf
  hSf : Sf ≤ S
  full : OF b (reg m0 .rdi) m0.dmem

/-- **The run's invariant** with the blocks `d` given back: the out in RBX, the callee-saved registers
the drop does not push kept. -/
structure OI [Host] (rt : Runtime) (S : Nat) (σ : RtState) (b : OutB) (m0 mp : MachineData)
    (d : List Blk) (st : MachineState) : Prop where
  T : Tail oF rt S σ (outD b) m0 mp d st
  rbx : st.data.regs.get64 .rbx = reg m0 .rdi
  kept : ∀ r ∈ oRegs, st.data.regs.get64 r = m0.regs.get64 r

end

public section

theorem oF_ok : oF.Ok := ⟨by decide, by decide⟩

theorem oRegs_saved : ∀ r ∈ oRegs, calleeSaved r = true := by decide

variable [Host] {k : Nat} {rt : Runtime} {S Sf : Nat} {σ : RtState} {b : OutB} {m0 mp : MachineData}
  {d : List Blk} {st : MachineState}

section
variable (C : Ox k rt S Sf σ b m0 mp)
include C

/-- The out's address. -/
abbrev Ox.a (_ : Ox k rt S Sf σ b m0 mp) : BitVec 64 := reg m0 .rdi

theorem Ox.obj : (C.a, outSz) ∈ [(reg m0 .rdi, outSz)] := List.mem_singleton_self _

theorem Ox.onw : NoWrap C.a outSz := (C.V.obj _ C.obj).2.1

/-- A word of the out loaded in `OE`. -/
theorem Ox.load (I : OI rt S σ b m0 mp d st) (ret : BitVec 64) {off : Nat} (h : off + 8 ≤ outSz) {v : Nat}
    (hw : WordAt m0.dmem (C.a + BitVec.ofNat 64 off) 8 v) :
    (OE m0 st.data C.a ret).load 1 off 8 = BitVec.ofNat 64 v := by
  rw [ProverX64V3Clmul.Pool.load_eq_wordOf]
  show BitVec.ofNat 64 (wordOf st.data.dmem (C.a + BitVec.ofNat 64 off) 8) = _
  rw [I.T.wordOf_obj C.V C.P C.obj (within_add C.onw h (by decide)), hw.2]

/-- `OE` is well formed. -/
theorem Ox.wf (I : OI rt S σ b m0 mp d st) (ret : BitVec 64) : (OE m0 st.data C.a ret).WF := by
  have hk := I.T.kept C.P
  have ha := C.V.area_obj hk C.obj within_self (show 0 < outSz by decide)
  have hg := C.V.area_got hk
  refine wf_of_list (fun x hx ↦ ?_) ?_
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    exacts [⟨C.V.frm_mapped hk, C.V.frm_noWrap⟩, ha.1, hg.1]
  · simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq, List.Pairwise.nil, and_true, IsEmpty.forall_iff, implies_true]
    exact ⟨⟨ha.2, hg.2⟩, C.V.apart_og C.obj within_self (show 0 < outSz by decide)⟩

/-- `oT` matches a state of the run. -/
theorem Ox.mt (I : OI rt S σ b m0 mp d st) (ret : BitVec 64) :
    Match (OE m0 st.data C.a ret) oT st.data := by
  have h0 : Match (OE m0 st.data C.a ret) (init [24, 584, 8] [(.rsp, .ptr 0 8), (.rbx, .ptr 1 0)] [] []
      [(.label "free@GOTPCREL", 2, 0)]) st.data :=
    match_ofMachine ⟨rfl, rfl, rfl, trivial⟩
      ⟨I.T.rsp.trans Shim.Drop.frm8.symm, I.rbx.trans (BitVec.add_zero _).symm, trivial⟩ trivial trivial
      ⟨(BitVec.add_zero _).symm, trivial⟩
  exact h0.withKnownBytes fun j hj ↦ by
    simp only [Env.ofMachine_mem0, Env.base_ofMachine_eq, List.getElem?_cons_succ,
      List.getElem?_cons_zero, Option.map_some, Option.getD_some, Nat.zero_add, Sym.eval]
    rw [I.T.get_got C.V C.P hj]
    exact bytes_of_wordAt (C.V.pre.2.2.2.2.1.1 "free" (by decide)).1 j hj

/-- **A test block keeps the invariant**: it writes nothing and leaves RSP, RBX and the registers not
pushed. -/
theorem Ox.test (I : OI rt S σ b m0 mp d st) {bt : List Directive} {kt : Nat} {St : SState} {c : SBool}
    {lbl : Label} {R : MachineState → Prop} (hkt : bt.IsInfixAt Host.prog kt)
    (hxt : exec bt oT = some (St, .cond c lbl)) (hmt : St.mem = [])
    (hr : ∀ r ∈ Reg64.rsp :: .rbx :: oRegs, St.reg r = oT.reg r) (pc : st.pc = Host.addrOf kt)
    (cont : ∀ st1, OI rt S σ b m0 mp d st1 →
      st1.pc = (if c.eval (OE m0 st.data C.a 0) then Kraken.label! lbl else Host.addrOf (kt + bt.length)) →
      Eventually (step1 Host.exe) R st1) : Eventually (step1 Host.exe) R st := by
  refine I.T.test C.hdk hkt hxt (C.wf I 0) (C.mt I 0) rfl hmt
    ⟨hr .rsp List.mem_cons_self, oT_known .rsp List.mem_cons_self⟩ pc fun st1 T1 hm1 _ hpc1 ↦ ?_
  have kp : ∀ r ∈ Reg64.rsp :: .rbx :: oRegs, st1.data.regs.get64 r = st.data.regs.get64 r := fun r h ↦
    reg_kept (C.mt I 0) hm1 (hr r h) (oT_known r h)
  exact cont st1 ⟨T1, (kp .rbx (by simp)).trans I.rbx,
    fun r h ↦ (kp r (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h))).trans (I.kept r h)⟩ hpc1

/-- **A `Vec`'s free**: the test of its capacity at the out's word `off`, the call of `free` on its
buffer unless it is `0`. -/
theorem Ox.vec {off : Nat} (hoff : off + 16 ≤ outSz) {bt bc : List Directive} {kt kc : Nat}
    {St Sc' : SState} {lbl : Label} {R : MachineState → Prop} {h : VecHdr} {size n : Nat}
    (hkt : bt.IsInfixAt Host.prog kt)
    (hxt : exec bt oT = some (St, .cond (.cmp .eq .W64 (.load 1 off 8) (.lit 0)) lbl))
    (hmt : St.mem = []) (hrt : ∀ r ∈ Reg64.rsp :: .rbx :: oRegs, St.reg r = oT.reg r)
    (hnx : kt + bt.length = kc) (hkc : bc.IsInfixAt Host.prog kc)
    (hxc : exec bc oT = some (Sc', .call "free")) (hmc : Sc'.mem = [⟨0, 0, 8, .retAddr⟩])
    (hrc : Sc'.reg .rsp = some (.ptr 0 0)) (hkpc : keeps oT Sc' = true)
    (hdc : Sc'.reg .rdi = some (.load 1 (off + 8) 8))
    (hlbl : Kraken.label! lbl = Host.addrOf (kc + bc.length))
    (hv : VecHdrAt m0.dmem (C.a + BitVec.ofNat 64 off) h n) (hp : d ++ h.block size <+: outD b)
    (I : OI rt S σ b m0 mp d st) (pc : st.pc = Host.addrOf kt)
    (cont : ∀ st', OI rt S σ b m0 mp (d ++ h.block size) st' → st'.pc = Host.addrOf (kc + bc.length) →
      Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  refine C.test I hkt hxt hmt hrt pc fun st1 I1 hpc1 ↦ ?_
  have hc : (SBool.cmp .eq .W64 (.load 1 off 8) (.lit 0)).eval (OE m0 st.data C.a 0) =
      decide (h.cap.toNat = 0) := by
    show CmpOp.apply .eq .W64 ((OE m0 st.data C.a 0).load 1 off 8) (BitVec.ofNat 64 0) = _
    rw [C.load I 0 (by omega) hv.1, BitVec.ofNat_toNat, BitVec.setWidth_eq, eq0]
  rw [hc] at hpc1
  by_cases h0 : h.cap.toNat = 0
  · simp only [h0, decide_true, ↓reduceIte, hlbl] at hpc1
    refine cont st1 ?_ hpc1
    rw [vblock_zero h0, List.append_nil]
    exact I1
  simp only [h0, decide_false, Bool.false_eq_true, ↓reduceIte, hnx] at hpc1
  rw [vblock_ne h0] at hp
  rw [vblock_ne h0] at cont
  have hdv : (Sym.load 1 (off + 8) 8).eval (OE m0 st1.data C.a (Host.addrOf (kc + bc.length)).toBitVec) =
      (h.ptr, size * h.cap.toNat).1 := by
    show (OE m0 st1.data C.a _).load 1 (off + 8) 8 = h.ptr
    rw [C.load I1 _ (by omega) (v := h.ptr.toNat) ?_, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    have := hv.2.1
    rwa [BitVec.add_assoc, ← BitVec.ofNat_add] at this
  refine Shim.Drop.Tail.call C.V C.P C.hdk C.hSf C.hfree I1.T hkc hxc (C.wf I1 _) rfl (C.mt I1 _) rfl rfl
    hmc hrc hkpc hdc hdv hpc1 (r := []) hp fun st3 T3 hpc3 hsv3 _ ↦ ?_
  exact cont st3 ⟨T3, (hsv3.1 .rbx rfl).trans I1.rbx,
    fun r hr ↦ (hsv3.1 r (oRegs_saved r hr)).trans (I1.kept r hr)⟩ hpc3

/-- **What a callee drop reads at its entry is the drop's entry's**: after a block that writes only the
call's return address, the out's bytes and the blocks not yet given back. -/
theorem Ox.agree (I : OI rt S σ b m0 mp d st) {ds : List Blk} (hp : d ++ ds <+: outD b) {m : MachineData}
    (hso : SameOutside st.data.dmem m.dmem (InRange (rspOf st.data - 8#64) 8)) {p : BitVec 64}
    (h : InRange C.a outSz p ∨ ∃ x ∈ ds, InRange x.1 x.2 p) : m.dmem.get? p = m0.dmem.get? p := by
  have hF : oF.P = 8 := rfl
  have := C.V.T
  have := C.V.top
  have hrst : (rspOf st.data).toNat = (rspOf m0).toNat - 8 := by
    rw [I.T.rsp]
    exact KeccakGkr.toNat_sub_of_le (by omega)
  have hslot : InRange (rspOf st.data - 8#64) 8 p → scratchRet m0 (S + oF.P + 8) p := fun h ↦ by
    rw [inRange_num (by rw [KeccakGkr.toNat_sub_of_le (S := 8) (by omega), hrst]) (by omega)] at h
    rw [scratchRet_iff C.V.T C.V.top]
    omega
  have hin : ∀ x ∈ ds, x ∈ outD b := fun x hx ↦ hp.subset (List.mem_append_right _ hx)
  have hnot : ¬ InRange (rspOf st.data - 8#64) 8 p := fun hs ↦ by
    rcases h with h | ⟨x, hx, h⟩
    · exact (C.V.obj_off C.obj h).2.1 (hslot hs)
    · exact C.V.blk_off (hin x hx) h (hslot hs)
  rw [hso p hnot]
  rcases h with h | ⟨x, hx, h⟩
  · exact I.T.get_obj C.V C.P C.obj h
  · exact I.T.get_blk C.V C.P (hin x hx) (notin_of_pfx hp C.V.nodup hx) h

/-- An area of the out as a callee's object. -/
theorem Ox.sub {o n : Nat} (hon : o + n ≤ outSz) (hn : 0 < n) :
    ∀ x ∈ [(C.a + BitVec.ofNat 64 o, n)], NoWrap x.1 x.2 ∧ GotApart x.1 x.2 ∧
      ∀ i < x.2, ∃ o' ∈ [(reg m0 .rdi, outSz)], InRange o'.1 o'.2 (x.1 + BitVec.ofNat 64 i) := by
  intro x hx
  rw [List.mem_singleton] at hx
  subst hx
  have hW : Within (C.a + BitVec.ofNat 64 o) n C.a outSz := within_add C.onw hon hn
  refine ⟨hW.noWrap C.onw, fun l hl i hi h ↦ ?_, fun i hi ↦ ⟨_, C.obj, hW.inRange C.onw hi⟩⟩
  obtain ⟨e, hi'⟩ := Shim.Drop.inRange_eq_add h
  exact (C.V.obj _ C.obj).2.2.2 l hl i hi (by rw [e]; exact hW.inRange C.onw hi')

/-- **The `RowSet` at `48`**: the call of `drop_glue::<RowSet>`. -/
theorem Ox.rows {Sr : Nat} (hrs : RowSetDropSpecH rt (Sr + 8)) (hSr : Sr + 8 ≤ S)
    {R : MachineState → Prop} (hp : d ++ rowSetDrop b.rh <+: outD b) (I : OI rt S σ b m0 mp d st)
    (pc : st.pc = Host.addrOf (k + b4Offset))
    (cont : ∀ st', OI rt S σ b m0 mp (d ++ rowSetDrop b.rh) st' → st'.pc = Host.addrOf (k + b5Offset) →
      Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  have hW : Within (C.a + BitVec.ofNat 64 48) 184 C.a outSz := within_add C.onw (by decide) (by decide)
  have hin : ∀ x ∈ rowSetDrop b.rh, x ∈ outD b := fun x hx ↦ hp.subset (List.mem_append_right _ hx)
  have hR := C.full.rows
  have hfr : rowSetFree m0.dmem (C.a + BitVec.ofNat 64 48) = (rowSetDrop b.rh).map (·.1) := rowSet_free hR
  have hok : RowSetOk m0.dmem (C.a + BitVec.ofNat 64 48) := rowSet_ok hR
  have hrd : ∀ r ∈ rowSetReads m0.dmem (C.a + BitVec.ofNat 64 48),
      ∃ x ∈ rowSetDrop b.rh, Within r.1 r.2 x.1 x.2 := rowSet_reads hR
  refine I.T.callDrop C.V C.P C.hdk (Fc := cF) (Sc := Sr) (by show Sr + 0 + 8 ≤ S; omega) cF_ok
    (X := GlueX RowSetOk rowSetFree rowSetReads (C.a + BitVec.ofNat 64 48) (rowSetDrop b.rh))
    (fun σc ↦ glue_callee hrs (C.a + BitVec.ofNat 64 48) (rowSetDrop b.rh) σc)
    (C.sub (o := 48) (n := 184) (by decide) (by decide)) (List.pairwise_singleton _ _)
    (b4_in_code.trans C.hp.1 (List.cons_ne_nil _ _)) (u4_exit ▸ u4.run) (C.wf I _) rfl (C.mt I _) rfl rfl
    u4_mem u4_regs.1 u4_keeps pc (r := []) (by rw [List.append_nil]; exact hp) (fun m hmS hso ↦ ?_)
    fun st3 T3 hpc3 hsv3 _ ↦ cont st3 ⟨T3, (hsv3.1 .rbx rfl).trans I.rbx,
      fun r hr ↦ (hsv3.1 r (oRegs_saved r hr)).trans (I.kept r hr)⟩ (by rw [hpc3, Nat.add_assoc, b4_next])
  obtain ⟨hf, hr, hok'⟩ := rowSet_congr (d := m0.dmem) (d' := m.dmem) (T := C.a + BitVec.ofNat 64 48)
    (fun i hi ↦ C.agree I hp hso (.inl (hW.inRange C.onw hi)))
    fun r hr i hi ↦ by
      obtain ⟨x, hx, hWx⟩ := hrd r hr
      exact C.agree I hp hso (.inr ⟨x, hx, hWx.inRange (C.V.blk (hin x hx)).2.2 hi⟩)
  refine ⟨?_, hok'.mpr hok, by rw [hf]; exact hfr.symm, fun x hx ↦ C.pos x (hin x hx), by rw [hr]; exact hrd⟩
  show m.regs.get64 .rdi = _
  rw [hmS.regs .rdi _ u4_regs.2]
  exact congrArg (C.a + ·) (by decide : BitVec.ofInt 64 48 = BitVec.ofNat 64 48)

/-- **The segment at `288`**: the call of `drop_glue::<Segment>`. -/
theorem Ox.seg {ks Sg : Nat} (hps : Placed ProverX64V3Clmul.Execute.SegmentsSegmentSegment.code ks)
    (hSg : Sg + 64 ≤ S) (hSfg : Sf ≤ Sg) {R : MachineState → Prop} (hp : d ++ segD b.sg <+: outD b)
    (I : OI rt S σ b m0 mp d st) (pc : st.pc = Host.addrOf (k + b7Offset))
    (cont : ∀ st', OI rt S σ b m0 mp (d ++ segD b.sg) st' → st'.pc = Host.addrOf (k + b8Offset) →
      Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  have hW : Within (C.a + BitVec.ofNat 64 288) segSz C.a outSz := within_add C.onw (by decide) (by decide)
  have hin : ∀ x ∈ segD b.sg, x ∈ outD b := fun x hx ↦ hp.subset (List.mem_append_right _ hx)
  refine I.T.callDrop C.V C.P C.hdk (Fc := mF) (Sc := Sg) (by show Sg + 56 + 8 ≤ S; omega) mF_ok
    (X := fun m ↦ reg m .rdi = C.a + BitVec.ofNat 64 288 ∧ (∀ x ∈ segD b.sg, 0 < x.2) ∧
      SF b.sg (C.a + BitVec.ofNat 64 288) m.dmem)
    (fun σc ↦ seg_callee hps C.hdk C.hfree hSfg b.sg σc (C.a + BitVec.ofNat 64 288))
    (C.sub (o := 288) (n := segSz) (by decide) (by decide)) (List.pairwise_singleton _ _)
    (b7_in_code.trans C.hp.1 (List.cons_ne_nil _ _)) (u7_exit ▸ u7.run) (C.wf I _) rfl (C.mt I _) rfl rfl
    u7_mem u7_regs.1 u7_keeps pc (r := []) (by rw [List.append_nil]; exact hp) (fun m hmS hso ↦ ?_)
    fun st3 T3 hpc3 hsv3 _ ↦ cont st3 ⟨T3, (hsv3.1 .rbx rfl).trans I.rbx,
      fun r hr ↦ (hsv3.1 r (oRegs_saved r hr)).trans (I.kept r hr)⟩ (by rw [hpc3, Nat.add_assoc, b7_next])
  refine ⟨?_, fun x hx ↦ C.pos x (hin x hx), C.full.seg.agree
    (fun i hi ↦ C.agree I hp hso (.inl (hW.inRange C.onw hi)))
    fun x hx ↦ SegWalk.AgreeAt.of_inRange fun p hpx ↦ C.agree I hp hso (.inr ⟨x, hx, hpx⟩)⟩
  show m.regs.get64 .rdi = _
  rw [hmS.regs .rdi _ u7_regs.2]
  exact congrArg (C.a + ·) (by decide : BitVec.ofInt 64 288 = BitVec.ofNat 64 288)

/-- **The profile's test** (`b5`): `None`, on to the segment. -/
theorem Ox.prof {R : MachineState → Prop} (I : OI rt S σ b m0 mp d st)
    (pc : st.pc = Host.addrOf (k + b5Offset))
    (cont : ∀ st', OI rt S σ b m0 mp d st' → st'.pc = Host.addrOf (k + b7Offset) →
      Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  refine C.test I (b5_in_code.trans C.hp.1 (List.cons_ne_nil _ _)) (u5_exit ▸ u5.run) u5_mem u5_regs pc
    fun st1 I1 hpc1 ↦ cont st1 I1 ?_
  have hl : (OE m0 st.data C.a 0).load 1 240 8 = BitVec.ofNat 64 (2 ^ 64 - 1) :=
    C.load I 0 (by decide) C.full.prof
  rw [ProverX64V3Clmul.DropGlue.Run.sle_eval (w := 2 ^ 64 - 1) hl (by decide)] at hpc1
  simp only [show ((2 : Nat) ^ 64 - 1 = 0 ∨ (2 : Nat) ^ 63 ≤ 2 ^ 64 - 1) from .inr (by decide), decide_true,
    ↓reduceIte, C.hp.label label_6_at, olabel_6_eq] at hpc1
  exact hpc1

/-- **The end** (`b8` to `b10`): the steps' `Vec`'s buffer given back by a tail call of `free` if its
capacity is not `0`, else the return. -/
theorem Ox.fin (hd : d ++ b.hl.block 200 = outD b) (I : OI rt S σ b m0 mp d st)
    (pc : st.pc = Host.addrOf (k + b8Offset)) :
    Eventually (step1 Host.exe) (Done oF rt S σ (outD b) m0) st := by
  obtain ⟨n, hv⟩ := C.full.lanes
  refine C.test I (b8_in_code.trans C.hp.1 (List.cons_ne_nil _ _)) (u8_exit ▸ u8.run) u8_mem u8_regs pc
    fun st1 I1 hpc1 ↦ ?_
  have hc : (SBool.cmp .eq .W64 (.load 1 560 8) (.lit 0)).eval (OE m0 st.data C.a 0) =
      decide (b.hl.cap.toNat = 0) := by
    show CmpOp.apply .eq .W64 ((OE m0 st.data C.a 0).load 1 560 8) (BitVec.ofNat 64 0) = _
    rw [C.load I 0 (by decide) hv.1, BitVec.ofNat_toNat, BitVec.setWidth_eq, eq0]
  rw [hc] at hpc1
  have hcov : ∀ {Sx : SState}, (∀ r ∈ oRegs, Sx.reg r = some (.reg r)) → Cover oF m0 st1 Sx := by
    intro Sx hk
    refine Cover.of fun r hr ↦ ?_
    cases r <;> first
      | exact absurd hr (by decide)
      | exact .inl ⟨_, List.mem_cons_self⟩
      | exact .inr ⟨I1.kept _ (by simp [oRegs]), hk _ (by simp [oRegs])⟩
  by_cases h0 : b.hl.cap.toNat = 0
  · simp only [h0, decide_true, ↓reduceIte, C.hp.label label_7_at, olabel_7_eq] at hpc1
    rw [vblock_zero h0, List.append_nil] at hd
    have T1 := I1.T
    rw [hd] at T1
    exact ret_done C.V C.P C.hdk T1 (rest := [(C.a, outSz), got])
      (b10_in_code.trans C.hp.1 (List.cons_ne_nil _ _)) (u10_exit ▸ u10.run) (C.wf I1 0) (C.mt I1 0) u10_mem
      u10_regs.1 u10_regs.2.1 (hcov u10_regs.2.2) hpc1
  simp only [h0, decide_false, Bool.false_eq_true, ↓reduceIte, Nat.add_assoc, b8_next] at hpc1
  rw [vblock_ne h0] at hd
  refine free_done C.V C.P C.hdk C.hSf C.hfree hd I1.T (rest := [(C.a, outSz), got])
    (b9_in_code.trans C.hp.1 (List.cons_ne_nil _ _)) (u9_exit ▸ u9.run) (C.wf I1 0) (C.mt I1 0) u9_mem
    u9_regs.1 u9_regs.2.1 (hcov u9_regs.2.2.1) u9_regs.2.2.2 ?_ hpc1
  show (OE m0 st1.data C.a 0).load 1 568 8 = b.hl.ptr
  rw [C.load I1 0 (by decide) (v := b.hl.ptr.toNat) ?_, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have := hv.2.1
  rwa [BitVec.add_assoc, ← BitVec.ofNat_add] at this

end

/-- **`drop_glue::<(Run, Segment, Vec<Lanes>)>` in `Run`'s form**, placed at `k`, with
`drop_glue::<Segment>` at `ks`: from its entry, `Done`, given `free`'s contract with `Sf` bytes of stack
and `drop_glue::<RowSet>`'s with the hole left alone. -/
theorem out_spec {ks Sr : Nat} (hp : Placed code k)
    (hps : Placed ProverX64V3Clmul.Execute.SegmentsSegmentSegment.code ks) (hdk : DfKept)
    (hfree : FreeSpec rt Sf) (hSf : Sf + 64 ≤ S) (hrs : RowSetDropSpecH rt (Sr + 8)) (hSr : Sr + 8 ≤ S)
    (b : OutB) (σ : RtState) :
    Spec (Kraken.label! entryLabel)
      (fun m ↦ Pre oF rt S σ [(reg m .rdi, outSz)] (outD b) m ∧ (∀ x ∈ outD b, 0 < x.2) ∧
        OF b (reg m .rdi) m.dmem)
      (fun m m' ↦ Post oF rt S σ (outD b) m m' ∧ HoleKept m m') := by
  intro m0 ⟨V, hpos, hfull⟩
  rw [hp.label entry_at, oentry_eq]
  have hst : Kept m0.dmem (⟨m0, 0⟩ : MachineState).data.dmem := fun _ h ↦ h
  have hmo : (reg m0 .rdi, outSz) ∈ [(reg m0 .rdi, outSz)] := List.mem_singleton_self _
  have aM := V.area_obj hst hmo within_self (show 0 < outSz by decide)
  have aG := V.area_got hst
  have hwf : (OE m0 m0 (reg m0 .rdi) 0).WF := by
    refine wf_of_list (fun x hx ↦ ?_) ?_
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      exacts [⟨V.frm_mapped hst, V.frm_noWrap⟩, aM.1, aG.1]
    · simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
        forall_eq, List.Pairwise.nil, and_true, IsEmpty.forall_iff, implies_true]
      exact ⟨⟨aM.2, aG.2⟩, V.apart_og hmo within_self (show 0 < outSz by decide)⟩
  have hm0 : Match (OE m0 m0 (reg m0 .rdi) 0) oE m0 :=
    match_ofMachine ⟨rfl, rfl, rfl, trivial⟩
      ⟨((frame_rsp (m0 := m0) (m := m0) (rest := [(reg m0 .rdi, outSz), got]) (oF.P + 8) 0).trans
        (BitVec.add_zero _)).symm, (BitVec.add_zero _).symm, trivial⟩ trivial trivial trivial
  refine df_then hdk (exec_at (R := fun st ↦ Match (OE m0 m0 (reg m0 .rdi) 0) u0.out st.data ∧
      PcOk (OE m0 m0 (reg m0 .rdi) 0) u0.exit (Host.addrOf (k + b0Offset + b0.length)) st)
    (b0_in_code.trans hp.1 (List.cons_ne_nil _ _)) u0.run hwf (fun _ h ↦ by rw [u0_exit] at h; cases h) rfl hm0
    fun st h1 h2 ↦ .done _ ⟨h1, h2⟩) fun st1 ⟨hm1, hpc1⟩ hdf1 ↦ ?_
  have P := V.pushed hwf hm1 u0_find u0_written u0_regs.1
  have C : Ox k rt S Sf σ b m0 st1.data := ⟨V, P, hpos, hp, hdk, hfree, by omega, hfull⟩
  have I : OI rt S σ b m0 st1.data [] st1 :=
    ⟨⟨P.rsp, hdf1.trans V.df, ⟨σ, Frame.refl P.pre, rfl⟩, List.nil_prefix, HoleKept.refl _⟩,
      by rw [hm1.regs _ _ u0_regs.2.1]; exact BitVec.add_zero _,
      fun r hr ↦ by rw [hm1.regs r _ (u0_regs.2.2 r hr)]; rfl⟩
  obtain ⟨n0, hv0⟩ := hfull.streams
  obtain ⟨n1, hv1⟩ := hfull.counts
  -- From `b2` on.
  have rest : ∀ st', OI rt S σ b m0 st1.data (b.hs.block 40) st' → st'.pc = Host.addrOf (k + b2Offset) →
      Eventually (step1 Host.exe) (Done oF rt S σ (outD b) m0) st' := fun st2 I2 p2 ↦
    C.vec (off := 24) (size := 4) (by decide) (b2_in_code.trans hp.1 (List.cons_ne_nil _ _)) (u2_exit ▸ u2.run)
      u2_mem u2_regs (by rw [Nat.add_assoc, b2_next]) (b3_in_code.trans hp.1 (List.cons_ne_nil _ _))
      (u3_exit ▸ u3.run) u3_mem u3_regs.1 u3_keeps u3_regs.2
      (by rw [hp.label label_4_at, olabel_4_eq, Nat.add_assoc, b3_next]) hv1 (by simp [outD]) I2 p2
      fun st4 I4 p4 ↦ C.rows hrs hSr (by simp [outD]) I4 (by rw [p4, Nat.add_assoc, b3_next])
        fun st5 I5 p5 ↦ C.prof I5 p5 fun st7 I7 p7 ↦
          C.seg hps (Sg := S - 64) (by omega) (by omega) (by simp [outD]) I7 p7
            fun st8 I8 p8 ↦ C.fin (by simp [outD]) I8 p8
  rw [u0_exit] at hpc1
  have hc0 : (SBool.cmp .eq .W64 (.load 1 0 8) (.lit 0)).eval (OE m0 m0 (reg m0 .rdi) 0) =
      decide (b.hs.cap.toNat = 0) := by
    show CmpOp.apply .eq .W64 ((OE m0 m0 (reg m0 .rdi) 0).load 1 0 8) (BitVec.ofNat 64 0) = _
    rw [ProverX64V3Clmul.Pool.load_eq_wordOf]
    show CmpOp.apply .eq .W64 (BitVec.ofNat 64 (wordOf m0.dmem (reg m0 .rdi + BitVec.ofNat 64 0) 8))
      (BitVec.ofNat 64 0) = _
    rw [hv0.1.2, BitVec.ofNat_toNat, BitVec.setWidth_eq, eq0]
  simp only [PcOk, hc0] at hpc1
  by_cases h0 : b.hs.cap.toNat = 0
  · simp only [h0, decide_true, ↓reduceIte, hp.label label_2_at, olabel_2_eq] at hpc1
    exact rest st1 (by rw [vblock_zero h0]; exact I) hpc1
  simp only [h0, decide_false, Bool.false_eq_true, ↓reduceIte, Nat.add_assoc, b0_next] at hpc1
  have hdv : (Sym.load 1 8 8).eval (OE m0 st1.data C.a (Host.addrOf (k + b1Offset + b1.length)).toBitVec) =
      (b.hs.ptr, 40 * b.hs.cap.toNat).1 := by
    show (OE m0 st1.data C.a _).load 1 8 8 = b.hs.ptr
    rw [C.load I _ (by decide) (v := b.hs.ptr.toNat) ?_, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    have := hv0.2.1
    rwa [BitVec.add_assoc, ← BitVec.ofNat_add] at this
  refine Shim.Drop.Tail.call V P hdk C.hSf hfree I.T (b1_in_code.trans hp.1 (List.cons_ne_nil _ _))
    (u1_exit ▸ u1.run) (C.wf I _) rfl (C.mt I _) rfl rfl u1_mem u1_regs.1 u1_keeps u1_regs.2 hdv hpc1
    (r := []) (by simp [outD, vblock_ne h0]) fun st3 T3 hpc3 hsv3 _ ↦ ?_
  refine rest st3 ⟨by rw [vblock_ne h0]; exact T3, (hsv3.1 .rbx rfl).trans I.rbx,
    fun r hr ↦ (hsv3.1 r (oRegs_saved r hr)).trans (I.kept r hr)⟩ (by rw [hpc3, Nat.add_assoc, b1_next])

end

end ProverX64V3Clmul.Execute.SegDrop

module

public import ProverX64V3Clmul.Execute.SegRun.Top.Fences
public import ProverX64V3Clmul.Runtime.AllocAbort
public import ProverX64V3Clmul.Runtime.ReserveAlloc
public import ProverX64V3Clmul.Execute.Links.Extend
public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.LinksFind
public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.LinksPut
public import ProverAsm.Runtime.X64.CallRule
import ProverAsm.Runtime.X64.CallRuleTac

/-!
# `merge`'s links in `segments::run` (x86-64): the entry extended

- `LX.NoRoom.step`: `reserve_rehash` (`3001` to `2914`);
- `LX.Got`: the key's bucket with room for the item's list, at `2983`, `2957`, `2965`;
- `LX.Hit.step`: room there, or `do_reserve_and_handle` (`2949` to `2957`); `LX.Got.copy`: `memcpy` (`2957` to `2965`);
  `LX.Got.len`: the length set (`2965` to `2968`);
- `LX.Dn`: the list appended to the key's links, at `2968`; `LX.item_walk`: from the probe to there.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Merge

open ProverX64V3Clmul.Runtime (AllocAbort)
open ProverX64V3Clmul.Runtime (ReserveAlloc)
open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime

open ProverAsm.Statement.TranscriptTier

open ProverAsm.Statement.RawVec (ReservePostFor GrownPost coreReserveSym)

open ProverAsm.Runtime.HashTable (foldHash32)

open ProverX64V3Clmul.Execute.SegmentsRun

open ProverX64V3Clmul.Execute.Links

open ProverX64V3Clmul.Execute.WalkMem (walkFrame)

open ProverX64V3Clmul.Execute.SegWalk (AgreeAt)

open ProverAsm.Commit.X64 (not_inRange_of_apart')

open ProverX64V3Clmul.Hints (inRange_off0)

open ProverX64V3Clmul.Execute.SegWalk.Arith.Back.Get (load_of eq64 ult64)

@[expose] public section

namespace LX

variable [Host] (X : LX)

/-- **The key's bucket `I`** at directive `i`, its `Vec` with room for `l`. -/
structure Got (i : Nat) (s : LG) (I : Nat) (l : List Nat) (st : MachineState) : Prop where
  at' : X.c.At i st
  inn : X.In s st.data
  le : I ≤ s.g.mask
  full : s.g.Full I
  key : s.g.key I = X.key
  r13 : st.data.regs.get64 .r13 = linkBucket s.ctrl I + 32#64
  room : (s.g.val I).length + l.length ≤ (s.lvh I).cap.toNat
  r14 : i ≠ 2983 → st.data.regs.get64 .r14 = BitVec.ofNat 64 (s.g.val I).length
  el : i = 2965 → ElemsAt st.data.dmem ((s.lvh I).ptr + BitVec.ofNat 64 (4 * (s.g.val I).length)) l

/-- **The item's list appended** (`2968`): memory's links `f`, no entry empty. -/
structure Dn (f : Nat → List Nat) (s : LG) (st : MachineState) : Prop where
  at' : X.c.At 2968 st
  inn : X.In s st.data
  links : linksOf s.mp = f
  ne : ∀ i ≤ s.g.mask, s.g.Full i → s.g.val i ≠ []
  mask : s.g.mask ≠ 0

end LX

end

public section

variable [Host] {X : LX} {s : LG} {I : Nat} {st st' : MachineState} {R : MachineState → Prop} {l : List Nat}
  {vp : BitVec 64} {cap : Nat}

/-- **`reserve_rehash`**, and back to the insert's probe. -/
theorem LX.NoRoom.step (hp : PlacedBut 3626 code X.c.k) (hL : Layout X.c) (hX : X.S) (h : X.NoRoom s st)
    (hr : LinksRehashKept X.c.rt (X.c.S + walkFrame)) {f : Nat → List Nat} (hf : X.MapOk f s.mp)
    (kS : ∀ st', AllocAbort st' → R st')
    (kM : ∀ s' st', X.Miss s' st' → X.MapOk f s'.mp → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  have hI := h.inn
  refine run_stop (hr _ _ _ _) h.pc (hI.lh.tablePre hX.geo h.rsp ((hI.sofar hL hX).callRule hL h.rsp hI.df) h.rdi) kS fun st1 h1 h2 ⟨hP, hh⟩ ↦ ?_
  obtain ⟨σ', ctrl', g', lvh', hs, H, hgr⟩ := hI.lh.rehash hX.geo h.rsp h.rdi hP hh
  obtain ⟨hdf, _, _, _, ⟨⟨hsv, -⟩, -⟩, -⟩ := id hP
  set s' : LG := ⟨σ', ctrl', g', s.mp, lvh'⟩
  have hI1 : X.In s' st1.data := hI.next hX hs H (fun h0 ↦ by
    have := (H.tab.rep.empty h0).2.1
    omega) hdf (hsv .r12 rfl) (hsv .rbx rfl) (hsv .r15 rfl)
  have hat : X.c.At 3001 st1 := ⟨h1.trans h.ret, by rw [h2, h.rsp, BitVec.sub_add_cancel]⟩
  obtain ⟨hA, K⟩ := at_lk0 hL hI1.mask_lt (hI1.facts hL hX hat) [(76, st1.data.regs.get64 .rbp)] (C := cRehashed)
    (ret := 0) rfl (by lkregs)
  set e := lkG X.c X.it st1.data.dmem X.o s'.ctrl s'.g.mask (gh st1.data [(76, st1.data.regs.get64 .rbp)])
  have e76 : e 76 = BitVec.ofNat 64 (foldHash32 X.key) := (lkG_e (by decide)).trans ((hsv .rbp rfl).trans h.rbp)
  have e80 : e 80 = BitVec.ofNat 64 X.key.toNat := (lkG_e (by decide)).trans ((hsv .r14 rfl).trans h.r14)
  refine At2.walkB hp hA wRehashed ⟨trivial, trivial⟩ ⟨fun st' ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  obtain ⟨hat', hI', -, hr⟩ := LX.leafQ hI1 K (lkG_e (by decide)) (lkG_e (by decide)) (lkG_e (by decide)) hm
    wRehashed_leaf hpc
  exact kM s' st' ⟨hat', hI', ⟨(hr .rax rfl).trans (show e 90 = _ from lkG_90), (hr .rcx rfl).trans
      (show e 91 = _ from lkG_91),
    (hr .rbp rfl).trans e76, (hr .r14 rfl).trans e80⟩, h.none, hgr⟩ hf

/-- **The template at the key's bucket.** -/
theorem LX.bkt_cut (hL : Layout X.c) (hX : X.S) (h : X.In s st.data) {i : Nat} (hat : X.c.At i st)
    (hle : I ≤ s.g.mask) (hfull : s.g.Full I) (h13 : st.data.regs.get64 .r13 = linkBucket s.ctrl I + 32#64)
    {C : Cut2} {regs : List (Reg64 × Sym)} {dirty : List (Nat × Nat × Nat)} {ret : Nat}
    (hC : C = lk i regs (rs := [(46, 32)]) (al := [(.var 77, 16, 32)]) (dirty := dirty) (ret := ret))
    (hregs : ∀ p ∈ regs, ∃ k, p.2 = .var k ∧ lkG X.c X.it st.data.dmem X.o s.ctrl s.g.mask (gh st.data
      [(46, linkBucket s.ctrl I), (77, st.data.regs.get64 .r13), (84, st.data.regs.get64 .r14)]) k =
        st.data.regs.get64 p.1) :
    let g := lkG X.c X.it st.data.dmem X.o s.ctrl s.g.mask (gh st.data
      [(46, linkBucket s.ctrl I), (77, st.data.regs.get64 .r13), (84, st.data.regs.get64 .r14)])
    At2 X.c.k X.c.m0 Serial.frameSize (Out X.c) NoH C (fun _ _ ↦ True) g st X.c.rel ∧
      Cur X.c C [(46, 32)] X.o g st.data := by
  have hw := h.bkt hL hX (h.lh.mask_ne hle hfull) hle
  refine at_lk1 hL h.mask_lt (h.facts hL hX hat) _ hC hregs (fun p hp ↦ absurd hp List.not_mem_nil)
    (fun E hE ↦ ?_) hw.win.ok (fun _ ↦ hw) fun q hq ↦ absurd hq List.not_mem_nil
  show E.vars 77 = _
  rw [hE]
  exact (lkG_e (by decide)).trans h13

/-- **The entry** (`2949`): room for the item's list, or `do_reserve_and_handle`. -/
theorem LX.Hit.step (hp : PlacedBut 3626 code X.c.k) (hL : Layout X.c) (hX : X.S) (hW : X.W l vp cap)
    (hrs : ReserveAlloc coreReserveSym 4 4 X.c.rt (X.c.S + walkFrame)) (h : X.Hit s I st)
    (hB : (s.g.val I).length + l.length < 2 ^ 59)
    (kS : ∀ st', AllocAbort st' → R st') (k : ∀ lvh' σ' st', X.Got 2957 ⟨σ', s.ctrl, s.g, s.mp, lvh'⟩ I l st' →
      Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  have hI := h.inn
  have h0 := hI.lh.mask_ne h.le h.full
  obtain ⟨w8, -, w24⟩ := bucket_words hI.lh h.le h.full
  have hcap := (hI.lh.tab.hdr I h.le h.full).2.2.2
  obtain ⟨hA, K⟩ := LX.bkt_cut hL hX hI h.at' h.le h.full h.r13 (C := entryT 2949) rfl (by lkregs)
  set g := lkG X.c X.it st.data.dmem X.o s.ctrl s.g.mask (gh st.data
      [(46, linkBucket s.ctrl I), (77, st.data.regs.get64 .r13), (84, st.data.regs.get64 .r14)])
  have g77 : g 77 = linkBucket s.ctrl I + 32#64 := (lkG_e (by decide)).trans h.r13
  set E := (entryT 2949).envAt X.c.k g st.data with hE
  have hb16 : E.base 16 = linkBucket s.ctrl I := (K.base (r := 16) (n := 32) rfl).trans (lkG_e (by decide))
  have v8 : (Sym.load 16 8 8).eval E = BitVec.ofNat 64 (s.lvh I).cap.toNat := load_of (env := E) hb16 w8
  have v24 : (Sym.load 16 24 8).eval E = BitVec.ofNat 64 (s.g.val I).length := load_of (env := E) hb16 w24
  have hlw := hI.word hL hX (u := 168) hW.lenW (by decide)
  have vl : (Sym.load 0 176 8).eval E = BitVec.ofNat 64 l.length := frame_load (o := 168) K.b0 hlw
  have hc64 : (s.lvh I).cap.toNat < 2 ^ 64 := (s.lvh I).cap.isLt
  have hl64 := wordAt8_lt hlw
  have hsub : BinOp.apply .sub .W64 ((Sym.load 16 8 8).eval E) ((Sym.load 16 24 8).eval E) =
      BitVec.ofNat 64 ((s.lvh I).cap.toNat - (s.g.val I).length) := by
    rw [v8, v24]
    refine BitVec.eq_of_toNat_eq ((sub_toNat hc64 hcap).trans ?_)
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hcond : (SBool.and (.not (.cmp .ult .W64 (.load 0 176 8) (.bin .sub .W64 (.load 16 8 8) (.load 16 24 8))))
      (.not (.cmp .eq .W64 (.load 0 176 8) (.bin .sub .W64 (.load 16 8 8) (.load 16 24 8))))).eval E =
      decide ((s.lvh I).cap.toNat - (s.g.val I).length < l.length) := by
    show (!(CmpOp.apply .ult .W64 ((Sym.load 0 176 8).eval E) (BinOp.apply .sub .W64 ((Sym.load 16 8 8).eval E)
      ((Sym.load 16 24 8).eval E))) && !(CmpOp.apply .eq .W64 ((Sym.load 0 176 8).eval E)
        (BinOp.apply .sub .W64 ((Sym.load 16 8 8).eval E) ((Sym.load 16 24 8).eval E)))) = _
    rw [hsub, vl, ult64 hl64 (by omega), eq64 hl64 (by omega), Bool.eq_iff_iff]
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq]
    omega
  have to2957 : ∀ {st' : MachineState}, Match E wEntry.S1 st'.data → st'.pc = Host.addrOf (X.c.k + 2957) →
      (s.lvh I).cap.toNat - (s.g.val I).length ≥ l.length → Eventually (step1 Host.exe) R st' :=
    fun {st'} hm hpc hroom ↦ by
    obtain ⟨hat, hI', -, hr⟩ := LX.leafQ hI K (lkG_e (by decide)) (lkG_e (by decide)) (lkG_e (by decide)) hm
      wEntry_leaf.2 hpc
    exact k s.lvh s.σ st' ⟨hat, hI', h.le, h.full, h.key, (hr .r13 rfl).trans g77, show
        (s.g.val I).length + l.length ≤ (s.lvh I).cap.toNat by omega, fun _ ↦ (hr .r14 rfl).trans v24,
        fun h ↦ absurd h (by decide)⟩
  refine At2.walkB hp hA wEntry ⟨rfl, trivial, trivial, trivial⟩ ⟨fun st1 ⟨hm, hc, hpc⟩ ↦ ?_,
    fun st1 ⟨hm, hc, hpc⟩ ↦ ?_, fun st1 ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  · -- `do_reserve_and_handle`
    obtain ⟨hrsp, hI1, -, hr⟩ := LX.leafC hX hI K (lkG_e (by decide)) (lkG_e (by decide)) (lkG_e (by decide)) hm
      wEntry_leaf.1
    have hrdi : reg st1.data .rdi = linkBucket s.ctrl I + 8#64 := by
      refine (hr .rdi rfl).trans ?_
      show BinOp.apply .add .W64 (g 77) (BitVec.ofNat 64 18446744073709551592) = _
      rw [g77, ProverX64V3Clmul.Trace.add_apply, BitVec.add_assoc,
        show 32#64 + BitVec.ofNat 64 18446744073709551592 = 8#64 by decide]
    have hrsi : (reg st1.data .rsi).toNat = (s.g.val I).length := by
      refine (congrArg BitVec.toNat ((hr .rsi rfl).trans v24)).trans ?_
      exact Nat.mod_eq_of_lt (show (s.g.val I).length < 2 ^ 64 by omega)
    have hrdx : (reg st1.data .rdx).toNat = l.length := by
      refine (congrArg BitVec.toNat ((hr .rdx rfl).trans vl)).trans ?_
      exact Nat.mod_eq_of_lt hl64
    have hno : (s.lvh I).cap.toNat - (s.g.val I).length < l.length := of_decide_eq_true (hcond.symm.trans hc.1)
    refine run_stop (hrs _ _) hpc.1 ⟨reservePre hI1.lh hX.geo hrsp hI1.df h.le h.full hrdi hrsi
      (congrArg BitVec.toNat (hr .rcx rfl)) (congrArg BitVec.toNat (hr .r8 rfl)), by rw [hrsi, hrdx]; omega,
      by rw [hrsi, hrdx]; exact hB⟩ kS
      fun st2 h1 h2 hP ↦ ?_
    obtain ⟨σ', lvh', hs, H, hroom⟩ := hI1.lh.reserved hX.geo hrsp h.le h.full hrdi hrsi hP
    unfold ReservePostFor GrownPost at hP
    obtain ⟨_, _, ⟨⟨hsv, -⟩, -⟩, -, -, -, -, -, -, -, -, -, -, -, hdf⟩ := hP
    set s' : LG := ⟨σ', s.ctrl, s.g, s.mp, lvh'⟩ with hs'
    have hI2 : X.In s' st2.data := hI1.next hX hs H (fun e ↦ absurd e h0) hdf (hsv .r12 rfl) (hsv .rbx rfl)
      (hsv .r15 rfl)
    have hat2 : X.c.At 2983 st2 := ⟨h1.trans hpc.2, by rw [h2, hrsp, BitVec.sub_add_cancel]⟩
    have h13 : st2.data.regs.get64 .r13 = linkBucket s'.ctrl I + 32#64 :=
      (hsv .r13 rfl).trans ((hr .r13 rfl).trans g77)
    obtain ⟨-, -, w24'⟩ := bucket_words H h.le h.full
    obtain ⟨hA2, K2⟩ := LX.bkt_cut (s := s') hL hX hI2 hat2 h.le h.full h13 (C := cReserved) rfl (by lkregs)
    set e := lkG X.c X.it st2.data.dmem X.o s'.ctrl s'.g.mask (gh st2.data
      [(46, linkBucket s'.ctrl I), (77, st2.data.regs.get64 .r13), (84, st2.data.regs.get64 .r14)])
    have e77 : e 77 = linkBucket s'.ctrl I + 32#64 := (lkG_e (by decide)).trans h13
    refine At2.walkB hp hA2 wReserved ⟨trivial, trivial⟩ ⟨fun st3 ⟨hm3, _, hpc3⟩ ↦ ?_, trivial⟩
    obtain ⟨hat3, hI3, -, hr3⟩ := LX.leafQ hI2 K2 (lkG_e (by decide)) (lkG_e (by decide)) (lkG_e (by decide)) hm3
      wReserved_leaf hpc3
    refine k lvh' σ' st3 ⟨hat3, hI3, h.le, h.full, h.key, (hr3 .r13 rfl).trans e77, hrdx ▸ hroom, fun _ ↦
        (hr3 .r14 rfl).trans ?_,
      fun h ↦ absurd h (by decide)⟩
    exact load_of (env := cReserved.envAt X.c.k _ st2.data)
      ((K2.base (r := 16) (n := 32) rfl).trans (lkG_e (by decide))) w24'
  · -- an empty list: none
    refine absurd hW.pos ?_
    have h1 : CmpOp.apply .eq .W64 ((Sym.load 0 176 8).eval E) (BitVec.ofNat 64 0) = true := hc.1
    rw [vl, eq64 hl64 (by norm_num), decide_eq_true_eq] at h1
    omega
  · -- room
    have h1 := hcond.symm.trans hc.2.1
    rw [decide_eq_false_iff_not] at h1
    exact to2957 hm hpc (Nat.le_of_not_lt h1)

omit [Host] in
/-- The bytes of a list of `u32`s. -/
theorem mul4 (a : Nat) : BinOp.apply .mul .W64 (BitVec.ofNat 64 a) (BitVec.ofNat 64 4) = BitVec.ofNat 64 (4 * a) := by
  simp only [BinOp.apply, low_W64, ext_W64]
  rw [← BitVec.ofNat_mul, Nat.mul_comm]

/-- **The key's `Vec`'s block**, allocated: room for a list that is not empty. -/
theorem LX.Got.blk {i : Nat} (hW : X.W l vp cap) (h : X.Got i s I l st) :
    ((s.lvh I).ptr, 4 * (s.lvh I).cap.toNat) ∈ lb s.ctrl s.g s.lvh := by
  have hcne : (s.lvh I).cap ≠ 0 := fun e ↦ by
    have h1 := h.room
    have h2 := hW.pos
    rw [e] at h1
    have : (0 : BitVec 64).toNat = 0 := rfl
    omega
  exact List.mem_append_right _ (mem_gBlocks.2 ⟨I, h.le, h.full, by
    simp only [VecHdr.block, hcne, ↓reduceIte, List.mem_singleton]⟩)

/-- **`memcpy`** (`2957` to `2965`): the item's list in the room past the entry's elements. -/
theorem LX.Got.copy (hp : PlacedBut 3626 code X.c.k) (hL : Layout X.c) (hX : X.S) (hW : X.W l vp cap)
    (hcp : MemcpySpec X.c.rt (X.c.S + walkFrame)) (h : X.Got 2957 s I l st)
    (k : ∀ st', X.Got 2965 s I l st' → Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  have hI := h.inn
  have h0 := hI.lh.mask_ne h.le h.full
  obtain ⟨-, w16, -⟩ := bucket_words hI.lh h.le h.full
  obtain ⟨hA, K⟩ := LX.bkt_cut hL hX hI h.at' h.le h.full h.r13 (C := cCopy) rfl (by lkregs)
  set g := lkG X.c X.it st.data.dmem X.o s.ctrl s.g.mask (gh st.data
      [(46, linkBucket s.ctrl I), (77, st.data.regs.get64 .r13), (84, st.data.regs.get64 .r14)])
  have g77 : g 77 = linkBucket s.ctrl I + 32#64 := (lkG_e (by decide)).trans h.r13
  have g84 : g 84 = BitVec.ofNat 64 (s.g.val I).length := (lkG_e (by decide)).trans (h.r14 (by decide))
  refine At2.walkB hp hA wCopy ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  set E := cCopy.envAt X.c.k g st.data with hE
  have hb16 : E.base 16 = linkBucket s.ctrl I := (K.base (r := 16) (n := 32) rfl).trans (lkG_e (by decide))
  obtain ⟨hrsp, hI1, -, hr⟩ := LX.leafC hX hI K (lkG_e (by decide)) (lkG_e (by decide)) (lkG_e (by decide)) hm
    wCopy_leaf
  have hso := hI1.sofar hL hX
  -- the source
  have hsl := hso.live_of_lv (List.mem_append_left (lb s.ctrl s.g s.lvh) hW.src)
  obtain ⟨hsm, hsn, -, hs63, -⟩ := hso.apart.2.2 _ hsl
  dsimp only at hsm hsn hs63
  have hle := hW.le
  -- the destination
  have hb := h.blk hW
  obtain ⟨hdm, hdn, -, -⟩ := hI1.lh.blk hb
  dsimp only at hdm hdn
  have hroom := h.room
  have hrdi : reg st1.data .rdi = (s.lvh I).ptr + BitVec.ofNat 64 (4 * (s.g.val I).length) := by
    refine (hr .rdi rfl).trans ?_
    show BinOp.apply .add .W64 ((Sym.load 16 16 8).eval E) (BinOp.apply .mul .W64 (g 84) (BitVec.ofNat 64 4)) = _
    rw [g84, mul4, ProverX64V3Clmul.Trace.add_apply, load_of (env := E) hb16 w16,
      ProverX64V3Clmul.Trace.ofNat_toNat']
  have hrsi : reg st1.data .rsi = vp := by
    refine (hr .rsi rfl).trans ?_
    exact (frame_load (o := 296) K.b0 (hI.word hL hX (u := 296) hW.ptrW (by decide))).trans
      (ProverX64V3Clmul.Trace.ofNat_toNat' _)
  have hrdx : (reg st1.data .rdx).toNat = 4 * l.length := by
    have : reg st1.data .rdx = BitVec.ofNat 64 (4 * l.length) := by
      refine (hr .rdx rfl).trans ?_
      show BinOp.apply .mul .W64 ((Sym.load 0 176 8).eval E) (BitVec.ofNat 64 4) = _
      rw [show (Sym.load 0 176 8).eval E = _ from
        frame_load (o := 168) K.b0 (hI.word hL hX (u := 168) hW.lenW (by decide)), mul4]
    rw [this, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hst : StackOk st1.data (X.c.S + walkFrame) := (hI1.lh.rtPre hX.geo hrsp).1
  have hap : Apart (s.lvh I).ptr (4 * (s.lvh I).cap.toNat) vp (4 * cap) :=
    apart_of_ne hso.apart.2.1 (hso.live_of_lv (List.mem_append_right _ hb)) hsl (hI1.apart_rest hX hW.src hb)
  have hpos := hW.pos
  have hPre : MemcpyPre st1.data := by
    unfold MemcpyPre
    simp only [hrdi, hrsi, hrdx]
    refine ⟨⟨Nat.zero_le _, hst.2.1, fun i hi ↦ ?_⟩, fun i hi ↦ ?_, fun i hi ↦ hsm i (by omega), ?_, ?_, ?_, ?_⟩
    · obtain ⟨-, -, hmap⟩ := hst
      generalize X.c.S + walkFrame = N at hmap
      have := hmap (N + i) (by omega)
      rw [BitVec.ofNat_add, ← BitVec.add_assoc, BitVec.sub_add_cancel] at this
      rwa [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.sub_zero]
    · rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact hdm _ (by omega)
    · unfold NoWrap at hdn ⊢
      rw [ProverX64V3Clmul.KeccakGkr.toNat_add_of_lt (by omega)]
      omega
    · unfold NoWrap at hsn ⊢
      omega
    · have h1 := apart_win hdn (off := 4 * (s.g.val I).length) (m := 4 * l.length) (by omega) (by omega) hap
      unfold Apart at h1 ⊢
      omega
    · have h1 := (hI1.lh.off_blk hX.geo hb).2.2.1
      have h2 := apart_win hdn (off := 4 * (s.g.val I).length) (m := 4 * l.length) (by omega) (by omega)
        (apart_swap h1)
      rw [hrsp]
      have h2' : Apart ((s.lvh I).ptr + BitVec.ofNat 64 (4 * (s.g.val I).length)) (4 * l.length) (X.c.R - 8#64) 72 := h2
      unfold Apart at h2' ⊢
      omega
  refine run_spec hcp hpc.1 ⟨hPre, hst, .of_rt (hso.callRule hL hrsp hI1.df) (hI1.lh.rtPre hX.geo hrsp) fun q hq ↦ by
      rw [hrdi, hrdx] at hq
      obtain ⟨i, hi, rfl⟩ := InRange.offset hq
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      have hi' : 4 * (s.g.val I).length + i < 4 * (s.lvh I).cap.toNat := by omega
      exact (hso.live_safe (hso.live_of_lv (List.mem_append_right _ hb)) (inRange_off0 hi')).1.1⟩ fun st2 h1 h2 ⟨⟨⟨d, ⟨_, hby, hsd, hsv, _⟩, hsc⟩, hk⟩, hdf⟩ ↦ ?_
  rw [hrdi, hrsi, hrdx] at hby
  rw [hrdi, hrdx] at hsd
  -- a byte of a call's stack is none of the block's
  have hscr : ∀ p, scratch st1.data (X.c.S + walkFrame) p → InRange (linkL X.c).stk.1 ((linkL X.c).S + 8) p :=
    fun p hp ↦ stk_wr (m := st1.data) hX.geo (inRange_mono hp (Nat.le_add_right _ _)) hrsp
  obtain ⟨hs, H⟩ := hI1.lh.spare hX.geo h.le h.full hpos hroom hk fun p hp ↦
    (hsc p fun h' ↦ hp (.inl (hscr p h'))).trans (hsd p fun h' ↦ hp (.inr h'))
  have hI2 : X.In s st2.data := hI1.next hX hs H (fun e ↦ absurd e h0) hdf (hsv .r12 rfl) (hsv .rbx rfl)
    (hsv .r15 rfl)
  refine k st2 ⟨⟨h1.trans hpc.2, by rw [h2, hrsp, BitVec.sub_add_cancel]⟩, hI2, h.le, h.full, h.key,
    (hsv .r13 rfl).trans ((hr .r13 rfl).trans g77), hroom,
    fun _ ↦ (hsv .r14 rfl).trans ((hr .r14 rfl).trans g84), fun _ j hj ↦ ?_⟩
  refine (hW.elems j hj).move fun t ht ↦ ?_
  have hin : 4 * j + t < 4 * l.length := by omega
  have off4 : ∀ a : BitVec 64, a + BitVec.ofNat 64 (4 * j) + BitVec.ofNat 64 t = a + BitVec.ofNat 64 (4 * j + t) :=
    fun a ↦ by rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  rw [off4, off4, ← hI1.rest_get hL hX hW.src (p := vp + BitVec.ofNat 64 (4 * j + t)) (inRange_off0
      (by dsimp only; omega))]
  have hq : ¬ scratch st1.data (X.c.S + walkFrame)
      ((s.lvh I).ptr + BitVec.ofNat 64 (4 * (s.g.val I).length) + BitVec.ofNat 64 (4 * j + t)) := fun h' ↦ by
    refine (hI1.lh.off _ (hX.geo.wr (.inl (hscr _ h')))).2.2 ⟨_, hb, ?_⟩
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact inRange_off0 (by dsimp only; omega)
  rw [hsc _ hq]
  have h3 := hby (4 * j + t) (by simp [NativeRustcX64.bytesOf]; omega)
  rw [show d.get? _ = _ from h3]
  simp only [NativeRustcX64.bytesOf, List.getElem_map, List.getElem_range]
  obtain ⟨b, hb'⟩ := Option.isSome_iff_exists.mp (hsm (4 * j + t) (by omega))
  rw [hb']
  rfl

/-- **The length set** (`2965` to `2968`): the item's list is in the key's links. -/
theorem LX.Got.len (hp : PlacedBut 3626 code X.c.k) (hL : Layout X.c) (hX : X.S) (hW : X.W l vp cap)
    (h : X.Got 2965 s I l st) {f : Nat → List Nat} (hf : X.MapOk f s.mp)
    (k : ∀ s' st', X.Dn (fun c ↦ if c = X.key.toNat then f c ++ l else f c) s' st' → R st') :
    Eventually (step1 Host.exe) R st := by
  have hI := h.inn
  have h0 := hI.lh.mask_ne h.le h.full
  obtain ⟨hA, K⟩ := LX.bkt_cut hL hX hI h.at' h.le h.full h.r13 (C := cCopied) rfl (by lkregs)
  set g := lkG X.c X.it st.data.dmem X.o s.ctrl s.g.mask (gh st.data
      [(46, linkBucket s.ctrl I), (77, st.data.regs.get64 .r13), (84, st.data.regs.get64 .r14)])
  have g46 : g 46 = linkBucket s.ctrl I := lkG_e (by decide)
  have g84 : g 84 = BitVec.ofNat 64 (s.g.val I).length := (lkG_e (by decide)).trans (h.r14 (by decide))
  refine At2.walkB hp hA wCopied ⟨trivial, trivial⟩ ⟨fun st' ⟨hm, hc, hpc⟩ ↦ .done _ ?_, trivial⟩
  set E := cCopied.envAt X.c.k g st.data with hE
  obtain ⟨⟨hrsp, h12, hbx, h15, -⟩, hmem⟩ := wCopied_leaf
  have r16 : E.regions[16]? = some (linkBucket s.ctrl I, 32) := by
    have := K.region (r := 16) (n := 32) rfl
    rwa [g46] at this
  have hroom := h.room
  have hcb : (s.lvh I).cap.toNat < 2 ^ 64 := (s.lvh I).cap.isLt
  have hk := hm.kept_ro K.wf
  have hw : SameOutside st.data.dmem st'.data.dmem (InRange (linkBucket s.ctrl I + BitVec.ofNat 64 24) 8) :=
    fun p hp ↦ hm.sameOutside_ro K.wf p (by
      rintro ⟨w, hw, b, n, hb, h1, h2⟩
      rw [hmem, List.mem_singleton] at hw
      subst hw
      obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj (hb.symm.trans r16))
      exact hp (inRange_add h1 h2))
  have hlen : WordAt st'.data.dmem (linkBucket s.ctrl I + BitVec.ofNat 64 24) 8
      ((s.g.val I).length + l.length) := by
    refine word_of_write hm (o := 24) (n := 8) (v := .bin .add .W64 (.load 0 176 8) (.var 84)) r16 (by decide)
        (fun i hi ↦ ?_) ?_ (by omega)
    · rw [hmem]
      interval_cases i <;> rfl
    · show (BinOp.apply .add .W64 ((Sym.load 0 176 8).eval E) (g 84)).toNat = _
      rw [show (Sym.load 0 176 8).eval E = _ from
        frame_load (o := 168) K.b0 (hI.word hL hX (u := 168) hW.lenW (by decide)), g84,
        ProverX64V3Clmul.Trace.add_apply, ← BitVec.ofNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      omega
  have hb := h.blk hW
  have hT := LH.mem_tblk (ctrl := s.ctrl) (lvh := s.lvh) h0
  -- the elements copied are off the length
  have hel : ElemsAt st'.data.dmem ((s.lvh I).ptr + BitVec.ofNat 64 (4 * (s.g.val I).length)) l := by
    refine (h.el rfl).agree (AgreeAt.of_inRange fun p hp ↦ hw p fun h' ↦ ?_)
    have hTn := (hI.lh.blk hT).2.1
    have hvn := (hI.lh.blk hb).2.1
    have hpw := hI.lh.disj
    rw [lb, List.pairwise_append, tableBlock_eq h0] at hpw
    have hvB : ((s.lvh I).ptr, 4 * (s.lvh I).cap.toNat) ∈ gBlocks s.g s.lvh := by
      rcases List.mem_append.mp hb with hb' | hb'
      · rw [tableBlock_eq h0, List.mem_singleton] at hb'
        refine mem_gBlocks.2 ⟨I, h.le, h.full, ?_⟩
        have hcne : (s.lvh I).cap ≠ 0 := fun e ↦ by
          have h2 := hW.pos
          rw [e] at hroom
          have : (0 : BitVec 64).toNat = 0 := rfl
          omega
        simp only [VecHdr.block, hcne, ↓reduceIte, List.mem_singleton]
      · exact hb'
    refine not_inRange_of_apart' (hpw.2.2 _ (List.mem_singleton_self _) _ hvB) hTn hvn (p := p) ?_
      (inRange_part hvn (by dsimp only; omega) hp)
    rw [bucket_base s.ctrl h.le, BitVec.add_assoc, ← BitVec.ofNat_add] at h'
    have := h.le
    exact inRange_part hTn (by simp only [tblk]; omega) h'
  obtain ⟨hs, H⟩ := hI.lh.extended hX.geo h.le h.full hW.pos hroom hk (fun p hp ↦ hw p fun h' ↦ hp (.inr (.inl h')))
    hlen hel
  have hrep := hI.lh.tab.rep
  have hv := hrep.full I h.le h.full
  refine k ⟨s.σ, s.ctrl, setVal s.g I (s.g.val I ++ l),
    fun k ↦ if k = s.g.key I then some (s.g.val I ++ l) else s.mp k, s.lvh⟩ st' ⟨⟨hpc, K.rsp hm hrsp⟩,
    hI.next hX hs H (fun e ↦ absurd e h0) (hm.df.trans hI.df) ((hm.regs _ _ h12).trans (show g 70 = _ from lkG_e
        (by decide)))
      ((hm.regs _ _ hbx).trans (show g 71 = _ from lkG_e (by decide))) ((hm.regs _ _ h15).trans
          (show g 72 = _ from lkG_e (by decide))), ?_,
    fun i hi hfi ↦ ?_, h0⟩
  · show linksOf (fun k ↦ if k = s.g.key I then some (s.g.val I ++ l) else s.mp k) = _
    rw [linksOf_set, h.key, hf.1]
    funext c
    split
    · rename_i e
      rw [e, ← hf.1, linksOf_some (h.key ▸ hv)]
    · rfl
  · show (if i = I then s.g.val I ++ l else s.g.val i) ≠ []
    split
    · have := hW.pos
      intro e
      rw [(List.append_eq_nil_iff.mp e).2] at this
      exact absurd this (Nat.lt_irrefl 0)
    · rename_i hne
      refine hf.2 (s.g.key i) _ (fun e ↦ hne ?_) (hrep.full i hi hfi)
      exact hrep.uniq i hi I h.le hfi h.full (e.trans h.key.symm)

/-- The bucket's list is the key's links. -/
theorem LX.Hit.short (h : X.Hit s I st) {f : Nat → List Nat} (hf : X.MapOk f s.mp) {n : Nat} (hB : (f X.key.toNat).length + n < 2 ^ 59) :
    (s.g.val I).length + n < 2 ^ 59 := by
  have hv := h.inn.lh.tab.rep.full I h.le h.full
  rw [h.key] at hv
  rwa [← hf.1, linksOf_some hv] at hB

/-- **An item of the segment's own**, from the probe (`2882`) to `2968`: its list appended to its key's links. -/
theorem LX.item_walk (hp : PlacedBut 3626 code X.c.k) (hL : Layout X.c) (hX : X.S) (hW : X.W l vp cap)
    (hr : LinksRehashKept X.c.rt (X.c.S + walkFrame))
    (hrs : ReserveAlloc coreReserveSym 4 4 X.c.rt (X.c.S + walkFrame))
    (hcp : MemcpySpec X.c.rt (X.c.S + walkFrame)) {f : Nat → List Nat} (hf : X.MapOk f s.mp)
    (hB : (f X.key.toNat).length + l.length < 2 ^ 59) {F n pos stride : Nat}
    (h : X.Ml s F n pos stride st) (kS : ∀ st', AllocAbort st' → R st')
    (k : ∀ s' st', X.Dn (fun c ↦ if c = X.key.toNat then f c ++ l else f c) s' st' → R st') :
    Eventually (step1 Host.exe) R st := by
  have hit : ∀ {s' I' st'}, X.MapOk f s'.mp → X.Hit s' I' st' → Eventually (step1 Host.exe) R st' := fun hf' h' ↦
    h'.step hp hL hX hW hrs (h'.short hf' hB) kS fun _ _ _ h1 ↦ h1.copy hp hL hX hW hcp fun _ h2 ↦ h2.len hp hL hX hW hf' k
  have miss : ∀ {s' st'}, X.MapOk f s'.mp → X.Miss s' st' → Eventually (step1 Host.exe) R st' := fun {s' st'} hf' h' ↦
    (LX.slot_walk (R := fun st1 ↦ ∃ I, X.InsW s' I st1) hp hL hX h' fun I _ h1 ↦ ⟨I, h1⟩).bind fun st1 ⟨I, h1⟩ ↦
      (h1.step (R := fun st2 ↦ ∃ s2, X.Hit s2 I st2 ∧ X.MapOk f s2.mp) hp hL hX hW hf' fun s2 _ h2 h3 ↦
        ⟨s2, h2, h3⟩).bind fun st2 ⟨_, h2, h3⟩ ↦ hit h3 h2
  refine (LX.find_walk (s := s) (R := fun st1 ↦ (∃ I, X.Hit s I st1) ∨ X.Miss s st1 ∨ X.NoRoom s st1) hp hL hX
    (fun I _ h1 ↦ .inl ⟨I, h1⟩) (fun _ h1 ↦ .inr (.inl h1)) (fun _ h1 ↦ .inr (.inr h1)) _ _ _ _ _ h).bind
    fun st1 h1 ↦ ?_
  rcases h1 with ⟨I, h1⟩ | h1 | h1
  · exact hit hf h1
  · exact miss hf h1
  · exact h1.step hp hL hX hr hf kS fun _ _ h2 h3 ↦ miss h3 h2

end

end ProverX64V3Clmul.Execute.SegRun.Top.Merge

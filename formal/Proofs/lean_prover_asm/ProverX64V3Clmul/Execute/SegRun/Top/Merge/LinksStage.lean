module

public import ProverX64V3Clmul.Execute.SegRun.Top.Fences
public import ProverX64V3Clmul.Runtime.AllocAbort
public import ProverX64V3Clmul.Runtime.ReserveAlloc
public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.FirstHalf
public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.LinksDone
public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.TakeStep
public import ProverX64V3Clmul.Execute.WalkMem.LinksLt
import all ProverX64V3Clmul.Execute.SegRun.Top.Merge.LinksWalks

/-!
# The links' stage of `segments::run`'s merge (x86-64)

`links_stage`: from output `j`'s links taken next (`2767`, `MidAt`) to the events (`3022`, `LinksOut`), or a stop:

- `TakenAt.loop`: the links taken, as the loop's state (`LoopP.St`) before any item;
- `take_words`: the words the take puts in the frame; `take_group`: the first group of the table taken;
- `links_stage`: no item (the table freed, if it has a block), the first item, or the next group, then the loop.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Merge

open ProverX64V3Clmul.Runtime (AllocAbort)
open ProverX64V3Clmul.Runtime (ReserveAlloc)
open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime

open ProverAsm.Statement.TranscriptTier

open ProverAsm.Statement.RawVec (coreReserveSym)

open ProverAsm.Model.Execute (WalkState Mem)

open ProverAsm.Model.Hints (GPow)

open ProverAsm.Model.Segments (Prediction Arg RawTable SegOut)

open ProverX64V3Clmul.Hints (GPowHdr)

open ProverX64V3Clmul.Execute.ExecOnce.MemDrop (lview tblk block_eq)

open ProverX64V3Clmul.Execute.SegRun

open ProverX64V3Clmul.Execute.SegRun.Worker (notGrpS notGrp_low16 cond_ne16 CtrlAt fullBits of_mem_fullList)

open ProverX64V3Clmul.Execute.SegmentsRun

open ProverX64V3Clmul.Execute.Links (word_of_write LinksRehashKept)

open ProverX64V3Clmul.Execute.WalkMem (walkFrame)

open ProverX64V3Clmul.Execute.SegWalk.Arith.Back.Get (load_of eq64)

@[expose] public section

/-- The table's block and its size, as the take computes them. -/
def ptrS : Sym := .bin .add .W64 (.lit 18446744073709551584)
  (.bin .sub .W64 (.load 13 440 8) (.bin .shl .W64 (.load 13 448 8) (.lit 5)))
def sizeS : Sym := .bin .add .W64 (.lit 49)
  (.bin .add .W64 (.bin .shl .W64 (.load 13 448 8) (.lit 5)) (.load 13 448 8))

/-- **A leaf of the take with items left**: the table's mask, block and size, the segment's own cells and the count `x`
in the frame. -/
def TakeFw (S : SState) (x : Sym) : Prop :=
  (∀ i < 8, findWrite 0 (648 + i) S.mem = some (.load 13 448 8, i) ∧ findWrite 0 (736 + i) S.mem = some (ptrS, i) ∧
    findWrite 0 (744 + i) S.mem = some (sizeS, i) ∧ findWrite 0 (96 + i) S.mem = some (x, i)) ∧
    ∀ i < 4, findWrite 0 (528 + i) S.mem = some (.load 13 512 4, i) ∧
      findWrite 0 (920 + i) S.mem = some (.load 13 516 4, i) ∧ findWrite 0 (696 + i) S.mem = some (.load 13 520 4, i) ∧
      findWrite 0 (688 + i) S.mem = some (.load 13 524 4, i)

instance (S : SState) (x : Sym) : Decidable (TakeFw S x) := inferInstanceAs (Decidable (_ ∧ _))

end

public section

theorem wTake_regs :
    (wTake.S0.reg .rsp = some (.ptr 0 8)) ∧
    (wTake.S7.reg .rsp = some (.ptr 0 0) ∧ wTake.S7.reg .rdi = some ptrS) ∧
    (wTake.S8.reg .rsp = some (.ptr 0 8) ∧ wTake.S8.reg .rax = some (ctzEnd (.load 13 440 8) (notGrpS 17)) ∧
      wTake.S8.reg .r12 = some (blsrS (notGrpS 17)) ∧ wTake.S8.reg .rbx = some (.load 13 440 8) ∧
      wTake.S8.reg .r15 = some (.bin .add .W64 (.load 13 440 8) (.lit 16))) ∧
    wTake.S9.reg .rsp = some (.ptr 0 8) ∧ wTake.S9.reg .r12 = some (notGrpS 17) ∧
      wTake.S9.reg .rbx = some (.load 13 440 8) ∧
      wTake.S9.reg .r15 = some (.bin .add .W64 (.load 13 440 8) (.lit 16)) := by
  decide +kernel

theorem wTake_words : TakeFw wTake.S8 (.bin .sub .W64 (.load 13 464 8) (.lit 1)) ∧
    TakeFw wTake.S9 (.load 13 464 8) := by
  decide +kernel

/-- `ptrS` and `sizeS` of a table that has a block. -/
theorem eval_ptrS [Host] {E : Env} {ctrl : BitVec 64} {m : Nat}
    (h1 : (Sym.load 13 440 8).eval E = ctrl) (h2 : (Sym.load 13 448 8).eval E = BitVec.ofNat 64 m)
    (hm : 33 * (m + 1) + 16 < 2 ^ 64) :
    ptrS.eval E = ctrl - BitVec.ofNat 64 (32 * (m + 1)) ∧ (sizeS.eval E).toNat = 33 * (m + 1) + 16 := by
  have hsh : BinOp.apply .shl .W64 (BitVec.ofNat 64 m) (BitVec.ofNat 64 5) = BitVec.ofNat 64 (32 * m) := by
    have h5 : BinOp.apply .shl .W64 (BitVec.ofNat 64 m) (BitVec.ofNat 64 5) = BitVec.ofNat 64 m <<< 5 := by
      simp [BinOp.apply, low, ext, shiftCount, shiftMask]
    rw [h5]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega
  constructor
  · show BinOp.apply .add .W64 (BitVec.ofNat 64 18446744073709551584) (BinOp.apply .sub .W64
      ((Sym.load 13 440 8).eval E) (BinOp.apply .shl .W64 ((Sym.load 13 448 8).eval E) (BitVec.ofNat 64 5))) = _
    rw [h1, h2, hsh, ProverX64V3Clmul.Trace.add_apply, sub_apply64, show 32 * (m + 1) = 32 * m + 32 by omega,
      BitVec.ofNat_add]
    generalize BitVec.ofNat 64 (32 * m) = y
    bv_omega
  · show (BinOp.apply .add .W64 (BitVec.ofNat 64 49) (BinOp.apply .add .W64 (BinOp.apply .shl .W64
      ((Sym.load 13 448 8).eval E) (BitVec.ofNat 64 5)) ((Sym.load 13 448 8).eval E))).toNat = _
    rw [h2, hsh, ProverX64V3Clmul.Trace.add_apply, ProverX64V3Clmul.Trace.add_apply, ← BitVec.ofNat_add,
      ← BitVec.ofNat_add, BitVec.toNat_ofNat]
    omega

variable [Host] {c : Ctx} {i : Nat} {s t yp : WalkState GPow} {p : Prediction Arg} {n j : Nat}
  {es' : List ProverAsm.Model.Trace.Emit} {bl own ab : List Region} {tb : Option GPowHdr}
  {σ : RtState} {st : MachineState} {d0 : DataMem} {ctrl : BitVec 64} {T : RawTable (List Nat)} {lvh : Nat → VecHdr}

/-- **The links taken, as the loop's state** before any item. -/
theorem TakenAt.loop [ObPin] (h : TakenAt c i s t yp p n j es' bl own ab σ tb d0 ctrl T lvh st)
    (hkit : ∀ b ∈ ab, ∀ q, InRange b.1 b.2 q → ¬ InRegions c.KS.ro q ∧ ¬ c.KS.reads q) :
    ∃ (s' : WalkState GPow) (gs : List SegOut) (w : WalkState GPow) (g : SegOut) (ob : BitVec 64)
      (obl : Nat → List Region),
      let P : LoopP := ⟨c, s, t, yp, p, n, j, es', own, ab, ctrl, T, lvh, s', gs, w, g, ob, obl⟩
      P.St i bl σ tb (P.left 0) (P.mem 0) st ∧ (∀ q, InRegions (P.left 0) q → st.data.dmem.get? q = d0.get? q) ∧
        P.Ok0 d0 ∧ TableHdrAt d0 (slot ob j + 440#64) ctrl T ∧ WordAt d0 (c.R + 176#64) 8 (slot ob j).toNat ∧
        WordAt d0 (slot ob j + 512#64) 4 P.seg.own.1.1 ∧ WordAt d0 (slot ob j + 516#64) 4 P.seg.own.1.2 ∧
        WordAt d0 (slot ob j + 520#64) 4 P.seg.own.2.1 ∧ WordAt d0 (slot ob j + 524#64) 4 P.seg.own.2.2 := by
  obtain ⟨s', gs, w, g, ob, obl, hO, ⟨h176, o1, o2, o3, o4⟩, hLk, hG, hmg, hobj⟩ := h.model
  refine ⟨s', gs, w, g, ob, obl, ?_⟩
  intro P
  have e0 : P.mem 0 = ensured w.1 g := by
    unfold LoopP.mem LoopP.links
    rw [List.take_zero, linksTo_nil]
  have hlt : ∀ k, ∀ q ∈ (ensured w.1 g).links k, q < (ensured w.1 g).used := by
    obtain ⟨_, _, _, _, _, _, _, hM, -⟩ := id hobj
    exact hM.full.linksLt
  have hu : g.2.1.used ≤ (ensured w.1 g).used := by
    unfold ensured
    split
    · rw [Mem.used_ensure]
      omega
    · omega
  have hseg := WalkMem.linksLt_runSegs hO.segs (List.mem_of_getElem? hO.gj')
  exact ⟨⟨h.env, h.aEnd, h.held, h.next, hO, by rw [e0]; exact hobj⟩, fun q hq ↦ h.same q (.inl hq),
    ⟨h.passE, hkit, takenTab_of hLk hG h.vecs, hmg, hlt, fun k q hq ↦ Nat.lt_of_lt_of_le (hseg k q hq) hu⟩,
    hLk.hdr, h176, o1, o2, o3, o4⟩

/-- **The links' stage**: from output `j`'s links taken next (`2767`) to the events (`3022`), or a stop. -/
theorem links_stage [ObPin] (C : Callees c) (hr : LinksRehashKept c.rt (c.S + walkFrame))
    (hrs : ReserveAlloc coreReserveSym 4 4 c.rt (c.S + walkFrame)) (hcp : MemcpySpec c.rt (c.S + walkFrame))
    (h : MidAt c s t yp p n j es' bl own ab σ tb st) :
    Eventually (step1 Host.exe) (fun st' ↦ AllocAbort st' ∨ LinksOut c s t yp p n j es' own ab st') st := by
  have hL := C.layout
  have hK := C.kit
  obtain ⟨it, g, hg, hA⟩ := h.mid.toTake hL hK
  obtain ⟨h176, h47, -, -⟩ := id hA.p
  have hR : cTake.regions g = Top.baseRegions c ++ ((g 45, 584) :: _) := regions_of (C := cTake)
    (rest := [outR, (95, 8), (96, 16), (46, 32), (47, 16)]) hg rfl
  set E := cTake.envAt c.k g st.data with hE
  have r0 : E.regions[0]? = some (c.R - 8#64, 2456) := show (cTake.regions g)[0]? = _ by rw [hR]; rfl
  have r13 : E.regions[13]? = some (g 45, 584) := show (cTake.regions g)[13]? = _ by rw [hR]; rfl
  have b0 : E.base 0 = c.R - 8#64 := Env.base_eq r0
  have b13 : E.base 13 = g 45 := Env.base_eq r13
  have b17 : E.base 17 = g 47 := Env.base_eq (n := 16) (show (cTake.regions g)[17]? = _ by rw [hR]; rfl)
  -- the links taken, at a leaf's memory
  have take : ∀ {S : SState} {st1 : MachineState}, Match E S st1.data → TakeLeaf S → ∀ {i' : Nat} {st2 : MachineState},
      st2.data.dmem = st1.data.dmem → st2.data.df = false → c.At i' st2 →
      ∃ P : LoopP, P.c = c ∧ P.s = s ∧ P.t = t ∧ P.yp = yp ∧ P.p = p ∧ P.n = n ∧ P.j = j ∧ P.es' = es' ∧ P.own ⊆ own ∧
        P.ab = ab ∧ P.St i' bl σ tb (P.left 0) (P.mem 0) st2 ∧
        (∀ q, InRegions (P.left 0) q → st2.data.dmem.get? q = st.data.dmem.get? q) ∧ P.Ok0 st.data.dmem ∧
        TableHdrAt st.data.dmem (g 45 + 440#64) P.ctrl P.T ∧ WordAt st.data.dmem (g 45 + 512#64) 4 P.seg.own.1.1 ∧
        WordAt st.data.dmem (g 45 + 516#64) 4 P.seg.own.1.2 ∧ WordAt st.data.dmem (g 45 + 520#64) 4 P.seg.own.2.1 ∧
        WordAt st.data.dmem (g 45 + 524#64) 4 P.seg.own.2.2 := fun {S st1} hm hS {i' st2} hd hdf hat ↦ by
    obtain ⟨ctrl, T, lvh, own', hsub, -, -, hT⟩ := take_leaf hL hK h.mid h.held h.next hg hA hm hS hd hdf hat
    obtain ⟨s', gs, w, g', ob, obl, h1, h2, h3, h4, h5, h6⟩ := hT.loop h.kitOff
    have e : slot ob j = g 45 := BitVec.eq_of_toNat_eq (h5.2.symm.trans h176.2)
    rw [e] at h4 h6
    exact ⟨⟨c, s, t, yp, p, n, j, es', own', ab, ctrl, T, lvh, s', gs, w, g', ob, obl⟩, rfl, rfl, rfl, rfl, rfl, rfl,
        rfl,
      rfl, hsub, rfl, h1, h2, h3, h4, h6⟩
  -- the table's words, as the walk loads them
  have vals : ∀ {ctrl : BitVec 64} {T : RawTable (List Nat)}, TableHdrAt st.data.dmem (g 45 + 440#64) ctrl T →
      (Sym.load 13 440 8).eval E = ctrl ∧ (Sym.load 13 448 8).eval E = BitVec.ofNat 64 T.mask ∧
        (Sym.load 13 464 8).eval E = BitVec.ofNat 64 T.items ∧ T.mask < 2 ^ 64 ∧ T.items < 2 ^ 64 ∧ g 47 = ctrl :=
    fun {ctrl T} hT ↦ by
      have w1 := hT.mask
      have w2 := hT.items
      rw [BitVec.add_assoc] at w1 w2
      exact ⟨(load_of (env := E) b13 hT.ptr).trans (ProverX64V3Clmul.Trace.ofNat_toNat' _), load_of (env := E) b13 w1,
        load_of (env := E) b13 w2, wordAt8_lt w1, wordAt8_lt w2, BitVec.eq_of_toNat_eq (h47.2.symm.trans hT.ptr.2)⟩
  have sp : ∀ {S : SState} {st' : MachineState} {o : Int}, Match E S st'.data → S.reg .rsp = some (.ptr 0 o) →
      rspOf st'.data = c.R - 8#64 + BitVec.ofInt 64 o := fun {S st' o} hm hS ↦ by
    refine (hm.regs .rsp _ hS).trans ?_
    show E.base 0 + BitVec.ofInt 64 o = _
    rw [b0]
  have sp8 : ∀ {S : SState} {st' : MachineState}, Match E S st'.data → S.reg .rsp = some (.ptr 0 8) →
      rspOf st'.data = c.R := fun hm hS ↦ (sp hm hS).trans (BitVec.sub_add_cancel _ _)
  have df1 : ∀ {S : SState} {st' : MachineState}, Match E S st'.data → st'.data.df = false :=
    fun hm ↦ hm.df.trans h.mid.env.base.df
  -- a leaf the conditions exclude or without an item: the mask is zero just with no full bucket
  have done : ∀ {st' : MachineState} (P : LoopP), P.c = c → P.s = s → P.t = t → P.yp = yp → P.p = p → P.n = n →
      P.j = j →
      P.es' = es' → P.own ⊆ own → P.ab = ab → P.Ok0 st.data.dmem → ∀ {v : Nat} {bl : List Region} {σ : RtState}
        {tb : Option GPowHdr}, (lview P.T).fullList.length ≤ v → P.St 3022 bl σ tb [] (P.mem v) st' →
      Eventually (step1 Host.exe) (fun st' ↦ AllocAbort st' ∨ LinksOut c s t yp p n j es' own ab st') st' := by
    intro st' P e1 e2 e3 e4 e5 e6 e7 e8 hsub e9 hP v bl σ tb hv hS
    subst e1 e2 e3 e4 e5 e6 e7 e8 e9
    exact .done _ (.inr (hS.events hL hP hv hsub))
  -- the loop from a state that has an item or a group
  have frame : ∀ {S : SState} {st' : MachineState}, Match E S st'.data → ∀ {o k v : Nat} {x : Sym}, o + 8 + k ≤ 2456 →
      (∀ i < k, findWrite 0 (o + 8 + i) S.mem = some (x, i)) → (x.eval E).toNat = v → v < 256 ^ k →
      WordAt st'.data.dmem (c.R + BitVec.ofNat 64 o) k v := fun {S st'} hm {o k v x} ho hf hx hv ↦ by
    have h := word_of_write hm (o := o + 8) (n := k) r0 ho hf hx hv
    rwa [frame_add] at h
  -- the frame's words the loop reads
  have words : ∀ {S : SState} {st' : MachineState} {x : Sym} (P : LoopP), P.c = c → Match E S st'.data → TakeFw S x →
      TableHdrAt st.data.dmem (g 45 + 440#64) P.ctrl P.T → P.T.mask ≠ 0 → P.T.items = (lview P.T).fullList.length →
      33 * (P.T.mask + 1) + 16 < 2 ^ 64 →
      WordAt st.data.dmem (g 45 + 512#64) 4 P.seg.own.1.1 → WordAt st.data.dmem (g 45 + 516#64) 4 P.seg.own.1.2 →
      WordAt st.data.dmem (g 45 + 520#64) 4 P.seg.own.2.1 → WordAt st.data.dmem (g 45 + 524#64) 4 P.seg.own.2.2 →
      ∀ {k : Nat}, (x.eval E).toNat = (lview P.T).fullList.length - k →
      P.Words st'.data.dmem ∧ LeftW P.c P.T k st'.data.dmem := by
    intro S st' x P e hm hS hT hm0 hit hsz o1 o2 o3 o4 k hx
    subst e
    obtain ⟨v1, v2, v3, l2, l3, -⟩ := vals hT
    obtain ⟨p1, p2⟩ := eval_ptrS v1 v2 hsz
    have u4 : ∀ {o v : Nat}, WordAt st.data.dmem (g 45 + BitVec.ofNat 64 o) 4 v →
        ((Sym.load 13 o 4).eval E).toNat = v ∧ v < 256 ^ 4 := fun {o v} hw ↦ by
      have hl := word4_lt hw
      refine ⟨?_, hl⟩
      rw [show (Sym.load 13 o 4).eval E = _ from load_of (env := E) b13 hw, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (Nat.lt_trans hl (by decide))]
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
    · exact frame (o := 640) (k := 8) hm (by decide) (fun i hi ↦ (hS.1 i hi).1)
        (by rw [v2, BitVec.toNat_ofNat, Nat.mod_eq_of_lt l2]) l2
    · exact frame (o := 728) (k := 8) hm (by decide) (fun i hi ↦ (hS.1 i hi).2.1) (congrArg BitVec.toNat p1)
        (BitVec.isLt _)
    · exact frame (o := 736) (k := 8) hm (by decide) (fun i hi ↦ (hS.1 i hi).2.2.1) p2 hsz
    · exact frame (o := 520) (k := 4) hm (by decide) (fun i hi ↦ (hS.2 i hi).1) (u4 (o := 512) o1).1 (u4
        (o := 512) o1).2
    · exact frame (o := 912) (k := 4) hm (by decide) (fun i hi ↦ (hS.2 i hi).2.1) (u4 (o := 516) o2).1
        (u4 (o := 516) o2).2
    · exact frame (o := 688) (k := 4) hm (by decide) (fun i hi ↦ (hS.2 i hi).2.2.1) (u4 (o := 520) o3).1
        (u4 (o := 520) o3).2
    · exact frame (o := 680) (k := 4) hm (by decide) (fun i hi ↦ (hS.2 i hi).2.2.2) (u4 (o := 524) o4).1
        (u4 (o := 524) o4).2
    · exact frame (o := 88) (k := 8) hm (by decide) (fun i hi ↦ (hS.1 i hi).2.2.2) hx (by
        have : (lview P.T).fullList.length < 2 ^ 64 := hit ▸ l3
        show _ < 2 ^ 64
        omega)
  -- the iterator's start
  have scan : ∀ (P : LoopP), P.Ok0 st.data.dmem → g 47 = P.ctrl → (Sym.load 13 440 8).eval E = P.ctrl →
      ∀ it' : Nat → BitVec 64, it' 70 = (notGrpS 17).eval E → it' 71 = (Sym.load 13 440 8).eval E →
        it' 72 = (Sym.bin .add .W64 (.load 13 440 8) (.lit 16)).eval E → LScan P.T P.ctrl it' 0 0 0 :=
    fun P hP h47 v1 it' h70 h71 h72 ↦ by
      refine LScan.start ?_ (h71.trans v1) ?_
      · rw [h70]
        refine notGrp_low16 (t := lview P.T) hP.tab.shape (Nat.zero_le _) fun u hu ↦ ?_
        show st.data.dmem.get? (E.base 17 + BitVec.ofNat 64 u) = _
        rw [b17, h47, Nat.mul_zero, Nat.zero_add]
        exact hP.tab.bytes u (by omega)
      · rw [h72]
        show BinOp.apply .add .W64 ((Sym.load 13 440 8).eval E) (BitVec.ofNat 64 16) = _
        rw [v1, ProverX64V3Clmul.Trace.add_apply]
  -- a table with a block is not too large
  have size : ∀ {P : LoopP} {i' : Nat} {bl : List Region} {σ : RtState} {tb : Option GPowHdr} {st2 : MachineState},
      P.St i' bl σ tb (P.left 0) (P.mem 0) st2 → P.T.mask ≠ 0 → 33 * (P.T.mask + 1) + 16 < 2 ^ 64 :=
    fun {P i' bl σ tb st2} hS h0 ↦ by
      have hb : tblk P.ctrl P.T.mask ∈ P.left 0 := by
        rw [P.left_eq h0]
        exact List.mem_cons_self
      have := (hS.env.base.sofar.apart.2.2 _ (hS.env.base.sofar.live_of_lv
        (List.mem_append_right _ (List.mem_append_right _ hb)))).2.2.2.1
      simp only [tblk] at this
      omega
  -- a test of a word for zero
  have z0 : ∀ {x : Sym} {n : Nat} {b : Bool}, x.eval E = BitVec.ofNat 64 n → n < 2 ^ 64 →
      (SBool.cmp .eq .W64 x (.lit 0)).eval E = b → (n = 0 ↔ b = true) := fun {x n b} hx hn hb ↦ by
    subst hb
    show _ ↔ CmpOp.apply .eq .W64 (x.eval E) (BitVec.ofNat 64 0) = true
    rw [hx, eq64 hn (by norm_num), decide_eq_true_eq]
  obtain ⟨l0, l1, l2, l3, l4, l5, l6, l7, l8, l9⟩ := wTake_leaf
  obtain ⟨g0, g7, g8, g9⟩ := wTake_regs
  -- a table's mask and items at `Mid`, from any leaf's state
  have tab : ∀ {S : SState} {st1 : MachineState}, Match E S st1.data → TakeLeaf S → ∃ (T : RawTable (List Nat)),
      (Sym.load 13 448 8).eval E = BitVec.ofNat 64 T.mask ∧ (Sym.load 13 464 8).eval E = BitVec.ofNat 64 T.items ∧
        T.mask < 2 ^ 64 ∧ T.items < 2 ^ 64 ∧ (T.mask = 0 → T.items = 0) := fun {S st1} hm hS ↦ by
    obtain ⟨P, -, -, -, -, -, -, -, -, -, -, -, -, hP, hT, -⟩ := take hm hS (i' := 2767)
      (st2 := { st with data := { st.data with dmem := st1.data.dmem } }) rfl h.mid.env.base.df h.mid.env.base.at'
    obtain ⟨-, v2, v3, l2, l3, -⟩ := vals hT
    refine ⟨P.T, v2, v3, l2, l3, fun h0 ↦ ?_⟩
    rw [hP.tab.items, List.length_eq_zero_iff, List.eq_nil_iff_forall_not_mem]
    intro y hy
    obtain ⟨h1, h2⟩ := of_mem_fullList hy
    exact hP.tab.empty h0 y h1 h2
  refine At2.walkB C.code hA wTake ⟨trivial, trivial, rfl, trivial, trivial, trivial, trivial, rfl, trivial, trivial,
      trivial⟩
    ⟨fun st' ⟨hm, hc, hpc⟩ ↦ ?_, fun st' ⟨hm, hc, hpc⟩ ↦ ?_, fun st' ⟨hm, hc, hpc⟩ ↦ ?_, fun st' ⟨hm, hc, hpc⟩ ↦ ?_,
      fun st' ⟨hm, hc, hpc⟩ ↦ ?_, fun st' ⟨hm, hc, hpc⟩ ↦ ?_, fun st' ⟨hm, hc, hpc⟩ ↦ ?_, fun st' ⟨hm, hc, hpc⟩ ↦ ?_,
      fun st' ⟨hm, hc, hpc⟩ ↦ ?_, fun st' ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  · -- the empty table
    obtain ⟨P, e1, e2, e3, e4, e5, e6, e7, e8, hsub, e9, hS, -, hP, hT, -⟩ := take hm l0 rfl (df1 hm)
      ⟨hpc, sp8 hm g0⟩
    obtain ⟨-, v2, v3, l2, l3, -⟩ := vals hT
    have h0 := (z0 v2 l2 hc.1).mpr rfl
    have hi := (cond_test0 v3 l3 hc.2.1).mpr rfl
    have hf : (lview P.T).fullList.length = 0 := hP.tab.items.symm.trans hi
    have hl : P.left 0 = [] := by
      unfold LoopP.left leftBlocks
      rw [List.length_eq_zero_iff.mp hf, List.drop_nil, List.flatMap_nil, List.append_nil, h0]
      rfl
    rw [hl] at hS
    exact done P e1 e2 e3 e4 e5 e6 e7 e8 hsub e9 hP (Nat.le_of_eq hf) hS
  · obtain ⟨T, v2, -, l2, -⟩ := tab hm l1
    exact absurd ((z0 v2 l2 hc.2.1).mp ((cond_test0 v2 l2 hc.2.2.2.1).mpr rfl)) (by decide)
  · obtain ⟨T, v2, -, l2, -⟩ := tab hm l2
    exact absurd ((z0 v2 l2 hc.2.1).mp ((cond_test0 v2 l2 hc.2.2.2.1).mpr rfl)) (by decide)
  · obtain ⟨T, v2, v3, l2, l3', he⟩ := tab hm l3
    exact absurd ((cond_test0 v3 l3' hc.2.1).mp (he ((cond_test0 v2 l2 hc.2.2.1).mpr rfl))) (by decide)
  · obtain ⟨T, v2, v3, l2, l3', he⟩ := tab hm l4
    exact absurd ((cond_test0 v3 l3' hc.2.1).mp (he ((cond_test0 v2 l2 hc.2.2.1).mpr rfl))) (by decide)
  · obtain ⟨T, v2, -, l2, -⟩ := tab hm l5
    exact absurd ((cond_test0 v2 l2 hc.2.2.1).mp ((z0 v2 l2 hc.1).mpr rfl)) (by decide)
  · -- a size of zero: none
    obtain ⟨P, -, -, -, -, -, -, -, -, -, -, hS, -, hP, hT, -⟩ := take hm l6 (i' := 2767)
      (st2 := { st with data := { st.data with dmem := st'.data.dmem } }) rfl h.mid.env.base.df h.mid.env.base.at'
    obtain ⟨v1, v2, -, l2, -, -⟩ := vals hT
    have h0 : P.T.mask ≠ 0 := fun h0 ↦ absurd ((z0 v2 l2 hc.2.1).mp h0) (by decide)
    obtain ⟨-, p2⟩ := eval_ptrS v1 v2 (size hS h0)
    have h1 := (z0 (x := sizeS) (ProverX64V3Clmul.Trace.ofNat_toNat' _).symm (BitVec.isLt _) hc.1).mpr rfl
    omega
  · -- no item: the table freed
    obtain ⟨P, e1, e2, e3, e4, e5, e6, e7, e8, hsub, e9, hS, -, hP, hT, -⟩ := take hm l7 (i' := 2767)
      (st2 := { st with data := { st.data with dmem := st'.data.dmem } }) rfl h.mid.env.base.df h.mid.env.base.at'
    obtain ⟨v1, v2, v3, l2, l3, -⟩ := vals hT
    have h0 : P.T.mask ≠ 0 := fun h0 ↦ absurd ((z0 v2 l2 hc.2.1).mp h0) (by decide)
    have hi := (cond_test0 v3 l3 hc.2.2.1).mpr rfl
    have hf : (lview P.T).fullList.length = 0 := hP.tab.items.symm.trans hi
    have hl : P.left 0 = [] ++ tblk P.ctrl P.T.mask :: [] := by
      rw [P.left_eq h0]
      unfold leftBlocks
      rw [List.length_eq_zero_iff.mp hf]
      rfl
    obtain ⟨p1, -⟩ := eval_ptrS v1 v2 (size hS h0)
    rw [hl] at hS
    subst e1
    refine hS.free hL hK C.free rfl (df1 hm) ((sp hm g7.1).trans (BitVec.add_zero _))
      ((hm.regs .rdi _ g7.2).trans p1) hpc.1 hpc.2 fun σ' st2 h2 _ _ _ ↦
        done P rfl e2 e3 e4 e5 e6 e7 e8 hsub e9 hP (Nat.le_of_eq hf) h2
  · -- the first item in the first group
    obtain ⟨a1, a2, a3, a4, a5⟩ := g8
    obtain ⟨P, e1, e2, e3, e4, e5, e6, e7, e8, hsub, e9, hS, hsame, hP, hT, o1, o2, o3, o4⟩ := take hm l8 rfl (df1 hm)
      ⟨hpc, sp8 hm a1⟩
    obtain ⟨v1, v2, v3, l2, l3, h47'⟩ := vals hT
    have h0 : P.T.mask ≠ 0 := fun h0 ↦ absurd ((cond_test0 v2 l2 hc.2.2.1).mp h0) (by decide)
    have hi : P.T.items ≠ 0 := fun hi ↦ absurd ((cond_test0 v3 l3 hc.2.1).mp hi) (by decide)
    have hit := hP.tab.items
    have hv : 0 < (lview P.T).fullList.length := by omega
    let it0 : Nat → BitVec 64 := fun k ↦ if k = 70 then (notGrpS 17).eval E else if k = 71 then
      (Sym.load 13 440 8).eval E else (Sym.bin .add .W64 (.load 13 440 8) (.lit 16)).eval E
    have hsc := scan P hP h47' v1 it0 rfl rfl rfl
    have hnz : (it0 70).toNat % 2 ^ 16 ≠ 0 := (cond_ne16 (x := notGrpS 17) hc.1).mpr rfl
    obtain ⟨h1, -, -, h2⟩ := hsc.item (g' := gh st'.data []) hv hnz ((hm.regs .r12 _ a3).trans rfl)
      ((hm.regs .rbx _ a4).trans rfl) ((hm.regs .r15 _ a5).trans rfl)
    obtain ⟨hW, h88⟩ := words P e1 hm wTake_words.1 hT h0 hit (size hS h0) o1 o2 o3 o4 (k := 1) (by
      show (BinOp.apply .sub .W64 ((Sym.load 13 464 8).eval E) (BitVec.ofNat 64 1)).toNat = _
      rw [v3, sub_apply64, BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, ← hit]
      omega)
    subst e1
    refine ((P.loop C.code hL hK C.table0 C.free hr hrs hcp ⟨hP, h0⟩ (fun _ ↦ .inl) fun v bl σ tb st3 hv3 h3 ↦
      done P rfl e2 e3 e4 e5 e6 e7 e8 hsub e9 hP hv3 h3).2 0 0 _ _ st' ⟨⟨_, _, _, hS, hsame, hW, h88⟩, h2, h1, ?_⟩)
    have hb := hsc.bucket hnz
    refine (hm.regs .rax _ a2).trans ?_
    rw [← hb]
    show BinOp.apply .sub .W64 ((Sym.load 13 440 8).eval E) (BinOp.apply .shl .W32 (UnOp.apply .ctz .W32
      ((notGrpS 17).eval E)) (BitVec.ofNat 64 5)) = _
    generalize hy : BinOp.apply .sub .W64 ((Sym.load 13 440 8).eval E) _ = y
    show y = BinOp.apply .sub .W64 (BinOp.apply .sub .W64 (it0 71) (BinOp.apply .shl .W32
      (UnOp.apply .ctz .W32 (it0 70)) (BitVec.ofNat 64 5))) (BitVec.ofNat 64 32) + 32#64
    rw [show BinOp.apply .sub .W64 (it0 71) (BinOp.apply .shl .W32 (UnOp.apply .ctz .W32 (it0 70))
        (BitVec.ofNat 64 5)) =
      y from hy, sub_apply64, show BitVec.ofNat 64 32 = 32#64 from rfl, BitVec.sub_add_cancel]
  · -- no item in the first group
    obtain ⟨a1, a3, a4, a5⟩ := g9
    obtain ⟨P, e1, e2, e3, e4, e5, e6, e7, e8, hsub, e9, hS, hsame, hP, hT, o1, o2, o3, o4⟩ := take hm l9 rfl (df1 hm)
      ⟨hpc, sp8 hm a1⟩
    obtain ⟨v1, v2, v3, l2, l3, h47'⟩ := vals hT
    have h0 : P.T.mask ≠ 0 := fun h0 ↦ absurd ((cond_test0 v2 l2 hc.2.2.1).mp h0) (by decide)
    have hi : P.T.items ≠ 0 := fun hi ↦ absurd ((cond_test0 v3 l3 hc.2.1).mp hi) (by decide)
    have hit := hP.tab.items
    have hv : 0 < (lview P.T).fullList.length := by omega
    have hsc := scan P hP h47' v1 (gh st'.data []) (hm.regs .r12 _ a3) (hm.regs .rbx _ a4) (hm.regs .r15 _ a5)
    obtain ⟨hW, h88⟩ := words P e1 hm wTake_words.2 hT h0 hit (size hS h0) o1 o2 o3 o4 (k := 0) (by
      rw [v3, BitVec.toNat_ofNat, Nat.mod_eq_of_lt l3, hit]
      rfl)
    subst e1
    obtain ⟨hhead, hitem⟩ := P.loop C.code hL hK C.table0 C.free hr hrs hcp ⟨hP, h0⟩ (fun _ ↦ .inl)
      fun v bl σ tb st3 hv3 h3 ↦ done P rfl e2 e3 e4 e5 e6 e7 e8 hsub e9 hP hv3 h3
    refine LoopP.Group.walk C.code hL hK ⟨hP, h0⟩ (fun G j0 x st3 h3 ↦ hitem 0 G j0 x st3 h3) (P.T.mask + 1) 0 0 st'
      (by omega) ⟨⟨_, _, _, hS, hsame, hW, h88⟩, hsc, hv, ?_⟩
    rw [hm.regs .r12 _ a3]
    by_contra hn
    exact absurd ((cond_ne16 (x := notGrpS 17) hc.1).mp hn) (by decide)

end

#guard_axioms links_stage

end ProverX64V3Clmul.Execute.SegRun.Top.Merge

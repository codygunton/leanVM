module

public import ProverX64V3Clmul.Execute.SegRun.Top.Fences
public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.LinksCut
public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.LinksLeaves
public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.LinksState
public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.TakeStep
public import ProverX64V3Clmul.Execute.Links.Insert
import all ProverX64V3Clmul.Execute.SegRun.Top.Merge.LinksWalks

/-!
# `merge`'s links in `segments::run` (x86-64): the iterator over the table taken

- `loopW`, `limF`: the frame's words the loop writes; `Cur.frameWr`: what a leaf that writes only them leaves;
- `LoopP.Ok`: what the loop knows of its table and of the model; `LoopP.At`: its state; `LoopP.At.wr`: across a leaf;
- `LoopP.Head` (`2822`), `LoopP.Group` (`2829`), `LoopP.Item` (`2848`): the iterator at its cuts;
- `LoopP.St.free`: `free` of one of the function's other blocks;
- `LoopP.Head.walk`: to the next item, or to `3022` with the table freed.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Merge

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime

open ProverAsm.Statement.TranscriptTier

open ProverAsm.Model.Execute (WalkState Mem)

open ProverAsm.Model.Hints (GPow)

open ProverAsm.Model.Segments (Prediction Arg SegOut RawTable segMerge)

open ProverX64V3Clmul.Hints (GPowHdr inRange_off0)

open ProverX64V3Clmul.KeccakGkr (Frame Frame.of_postRel Frame.mono)

open ProverX64V3Clmul.Execute.ExecOnce.MemDrop (lview block_eq tblk align16)

open ProverX64V3Clmul.Execute.SegRun

open ProverX64V3Clmul.Execute.SegRun.Worker (of_mem_fullList mergeGrpS grpMaskS mergeGrp_low16 cond_merge16 cond_ne16
  CtrlAt fullBits)

open ProverX64V3Clmul.Execute.SegmentsRun

open ProverX64V3Clmul.Execute.Links (word_of_write)

open ProverX64V3Clmul.Execute.WalkMem (walkFrame)

open ProverX64V3Clmul.Execute.SegWalk (AgreeAt)

open ProverX64V3Clmul.Execute.SegWalk.Arith.Back.Get (load_of eq64)

@[expose] public section

/-- The frame's words the loop writes: the items left (`88`), an item's `Vec` (`168`, `288`, `296`) and its key's `h2`
(`648`), the iterator (`1024` to `1088`). -/
def loopW : List (Nat × Nat) := [(88, 8), (168, 8), (288, 16), (648, 8), (1024, 64)]

/-- The same words at the templates' region `0`, and a call's return address. -/
def limF : List (Nat × Nat × Nat) := [(0, 0, 8), (0, 96, 104), (0, 176, 184), (0, 296, 312), (0, 656, 664), (0, 1032,
    1096)]

/-- The mask with its lowest bit cleared (R12). -/
def blsrS (x : Sym) : Sym := .bin .and .W32 x (.bin .sub .W32 x (.lit 1))

/-- The end of the bucket the mask `x` gives, `e` the group's buckets' end. -/
def ctzEnd (e x : Sym) : Sym := .bin .sub .W64 e (.bin .shl .W32 (.un .ctz .W32 x) (.lit 5))

/-- One item off the count. -/
def takenS : Sym := .bin .sub .W64 (.load 0 96 8) (.lit 1)

/-- **A leaf that writes the loop's words**, with the registers `rs`, the count `x` at the frame's word `88`. -/
def LeafN (S : SState) (rs : List (Reg64 × Sym)) (x : Sym) : Prop :=
  writesWithin S limF = true ∧ S.reg .rsp = some (.ptr 0 8) ∧ (∀ p ∈ rs, S.reg p.1 = some p.2) ∧
    ∀ i < 8, findWrite 0 (96 + i) S.mem = some (x, i)

instance (S : SState) (rs : List (Reg64 × Sym)) (x : Sym) : Decidable (LeafN S rs x) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- The next group's buckets' end and the group after it. -/
def nextEnd : Sym := .bin .add .W64 (.lit 18446744073709551104) (.var 71)
def nextGrp : Sym := .bin .add .W64 (.lit 16) (.var 72)

/-- The items left, at the frame's word `88`. -/
def LeftW [Host] (c : Ctx) (T : RawTable (List Nat)) (v : Nat) (d : DataMem) : Prop :=
  WordAt d (c.R + 88#64) 8 ((lview T).fullList.length - v)

namespace LoopP

variable [Host] (P : LoopP)

/-- **The frame's words fixed in the loop**: the table's mask (`640`), its block (`728`) and size (`736`), the segment's
own cells (`520`, `912`, `688`, `680`). -/
structure Words (d : DataMem) : Prop where
  mask : WordAt d (P.c.R + 640#64) 8 P.T.mask
  ptr : WordAt d (P.c.R + 728#64) 8 (P.ctrl - BitVec.ofNat 64 (32 * (P.T.mask + 1))).toNat
  size : WordAt d (P.c.R + 736#64) 8 (33 * (P.T.mask + 1) + 16)
  lo1 : WordAt d (P.c.R + 520#64) 4 P.seg.own.1.1
  hi1 : WordAt d (P.c.R + 912#64) 4 P.seg.own.1.2
  lo2 : WordAt d (P.c.R + 688#64) 4 P.seg.own.2.1
  hi2 : WordAt d (P.c.R + 680#64) 4 P.seg.own.2.2

/-- **What the links' stage knows**: the table taken as it was in the memory `d0` at `Mid`; the model's merge from
there;
every link leads below `used`. -/
structure Ok0 (d0 : DataMem) : Prop where
  passE : PassE P.c P.p P.n P.yp P.es'
  kitOff : ∀ b ∈ P.ab, ∀ q, InRange b.1 b.2 q → ¬ InRegions P.c.KS.ro q ∧ ¬ P.c.KS.reads q
  tab : TakenTab P.T P.ctrl P.lvh P.g.2.1.links d0
  mg : segMerge P.w P.g P.p (bnd P.n P.c.threads P.j) (lastOf P.j P.gs.length) =
    mergeRest (ensured P.w.1 P.g) { P.w.2.1 with steps := P.w.2.1.steps + P.g.1.steps } P.w.2.2 P.seg P.p
      (bnd P.n P.c.threads P.j) (lastOf P.j P.gs.length)
  memLt : ∀ k, ∀ q ∈ (ensured P.w.1 P.g).links k, q < (ensured P.w.1 P.g).used
  segLt : ∀ k, ∀ q ∈ P.g.2.1.links k, q < (ensured P.w.1 P.g).used

/-- **In the loop** the table is not the empty one. -/
structure Ok (d0 : DataMem) : Prop extends P.Ok0 d0 where
  mask : P.T.mask ≠ 0

/-- **The loop's state at directive `i`**: the `Vec`s of the items from `u` on not freed, `v` items' links moved, `k`
items off the count. -/
def At [ObPin] (d0 : DataMem) (i u v k : Nat) (st : MachineState) : Prop :=
  ∃ bl σ tb, P.St i bl σ tb (P.left u) (P.mem v) st ∧
    (∀ q, InRegions (P.left u) q → st.data.dmem.get? q = d0.get? q) ∧ P.Words st.data.dmem ∧
    LeftW P.c P.T k st.data.dmem

/-- **At `2822`**, `v` items done. -/
structure Head [ObPin] (d0 : DataMem) (v G j0 : Nat) (st : MachineState) : Prop where
  at' : P.At d0 2822 v v v st
  scan : LScan P.T P.ctrl (gh st.data []) G j0 v

/-- **At `2829`**: the mask is empty, an item is left. -/
structure Group [ObPin] (d0 : DataMem) (v G j0 : Nat) (st : MachineState) : Prop where
  at' : P.At d0 2829 v v v st
  scan : LScan P.T P.ctrl (gh st.data []) G j0 v
  lt : v < (lview P.T).fullList.length
  zero : (st.data.regs.get64 .r12).toNat % 2 ^ 16 = 0

/-- **At `2848`**: item `v` is bucket `x`, its end in RAX; the iterator is past it, the count taken down. -/
structure Item [ObPin] (d0 : DataMem) (v G j0 x : Nat) (st : MachineState) : Prop where
  at' : P.At d0 2848 v v (v + 1) st
  scan : LScan P.T P.ctrl (gh st.data []) G j0 (v + 1)
  item : (lview P.T).fullList[v]? = some x
  rax : st.data.regs.get64 .rax = linkBucket P.ctrl x + 32#64

end LoopP

end

public section

set_option Elab.async false in
theorem wIter_leaf : LeafC wIter.S2 [(.rdi, .load 0 736 8)] ∧
    LeafN wIter.S3 [(.rax, ctzEnd (.var 71) (.var 70)), (.r12, blsrS (.var 70)), (.rbx, .var 71), (.r15, .var 72)]
      takenS ∧ LeafQ wIter.S4 [] := by
  decide +kernel

theorem wIterGroup_leaf :
    (wIterGroup.S0.mem = [] ∧ wIterGroup.S0.reg .rsp = some (.ptr 0 8) ∧
      wIterGroup.S0.reg .r12 = some (mergeGrpS 16) ∧ wIterGroup.S0.reg .rbx = some nextEnd ∧
      wIterGroup.S0.reg .r15 = some nextGrp) ∧
    LeafN wIterGroup.S1 [(.rax, ctzEnd nextEnd (mergeGrpS 16)), (.r12, blsrS (mergeGrpS 16)), (.rbx, nextEnd),
      (.r15, nextGrp)] takenS := by
  decide +kernel

theorem loopW_below : Below loopW := by decide

variable [Host] {c : Ctx} {C : Cut2} {rs : List (Nat × Nat)} {o : BitVec 64} {g : Nat → BitVec 64}
  {m m' : MachineData} {S : SState}

/-- **What a leaf that writes the loop's words leaves.** -/
theorem Cur.frameWr (h : Cur c C rs o g m) (hm : Match (C.envAt c.k g m) S m') (hS : writesWithin S limF = true) :
    Kept m.dmem m'.dmem ∧
      SameOutside m.dmem m'.dmem (fun q ↦ InWords c loopW q ∨ InRange (c.R - 8#64) 8 q) := by
  have h0 : (C.envAt c.k g m).regions[0]? = some (c.R - 8#64, 2456) := h.region rfl
  have nw0 : (c.R - 8#64).toNat + 2456 ≤ 2 ^ 64 := h.wf.noWrap 0 _ _ h0
  refine ⟨hm.kept_ro h.wf, (hm.sameOutside_within h.wf hS).mono fun a ⟨q, hq, b, sz, hb, h1, h2⟩ ↦ ?_⟩
  have fr : ∀ {o k : Nat}, (o, k) ∈ loopW → o + 8 + k ≤ 2456 → (c.R - 8#64).toNat + (o + 8) ≤ a.toNat →
      a.toNat < (c.R - 8#64).toNat + (o + 8 + k) → InWords c loopW a := fun {o k} ho hk h1 h2 ↦ by
    have h := inRange_part nw0 hk h1 h2
    rw [frame_add, Nat.add_sub_cancel_left] at h
    exact ⟨(o, k), ho, h⟩
  simp only [limF, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;>
    obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj (hb.symm.trans h0))
  · have h := inRange_part nw0 (lo := 0) (hi := 8) (by decide) h1 h2
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at h
    exact .inr h
  · exact .inl (fr (o := 88) (k := 8) (by decide) (by decide) h1 h2)
  · exact .inl (fr (o := 168) (k := 8) (by decide) (by decide) h1 h2)
  · exact .inl (fr (o := 288) (k := 16) (by decide) (by decide) h1 h2)
  · exact .inl (fr (o := 648) (k := 8) (by decide) (by decide) h1 h2)
  · exact .inl (fr (o := 1024) (k := 64) (by decide) (by decide) h1 h2)

/-- A loop's word is one of the links' stage's. -/
theorem loopW_takeW {q : BitVec 64} (h : InWords c loopW q ∨ InRange (c.R - 8#64) 8 q) :
    InWords c takeW q ∨ InRange (c.R - 8#64) 8 q :=
  h.imp_left fun ⟨w, hw, hin⟩ ↦ ⟨w, (by decide : ∀ w ∈ loopW, w ∈ takeW) w hw, hin⟩

variable {P : LoopP} {i i' u v k : Nat} {bl xb : List Region} {σ : RtState} {tb : Option GPowHdr}
  {mo : Mem GPow} {st st' : MachineState} {d0 d d' : DataMem} {R : MachineState → Prop} {G j0 : Nat}

/-- The frame off the loop's words across such a leaf. -/
theorem LoopP.St.off [ObPin] (h : P.St i bl σ tb xb mo st)
    (hs : SameOutside st.data.dmem d' (fun q ↦ InWords P.c loopW q ∨ InRange (P.c.R - 8#64) 8 q)) {o k : Nat}
    (hon : o + k ≤ 2448) (hav : OffW loopW o k) : AgreeAt st.data.dmem d' (P.c.R + BitVec.ofNat 64 o) k :=
  fun u hu ↦ hs _ fun hq ↦ hq.elim (frameW_off h.env.base.sofar loopW_below hon hav hu) fun hq ↦ by
    unfold InRange at hq
    bv_omega

/-- The loop's fixed words where the frame agrees off the words it writes. -/
theorem LoopP.Words.agree (h : P.Words d)
    (hf : ∀ {o k : Nat}, o + k ≤ 2448 → OffW loopW o k → AgreeAt d d' (P.c.R + BitVec.ofNat 64 o) k) : P.Words d' :=
  ⟨WordAt.of_agree h.mask (hf (o := 640) (by decide) (by decide)),
    WordAt.of_agree h.ptr (hf (o := 728) (by decide) (by decide)),
    WordAt.of_agree h.size (hf (o := 736) (by decide) (by decide)),
    WordAt.of_agree h.lo1 (hf (o := 520) (by decide) (by decide)),
    WordAt.of_agree h.hi1 (hf (o := 912) (by decide) (by decide)),
    WordAt.of_agree h.lo2 (hf (o := 688) (by decide) (by decide)),
    WordAt.of_agree h.hi2 (hf (o := 680) (by decide) (by decide))⟩

/-- **The state across a leaf that writes the loop's words.** -/
theorem LoopP.At.wr [ObPin] (hL : Layout P.c) (hK : KitImage P.c) (h : P.At d0 i u v k st) (hat : P.c.At i' st')
    (hdf : st'.data.df = st.data.df) (hk : Kept st.data.dmem st'.data.dmem)
    (hs : SameOutside st.data.dmem st'.data.dmem (fun q ↦ InWords P.c loopW q ∨ InRange (P.c.R - 8#64) 8 q)) {k' : Nat}
    (hw : LeftW P.c P.T k' st'.data.dmem) : P.At d0 i' u v k' st' := by
  obtain ⟨bl, σ, tb, hS, hsame, hW, -⟩ := h
  obtain ⟨hS', -, hlv, -⟩ := hS.wr hL hK hat hdf hk (hs.mono fun _ ↦ loopW_takeW)
  exact ⟨bl, σ, tb, hS', fun q ⟨r, hr, hq⟩ ↦
    (hlv r (List.mem_append_right _ (List.mem_append_right _ hr)) q hq).trans (hsame q ⟨r, hr, hq⟩),
    hW.agree (hS.off hs), hw⟩

/-- **What the templates ask of the machine.** -/
theorem LoopP.St.facts [ObPin] (hL : Layout P.c) (h : P.St i bl σ tb xb mo st) :
    ∃ (it mctrl : BitVec 64) (m : Nat), m < 2 ^ 64 ∧
      LkFacts P.c i σ (bl ++ P.own ++ (P.ab ++ xb)) tb it (slot P.ob P.j) mctrl m st := by
  have hE := h.env
  have hso := hE.base.sofar
  have hj : P.j < P.gs.length := (List.getElem?_eq_some_iff.mp h.outs.gj').1
  obtain ⟨it, hsl⟩ := hE.slots
  obtain ⟨hm, _, _, _, _, _, _, hM, -⟩ := h.objs
  have hh := hM.full.mem.links.hdr
  have wm := hh.mask
  rw [BitVec.add_assoc] at wm
  have hob : (P.ob, outBytes * P.gs.length) ∈ bl ++ P.own ++ (P.ab ++ xb) :=
    List.mem_append_left _ (List.mem_append_right _ h.outs.blocks.1)
  have h584 : outBytes * P.j + 584 ≤ outBytes * P.gs.length := by
    unfold outBytes
    omega
  obtain ⟨hS1, hS2, -⟩ := win_step hso hE.env.1 hob h584
  exact ⟨it, hm.ctrl, hm.t.mask, wordAt8_lt wm, hE.base, hsl, h.outs.words.2.2.2.2, win_obj hL hso hob h584,
    hE.objs.2.2.1, hh.ptr, wm, win_got hso hob h584, hS1, hS2⟩

/-- The loop's state as `LinksLoop`'s. -/
theorem LoopP.St.move [ObPin] (hP : P.Ok d0) (h : P.St i bl σ tb (P.left v) (P.mem v) st)
    (hs : ∀ q, InRegions (P.left v) q → st.data.dmem.get? q = d0.get? q) :
    MoveAt P.c i P.s P.t P.yp P.p P.n P.j P.es' bl P.own P.ab σ tb d0 P.ctrl P.T P.lvh v st :=
  ⟨h.env, hP.passE, h.aEnd, h.held, h.next, fun q hq ↦ hq.elim (hs q) fun h0 ↦ absurd h0.1 hP.mask,
    fun h0 ↦ absurd h0 hP.mask, P.s', P.gs, P.w, P.g, P.ob, P.obl, h.outs, hP.tab, hP.mg, h.objs⟩

/-- **`free` of the block `b`**, one of the function's others: from the call (its leaf wrote only the return address,
the
state `h` at its memory) to the return. -/
theorem LoopP.St.free [ObPin] (hL : Layout P.c) (hK : KitImage P.c) (hfree : FreeSpec P.c.rt (P.c.S + walkFrame))
    {b : Region} {l1 l2 : List Region} (h : P.St i bl σ tb (l1 ++ b :: l2) mo st) {st1 : MachineState} {r : Nat}
    (hd : st1.data.dmem = st.data.dmem) (hdf : st1.data.df = false) (hrsp : rspOf st1.data = P.c.R - 8#64)
    (hrdi : reg st1.data .rdi = b.1) (hpc : st1.pc = Kraken.label! "free")
    (hret : retOf st1.data = Host.addrOf (P.c.k + r))
    (kF : ∀ σ' st2, P.St r bl σ' tb (l1 ++ l2) mo st2 →
      (∀ u < 2448, st2.data.dmem.get? (P.c.R + BitVec.ofNat 64 u) = st.data.dmem.get? (P.c.R + BitVec.ofNat 64 u)) →
      (∀ q, InRegions (l1 ++ l2) q → st2.data.dmem.get? q = st.data.dmem.get? q) →
      (∀ q, calleeSaved q = true → reg st2.data q = reg st1.data q) → Eventually (step1 Host.exe) R st2) :
    Eventually (step1 Host.exe) R st1 := by
  have hso := h.env.base.sofar
  have hbx : b ∈ l1 ++ b :: l2 := List.mem_append_right _ List.mem_cons_self
  have hbσ : b ∈ σ.live := hso.live_of_lv (List.mem_append_right _ (List.mem_append_right _ hbx))
  obtain ⟨-, -, b3, -, hpos, -⟩ := hso.apart.2.2 b hbσ
  have hso1 : Sofar P.c σ (bl ++ P.own ++ (P.ab ++ (l1 ++ b :: l2))) tb st1.data.dmem := hd ▸ hso
  have hnd : (l1 ++ b :: l2).Nodup := by
    have h1 := (List.pairwise_append.mp (List.pairwise_append.mp h.env.disj.2).2.1).2.1
    refine h1.imp_of_mem fun {x y} hx _ hxy e ↦ ?_
    subst e
    have h2 := (h.env.ownLive x (List.mem_append_right _ (List.mem_append_right _ hx))).2
    unfold Apart at hxy
    omega
  have hiff : ∀ x, x ∈ l1 ++ l2 ↔ x ∈ l1 ++ b :: l2 ∧ x ∉ [b] := fun x ↦ by
    obtain ⟨h1, h2, h3⟩ := List.nodup_append.mp hnd
    obtain ⟨h4, -⟩ := List.nodup_cons.mp h2
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · rintro (hx | hx)
      · exact ⟨.inl hx, fun e ↦ h3 x hx b List.mem_cons_self e⟩
      · exact ⟨.inr (.inr hx), fun e ↦ h4 (e ▸ hx)⟩
    · rintro ⟨hx | hx | hx, hn⟩
      · exact .inl hx
      · exact absurd hx hn
      · exact .inr hx
  refine run_spec (hfree σ b.2) hpc ⟨freePre_live (hso1.rtPre_callee hrsp) (by
      rw [show st1.data.regs.get64 .rdi = _ from hrdi]; exact hbσ) (by
      rw [show st1.data.regs.get64 .rdi = _ from hrdi]
      exact fun i hi hs ↦ (hso1.live_safe hbσ (inRange_off0 hi)).2
        (scratchRet_of_scratch (P.c.call_scratch (P.c.callStk_of_scratchRet hrsp hs)))), hso1.callRule hL hrsp hdf⟩
    fun st2 h1 h2 ⟨⟨σ', hcase, hhole⟩, hdf2⟩ ↦ ?_
  rcases hcase with ⟨h0, -⟩ | ⟨-, hpost, hlive⟩
  · rw [hrdi] at h0
    exact absurd h0 b3
  rw [hrdi] at hpost hlive
  have e : InRange b.1 b.2 = InRegions [b] := funext fun q ↦ propext
    ⟨fun h ↦ ⟨b, List.mem_singleton_self b, h⟩, fun ⟨r, hr, h⟩ ↦ List.mem_singleton.mp hr ▸ h⟩
  rw [e] at hpost
  have F : Frame P.c.rt σ σ' P.c.callStk (InRegions [b]) (P.c.virt st.data.dmem) (P.c.virt st2.data.dmem) := by
    rw [← hd]
    exact (Frame.of_postRel hpost fun _ h ↦ h).mono
      (fun q hq ↦ P.c.callStk_of_scratchRet hrsp (scratchRet_of_scratch hq)) fun _ hq ↦ hq
  have hsw : LiveSwap σ σ' [b] [] := fun x ↦ by
    rw [hlive, (nodup_live hso.apart).mem_erase_iff]
    simp only [List.mem_singleton, List.not_mem_nil, or_false]
    exact And.comm
  obtain ⟨hS', hfr, hblk, -⟩ := h.frees hL hK (st' := st2) (i' := r) (xb' := l1 ++ l2)
    (fun x hx ↦ by rw [List.mem_singleton.mp hx]; exact hbx) (List.Sublist.append_left (List.sublist_cons_self _ _) _)
    hiff F hsw (by rw [← hd]; exact hhole) ⟨h1.trans hret, by rw [h2, hrsp, BitVec.sub_add_cancel]⟩ hdf2
  exact kF σ' st2 hS' hfr (fun q ⟨x, hx, hq⟩ ↦ hblk x (List.mem_append_right _ (List.mem_append_right _ hx)) q hq)
    hpost.1.1

/-- **A call's leaf of the loop**: it writes the return address only; the state at the call's memory. -/
theorem LoopP.St.atCall [ObPin] (hL : Layout P.c) (hK : KitImage P.c) (h : P.St i bl σ tb xb mo st) {st1 : MachineState}
    (hk : Kept st.data.dmem st1.data.dmem)
    (hs : SameOutside st.data.dmem st1.data.dmem (InRange (P.c.R - 8#64) 8)) :
    P.St i bl σ tb xb mo { st with data := { st.data with dmem := st1.data.dmem } } ∧
      (∀ u < 2448, st1.data.dmem.get? (P.c.R + BitVec.ofNat 64 u) = st.data.dmem.get? (P.c.R + BitVec.ofNat 64 u)) ∧
      ∀ r ∈ bl ++ P.own ++ (P.ab ++ xb), ∀ q, InRange r.1 r.2 q → st1.data.dmem.get? q = st.data.dmem.get? q := by
  obtain ⟨h1, -, h3, -⟩ := h.wr hL hK (st' := { st with data := { st.data with dmem := st1.data.dmem } }) h.env.base.at'
    rfl hk (hs.mono fun _ ↦ .inr)
  exact ⟨h1, fun u hu ↦ hs _ fun hq ↦ by
    unfold InRange at hq
    bv_omega, h3⟩

/-- The table's block first, then the items' left. -/
theorem LoopP.left_eq (P : LoopP) (h0 : P.T.mask ≠ 0) (v : Nat) :
    P.left v = tblk P.ctrl P.T.mask :: leftBlocks P.T P.lvh v := by
  unfold LoopP.left
  rw [block_eq h0]
  rfl

/-- The count at the frame's word `88` after an item. -/
theorem left_taken {g : Nat → BitVec 64} (K : Cur c C rs o g m) (hm : Match (C.envAt c.k g m) S m')
    {T : RawTable (List Nat)} {v : Nat} (hv : v < (lview T).fullList.length) (h88 : LeftW c T v m.dmem)
    (hS : ∀ i < 8, findWrite 0 (96 + i) S.mem = some (takenS, i)) : LeftW c T (v + 1) m'.dmem := by
  have h0 : (C.envAt c.k g m).regions[0]? = some (c.R - 8#64, 2456) := K.region rfl
  have hlt := wordAt8_lt h88
  have e : takenS.eval (C.envAt c.k g m) = BitVec.ofNat 64 ((lview T).fullList.length - v - 1) := by
    show BinOp.apply .sub .W64 ((C.envAt c.k g m).load 0 (88 + 8) 8) (BitVec.ofNat 64 1) = _
    rw [frame_load K.b0 h88, sub_apply64]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega
  have h := word_of_write hm (o := 96) (n := 8) h0 (by decide) hS (x := (lview T).fullList.length - (v + 1)) (by
    rw [e, BitVec.toNat_ofNat]
    omega) (by omega)
  rwa [show (96 : Nat) = 88 + 8 from rfl, frame_add] at h

/-- **An item**, from a leaf that takes it: the iterator before it in the values `r12`, `rbx`, `r15`. -/
theorem LoopP.At.item [ObPin] (hL : Layout P.c) (hK : KitImage P.c) (h : P.At d0 i v v v st) {it : Nat → BitVec 64}
    (hS : LScan P.T P.ctrl it G j0 v) (hv : v < (lview P.T).fullList.length) (hnz : (it 70).toNat % 2 ^ 16 ≠ 0)
    (K : Cur P.c C rs o g st.data) {X E' F' : Sym} (hm : Match (C.envAt P.c.k g st.data) S st'.data)
    (hl : LeafN S [(.rax, ctzEnd E' X), (.r12, blsrS X), (.rbx, E'), (.r15, F')] takenS)
    (eX : X.eval (C.envAt P.c.k g st.data) = it 70) (eE : E'.eval (C.envAt P.c.k g st.data) = it 71)
    (eF : F'.eval (C.envAt P.c.k g st.data) = it 72) (hpc : st'.pc = Host.addrOf (P.c.k + 2848)) :
    ∃ x, P.Item d0 v G (tz (it 70) + 1) x st' := by
  obtain ⟨hw, hrsp, hr, h88⟩ := hl
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at hr
  obtain ⟨hax, h12, hbx, h15⟩ := hr
  obtain ⟨hk, hs⟩ := K.frameWr hm hw
  have e12 : gh st'.data [] 70 = BinOp.apply .and .W32 (it 70) (BinOp.apply .sub .W32 (it 70) (BitVec.ofNat 64 1)) := by
    refine (hm.regs .r12 _ h12).trans ?_
    rw [← eX]
    rfl
  obtain ⟨h1, -, -, h2⟩ := hS.item hv hnz e12 ((hm.regs .rbx _ hbx).trans eE) ((hm.regs .r15 _ h15).trans eF)
  obtain ⟨_, _, _, _, _, _, hL88⟩ := id h
  refine ⟨_, h.wr hL hK ⟨hpc, K.rsp hm hrsp⟩ hm.df hk hs (left_taken K hm hv hL88 h88), h2, h1, ?_⟩
  refine (hm.regs .rax _ hax).trans ?_
  have hb := hS.bucket hnz
  rw [← hb]
  show BinOp.apply .sub .W64 (E'.eval _) (BinOp.apply .shl .W32 (UnOp.apply .ctz .W32 (X.eval _))
      (BitVec.ofNat 64 5)) = _
  rw [eE, eX]
  generalize BinOp.apply .sub .W64 (it 71) _ = y
  rw [sub_apply64, show BitVec.ofNat 64 32 = 32#64 from rfl, BitVec.sub_add_cancel]

/-- **The next group** (`2829`), to itself or an item. -/
theorem LoopP.Group.step [ObPin] (hp : PlacedBut 3626 code P.c.k) (hL : Layout P.c) (hK : KitImage P.c) (hP : P.Ok d0)
    (h : P.Group d0 v G j0 st) (kI : ∀ G j0 x st', P.Item d0 v G j0 x st' → Eventually (step1 Host.exe) R st')
    (kG : ∀ st', 16 * (G + 1) + 16 ≤ P.T.mask + 1 → P.Group d0 v (G + 1) 0 st' → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  obtain ⟨bl, σ, tb, hS, hsame, hW, h88⟩ := id h.at'
  obtain ⟨it, mctrl, m, hm64, F⟩ := hS.facts hL
  have hsc := h.scan
  have hj : P.j < P.gs.length := (List.getElem?_eq_some_iff.mp hS.outs.gj').1
  have hz : (gh st.data [] 70).toNat % 2 ^ 16 = 0 := h.zero
  have hnx := ((hsc.it h.lt).next hP.tab.shape (hsc.mask.symm.trans hz)).1
  obtain ⟨hw, hal, hby⟩ := (hS.move hP hsame).group_win hL hK hP.tab hS.outs.blocks.1 hj (G := G + 1) (.inr hnx)
  rw [← hsc.next] at hw hal hby
  obtain ⟨hA, K⟩ := at_lk1 hL hm64 F [(46, st.data.regs.get64 .r15)] (C := cIterGroup) rfl (by lkregs)
    (fun p hp ↦ absurd hp List.not_mem_nil) (fun E hE ↦ by
      show E.vars 72 = _
      rw [hE]
      exact (lkG_e (by decide)).trans (BitVec.add_zero _).symm) hw (fun h ↦ absurd (by decide) h)
    (fun q hq ↦ ⟨List.mem_singleton.mp hq, hal⟩)
  set g := lkG P.c it st.data.dmem (slot P.ob P.j) mctrl m (gh st.data [(46, st.data.regs.get64 .r15)])
  have g71 : g 71 = st.data.regs.get64 .rbx := lkG_e (by decide)
  have g72 : g 72 = st.data.regs.get64 .r15 := lkG_e (by decide)
  have g46 : g 46 = st.data.regs.get64 .r15 := lkG_e (by decide)
  set E := cIterGroup.envAt P.c.k g st.data with hE
  have hb16 : E.base 16 = st.data.regs.get64 .r15 := (K.base (r := 16) (n := 16) rfl).trans g46
  have hlow : ((mergeGrpS 16).eval E).toNat % 2 ^ 16 = fullBits (lview P.T) (G + 1) := by
    refine mergeGrp_low16 hP.tab.shape (show 16 * (G + 1) ≤ P.T.mask by
      have h : 16 * (G + 1) + 16 ≤ P.T.mask + 1 := hnx
      omega) fun i hi ↦ ?_
    show st.data.dmem.get? (E.base 16 + BitVec.ofNat 64 i) = _
    rw [hb16]
    exact hby i hi
  -- the iterator at the next group
  let it' : Nat → BitVec 64 := fun k ↦ if k = 70 then (mergeGrpS 16).eval E else if k = 71 then nextEnd.eval E
    else nextGrp.eval E
  have hS1 : LScan P.T P.ctrl it' (G + 1) 0 v := (hsc.nextGroup hP.tab.shape h.lt hz (g' := it') hlow (by
      show BinOp.apply .add .W64 (BitVec.ofNat 64 18446744073709551104) (g 71) = _
      rw [g71]
      rfl) (by
      show BinOp.apply .add .W64 (BitVec.ofNat 64 16) (g 72) = _
      rw [g72]
      rfl)).2
  refine At2.walkB hp hA wIterGroup ⟨trivial, trivial, trivial⟩ ⟨fun st' ⟨hm, hc, hpc⟩ ↦ ?_,
    fun st' ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  · -- no full bucket
    obtain ⟨hmem, hrsp, h12, hbx, h15⟩ := wIterGroup_leaf.1
    have hd : st'.data.dmem = st.data.dmem := hm.dmem_eq_ro K.wf hmem
    refine kG st' hnx ⟨h.at'.wr hL hK ⟨hpc, K.rsp hm hrsp⟩ hm.df (fun _ hq ↦ by rw [hd]; exact hq)
      (fun _ _ ↦ by rw [hd]) (by rw [hd]; exact h88), hS1.congr (hm.regs .r12 _ h12) (hm.regs .rbx _ hbx)
        (hm.regs .r15 _ h15), h.lt, ?_⟩
    rw [hm.regs .r12 _ h12]
    exact (cond_merge16 (X := grpMaskS 16) hc.1).mpr rfl
  · -- an item
    have hnz : (it' 70).toNat % 2 ^ 16 ≠ 0 := fun h ↦
      absurd ((cond_merge16 (X := grpMaskS 16) hc.1).mp h) (by decide)
    obtain ⟨x, hx⟩ := h.at'.item hL hK hS1 h.lt hnz K hm wIterGroup_leaf.2 rfl rfl rfl hpc
    exact kI _ _ x st' hx

/-- **Past the groups without a full bucket**, to the next item. -/
theorem LoopP.Group.walk [ObPin] (hp : PlacedBut 3626 code P.c.k) (hL : Layout P.c) (hK : KitImage P.c) (hP : P.Ok d0)
    (kI : ∀ G j0 x st', P.Item d0 v G j0 x st' → Eventually (step1 Host.exe) R st') :
    ∀ (N G j0 : Nat) (st : MachineState), P.T.mask < 16 * G + N → P.Group d0 v G j0 st →
      Eventually (step1 Host.exe) R st := by
  intro N
  induction N with
  | zero =>
    intro G j0 st hN h
    exact h.step hp hL hK hP kI fun st' hn _ ↦ by omega
  | succ N ih => exact fun G j0 st hN h ↦ h.step hp hL hK hP kI fun st' _ h' ↦ ih (G + 1) 0 st' (by omega) h'

/-- **The head** (`2822`): the next item (`kI`), or the table freed after the last (`kE`, `3022`). -/
theorem LoopP.Head.step [ObPin] (hp : PlacedBut 3626 code P.c.k) (hL : Layout P.c) (hK : KitImage P.c)
    (hfree : FreeSpec P.c.rt (P.c.S + walkFrame)) (hP : P.Ok d0) (h : P.Head d0 v G j0 st)
    (kI : ∀ G j0 x st', P.Item d0 v G j0 x st' → Eventually (step1 Host.exe) R st')
    (kE : (lview P.T).fullList.length ≤ v → ∀ bl σ tb st', P.St 3022 bl σ tb [] (P.mem v) st' →
      Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  obtain ⟨bl, σ, tb, hS, hsame, hW, h88⟩ := id h.at'
  obtain ⟨it, mctrl, m, hm64, F⟩ := hS.facts hL
  have hsc := h.scan
  obtain ⟨hA, K⟩ := at_lk0 hL hm64 F [] (C := iterT 2822) (ret := 3022) rfl (by lkregs)
  set g := lkG P.c it st.data.dmem (slot P.ob P.j) mctrl m (gh st.data [])
  have g70 : g 70 = st.data.regs.get64 .r12 := lkG_e (by decide)
  have g71 : g 71 = st.data.regs.get64 .rbx := lkG_e (by decide)
  have g72 : g 72 = st.data.regs.get64 .r15 := lkG_e (by decide)
  set E := (iterT 2822).envAt P.c.k g st.data with hE
  have v88 : (Sym.load 0 96 8).eval E = BitVec.ofNat 64 ((lview P.T).fullList.length - v) := frame_load
      (o := 88) K.b0 h88
  have vm : (Sym.load 0 648 8).eval E = BitVec.ofNat 64 P.T.mask := frame_load (o := 640) K.b0 hW.mask
  have vs : (Sym.load 0 744 8).eval E = BitVec.ofNat 64 (33 * (P.T.mask + 1) + 16) := frame_load (o := 736) K.b0 hW.size
  have l88 := wordAt8_lt h88
  have lm := wordAt8_lt hW.mask
  have ls := wordAt8_lt hW.size
  -- a test for zero
  have tz0 : ∀ {x : Sym} {n : Nat} {b : Bool}, x.eval E = BitVec.ofNat 64 n → n < 2 ^ 64 →
      (SBool.cmp .eq .W64 x (.lit 0)).eval E = b → (n = 0 ↔ b = true) := fun {x n b} hx hn hb ↦ by
    subst hb
    show _ ↔ CmpOp.apply .eq .W64 (x.eval E) (BitVec.ofNat 64 0) = true
    rw [hx, eq64 hn (by norm_num), decide_eq_true_eq]
  refine At2.walkB hp hA wIter ⟨trivial, trivial, rfl, trivial, trivial, trivial⟩ ⟨fun st' ⟨hm, hc, hpc⟩ ↦ ?_,
    fun st' ⟨hm, hc, hpc⟩ ↦ ?_, fun st' ⟨hm, hc, hpc⟩ ↦ ?_, fun st' ⟨hm, hc, hpc⟩ ↦ ?_, fun st' ⟨hm, hc, hpc⟩ ↦ ?_,
    trivial⟩
  · exact absurd ((tz0 vm lm hc.1).mpr rfl) hP.mask
  · exact absurd ((tz0 vs ls hc.1).mpr rfl) (by omega)
  · -- the table's block freed
    have hv : (lview P.T).fullList.length ≤ v := Nat.sub_eq_zero_iff_le.mp ((tz0 v88 l88 hc.2.2.1).mpr rfl)
    obtain ⟨hmem, hrsp, -, -, -, hr⟩ := wIter_leaf.1
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at hr
    obtain ⟨hk, hs⟩ := K.retWrite hm hmem
    obtain ⟨h1, -, -⟩ := hS.atCall hL hK hk hs
    have hb : leftBlocks P.T P.lvh v = [] := by
      unfold leftBlocks
      rw [List.drop_eq_nil_of_le hv, List.flatMap_nil]
    rw [P.left_eq hP.mask, hb] at h1
    refine h1.free hL hK hfree (l1 := []) (l2 := []) (b := tblk P.ctrl P.T.mask) rfl (hm.df.trans hS.env.base.df)
      (K.rspCall hm hrsp) ((hm.regs .rdi _ hr).trans ?_) hpc.1 hpc.2 fun σ' st2 h2 _ _ _ ↦ kE hv _ _ _ _ h2
    exact (frame_load (o := 728) K.b0 hW.ptr).trans (ProverX64V3Clmul.Trace.ofNat_toNat' _)
  · -- an item of this group
    have hv : v < (lview P.T).fullList.length := by
      by_contra hn
      exact absurd ((tz0 v88 l88 hc.2.1).mp (by omega)) (by decide)
    have hnz : (gh st.data [] 70).toNat % 2 ^ 16 ≠ 0 := by
      have := (cond_ne16 (x := .var 70) hc.1).mpr rfl
      rwa [show (Sym.var 70).eval E = _ from g70] at this
    obtain ⟨x, hx⟩ := h.at'.item hL hK hsc hv hnz K hm wIter_leaf.2.1 g70 g71 g72 hpc
    exact kI _ _ x st' hx
  · -- the next group
    have hv : v < (lview P.T).fullList.length := by
      by_contra hn
      exact absurd ((tz0 v88 l88 hc.2.1).mp (by omega)) (by decide)
    obtain ⟨hmem, hrsp, h12, hbx, h15, -⟩ := wIter_leaf.2.2
    have hd : st'.data.dmem = st.data.dmem := hm.dmem_eq_ro K.wf hmem
    have e12 : st'.data.regs.get64 .r12 = st.data.regs.get64 .r12 := (hm.regs .r12 _ h12).trans g70
    refine LoopP.Group.walk hp hL hK hP kI (P.T.mask + 1) G j0 st' (by omega) ⟨h.at'.wr hL hK
      ⟨hpc, K.rsp hm hrsp⟩ hm.df (fun _ hq ↦ by rw [hd]; exact hq) (fun _ _ ↦ by rw [hd]) (by rw [hd]; exact h88),
      hsc.congr e12 ((hm.regs .rbx _ hbx).trans g71) ((hm.regs .r15 _ h15).trans g72), hv, ?_⟩
    rw [e12]
    by_contra hn
    refine absurd ((cond_ne16 (x := .var 70) hc.1).mp ?_) (by decide)
    rwa [show (Sym.var 70).eval E = _ from g70]

end

end ProverX64V3Clmul.Execute.SegRun.Top.Merge

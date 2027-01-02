module

public import ProverX64V3Clmul.Execute.SegRun.Top.Fences
public import ProverX64V3Clmul.Runtime.AllocAbort
public import ProverX64V3Clmul.Runtime.ReserveAlloc
public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.EvAt
public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.LinksOwnItem

/-!
# `merge`'s links in `segments::run` (x86-64): the loop, to the events

- `at_events`: the events' cut (`cEvents0`, `3022`) from the machine's facts;
- `LinksOut`: the links moved: the state at `3022` as the events' stage takes it; `LoopP.St.events`: from the loop's
  last
  state;
- `LoopP.loop`: from the iterator's head (`2822`) to there, or a stop: by induction on the items left.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Merge

open ProverX64V3Clmul.Runtime (AllocAbort)
open ProverX64V3Clmul.Runtime (ReserveAlloc)
open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime

open ProverAsm.Statement.TranscriptTier

open ProverAsm.Statement.RawVec (coreReserveSym)

open ProverAsm.Model.Execute (WalkState Mem)

open ProverAsm.Model.Hints (GPow)

open ProverAsm.Model.Segments (Prediction Arg Event)

open ProverX64V3Clmul.Hints (GPowHdr DlogTableAt)

open ProverX64V3Clmul.Trace (ofNat_toNat')

open ProverX64V3Clmul.Execute.ExecOnce.MemDrop (lview)

open ProverX64V3Clmul.Execute.SegRun

open ProverX64V3Clmul.Execute.SegRun.Worker (of_mem_fullList mem_fullList)

open ProverX64V3Clmul.Execute.SegmentsRun

open ProverX64V3Clmul.Execute.Links (LinksRehashKept)

open ProverX64V3Clmul.Execute.WalkMem (walkFrame)

@[expose] public section

/-- **The links moved** (`3022`): the events' cut, every event left (as many as the events' `Vec` at output `j`'s byte
`304` holds), the function's blocks `own'` those before but the links' that were given back. -/
def LinksOut [ObPin] [Host] (c : Ctx) (s t yp : WalkState GPow) (p : Prediction Arg) (n j : Nat)
    (es' : List ProverAsm.Model.Trace.Emit) (own ab : List Region) (st : MachineState) : Prop :=
  ∃ (bl own' : List Region) (σ : RtState) (tb : Option GPowHdr) (l : List Event) (m : Mem GPow) (it : BitVec 64)
    (g : Nat → BitVec 64), own' ⊆ own ∧ BaseG c it g ∧ EvAt c 3022 s t yp p n j es' bl own' ab σ tb l m st ∧
    At2 c.k c.m0 Serial.frameSize (Out c) NoH cEvents0 (fun _ _ ↦ True) g st c.rel ∧
    ∀ (o : BitVec 64) (N : Nat), WordAt st.data.dmem (c.R + 176#64) 8 o.toNat →
      WordAt st.data.dmem (o + BitVec.ofNat 64 304) 8 N → l.length = N

end

public section

/-- **The events' cut** from what the machine holds there. -/
theorem at_events [Host] {c : Ctx} {σ : RtState} {lv : List Region} {tb : Option GPowHdr} (hL : Layout c)
    {it o ctrl : BitVec 64} {m : Nat} {st : MachineState} (F : LkFacts c 3022 σ lv tb it o ctrl m st) :
    ∃ g, BaseG c it g ∧
      At2 c.k c.m0 Serial.frameSize (Out c) NoH cEvents0 (fun _ _ ↦ True) g st c.rel := by
  set g := lkG c it st.data.dmem o ctrl m (fun _ ↦ 0#64) with hgdef
  have hg : BaseG c it g := baseG_baseGhosts c it _
  have hR : cEvents0.regions g = Top.baseRegions c ++ [(o, 584)] := by
    have h := regions_of hg (C := cEvents0) (rest := [outR]) rfl
    rw [h]
    show _ ++ [(g 45, 584)] = _
    rw [hgdef, lkG_45]
  have hb0 : (cEvents0.envAt c.k g st.data).base 0 = c.R - 8#64 :=
    Env.base_eq (n := 2456) (show (cEvents0.regions g)[0]? = _ by rw [hR]; rfl)
  have hb3 : (cEvents0.envAt c.k g st.data).base 3 = c.ma :=
    Env.base_eq (n := 768) (show (cEvents0.regions g)[3]? = _ by rw [hR]; rfl)
  have hb13 : (cEvents0.envAt c.k g st.data).base 13 = o :=
    Env.base_eq (n := 584) (show (cEvents0.regions g)[13]? = _ by rw [hR]; rfl)
  have hv : ∀ j, (Sym.var j).eval (cEvents0.envAt c.k g st.data) = g j := fun _ ↦ rfl
  refine ⟨g, hg, at2_of_base (C := cEvents0) F.base hL hg F.slots (words := mw) (rs := [outR]) (al := [outAl])
      (born := [])
    rfl (fun r hr ↦ absurd hr List.not_mem_nil) (fun p hp ↦ absurd hp List.not_mem_nil) ?_ ?_
    (fun p hp ↦ absurd hp List.not_mem_nil) (fun p hp ↦ absurd hp List.not_mem_nil)
    (fun p hp ↦ absurd hp List.not_mem_nil) ?_ trivial⟩
  · intro w hw k hk
    have hmo := F.obj.map
    simp only [mw, outW, memW, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with (rfl | rfl | rfl | rfl | rfl) | (rfl | rfl | rfl) <;> dsimp only at hk ⊢
    · rw [hb13, hv, hgdef, lkG_mw (by decide)]
      exact get?_word (mapped_win hmo (by decide)) (by decide) hk
    · rw [hb13, hv, hgdef, lkG_mw (by decide)]
      exact get?_word (mapped_win hmo (by decide)) (by decide) hk
    · rw [hb13, hv, hgdef, lkG_mw (by decide)]
      exact get?_word (mapped_win hmo (by decide)) (by decide) hk
    · rw [hb13, hv, hgdef, lkG_mw (by decide)]
      exact get?_word (mapped_win hmo (by decide)) (by decide) hk
    · rw [hb13, hv, hgdef, lkG_mw (by decide)]
      exact get?_word (mapped_win hmo (by decide)) (by decide) hk
    · rw [hb3, hv, hgdef, lkG_mw (by decide)]
      exact get?_word (mapped_win F.mem (by decide)) (by decide) hk
    · rw [hb3, hv, hgdef, lkG_mw (by decide)]
      exact get?_word (mapped_win F.mem (by decide)) (by decide) hk
    · rw [hb3, hv, hgdef, lkG_mw (by decide)]
      exact get?_word (mapped_win F.mem (by decide)) (by decide) hk
  · intro q hq
    obtain rfl := List.mem_singleton.mp hq
    show (cEvents0.envAt c.k g st.data).load 0 (176 + 8) 8 =
      (cEvents0.envAt c.k g st.data).base 13 + BitVec.ofInt 64 0
    rw [frame_load hb0 F.h176, hb13, ofNat_toNat', show BitVec.ofInt 64 (0 : Int) = 0#64 from rfl, BitVec.add_zero]
  · intro r b n hr hrb
    rw [hR] at hrb
    obtain ⟨rfl, rfl, rfl⟩ : r = 13 ∧ b = o ∧ n = 584 := by
      rw [List.getElem?_append_right (by rw [baseRegions_length]; omega), baseRegions_length] at hrb
      have h0 : r - 13 = 0 := Nat.lt_one_iff.mp (List.getElem?_eq_some_iff.mp hrb).1
      rw [h0] at hrb
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hrb)
      exact ⟨by omega, rfl, rfl⟩
    refine ⟨F.obj.map, F.obj.noWrap, fun r2 b2 n2 hne h2 _ ↦ ?_, fun k hk ↦ .inl (F.obj.out k hk)⟩
    rw [hR] at h2
    have hlt : r2 < 13 := by
      have := (List.getElem?_eq_some_iff.mp h2).1
      rw [List.length_append, baseRegions_length] at this
      simp only [List.length_singleton] at this
      omega
    rw [List.getElem?_append_left (by rw [baseRegions_length]; exact hlt)] at h2
    exact F.obj.base _ (List.mem_of_getElem? h2)

variable [Host] {P : LoopP} {i v G j0 : Nat} {bl own xb : List Region} {σ : RtState} {tb : Option GPowHdr}
  {mo : Mem GPow} {st : MachineState} {d0 : DataMem} {R : MachineState → Prop}

/-- **Every item moved, the table freed**: the events next. -/
theorem LoopP.St.events [ObPin] (hL : Layout P.c) (hP : P.Ok0 d0) (hv : (lview P.T).fullList.length ≤ v) (hown : P.own ⊆ own)
    (h : P.St 3022 bl σ tb [] (P.mem v) st) :
    LinksOut P.c P.s P.t P.yp P.p P.n P.j P.es' own P.ab st := by
  obtain ⟨it, mctrl, m, -, F⟩ := h.facts hL
  obtain ⟨g, hg, hA⟩ := at_events hL F
  have hlinked : P.mem v = Merge.linked (ensured P.w.1 P.g) P.seg := by
    rw [linked_eq (seg := P.seg) (t := P.T) (L := (lview P.T).fullList) hP.tab.entries fun x ↦
      ⟨fun hx ↦ of_mem_fullList hx, fun hx ↦ mem_fullList (t := lview P.T) hx.1 hx.2⟩]
    unfold LoopP.mem LoopP.links
    rw [List.take_of_length_le hv]
  refine ⟨bl, P.own, σ, tb, P.g.2.1.events.toList, P.mem v, it, g, hown, hg, ⟨?_, hP.passE, hP.kitOff, h.aEnd, h.held,
    h.next, fun k ↦ ?_, P.s', P.gs, P.w, P.g, P.ob, P.obl, h.outs, List.suffix_refl _, ?_, h.objs⟩, hA, fun o N h1 h2 ↦ ?_⟩
  · have := h.env
    rwa [List.append_nil] at this
  · have h1 := (h.outs.fits P.g (List.mem_of_getElem? (i := 0) (by rw [List.getElem?_drop, Nat.add_zero]; exact h.outs.gj'))).2.2.2.2 k
    have h2 : (ensured P.w.1 P.g).links = P.w.1.links := by
      unfold ensured
      split
      · exact ProverAsm.Model.Execute.Mem.links_ensure _
      · rfl
    have h3 : ((P.mem v).links k).length ≤ (P.w.1.links k).length + (P.g.2.1.links k).length := by
      rw [hlinked]
      show (if _ then _ else _ : List Nat).length ≤ _
      split
      · rw [List.length_append, h2]
        exact Nat.le_refl _
      · rw [h2]
        exact Nat.le_add_right _ _
    omega
  · rw [hlinked]
    exact hP.mg.trans mergeRest_eq
  · obtain rfl : o = slot P.ob P.j := BitVec.eq_of_toNat_eq (h1.2.symm.trans h.outs.words.2.2.2.2.2)
    obtain ⟨⟨y, hOut, -⟩, -⟩ := h.outs.out
    have h3 := hOut.seg.events.2.2.1
    rw [BitVec.add_assoc] at h3
    rw [Array.length_toList]
    exact h3.2.symm.trans h2.2

/-- **The loop over the table taken** (`2822` to `3022`), or a stop: by induction on the items left. -/
theorem LoopP.loop [ObPin] (hp : PlacedBut 3626 code P.c.k) (hL : Layout P.c) (hK : KitImage P.c)
    (htb0 : DlogTableAt P.c.σ0 P.c.m0.dmem P.c.tb0) (hfree : FreeSpec P.c.rt (P.c.S + walkFrame))
    (hr : LinksRehashKept P.c.rt (P.c.S + walkFrame))
    (hrs : ReserveAlloc coreReserveSym 4 4 P.c.rt (P.c.S + walkFrame)) (hcp : MemcpySpec P.c.rt (P.c.S + walkFrame))
    (hP : P.Ok d0) (kS : ∀ st', AllocAbort st' → R st')
    (kE : ∀ v bl σ tb st', (lview P.T).fullList.length ≤ v → P.St 3022 bl σ tb [] (P.mem v) st' →
      Eventually (step1 Host.exe) R st') :
    (∀ (N v G j0 : Nat) (st : MachineState), (lview P.T).fullList.length ≤ v + N → P.Head d0 v G j0 st →
      Eventually (step1 Host.exe) R st) ∧
    ∀ (v G j0 x : Nat) (st : MachineState), P.Item d0 v G j0 x st → Eventually (step1 Host.exe) R st := by
  have item : ∀ {v : Nat}, (∀ G j0 st', P.Head d0 (v + 1) G j0 st' → Eventually (step1 Host.exe) R st') →
      ∀ (G j0 x : Nat) (st : MachineState), P.Item d0 v G j0 x st → Eventually (step1 Host.exe) R st :=
    fun {v} kH G j0 x st h ↦ by
      have moved : ∀ st', P.Moved d0 v G j0 x st' → Eventually (step1 Host.exe) R st' := fun st' h' ↦
        h'.step hp hL hK hfree hP (kH G j0)
      exact h.step hp hL hK hP (fun st' h' ↦ h'.step hp hL hK htb0 hr hrs hcp hP kS moved) moved
  have head : ∀ (N v G j0 : Nat) (st : MachineState), (lview P.T).fullList.length ≤ v + N → P.Head d0 v G j0 st →
      Eventually (step1 Host.exe) R st := by
    intro N
    induction N with
    | zero =>
      intro v G j0 st hN h
      refine h.step hp hL hK hfree hP (fun G' j' x st' h' ↦ ?_) fun hv bl σ tb st' ↦ kE v bl σ tb st' hv
      have := (List.getElem?_eq_some_iff.mp h'.item).1
      omega
    | succ N ih =>
      intro v G j0 st hN h
      exact h.step hp hL hK hfree hP (item fun G' j' st' h' ↦ ih (v + 1) G' j' st' (by omega) h')
        fun hv bl σ tb st' ↦ kE v bl σ tb st' hv
  exact ⟨head, fun v G j0 x st h ↦ item (fun G' j' st' h' ↦
    head (lview P.T).fullList.length (v + 1) G' j' st' (by omega) h') G j0 x st h⟩

end

end ProverX64V3Clmul.Execute.SegRun.Top.Merge

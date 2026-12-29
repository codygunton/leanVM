module

public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.LinksLoop
public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.BcmpStep
public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.MemStep

/-!
# `merge`'s links in `segments::run` (x86-64): the state between the links' moves

- `LoopP`: what stays fixed while output `j`'s links move: the segments' model, the table taken;
- `LoopP.St`: the state at a directive: the function's other blocks `xb` (the table's and the `Vec`s' not freed yet),
  memory's model `mo`;
- `LoopP.St.wr`: a leaf that writes words of the frame (`takeW`) and a call's return address;
- `LoopP.St.frees`: a call that gives back some of `xb`;
- `LoopP.St.back`: a run on the `Mem` (`MemBack`).
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Merge

open NativeRustcX64 ProverAsm.Runtime

open ProverAsm.Statement.TranscriptTier

open ProverAsm.Model.Execute (WalkState Mem)

open ProverAsm.Model.Hints (GPow)

open ProverAsm.Model.Segments (Prediction Arg SegOut RawTable Segment)

open ProverAsm.Commit.X64 (not_inRange_of_apart')

open ProverX64V3Clmul.Hints (GPowHdr gpowBytes inRange_off inRange_off0)

open ProverX64V3Clmul.KeccakGkr (Frame Frame.mono Frame.get_eq not_isNone_of_isSome)

open ProverX64V3Clmul.Execute.ExecOnce (segRunFrame segRunRoRegions)

open ProverX64V3Clmul.Execute.ExecOnce.MemDrop (lview)

open ProverX64V3Clmul.Execute.SegRun

open ProverX64V3Clmul.Execute.SegRun.Args (argsConsts emptyTableLabel)

open ProverX64V3Clmul.Execute.SegWalk (AgreeAt)

open ProverX64V3Clmul.Execute.WalkMem (MemHdrs MemHeld memBytes)

@[expose] public section

/-- **What stays fixed while output `j`'s links move**: the merge's state at `Mid j` (the segments `gs`, output `g`
the `j`-th, the memory `w.1` before it), the outputs' blocks `obl`, the table taken, `T` at `ctrl`, its `Vec`s `lvh`. -/
structure LoopP [Kraken.Labels] where
  (c : Ctx) (s t yp : WalkState GPow) (p : Prediction Arg) (n j : Nat) (es' : List ProverAsm.Model.Trace.Emit)
  (own ab : List Region) (ctrl : BitVec 64) (T : RawTable (List Nat)) (lvh : Nat → VecHdr) (s' : WalkState GPow)
  (gs : List SegOut) (w : WalkState GPow) (g : SegOut) (ob : BitVec 64) (obl : Nat → List Region)

namespace LoopP

variable [Kraken.Labels] (P : LoopP)

/-- The segment at the cut, its links not yet moved. -/
def seg : Segment := midSeg P.w.1 P.g (lastOf P.j P.gs.length)

/-- The walk's state with memory `mo`. -/
def walk (mo : Mem GPow) : WalkState GPow := (mo, { P.w.2.1 with steps := P.w.2.1.steps + P.g.1.steps }, P.w.2.2)

/-- Memory's links once `v` of the table's items moved. -/
def links (v : Nat) : Nat → List Nat :=
  linksTo (ownOf P.seg) P.T ((lview P.T).fullList.take v) (ensured P.w.1 P.g).links

/-- Memory once `v` of the table's items moved. -/
def mem (v : Nat) : Mem GPow := { ensured P.w.1 P.g with links := P.links v }

/-- The table's block and the `Vec`s' of the items left after `v`. -/
def left (v : Nat) : List Region := HashTable.block 32 P.ctrl P.T.mask ++ leftBlocks P.T P.lvh v

end LoopP

/-- **The state at directive `i`**: the blocks `xb` beside the call's own, memory's model `mo`. -/
structure LoopP.St [ObPin] [Host] (P : LoopP) (i : Nat) (bl : List Region) (σ : RtState) (tb : Option GPowHdr)
    (xb : List Region) (mo : Mem GPow)
    (st : MachineState) : Prop where
  env : MergeEnv P.c i P.s P.t P.yp P.p P.n bl P.own (P.ab ++ xb) σ tb st
  aEnd : AEnd P.c P.p (bnd P.n P.c.threads P.j) P.ab st.data.dmem
  held : HeldW P.c P.p P.n P.j P.yp st.data.dmem
  next : NextOut P.c P.j st.data.dmem
  outs : MergeOuts P.c P.yp P.p P.n P.j P.own P.s' P.gs P.w P.g P.ob P.obl (P.g.1, taken P.seg, P.g.2.2) st.data.dmem
  objs : ObjsHeld P.c σ tb st.data.dmem (P.walk mo) (P.c.es0 ++ P.es') bl

end

public section

variable [Host] {P : LoopP} {i i' : Nat} {bl xb xb' eb : List Region} {σ σ' : RtState} {tb tb' : Option GPowHdr}
  {mo mo' : Mem GPow} {st st' : MachineState}

/-- `Prediction::args`' constants are read-only bytes. -/
private theorem argsRo {c : Ctx} {q : BitVec 64} (hq : ArgsFoot q) : RoByte c q := by
  have key : ∀ {r : Region}, r ∈ segRunRoRegions → InRange r.1 r.2 q → RoByte c q := fun hr hin ↦
    .inl ⟨_, List.mem_append_right _ (List.mem_append_left _ hr), hin⟩
  rcases hq with hq | ⟨x, hx, hq⟩
  · exact key (r := (addrOf emptyTableLabel, 32)) (List.mem_append_left _
      (List.mem_cons_of_mem _ List.mem_cons_self)) hq
  · rw [argsConsts_len x hx] at hq
    exact key (r := (addrOf x.1, 16))
      (List.mem_append_right _ (List.mem_append_right _ (List.mem_map.mpr ⟨x, hx, rfl⟩))) hq

/-- **The merge's outputs at new memory**, the frame the same at the words they read. -/
theorem MergeOuts.agreeAt [ObPin] {c : Ctx} {yp : WalkState GPow} {p : Prediction Arg} {n j : Nat} {own : List Region}
    {d d' : DataMem} {s' w : WalkState GPow} {gs : List SegOut} {g gj : SegOut} {ob : BitVec 64}
    {obl : Nat → List Region} (h : MergeOuts c yp p n j own s' gs w g ob obl gj d)
    (hf : ∀ r ∈ [(16, 8), (24, 8), (104, 8), (176, 8), (192, 8), (240, 8), (1744, gpowBytes)] ++ heldW,
      AgreeAt d d' (c.R + BitVec.ofNat 64 r.1) r.2)
    (hr : AgreeAt d d' (c.ra + 40#64) 8)
    (ho : ∀ l : List Region, l ⊆ own → ∀ q, InRegions l q → d'.get? q = d.get? q)
    (hk : ∀ q, InRegions c.KS.ro q ∨ c.KS.reads q → d'.get? q = d.get? q)
    (hl : WalkMem.LinksKept c.ma d d') :
    MergeOuts c yp p n j own s' gs w g ob obl gj d' := by
  have hj : j < gs.length := (List.getElem?_eq_some_iff.mp h.gj').1
  have hag : ∀ i < gs.length, ∀ q, InRange ob (outBytes * gs.length) q ∨ InRegions (obl i) q ∨
      InRegions c.KS.ro q ∨ c.KS.reads q → d'.get? q = d.get? q := fun i hi q hq ↦ by
    rcases hq with hq | hq | hq
    · exact ho [(ob, outBytes * gs.length)] (fun r hr ↦ by
        rw [List.mem_singleton.mp hr]
        exact h.blocks.1) q ⟨_, List.mem_singleton_self _, hq⟩
    · exact ho (obl i) (h.blocks.2.sub i hi) q hq
    · exact hk q hq
  have fw : ∀ {o v : Nat}, (o, 8) ∈ [(16, 8), (24, 8), (104, 8), (176, 8), (192, 8), (240, 8),
      (1744, gpowBytes)] ++ heldW → WordAt d (c.R + BitVec.ofNat 64 o) 8 v →
      WordAt d' (c.R + BitVec.ofNat 64 o) 8 v := fun hm hw ↦ WordAt.of_agree hw (hf _ hm)
  refine { h with
    others := fun i g' hne hg' ↦ ?_
    out := ?_
    blocks := ⟨h.blocks.1, OutsPin.agree h.blocks.2 (hf (1744, gpowBytes) (by simp)) (hf (192, 8) (by simp))
      (fun r hr' ↦ hf r (List.mem_append_right _ hr')) hr ho hl⟩
    words := ⟨fw (List.mem_append_left _ (by simp)) h.words.1, fw (List.mem_append_left _ (by simp)) h.words.2.1,
      fw (List.mem_append_left _ (by simp)) h.words.2.2.1, fw (List.mem_append_left _ (by simp)) h.words.2.2.2.1,
      fw (List.mem_append_left _ (by simp)) h.words.2.2.2.2⟩ }
  · have hi : i < gs.length := (List.getElem?_eq_some_iff.mp hg').1
    have h' := h.others i g' hne hg'
    dsimp only at h' ⊢
    obtain ⟨⟨y, hO, hy⟩, hH, fx, fp, cl, tt, cp, nch, addr, hF, hin⟩ := h'
    exact ⟨⟨y, outAt_keep hi hH hO (hag i hi), hy⟩, heap_keep hi hH (hag i hi), fx, fp, cl, tt, cp,
      nch, addr, fixups_keep hi hF hin (fun q hq ↦ hag i hi q (hq.elim .inl fun h ↦ .inr (.inl h))), hin⟩
  · obtain ⟨⟨y, hO, hy⟩, hH, fx, fp, cl, tt, cp, nch, addr, hF, hin⟩ := h.out
    exact ⟨⟨y, outAt_keep hj hH hO (hag j hj), hy⟩, heap_keep hj hH (hag j hj), fx, fp, cl, tt, cp,
      nch, addr, fixups_keep hj hF hin (fun q hq ↦ hag j hj q (hq.elim .inl fun h ↦ .inr (.inl h))), hin⟩

omit [Host] in
/-- The merge's words off the ones the links' move writes. -/
private theorem outsW_off : ∀ r ∈ [(16, 8), (24, 8), (104, 8), (176, 8), (192, 8), (240, 8), (1744,
    gpowBytes)] ++ heldW,
    r.1 + r.2 ≤ 2448 ∧ OffW takeW r.1 r.2 := by decide

omit [Host] in
/-- `held`'s words off them. -/
private theorem heldOff {u : Nat} (hu : (36 ≤ u ∧ u < 40) ∨ (160 ≤ u ∧ u < 164) ∨ (684 ≤ u ∧ u < 688) ∨
    (944 ≤ u ∧ u < 948)) : u + 1 ≤ 2448 ∧ OffW takeW u 1 := by
  refine ⟨by omega, fun x hx ↦ ?_⟩
  simp only [takeW, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only <;> omega

/-- **A leaf that writes words of the frame** (`takeW`) and a call's return address. -/
theorem LoopP.St.wr [ObPin] (hL : Layout P.c) (hK : KitImage P.c) (h : P.St i bl σ tb xb mo st) (hat : P.c.At i' st')
    (hdf : st'.data.df = st.data.df) (hk : Kept st.data.dmem st'.data.dmem)
    (hs : SameOutside st.data.dmem st'.data.dmem (fun q ↦ InWords P.c takeW q ∨ InRange (P.c.R - 8#64) 8 q)) :
    P.St i' bl σ tb xb mo st' ∧
      (∀ o k, o + k ≤ 2448 → OffW takeW o k → AgreeAt st.data.dmem st'.data.dmem (P.c.R + BitVec.ofNat 64 o) k) ∧
      (∀ r ∈ bl ++ P.own ++ (P.ab ++ xb), ∀ q, InRange r.1 r.2 q → st'.data.dmem.get? q = st.data.dmem.get? q) ∧
      ∀ q, RoByte P.c q → st'.data.dmem.get? q = st.data.dmem.get? q := by
  have hso := h.env.base.sofar
  obtain ⟨hE, fa, hra, -, -, ro, hobj, hlk⟩ := h.env.takeWr hL h.outs hat (hdf.trans h.env.base.df) hk
    (hs.mono fun _ hq ↦ hq.imp_right .inl)
  have live : ∀ r ∈ bl ++ P.own ++ (P.ab ++ xb), ∀ q, InRange r.1 r.2 q →
      st'.data.dmem.get? q = st.data.dmem.get? q := fun r hr q hq ↦ hs q fun hw ↦ by
    refine (hso.live_safe (hso.live_of_lv hr) hq).2 (hw.elim (fun hw ↦ ?_) fun hw ↦ ?_)
    · exact scratchRet_of_scratch (inWords_scratch hso takeW_below hw)
    · exact scratchRet_of_scratch (P.c.call_scratch (hso.ret_callStk hw))
  have hown : ∀ l : List Region, l ⊆ P.own → ∀ q, InRegions l q → st'.data.dmem.get? q = st.data.dmem.get? q :=
    fun l hl q ⟨r, hr, hq⟩ ↦ live r (List.mem_append_left _ (List.mem_append_right _ (hl hr))) q hq
  refine ⟨⟨hE, h.aEnd.agree (fun u hu ↦ fa 128 8 (by decide) (by decide) u hu) fun q ⟨r, hr, hq⟩ ↦
    live r (List.mem_append_right _ (List.mem_append_left _ hr)) q hq, h.held.agree fun u hu ↦ ?_, fun ob' h' ↦ ?_,
    h.outs.agreeAt (fun r hr ↦ fa _ _ (outsW_off r hr).1 (outsW_off r hr).2) hra hown (fun q hq ↦ ro q (hK q hq)) hlk,
    hobj h.objs⟩, fa, live, ro⟩
  · have h1 := fa u 1 (heldOff hu).1 (heldOff hu).2 0 (by decide)
    rwa [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at h1
  · exact WordAt.of_agree (h.next ob' (WordAt.of_agree h' fun u hu ↦ (fa 24 8 (by decide) (by decide) u hu).symm))
      (fa 936 8 (by decide) (by decide))

/-- `held`, `aEnd` and `next` where the whole frame and `ab` stay. -/
private theorem frame_facts {c : Ctx} {p : Prediction Arg} {n j : Nat} {yp : WalkState GPow} {ab : List Region}
    {d d' : DataMem} (hf : ∀ u < 2448, d'.get? (c.R + BitVec.ofNat 64 u) = d.get? (c.R + BitVec.ofNat 64 u))
    (ha : AEnd c p (bnd n c.threads j) ab d) (hh : HeldW c p n j yp d) (hn : NextOut c j d)
    (hab : ∀ q, InRegions ab q → d'.get? q = d.get? q) :
    AEnd c p (bnd n c.threads j) ab d' ∧ HeldW c p n j yp d' ∧ NextOut c j d' := by
  have fa : ∀ o k, o + k ≤ 2448 → AgreeAt d d' (c.R + BitVec.ofNat 64 o) k := fun o k ho x hx ↦ by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact hf (o + x) (by omega)
  exact ⟨ha.agree (fun u hu ↦ fa 128 8 (by decide) u hu) hab, hh.agree fun u hu ↦ hf u (by omega), fun ob' h' ↦
    WordAt.of_agree (hn ob' (WordAt.of_agree h' fun u hu ↦ (fa 24 8 (by decide) u hu).symm))
      (fa 936 8 (by decide))⟩

/-- **A call that gives back the blocks `eb`** of `xb`, `xb'` the ones left. -/
theorem LoopP.St.frees [ObPin] (hL : Layout P.c) (hK : KitImage P.c) (h : P.St i bl σ tb xb mo st)
    (hsub : ∀ b ∈ eb, b ∈ xb) (hsl : xb'.Sublist xb) (hiff : ∀ b, b ∈ xb' ↔ b ∈ xb ∧ b ∉ eb)
    (F : Frame P.c.rt σ σ' P.c.callStk (InRegions eb) (P.c.virt st.data.dmem) (P.c.virt st'.data.dmem))
    (hlive : LiveSwap σ σ' eb []) (hhole : HoleKept (P.c.virt st.data.dmem) (P.c.virt st'.data.dmem))
    (hat : P.c.At i' st') (hdf : st'.data.df = false) :
    P.St i' bl σ' tb xb' mo st' ∧
      (∀ u < 2448, st'.data.dmem.get? (P.c.R + BitVec.ofNat 64 u) = st.data.dmem.get? (P.c.R + BitVec.ofNat 64 u)) ∧
      (∀ r ∈ bl ++ P.own ++ (P.ab ++ xb'), ∀ q, InRange r.1 r.2 q → st'.data.dmem.get? q = st.data.dmem.get? q) ∧
      ∀ q, RoByte P.c q → st'.data.dmem.get? q = st.data.dmem.get? q := by
  have hE := h.env
  have hso := hE.base.sofar
  obtain ⟨hR, hA⟩ := hE.env
  have F' : Frame P.c.rt σ σ' (scratch P.c.m0 (P.c.S + segRunFrame)) (InRegions eb) (P.c.virt st.data.dmem)
      (P.c.virt st'.data.dmem) := F.mono (fun _ hq ↦ P.c.call_scratch hq) fun _ hq ↦ hq
  have hb : ∀ b ∈ eb, b ∈ bl ++ P.own ++ (P.ab ++ xb) := fun b hb ↦
    List.mem_append_right _ (List.mem_append_right _ (hsub b hb))
  have hbσ : ∀ b ∈ eb, b ∈ σ.live := fun b h1 ↦ hso.live_of_lv (hb b h1)
  have hnw : ∀ b ∈ eb, NoWrap b.1 b.2 := fun b h1 ↦ (hso.apart.2.2 b (hbσ b h1)).2.1
  have hpos : ∀ b ∈ eb, 0 < b.2 := fun b h1 ↦ (hso.apart.2.2 b (hbσ b h1)).2.2.2.2.1
  have pw : ∀ r ∈ bl ++ P.own ++ P.ab, ∀ b ∈ xb, Apart r.1 r.2 b.1 b.2 := by
    have h1 := hE.disj.2
    rw [← List.append_assoc] at h1
    exact (List.pairwise_append.mp h1).2.2
  have hne : ∀ r ∈ bl ++ P.own ++ P.ab, r ∉ eb := fun r hr hbe ↦ by
    have h1 := pw r hr r (hsub r hbe)
    have h2 := hpos r hbe
    unfold Apart at h1
    omega
  have hmem : ∀ x, x ∈ bl ++ P.own ++ (P.ab ++ xb') ↔ x ∈ bl ++ P.own ++ (P.ab ++ xb) ∧ x ∉ eb := fun x ↦ by
    rw [← List.append_assoc, ← List.append_assoc (bl ++ P.own), List.mem_append, List.mem_append (t := xb), hiff]
    constructor
    · rintro (hx | ⟨h1, h2⟩)
      · exact ⟨.inl hx, hne x hx⟩
      · exact ⟨.inr h1, h2⟩
    · rintro ⟨hx | hx, h2⟩
      · exact .inl hx
      · exact .inr ⟨hx, h2⟩
  -- a safe byte off `eb` stays
  have keep : ∀ q, Safe P.c σ st.data.dmem q → ¬ InRegions eb q → st'.data.dmem.get? q = st.data.dmem.get? q :=
    fun q hs hn ↦ F'.get_eq hs.1.1 (fun hq ↦ hs.2 (scratchRet_of_scratch hq)) hn hs.1.2
  have hro : ∀ q, RoByte P.c q → ¬ InRegions eb q := fun q hq ⟨b, h1, hin⟩ ↦
    (hso.ro_quiet hq).2.2.2 (.inr ⟨b, List.mem_append_right _ (hb b h1), hin⟩)
  have rokeep : ∀ q, RoByte P.c q → st'.data.dmem.get? q = st.data.dmem.get? q := fun q hq ↦ by
    obtain ⟨h1, h2, h3, -⟩ := hso.ro_quiet hq
    exact keep q ⟨⟨h1, h2⟩, h3⟩ (hro q hq)
  have hblk : ∀ r ∈ bl ++ P.own ++ (P.ab ++ xb'), ∀ q, InRange r.1 r.2 q →
      st'.data.dmem.get? q = st.data.dmem.get? q := fun r hr q hq ↦ by
    obtain ⟨h1, h2⟩ := (hmem r).mp hr
    have hrσ := hso.live_of_lv h1
    refine keep q (hso.live_safe hrσ hq) fun ⟨b, hbe, hin⟩ ↦ ?_
    exact not_inRange_of_apart' (apart_of_ne hso.apart.2.1 hrσ (hbσ b hbe) fun e ↦ h2 (e ▸ hbe))
      (hso.apart.2.2 r hrσ).2.1 (hnw b hbe) hq hin
  have ho : ∀ l : List Region, l ⊆ P.own → ∀ q, InRegions l q → st'.data.dmem.get? q = st.data.dmem.get? q :=
    fun l hl q ⟨r, hr, hin⟩ ↦ hblk r (List.mem_append_left _ (List.mem_append_right _ (hl hr))) q hin
  -- the frame
  have hfr : ∀ u < 2448, st'.data.dmem.get? (P.c.R + BitVec.ofNat 64 u) =
      st.data.dmem.get? (P.c.R + BitVec.ofNat 64 u) := fun u hu ↦ by
    have hin : InRange P.c.R 2448 (P.c.R + BitVec.ofNat 64 u) := inRange_off0 hu
    have hst := hso.frame_stack (hso.frame_hi hin)
    exact F.get_eq (hso.rtPre.2.2.2.1 _ hst) (hso.not_callStk hin)
      (fun ⟨b, h1, hb'⟩ ↦ not_inRange_of_apart' (hso.stackLive b (hbσ b h1)) (hnw b h1) hso.stack_noWrap hb' hst)
      (hso.stack_mapped hst)
  have fa : ∀ o k, o + k ≤ 2448 → AgreeAt st.data.dmem st'.data.dmem (P.c.R + BitVec.ofNat 64 o) k :=
    fun o k ho x hx ↦ by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact hfr (o + x) (by omega)
  have fw : ∀ {o k v : Nat}, WordAt st.data.dmem (P.c.R + BitVec.ofNat 64 o) k v → o + k ≤ 2448 →
      WordAt st'.data.dmem (P.c.R + BitVec.ofNat 64 o) k v := fun hw hon ↦ WordAt.of_agree hw (fa _ _ hon)
  -- the environments
  have hR' := RunEnv.frees hL hso hR hb (fun q hq ↦ hro q (hK q hq)) F' hlive
  have hA' : ArgsEnv P.c σ' st'.data.dmem := by
    refine (ArgsEnv.swapOn hA fun q hq hown ↦ ?_).agree fun q hq ↦ rokeep q (argsRo hq)
    obtain ⟨h1, h2, -, -⟩ := hso.ro_quiet (argsRo (c := P.c) hq)
    exact (F.2.2.2.2.1 q hown).elim h1 fun h' ↦ h'.elim (not_isNone_of_isSome h2) (hro q (argsRo hq))
  have hso' : Sofar P.c σ' (bl ++ P.own ++ (P.ab ++ xb')) tb st'.data.dmem :=
    hso.frees hR hb hmem F' hlive hhole hL
  have hsl' : ∀ L : List Region, List.Sublist (L ++ bl ++ P.own ++ (P.ab ++ xb')) (L ++ bl ++ P.own ++ (P.ab ++ xb)) :=
    fun L ↦ List.Sublist.append_left (List.Sublist.append_left hsl _) _
  have hdis : ∀ {L L' : List Region}, List.Sublist L L' → Disjoint L' → Disjoint L := fun hs hd ↦
    ⟨fun r hr ↦ hd.1 r (hs.subset hr), hd.2.sublist hs⟩
  obtain ⟨hc, hd', ha, hP, hAr, hcs, hds, has, h480, h256⟩ := hE.pred
  have hE' : MergeEnv P.c i' P.s P.t P.yp P.p P.n bl P.own (P.ab ++ xb') σ' tb st' :=
    { hE with
      base := ⟨hat, hdf, saved_of_frame (fun hw hon _ ↦ fw hw hon) hE.base.saved, hso'⟩
      site := hE.site.frees hL hso hso' hb (fun x hx ↦ ((hmem x).mp hx).1) F' hlive fun x hx ↦
        fa 64 8 (by decide) x hx
      slots := hE.slots.imp fun _ h ↦ slots_of_frame (fun hw hon _ ↦ fw hw hon) h
      env := ⟨hR', hA'⟩
      pred := ⟨hc, hd', ha, hP.agree (fa 328 _ (by decide)) (fun i hi k hk ↦ ho _ hcs _ (vec_elem_in hP.cursors hi hk))
          (fun i hi k hk ↦ ho _ hds _ (vec_elem_in hP.dcurs hi hk)),
        hAr.agree (fa 384 _ (by decide)) (fun i hi k hk ↦ ho _ has _ (vec_elem_in hAr.hdr hi hk)), hcs, hds, has,
        fw h480 (by decide), fw h256 (by decide)⟩
      setup := setup_of_frame (fun hw hon _ ↦ fw hw hon) hE.setup
      bounds := bounds_of_frame (fun hw hon _ ↦ fw hw hon) (fun bp hbo q hq ↦ ho [_] (fun r hr' ↦ by
        rw [List.mem_singleton.mp hr']; exact hbo) q ⟨_, List.mem_singleton_self _, hq⟩) hE.bounds
      ownLive := fun b hb ↦ by
        obtain ⟨h1, h2⟩ := (hmem b).mp (by
          rw [List.append_assoc]
          exact List.mem_append_right _ hb)
        rw [List.append_assoc] at h1
        exact ⟨(hlive b).mpr (.inl ⟨hso.live_of_lv (by rw [List.append_assoc]; exact h1), h2⟩),
          (hso'.apart.2.2 b (hso'.live_of_lv (by rw [List.append_assoc]; exact List.mem_append_right _ hb))).2.2.2.2.1⟩
      disj := hdis (hsl' []) hE.disj
      objs := ⟨hdis (hsl' _) hE.objs.1, fun i hi ↦ hso'.wrs_mapped ⟨(P.c.R - 8#64, 2456), by simp [wrs],
          inRange_off0 hi⟩,
        fun i hi ↦ hso'.wrs_mapped ⟨(P.c.ma, memBytes), by simp [wrs, memBytes], inRange_off0 hi⟩,
        fun i hi ↦ hso'.wrs_mapped ⟨(P.c.ra, SegRun.runBytes), by simp [wrs, SegRun.runBytes], inRange_off0 hi⟩⟩ }
  have hra40 : AgreeAt st.data.dmem st'.data.dmem (P.c.ra + 40#64) 8 := fun x hx ↦ by
    have hin : InRange P.c.ra SegRun.runBytes (P.c.ra + 40#64 + BitVec.ofNat 64 x) :=
      inRange_off (show 40 + x < 288 by omega)
    have hr : (P.c.ra, SegRun.runBytes) ∈ objRegions P.c := by simp [objRegions]
    exact keep _ (hso.obj_safe hL hr hin) fun ⟨b, h1, hb'⟩ ↦
      not_inRange_of_apart' (hso.objsLive _ hr b (hbσ b h1)) (hL.objs_noWrap _ hr) (hnw b h1) hin hb'
  obtain ⟨g1, g2, g3⟩ := frame_facts hfr h.aEnd h.held h.next fun q ⟨r, hr, hq⟩ ↦
    hblk r (List.mem_append_right _ (List.mem_append_left _ hr)) q hq
  have inL : ∀ x ∈ bl, x ∈ bl ++ P.own ++ P.ab := fun x hx ↦ List.mem_append_left _ (List.mem_append_left _ hx)
  exact ⟨⟨hE', g1, g2, g3, h.outs.agree fa hra40 ho (fun q hq ↦ rokeep q (hK q hq))
    (linksKept_of fun i hi ↦ keep _ (hso.obj_safe hL (r := (P.c.ma, memBytes)) (by simp [objRegions]) (linksW_in hi)) fun ⟨b, h1, h2⟩ ↦
      not_inRange_of_apart' (hso.objsLive (P.c.ma, memBytes) (by simp [objRegions]) b (hbσ b h1))
        (hL.objs_noWrap (P.c.ma, memBytes) (by simp [objRegions])) (hnw b h1) (linksW_in hi) h2),
    ObjsHeld.frees hL hso hR hb h.objs (fun x hx ↦ hso.live_of_lv (List.mem_append_left _ (List.mem_append_left _ hx)))
      (fun x hx ↦ hne x (inL x hx)) F' hlive⟩, hfr, hblk, rokeep⟩

/-- **The `Mem` and the rest**: the `Mem`'s headers `hm`, the other objects' blocks `rs`; after a run that leaves the
`Mem` at `mo'` (`MemBack`), the state there. -/
theorem LoopP.St.back [ObPin] (hL : Layout P.c) (hK : KitImage P.c) (h : P.St i bl σ tb xb mo st) :
    ∃ (hm : MemHdrs) (rs : List Region), bl = hm.blocks (gless mo) ++ rs ∧
      MemHeld σ st.data.dmem P.c.ma hm (gless mo) tb ∧
      (hm.t.mask = 0 → Apart hm.ctrl 16 (rspOf P.c.m0 - BitVec.ofNat 64 (P.c.S + segRunFrame))
        (P.c.S + segRunFrame + 8)) ∧
      Sofar P.c σ (hm.blocks (gless mo) ++ (rs ++ (P.own ++ (P.ab ++ xb)))) tb st.data.dmem ∧
      (∀ b ∈ rs ++ (P.own ++ (P.ab ++ xb)), b ∉ hm.blocks (gless mo)) ∧
      ∀ {i' : Nat} {σ' : RtState} {hm' : MemHdrs} {tb' : Option GPowHdr} {mo' : Mem GPow} {st' : MachineState},
        MemBack P.c σ σ' hm hm' (gless mo) (gless mo') tb tb' (rs ++ (P.own ++ (P.ab ++ xb))) st.data.dmem
          st'.data.dmem → P.c.At i' st' → st'.data.df = false →
        P.St i' (hm'.blocks (gless mo') ++ rs) σ' tb' xb mo' st' ∧
          (∀ u < 2448, st'.data.dmem.get? (P.c.R + BitVec.ofNat 64 u) =
            st.data.dmem.get? (P.c.R + BitVec.ofNat 64 u)) ∧
          (∀ r ∈ P.own ++ (P.ab ++ xb), ∀ q, InRange r.1 r.2 q → st'.data.dmem.get? q = st.data.dmem.get? q) := by
  have hE := h.env
  have hap := hE.objs.1
  simp only [List.append_assoc] at hap
  have hH5 := (List.pairwise_append.mp hap.2).1
  simp only [List.pairwise_cons] at hH5
  have hra : Apart P.c.ma memBytes P.c.ra SegRun.runBytes := hH5.2.2.1 (P.c.ra, SegRun.runBytes) (by simp)
  have hla : Apart P.c.ma memBytes P.c.la 24 := hH5.2.2.1 (P.c.la, 24) (by simp)
  have hdA := (List.append_assoc bl P.own (P.ab ++ xb)) ▸ hE.disj
  have hdb : Disjoint bl := ⟨fun r hr ↦ hdA.1 r (List.mem_append_left _ hr), (List.pairwise_append.mp hdA.2).1⟩
  obtain ⟨hm, rs, hbl, hrs, hM, hes, hback⟩ := h.objs.split hL hra hla hdb
  have hbl' : bl = hm.blocks (gless mo) ++ rs := hbl
  have hso0 := hE.base.sofar
  have hso : Sofar P.c σ (hm.blocks (gless mo) ++ (rs ++ (P.own ++ (P.ab ++ xb)))) tb st.data.dmem := by
    rw [hbl'] at hso0
    simpa only [List.append_assoc] using hso0
  have hne : ∀ b ∈ rs ++ (P.own ++ (P.ab ++ xb)), b ∉ hm.blocks (gless mo) := fun b hb hbx ↦ by
    rcases List.mem_append.mp hb with hb | hb
    · exact hrs b hb hbx
    have h1 := (List.pairwise_append.mp hdA.2).2.2 b (hbl' ▸ List.mem_append_left _ hbx) b hb
    have h2 := (hE.ownLive b hb).2
    unfold Apart at h1
    omega
  refine ⟨hm, rs, hbl', hM, hes, hso, hne, ?_⟩
  intro i' σ' hm' tb' mo' st' hB hat hdf
  have hfr : ∀ u < 2448, st'.data.dmem.get? (P.c.R + BitVec.ofNat 64 u) =
      st.data.dmem.get? (P.c.R + BitVec.ofNat 64 u) := fun u hu ↦
    (hB.quiet _ (quiet_frame hL hso hE.env.1 (inRange_off0 hu))).1
  have fw : ∀ {o k v : Nat}, WordAt st.data.dmem (P.c.R + BitVec.ofNat 64 o) k v → o + k ≤ 2448 →
      WordAt st'.data.dmem (P.c.R + BitVec.ofNat 64 o) k v := fun hw hon ↦ WordAt.of_agree hw fun x hx ↦ by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact hfr _ (by omega)
  have hb : Base P.c i' σ' (hm'.blocks (gless mo') ++ rs ++ P.own ++ (P.ab ++ xb)) tb' st' :=
    ⟨hat, hdf, saved_of_frame (fun hw hon _ ↦ fw hw hon) hE.base.saved, Sofar.congr hB.after fun b ↦ by
      simp only [List.mem_append]
      tauto⟩
  obtain ⟨hE', hf, hr, ho, hk⟩ := hE.memBack hL hK hbl' (fun _ _ ↦ rfl) (fun _ h ↦ h) hso hE.env.1 hE.env.2 hrs hB hb
  obtain ⟨g1, g2, g3⟩ := frame_facts hfr h.aEnd h.held h.next
    (ho P.ab fun _ hx ↦ List.mem_append_right _ (List.mem_append_left _ hx))
  exact ⟨⟨hE', g1, g2, g3, h.outs.agree hf hr (fun l hl ↦ ho l fun _ hx ↦ List.mem_append_left _ (hl hx)) hk (hB.linksKept hM),
    hback hso hB⟩, hfr, fun r hr q hq ↦ ho [r] (fun x hx ↦ by rw [List.mem_singleton.mp hx]; exact hr) q
      ⟨r, List.mem_singleton_self _, hq⟩⟩

end

end ProverX64V3Clmul.Execute.SegRun.Top.Merge

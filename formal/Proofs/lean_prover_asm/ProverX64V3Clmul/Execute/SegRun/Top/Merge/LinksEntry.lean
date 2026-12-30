module

public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.EnvWin
public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.LinksTpl

/-!
# `merge`'s links in `segments::run` (x86-64): from `Mid` to the take

- `MergeEnv.linkGroup`: the first group of output `j`'s links' control bytes, a block of output `j` or, for one
  bucket, the static empty group;
- `Mid.toTake`: `Mid` (`2767`) at the template `cTake`: hashbrown's empty table (`RawTable::NEW`) and the links'
  first group its windows.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Merge

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime

open ProverAsm.Statement.TranscriptTier

open ProverAsm.Model.Execute (WalkState)

open ProverAsm.Model.Hints (GPow)

open ProverAsm.Model.Segments (Prediction Arg SegOut)

open ProverX64V3Clmul.Hints (GPowHdr)

open ProverX64V3Clmul.Execute.SegRun (slot outBytes)

open ProverX64V3Clmul.Execute.SegRun.Args (emptyTableLabel)

open ProverX64V3Clmul.Execute.SegWalk.Arith.Back.Get (load_of)

open ProverX64V3Clmul.Execute.ExecOnce.MemDrop (align16)

@[expose] public section

/-- **At `cTake`**: the ghosts' words. Output `j` (ghost `45`) at the frame's word `176`, its links' control
bytes (`47`) at its word `440`; `RawTable::NEW` (`46`); memory's links' control bytes (`90`) and mask (`91`). -/
def TakeQ [Kraken.Labels] (c : Ctx) : (Nat → BitVec 64) → MachineData → Prop := fun g m ↦
  WordAt m.dmem (c.R + 176#64) 8 (g 45).toNat ∧ WordAt m.dmem (g 45 + 440#64) 8 (g 47).toNat ∧
    g 46 = addrOf emptyTableLabel ∧ WordAt m.dmem (c.ma + 696#64) 8 (g 90).toNat ∧
    WordAt m.dmem (c.ma + 704#64) 8 (g 91).toNat

end

public section

variable [Host] {c : Ctx} {i : Nat} {s t yp : WalkState GPow} {p : Prediction Arg} {n j : Nat}
  {es' : List ProverAsm.Model.Trace.Emit} {bl own ab : List Region} {σ : RtState}
  {tb : Option GPowHdr} {st : MachineState} {ob : BitVec 64}

/-- **The first group of output `j`'s links' control bytes**, 16-aligned. -/
theorem MergeEnv.linkGroup [ObPin] (hL : Layout c) (hK : KitImage c)
    (hE : MergeEnv c i s t yp p n bl own ab σ tb st) {s' w : WalkState GPow} {gs : List SegOut}
    {g gj : SegOut} {obl : Nat → List Region}
    (hO : MergeOuts c yp p n j own s' gs w g ob obl gj st.data.dmem) :
    ∃ ctrl : BitVec 64, WordAt st.data.dmem (slot ob j + 440#64) 8 ctrl.toNat ∧
      WinOk c st.data.dmem (slot ob j) ctrl 16 ∧ ctrl.toNat % 16 = 0 := by
  have hj : j < gs.length := (List.getElem?_eq_some_iff.mp hO.gj').1
  obtain ⟨⟨y, hOut, -, -, hal⟩, hH, -⟩ := hO.out
  have hH' : SegWalk.Kit.HeapAt SegRun.walkConsts st.data.dmem (slot ob j) (slot ob j + 288#64)
    (slot ob j + 560#64) gj.1 gj.2.1 gj.2.2 (obl j) := hH
  obtain ⟨hs, _, hc, _, x, sh, rs, lb, -, hseg, hP, hbl, hem⟩ := hH'
  have w1 := hseg.links.hdr.ptr
  have ha : x.linkCtrl.toNat % 16 = 0 := by
    rw [w1.2.symm.trans hOut.seg.links.hdr.ptr.2]
    exact hal
  refine ⟨x.linkCtrl, by rwa [BitVec.add_assoc] at w1, ?_, ha⟩
  by_cases h0 : x.links.mask = 0
  · -- one bucket: the static empty group
    refine hE.winRo hO.blocks.1 hj (by decide) (by unfold NoWrap; omega) fun q hq ↦
      hK q (.inl (hem x.linkCtrl ?_ q hq))
    unfold SegWalk.emptyCtrls
    rw [hP.hx, ite_eq_left h0]
    simp
  · have hb : (x.linkCtrl - BitVec.ofNat 64 (32 * (x.links.mask + 1)),
        32 * (x.links.mask + 1) + x.links.mask + 1 + 16) ∈ obl j := by
      rw [hbl]
      refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ ?_))
      have h1 : HashTable.block 32 x.linkCtrl x.links.mask = [(x.linkCtrl -
          BitVec.ofNat 64 (32 * (x.links.mask + 1)), 32 * (x.links.mask + 1) + x.links.mask + 1 + 16)] :=
        SegWalk.Kit.block_of_dvd (by decide) h0
      unfold SegWalk.SegHdrs.blocks
      rw [hP.hx, h1]
      simp
    have h := (hE.winBlk hL hO.blocks.1 hj (b := x.linkCtrl - BitVec.ofNat 64 (32 * (x.links.mask + 1)))
      (N := 32 * (x.links.mask + 1) + x.links.mask + 1 + 16)
      (.inr ⟨hO.blocks.2.sub j hj hb, hO.blocks.2.fresh j hj _ hb⟩)
      (x := 32 * (x.links.mask + 1)) (sz := 16) (by decide) (by omega)).ok
    rwa [BitVec.sub_add_cancel] at h

/-- **The take is next**: `Mid` at `cTake`. -/
theorem Mid.toTake [ObPin] (hL : Layout c) (hK : KitImage c) (h : Mid c s t yp p n j es' bl own ab σ tb st) :
    ∃ (it : BitVec 64) (g : Nat → BitVec 64), BaseG c it g ∧
      At2 c.k c.m0 Serial.frameSize (Out c) NoH cTake (TakeQ c) g st c.rel := by
  obtain ⟨s', gs, w, gj, ob, obl, hO, -, hobj⟩ := h.model
  have hE := h.env
  have hso := hE.base.sofar
  have hj : j < gs.length := (List.getElem?_eq_some_iff.mp hO.gj').1
  obtain ⟨it, hsl⟩ := hE.slots
  obtain ⟨hm, _, _, _, _, _, _, hM, -⟩ := hobj
  have hh := hM.full.mem.links.hdr
  have wm := hh.mask
  rw [BitVec.add_assoc] at wm
  obtain ⟨lc, w440, hW1, hal1⟩ := hE.linkGroup hL hK hO
  have hob : (ob, outBytes * gs.length) ∈ bl ++ own ++ ab :=
    List.mem_append_left _ (List.mem_append_right _ hO.blocks.1)
  have h584 : outBytes * j + 584 ≤ outBytes * gs.length := by
    unfold outBytes
    omega
  obtain ⟨hS1, hS2, -⟩ := win_step hso hE.env.1 hob h584
  have F : LkFacts c 2767 σ (bl ++ own ++ ab) tb it (slot ob j) hm.ctrl hm.t.mask st :=
    ⟨hE.base, hsl, hO.words.2.2.2.2, win_obj hL hso hob h584, hE.objs.2.2.1, hh.ptr, wm,
      win_got hso hob h584, hS1, hS2⟩
  have hT := hE.env.2.table
  have hW0 : WinOk c st.data.dmem (slot ob j) (addrOf emptyTableLabel) 32 :=
    win_ro hso hob h584 (by decide) hT.2.1 fun q hq ↦ .inl ⟨(addrOf emptyTableLabel, 32),
      List.mem_append_right _ (List.mem_append_left _ (List.mem_append_left _
        (List.mem_cons_of_mem _ List.mem_cons_self))), hq⟩
  obtain ⟨e, e46, e47⟩ : ∃ e : Nat → BitVec 64, e 46 = addrOf emptyTableLabel ∧ e 47 = lc :=
    ⟨fun k ↦ if k = 46 then addrOf emptyTableLabel else lc, by simp, by simp⟩
  have g46 : lkG c it st.data.dmem (slot ob j) hm.ctrl hm.t.mask e 46 = addrOf emptyTableLabel :=
    (lkG_e (by decide)).trans e46
  have g47 : lkG c it st.data.dmem (slot ob j) hm.ctrl hm.t.mask e 47 = lc :=
    (lkG_e (by decide)).trans e47
  set g := lkG c it st.data.dmem (slot ob j) hm.ctrl hm.t.mask e with hg
  have g45 : g 45 = slot ob j := lkG_45
  have hb13 : (cTake.envAt c.k g st.data).base 13 = slot ob j :=
    (Env.base_eq (n := 584) (show (cTake.regions g)[13]? = _ from rfl)).trans g45
  have hb16 : (cTake.envAt c.k g st.data).base 16 = addrOf emptyTableLabel :=
    (Env.base_eq (n := 32) (show (cTake.regions g)[16]? = _ from rfl)).trans g46
  have hb17 : (cTake.envAt c.k g st.data).base 17 = lc :=
    (Env.base_eq (n := 16) (show (cTake.regions g)[17]? = _ from rfl)).trans g47
  have hm64 : hm.t.mask < 2 ^ 64 := wordAt8_lt wm
  have g90 : g 90 = hm.ctrl := lkG_90
  have g91 : g 91 = BitVec.ofNat 64 hm.t.mask := lkG_91
  have key : TakeQ c g st.data := by
    unfold TakeQ
    rw [g45, g46, g47, g90, g91, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hm64]
    exact ⟨hO.words.2.2.2.2, w440, rfl, hh.ptr, wm⟩
  refine ⟨it, g, at_lk (C := cTake) hL hm64 F e rfl (by decide) (fun q hq ↦ absurd hq List.not_mem_nil)
    (fun q hq ↦ ?_) (fun q hq ↦ absurd hq List.not_mem_nil) (fun q hq ↦ ?_) (fun q hq ↦ ?_)
    (fun x q hq ↦ ?_) (fun x x' q q' _ hq _ hx ↦ ?_) key⟩
  · obtain rfl := List.mem_singleton.mp hq
    show (Sym.load 13 440 8).eval (cTake.envAt c.k g st.data) =
      (cTake.envAt c.k g st.data).base 17 + BitVec.ofInt 64 0
    rw [load_of hb13 w440, hb17, ProverX64V3Clmul.Trace.ofNat_toNat']
    exact (BitVec.add_zero _).symm
  · obtain rfl := List.mem_singleton.mp hq
    exact align16 (by rw [hb17]; exact hal1)
  · obtain rfl := List.mem_singleton.mp hq
    exact hb16
  · match x, hq with
    | 0, hq =>
      obtain rfl := Option.some.inj hq
      exact ⟨by rw [e46]; exact hW0, fun h ↦ absurd (by decide) h⟩
    | 1, hq =>
      obtain rfl := Option.some.inj hq
      exact ⟨by rw [e47]; exact hW1, fun h ↦ absurd (by decide) h⟩
  · have hlt := (List.getElem?_eq_some_iff.mp hq).1
    simp only [List.length_cons, List.length_nil] at hlt
    have : x = 0 ∨ x = 1 := by omega
    rcases this with rfl | rfl <;> exact absurd (by decide) hx

end

end ProverX64V3Clmul.Execute.SegRun.Top.Merge

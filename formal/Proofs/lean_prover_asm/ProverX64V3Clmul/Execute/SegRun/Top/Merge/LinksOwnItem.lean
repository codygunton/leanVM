module

public import ProverX64V3Clmul.Execute.SegRun.Top.Fences
public import ProverX64V3Clmul.Runtime.AllocAbort
public import ProverX64V3Clmul.Runtime.ReserveAlloc
public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.LinksEnt
public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.LinksItem

/-!
# `merge`'s links in `segments::run` (x86-64): an item of the segment's own

`LoopP.Probe.step`: from the probe (`2882`) to `2968` (`LoopP.Moved`): memory's links held (`links_open`), the item's
list appended to its key's (`LX.item_walk`), the `Mem` with the new links (`links_close`, `LoopP.St.back`).
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Merge

open ProverX64V3Clmul.Runtime (AllocAbort)
open ProverX64V3Clmul.Runtime (ReserveAlloc)
open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime

open ProverAsm.Statement.TranscriptTier

open ProverAsm.Statement.RawVec (coreReserveSym)

open ProverAsm.Model.Execute (Mem)

open ProverAsm.Model.Hints (GPow)

open ProverAsm.Runtime.HashTable (foldHash32)

open ProverAsm.Commit.X64 (not_inRange_of_apart')

open ProverX64V3Clmul.Hints (GPowHdr DlogTableAt inRange_off0)

open ProverX64V3Clmul.Execute.ExecOnce (segRunFrame)

open ProverX64V3Clmul.Execute.ExecOnce.MemDrop (lview)

open ProverX64V3Clmul.Execute.SegRun

open ProverX64V3Clmul.Execute.SegmentsRun

open ProverX64V3Clmul.Execute.WalkMem (walkFrame links_words)

open ProverX64V3Clmul.Execute.SegWalk (AgreeAt)

open ProverX64V3Clmul.Execute.Links

public section

variable [Host] {P : LoopP} {i v G j0 x : Nat} {bl xb : List Region} {σ : RtState} {tb : Option GPowHdr}
  {mo : Mem GPow} {st : MachineState} {d0 : DataMem} {R : MachineState → Prop}

/-- **The empty table's static group**, where memory's links have no block: a window. -/
theorem LoopP.St.empty_win [ObPin] (h : P.St i bl σ tb xb mo st) {ctrl : BitVec 64}
    (h1 : WordAt st.data.dmem (P.c.ma + 696#64) 8 ctrl.toNat) (h2 : WordAt st.data.dmem (P.c.ma + 704#64) 8 0)
    (hL : Layout P.c) : WinOk P.c st.data.dmem (slot P.ob P.j) ctrl 16 := by
  have hso := h.env.base.sofar
  have hj : P.j < P.gs.length := (List.getElem?_eq_some_iff.mp h.outs.gj').1
  obtain ⟨_, _, _, _, _, _, _, -, -, -, -, -, -, -, -, hEG, -⟩ := h.objs
  obtain ⟨a1, a2, -, -, a5⟩ := hEG ctrl h1 h2
  have hob : (P.ob, outBytes * P.gs.length) ∈ bl ++ P.own ++ (P.ab ++ xb) :=
    List.mem_append_left _ (List.mem_append_right _ h.outs.blocks.1)
  refine win_stat hso hob (show outBytes * P.j + 584 ≤ outBytes * P.gs.length by
    unfold outBytes
    omega) (by decide) a1 fun q hq ↦ ?_
  have hst : ¬ scratchRet P.c.m0 (P.c.S + segRunFrame) q :=
    not_inRange_of_apart' (a5 _ (List.mem_append_left _ List.mem_cons_self)) a1 hso.stack_noWrap hq
  refine ⟨?_, hst, fun hw ↦ ?_⟩
  · obtain ⟨k, hk, rfl⟩ := ProverAsm.Commit.X64.InRange.exists hq
    have := a2 k (by simpa using hk)
    rw [show st.data.dmem.get? _ = _ from this]
    rfl
  · rcases hw with hw | ⟨r, hr, hin⟩
    · exact hst (scratchRet_of_scratch hw)
    · rcases List.mem_append.mp hr with hr | hr
      · exact not_inRange_of_apart' (a5 r (List.mem_append_right _ hr)) a1 (hL.objs_noWrap r hr) hq hin
      · have hl := hso.live_of_lv hr
        exact not_inRange_of_apart' (a5 r (List.mem_append_left _ (List.mem_cons_of_mem _ hl))) a1
          (hso.apart.2.2 r hl).2.1 hq hin

/-- **Every link leads below `used`** on the way. -/
theorem LoopP.Ok.links_lt (hP : P.Ok d0) (v : Nat) : ∀ k, ∀ q ∈ P.links v k, q < (ensured P.w.1 P.g).used := by
  refine linksTo_lt hP.memLt fun i hi q hq ↦ ?_
  obtain ⟨h1, h2⟩ := Worker.of_mem_fullList (List.mem_of_mem_take hi)
  obtain ⟨mp, hm, hl⟩ := hP.tab.entries
  have h3 := (hm (P.T.key i) (P.T.val i)).mpr ⟨i, h1, h2, rfl, rfl⟩
  refine hP.segLt (P.T.key i) q ?_
  rw [← hl, h3]
  exact hq

/-- **An item of the segment's own** (`2882` to `2968`): its links moved, or a stop. -/
theorem LoopP.Probe.step [ObPin] (hp : PlacedBut 3626 code P.c.k) (hL : Layout P.c) (hK : KitImage P.c)
    (htb0 : DlogTableAt P.c.σ0 P.c.m0.dmem P.c.tb0) (hr : LinksRehashKept P.c.rt (P.c.S + walkFrame))
    (hrs : ReserveAlloc coreReserveSym 4 4 P.c.rt (P.c.S + walkFrame)) (hcp : MemcpySpec P.c.rt (P.c.S + walkFrame))
    (hP : P.Ok d0) (h : P.Probe d0 v G j0 x st) (kS : ∀ st', AllocAbort st' → R st')
    (kM : ∀ st', P.Moved d0 v G j0 x st' → Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  obtain ⟨bl, σ, tb, hS, hsame, hW, h88⟩ := id h.at'
  obtain ⟨hx1, hx2⟩ := item_full h.item
  obtain ⟨hm, rs, hbl, hM, hes, hso, hne, hback⟩ := hS.back hL hK
  have henv := hS.env.env.1
  obtain ⟨hgeo, g, mp, lvh, H0, hsegT, hlk, hlv⟩ := links_open hL hso henv hM hes
  have hmask : g.mask = hm.t.mask := by rw [← hsegT]; rfl
  obtain ⟨w1, w2⟩ := links_words hM.full
  have hj : P.j < P.gs.length := (List.getElem?_eq_some_iff.mp hS.outs.gj').1
  -- the links' blocks and the others
  set other := restRegs hm (gless (P.mem v)) ++ (rs ++ (P.own ++ (P.ab ++ P.left v))) with hother
  have hperm : (hm.blocks (gless (P.mem v)) ++ (rs ++ (P.own ++ (P.ab ++ P.left v)))).Perm
      (lb hm.ctrl g lvh ++ other) := by
    have h1 := (blocks_lb hm (gless (P.mem v))).append_right (rs ++ (P.own ++ (P.ab ++ P.left v)))
    rw [List.append_assoc _ (restRegs hm (gless (P.mem v)))] at h1
    rw [lb, hmask, ← hlv]
    exact h1
  have hnd : (lb hm.ctrl g lvh ++ other).Nodup := by
    refine hperm.nodup_iff.mp ?_
    have hd := hS.env.disj
    rw [hbl] at hd
    simp only [List.append_assoc] at hd
    exact nodup_of_disjoint hd fun b hb ↦ (hso.apart.2.2 b (hso.live_of_lv hb)).2.2.2.2.1
  have hso' : Sofar P.c σ (lb hm.ctrl g lvh ++ other) tb st.data.dmem := Sofar.congr hso fun b ↦ hperm.symm.mem_iff
  obtain ⟨it, hsl⟩ := hS.env.slots
  have hob : (P.ob, outBytes * P.gs.length) ∈ other :=
    List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ hS.outs.blocks.1))
  let X : LX := ⟨P.c, σ, lb hm.ctrl g lvh, other, tb, it, P.ob, P.gs.length, P.j, st.data, itemKey P.T x⟩
  have hX : X.S := ⟨hgeo, hso', henv, htb0, fun b hb hb' ↦ (List.nodup_append.mp hnd).2.2 b hb' b hb rfl,
    hS.env.base.saved, hsl, hS.outs.words.2.2.2.2, hob, hj⟩
  let s : LG := ⟨σ, hm.ctrl, g, mp, lvh⟩
  have hIn : X.In s st.data := LkIn.start hX hS.env.base.df H0 fun h0 ↦
    hS.empty_win w1 (by rw [hmask] at h0; rwa [h0] at w2) hL
  -- the probe's start
  obtain ⟨t1, t2, t3⟩ := h.tab hm.ctrl g.mask w1 (by rw [hmask]; exact w2)
  obtain ⟨n, hpr⟩ := PrG.start H0.tab.rep (itemKey P.T x)
  have hMl : X.Ml s (g.mask + 1) n (foldHash32 (itemKey P.T x) &&& g.mask) 0 st :=
    ⟨hS.env.base.at', hIn, ⟨t1, t2, h.rbp, h.r14⟩, h.mm0, hpr, t3, by rw [h.rdx]; rfl⟩
  -- the item's `Vec`
  have hvec := hP.tab.vec x hx1 hx2
  have hpos : 0 < (P.T.val x).length := List.length_pos_iff.mpr (hP.tab.nonempty x hx1 hx2)
  have hcap : (P.T.val x).length ≤ (P.lvh x).cap.toNat := hvec.2.2.2
  have hcne : (P.lvh x).cap ≠ 0 := fun e ↦ by
    rw [e] at hcap
    have : (0 : BitVec 64).toNat = 0 := rfl
    omega
  have hblk := (hS.item_blk h.item hcne).1
  have hWv : X.W (P.T.val x) (P.lvh x).ptr (P.lvh x).cap.toNat :=
    ⟨h.h2W, h.vecs.len, h.vecs.ptr, List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _
      (List.mem_append_right _ hblk))), hpos, hcap, (hP.tab.elems x hx1 hx2).agree fun u hu ↦
        hsame _ ⟨_, hblk, inRange_off0 (by dsimp only; omega)⟩⟩
  have hf : X.MapOk (P.links v) mp := ⟨hlk, fun k l _ hkl ↦ by
    obtain ⟨u, hu, -, e⟩ := H0.tab.rep.find_of_mem hkl (foldHash32_lt k)
    obtain ⟨a1, a2, -⟩ := H0.tab.rep.find_some (foldHash32_lt k) hu
    rw [← e]
    have h1 := hM.full.mem.links.nonempty u (by rw [← hmask]; exact a1) (by
      rw [← hsegT]
      exact a2)
    rw [← hsegT] at h1
    exact h1⟩
  have ek : (itemKey P.T x).toNat = P.T.key x := by
    unfold itemKey
    rw [UInt32.toNat_ofNat', Nat.mod_eq_of_lt h.keyLt]
  have hroom : (P.links v (itemKey P.T x).toNat).length + (P.T.val x).length < 2 ^ 59 := by
    rw [ek]
    have r1 := (hS.outs.fits P.g (List.mem_of_getElem? (i := 0) (by
      rw [List.getElem?_drop, Nat.add_zero]
      exact hS.outs.gj'))).2.2.2.2 (P.T.key x)
    have r2 : P.links v (P.T.key x) = P.w.1.links (P.T.key x) := by
      have e : (ensured P.w.1 P.g).links = P.w.1.links := by
        unfold ensured
        split
        · exact ProverAsm.Model.Execute.Mem.links_ensure _
        · rfl
      unfold LoopP.links linksTo
      rw [List.find?_eq_none.mpr fun i hi he ↦ hP.tab.fresh h.item i hi (beq_iff_eq.mp he), e]
      simp only [Option.map_none, Option.getD_none, List.append_nil, ite_self]
    have r3 : P.T.val x = P.g.2.1.links (P.T.key x) := by
      obtain ⟨mp1, m1, m2⟩ := hP.tab.entries
      have m3 := (m1 (P.T.key x) (P.T.val x)).mpr ⟨x, hx1, hx2, rfl, rfl⟩
      have m4 := m2 (P.T.key x)
      rw [m3] at m4
      exact m4
    rw [r2, r3]
    omega
  refine (LX.item_walk (X := X) (s := s) (R := fun st' ↦ AllocAbort st' ∨ ∃ s', X.Dn (fun c ↦
    if c = (itemKey P.T x).toNat then P.links v c ++ P.T.val x else P.links v c) s' st') hp hL hX hWv hr hrs hcp hf hroom hMl
    (fun _ ↦ .inl) fun s' _ h' ↦ .inr ⟨s', h'⟩).bind fun st' h' ↦ ?_
  rcases h' with h' | ⟨s', hD⟩
  · exact .done _ (kS st' h')
  -- back to the `Mem`
  have hlinks : linksOf s'.mp = P.links (v + 1) := by
    rw [hD.links, LoopP.links_own hP h.item h.own, ek]
  obtain ⟨σ2, hm2, tb2, hB⟩ := links_close hL hso henv hM hes htb0 hne (m := st.data) (m' := st'.data) rfl H0 hsegT hlv
    hD.inn.step hD.inn.lh hD.ne hD.mask (by
      rw [hlinks]
      exact hP.links_lt (v + 1))
  rw [hlinks] at hB
  obtain ⟨hS2, hfr, hlv2⟩ := hback (mo' := P.mem (v + 1)) hB hD.at' hD.inn.df
  have fa : ∀ {o k : Nat}, o + k ≤ 2448 → AgreeAt st.data.dmem st'.data.dmem (P.c.R + BitVec.ofNat 64 o) k :=
    fun ho u hu ↦ by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact hfr _ (by omega)
  exact kM st' ⟨⟨_, σ2, tb2, hS2, fun q ⟨r, hr, hq⟩ ↦
    (hlv2 r (List.mem_append_right _ (List.mem_append_right _ hr)) q hq).trans (hsame q ⟨r, hr, hq⟩),
    hW.agree fun ho _ ↦ fa ho, WordAt.of_agree h88 (fa (o := 88) (by decide))⟩,
    h.scan.congr hD.inn.r12 hD.inn.rbx hD.inn.r15, h.item,
    WordAt.of_agree h.vecs.cap (fa (o := 288) (by decide)), WordAt.of_agree h.vecs.ptr (fa (o := 296) (by decide)),
    WordAt.of_agree h.vecs.len (fa (o := 168) (by decide))⟩

end

end ProverX64V3Clmul.Execute.SegRun.Top.Merge

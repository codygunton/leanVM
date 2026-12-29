module

public import ProverX64V3Clmul.Execute.SegRun.Top.SiteKeep
public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.LoopB

/-!
# `merge`'s head in `segments::run` (x86-64): the facts across `wCmp` and `bcmp`

`wCmp` (from `cCmp`, `2437`) writes the frame's words `684` and `944` (the predicted frame and
`next_free`, `limC`) and, at its call, the return address; `bcmp` writes its scratch stack. All
are on the call's own stack:

- `saved_of_frameC`, `slots_of_frameC`, `setup_of_frameC`, `bounds_of_frameC`: the frame's words
  off `684` (four bytes), `936`, `944` (the seeds' check writes `936`), `36` (four bytes) and `160`
  (`held`'s ends) move (as `saved_of_frame` … off the head's words);
- `HeadB.keepFr`: `HeadB` across writes on the call's stack that keep the frame but those words;
  `HeadB.out_live`: output `j`'s bytes are in a live block;
- `add32_toNat`, `mul32_toNat`, `bytes4_toNat`, `fp32_eval`, `nf32_eval`, `cond_ne32`,
  `cond_ne64`, `cond_eax`: the checks' values;
- `bytes_of_words`, `words_of_bytes`: `bcmp`'s byte strings as words;
- `StartIs`: output `j`'s run starts at `start(b)` exactly when a proposition holds; from a
  differing frame, `next_free` or count (`startIs_fp`, `startIs_nf`, `startIs_len`) or from the
  cursors' bytes (`startIs_bytes`);
- `StartOk`: the same check on the model alone (segment `j` stops where `b` starts), which no write
  touches; from `StartIs` by `HeadB.startOk_iff`.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Merge

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime

open ProverAsm.Statement.TranscriptTier

open ProverAsm.Model.Execute (WalkState Run)

open ProverAsm.Model.Hints (GPow)

open ProverAsm.Model.Segments (Prediction Arg Start SegOut RunSegs runStart segMachine segmentCount)

open ProverX64V3Clmul.Hints (GPowHdr inRange_off inRange_off0)

open ProverX64V3Clmul.Execute.ExecOnce (segRunFrame)

open ProverX64V3Clmul.Execute.SegRun (slot outBytes RunAt)

public section

/-! ## The frame's words off `684`, `936`, `944`, `36` and `160` -/

section

variable [Host] {c : Ctx}

/-- **The frame's saved words move** (`fw`: a word off `684`, `936`, `944`,
`36` and `160` moves). -/
theorem saved_of_frameC {d d' : DataMem}
    (fw : ∀ {o k v : Nat}, WordAt d (c.R + BitVec.ofNat 64 o) k v → o + k ≤ 2448 →
      (o + k ≤ 684 ∨ 688 ≤ o) ∧ (o + k ≤ 936 ∨ 952 ≤ o) ∧
        (o + k ≤ 36 ∨ 40 ≤ o) ∧ (o + k ≤ 160 ∨ 168 ≤ o) →
      WordAt d' (c.R + BitVec.ofNat 64 o) k v)
    (h : Saved c d) : Saved c d' := by
  obtain ⟨hsv, hret⟩ := h
  have hlen : savedRegs.length = 6 := rfl
  exact ⟨fun i hi ↦ fw (hsv i hi) (by omega) (by omega), fw hret (by decide) (by decide)⟩

/-- **The loop head's frame slots move** (`fw`). -/
theorem slots_of_frameC {d d' : DataMem}
    (fw : ∀ {o k v : Nat}, WordAt d (c.R + BitVec.ofNat 64 o) k v → o + k ≤ 2448 →
      (o + k ≤ 684 ∨ 688 ≤ o) ∧ (o + k ≤ 936 ∨ 952 ≤ o) ∧
        (o + k ≤ 36 ∨ 40 ≤ o) ∧ (o + k ≤ 160 ∨ 168 ≤ o) →
      WordAt d' (c.R + BitVec.ofNat 64 o) k v)
    {it : BitVec 64} (h : HeadSlots c it d) : HeadSlots c it d' :=
  ⟨fw h.ma (by decide) (by decide), fw h.ra (by decide) (by decide),
    fw h.la (by decide) (by decide), fw h.res (by decide) (by decide),
    fw h.pl (by decide) (by decide), fw h.plan8 (by decide) (by decide),
    fw h.plan16 (by decide) (by decide), fw h.plan40 (by decide) (by decide),
    fw h.plan32 (by decide) (by decide), fw h.links (by decide) (by decide),
    fw h.g (by decide) (by decide), fw h.prog (by decide) (by decide),
    fw h.counts (by decide) (by decide), fw h.rows (by decide) (by decide),
    fw h.inTask (by decide) (by decide), fw h.zero (by decide) (by decide),
    fw h.mask (by decide) (by decide), fw h.anon (by decide) (by decide)⟩

/-- **The merge's setup words move** (the prediction's copies, `nn` and its masks; `fw`). -/
theorem setup_of_frameC {d d' : DataMem}
    (fw : ∀ {o k v : Nat}, WordAt d (c.R + BitVec.ofNat 64 o) k v → o + k ≤ 2448 →
      (o + k ≤ 684 ∨ 688 ≤ o) ∧ (o + k ≤ 936 ∨ 952 ≤ o) ∧
        (o + k ≤ 36 ∨ 40 ≤ o) ∧ (o + k ≤ 160 ∨ 168 ≤ o) →
      WordAt d' (c.R + BitVec.ofNat 64 o) k v)
    {p : Prediction Arg}
    (h : let nn := min p.at2.cursors.length p.dcur.length
      nn < 2 ^ 60 ∧ WordAt d (c.R + 224#64) 8 nn ∧ WordAt d (c.R + 312#64) 8 (8 * nn) ∧
      WordAt d (c.R + 952#64) 8 (nn &&& 1152921504606846968) ∧
      WordAt d (c.R + 248#64) 8 ((8 * nn) &&& 9223372036854775744) ∧
      WordAt d (c.R + 896#64) 4 p.at2.fp ∧ WordAt d (c.R + 696#64) 4 p.at2.nextFree ∧
      WordAt d (c.R + 700#64) 4 p.stride ∧ WordAt d (c.R + 692#64) 4 p.dnf) :
    let nn := min p.at2.cursors.length p.dcur.length
    nn < 2 ^ 60 ∧ WordAt d' (c.R + 224#64) 8 nn ∧ WordAt d' (c.R + 312#64) 8 (8 * nn) ∧
      WordAt d' (c.R + 952#64) 8 (nn &&& 1152921504606846968) ∧
      WordAt d' (c.R + 248#64) 8 ((8 * nn) &&& 9223372036854775744) ∧
      WordAt d' (c.R + 896#64) 4 p.at2.fp ∧ WordAt d' (c.R + 696#64) 4 p.at2.nextFree ∧
      WordAt d' (c.R + 700#64) 4 p.stride ∧ WordAt d' (c.R + 692#64) 4 p.dnf := by
  obtain ⟨hnn, h224, h312, h952, h248, h896, h696, h700, h692⟩ := h
  exact ⟨hnn, fw h224 (by decide) (by decide), fw h312 (by decide) (by decide),
    fw h952 (by decide) (by decide), fw h248 (by decide) (by decide),
    fw h896 (by decide) (by decide), fw h696 (by decide) (by decide),
    fw h700 (by decide) (by decide), fw h692 (by decide) (by decide)⟩

/-- **The bounds' words move** (`fw`), memory agreeing on the bounds' block (`hag`). -/
theorem bounds_of_frameC {d d' : DataMem}
    (fw : ∀ {o k v : Nat}, WordAt d (c.R + BitVec.ofNat 64 o) k v → o + k ≤ 2448 →
      (o + k ≤ 684 ∨ 688 ≤ o) ∧ (o + k ≤ 936 ∨ 952 ≤ o) ∧
        (o + k ≤ 36 ∨ 40 ≤ o) ∧ (o + k ≤ 160 ∨ 168 ≤ o) →
      WordAt d' (c.R + BitVec.ofNat 64 o) k v)
    {n : Nat} {own : List Region}
    (hag : ∀ bp : BitVec 64, (bp, 8 * (segmentCount n c.threads + 1)) ∈ own →
      ∀ x, InRange bp (8 * (segmentCount n c.threads + 1)) x → d'.get? x = d.get? x)
    (h : ∃ bp : BitVec 64,
      WordAt d (c.R + 112#64) 8 bp.toNat ∧
      WordAt d (c.R + 80#64) 8 (segmentCount n c.threads + 1) ∧
      (∀ i < segmentCount n c.threads + 1, WordAt d (bp + BitVec.ofNat 64 (8 * i)) 8
        ((Pass.bs n c.threads).getD i 0)) ∧
      (bp, 8 * (segmentCount n c.threads + 1)) ∈ own ∧
      WordAt d (c.R + 424#64) 8 (segmentCount n c.threads) ∧
      WordAt d (c.R + 72#64) 8 (segmentCount n c.threads)) :
    ∃ bp : BitVec 64,
      WordAt d' (c.R + 112#64) 8 bp.toNat ∧
      WordAt d' (c.R + 80#64) 8 (segmentCount n c.threads + 1) ∧
      (∀ i < segmentCount n c.threads + 1, WordAt d' (bp + BitVec.ofNat 64 (8 * i)) 8
        ((Pass.bs n c.threads).getD i 0)) ∧
      (bp, 8 * (segmentCount n c.threads + 1)) ∈ own ∧
      WordAt d' (c.R + 424#64) 8 (segmentCount n c.threads) ∧
      WordAt d' (c.R + 72#64) 8 (segmentCount n c.threads) := by
  obtain ⟨bp, h112, h80, hbs, hbo, h424, h72⟩ := h
  exact ⟨bp, fw h112 (by decide) (by decide), fw h80 (by decide) (by decide),
    fun i hi ↦ WordAt.of_agree (hbs i hi) fun k hk ↦ hag bp hbo _ (inRange_off (by omega)),
    hbo, fw h424 (by decide) (by decide), fw h72 (by decide) (by decide)⟩

end

/-! ## `HeadB` across writes on the call's stack -/

section

variable [Host] {c : Ctx} {s t yp : WalkState GPow} {p : Prediction Arg} {n j : Nat}
  {es' : List ProverAsm.Model.Trace.Emit} {bl own : List Region} {tb : Option GPowHdr}

/-- **`HeadB` across writes on the call's stack** (`W`, the entry's scratch stack: `wCmp`'s
leaves, `bcmp`), the runtime unchanged, the frame's bytes kept but the words at `684`, `936`,
`944`, `36` and `160` (`hfr`): `Sofar` by `Sofar.write`; the function's blocks, the objects, the environments' and the
kit's bytes are safe, so off the call's stack. -/
theorem HeadB.keepFr [ObPin] (hL : Layout c) {xb : List Region} {σ : RtState} {d0 d : DataMem}
    (hH : HeadB c s t yp p n j es' bl own xb σ tb d0) (hk : Kept d0 d) {W : BitVec 64 → Prop}
    (hso : SameOutside d0 d W) (hW : ∀ q, W q → scratch c.m0 (c.S + segRunFrame) q)
    (hfr : ∀ t, t < 2448 → (t < 684 ∨ 688 ≤ t) → (t < 936 ∨ 952 ≤ t) →
      (t < 36 ∨ 40 ≤ t) → (t < 160 ∨ 168 ≤ t) →
      d.get? (c.R + BitVec.ofNat 64 t) = d0.get? (c.R + BitVec.ofNat 64 t)) :
    HeadB c s t yp p n j es' bl own xb σ tb d := by
  have hso0 := hH.sofar
  have ag : ∀ x, ¬ scratchRet c.m0 (c.S + segRunFrame) x → d.get? x = d0.get? x :=
    fun x hx ↦ hso x fun hw ↦ hx (scratchRet_of_scratch (hW x hw))
  have fw : ∀ {o k v : Nat}, WordAt d0 (c.R + BitVec.ofNat 64 o) k v → o + k ≤ 2448 →
      (o + k ≤ 684 ∨ 688 ≤ o) ∧ (o + k ≤ 936 ∨ 952 ≤ o) ∧
        (o + k ≤ 36 ∨ 40 ≤ o) ∧ (o + k ≤ 160 ∨ 168 ≤ o) →
      WordAt d (c.R + BitVec.ofNat 64 o) k v := fun hw hon hav ↦
    WordAt.of_agree hw fun i hi ↦ by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact hfr _ (by omega) (by omega) (by omega) (by omega) (by omega)
  have fa : ∀ {o k : Nat}, o + k ≤ 2448 → (o + k ≤ 684 ∨ 688 ≤ o) ∧ (o + k ≤ 936 ∨ 952 ≤ o) ∧
        (o + k ≤ 36 ∨ 40 ≤ o) ∧ (o + k ≤ 160 ∨ 168 ≤ o) →
      SegWalk.AgreeAt d0 d (c.R + BitVec.ofNat 64 o) k := fun hon hav i hi ↦ by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact hfr _ (by omega) (by omega) (by omega) (by omega) (by omega)
  -- the function's blocks, the objects, the environments' and the kit's bytes: safe
  have agLive : ∀ r ∈ bl ++ own, ∀ x, InRange r.1 r.2 x → d.get? x = d0.get? x := fun r hr x hx ↦
    ag x (hso0.live_safe (hso0.live_of_lv (List.mem_append_right _ hr)) hx).2
  have inOwn : ∀ L : List Region, L ⊆ own → ∀ x, InRegions L x → d.get? x = d0.get? x :=
    fun L hL x ⟨r, hr, hin⟩ ↦ agLive r (List.mem_append_right _ (hL hr)) x hin
  have agR : ∀ x, RunFoot c tb x → d.get? x = d0.get? x := fun x hx ↦
    ag x (RunFoot.safe hL hso0 hH.env.1 hx).2
  have agA : ∀ x, ArgsFoot x → d.get? x = d0.get? x := fun x hx ↦
    ag x (ArgsFoot.safe hH.env.2 hx).2
  have agK : ∀ x, InRegions c.KS.ro x ∨ c.KS.reads x → d.get? x = d0.get? x := fun x hx ↦
    ag x (hH.env.1.kit_safe hx).2
  have hbl : ∀ r ∈ bl, r ∈ σ.live := fun r hr ↦
    hso0.live_of_lv (List.mem_append_right _ (List.mem_append_left _ hr))
  refine ⟨hso0.write (W := W) (fun x hx ↦ .inl (hW x hx)) hso hk, ?_, hH.pass, hH.passE,
    hH.site.write hL hso0 (fun x hx ↦ .inl (hW x hx)) hso hk (fa (o := 64) (k := 8) (by omega) (by omega)), ?_,
    ⟨hH.env.1.agree (fun p hp ↦ hk p (hH.env.1.mapped hp)) agR, hH.env.2.agree agA⟩, hH.fit, ?_, ?_, ?_, ?_, hH.ownLive, hH.disj,
    ?_, ?_⟩
  · -- the saved words
    exact saved_of_frameC fw hH.saved
  · -- the slots
    obtain ⟨it, h⟩ := hH.slots
    exact ⟨it, slots_of_frameC fw h⟩
  · -- the prediction
    obtain ⟨hc, hd, ha, hP, hA, hcs, hds, has, h480, h256, hpo⟩ := hH.pred
    refine ⟨hc, hd, ha, hP.agree (fa (by omega) (by omega)) (fun i hi k hk ↦ ?_)
      (fun i hi k hk ↦ ?_), hA.agree (fa (by omega) (by omega)) (fun i hi k hk ↦ ?_), hcs,
      hds, has, fw h480 (by omega) (by omega), fw h256 (by omega) (by omega),
      fun ob L h24 h16 ↦ hpo ob L
        (WordAt.of_agree h24 fun i hi ↦ (fa (o := 24) (k := 8) (by omega) (by omega) i hi).symm)
        (WordAt.of_agree h16 fun i hi ↦ (fa (o := 16) (k := 8) (by omega) (by omega) i hi).symm)⟩
    · exact inOwn _ hcs _ (vec_elem_in hP.cursors hi hk)
    · exact inOwn _ hds _ (vec_elem_in hP.dcurs hi hk)
    · exact inOwn _ has _ (vec_elem_in hA.hdr hi hk)
  · -- the setup's words
    exact setup_of_frameC fw hH.setup
  · -- the bounds
    exact bounds_of_frameC fw (fun _ hbo x hx ↦ agLive _ (List.mem_append_right _ hbo) x hx)
      hH.bounds
  · -- the model
    obtain ⟨s', gs, w, g, ob, obl, hrs, hlen, hg, hmg, hfits, hobj, hoth, hob, hobl, h24, h104,
      h16, h240, h176⟩ := hH.model
    have hagO : ∀ i < gs.length, ∀ x, InRange ob (outBytes * gs.length) x ∨
        InRegions (obl i) x ∨ InRegions c.KS.ro x ∨ c.KS.reads x →
        d.get? x = d0.get? x := fun i hi x hx ↦ by
      rcases hx with hx | hx | hx | hx
      · exact agLive _ (List.mem_append_right _ hob) x hx
      · exact inOwn _ (hobl.sub i hi) x hx
      · exact agK x (.inl hx)
      · exact agK x (.inr hx)
    refine ⟨s', gs, w, g, ob, obl, hrs, hlen, hg, hmg, hfits,
      hobj.agree fun x hx ↦ ag x (ObjsFoot.safe hL hso0 hH.env.1 hobj hbl hx).2,
      fun i g hg ↦ ?_, hob,
      OutsPin.agree hobl (fa (by decide) (by decide)) (fa (by decide) (by decide))
        (fun r hr ↦ fa (heldW_le r hr)
          ((by decide : ∀ r ∈ heldW, (r.1 + r.2 ≤ 684 ∨ 688 ≤ r.1) ∧ (r.1 + r.2 ≤ 936 ∨ 952 ≤ r.1) ∧
          (r.1 + r.2 ≤ 36 ∨ 40 ≤ r.1) ∧ (r.1 + r.2 ≤ 160 ∨ 168 ≤ r.1)) r hr))
        (fun i hi ↦ ag _ (hso0.obj_safe hL (r := (c.ra, runBytes)) (by simp [objRegions]) (countsLen_in hi)).2) inOwn
        (linksKept_of fun i hi ↦ ag _ (hso0.obj_safe hL (r := (c.ma, WalkMem.memBytes)) (by simp [objRegions]) (linksW_in hi)).2),
      fw h24 (by omega) (by omega), fw h104 (by omega) (by omega),
      fw h16 (by omega) (by omega), fw h240 (by omega) (by omega), fw h176 (by omega) (by omega)⟩
    have hi : i < gs.length := by
      by_contra hn
      rw [List.getElem?_eq_none (by omega)] at hg
      cases hg
    have ho := hoth i g hg
    dsimp only at ho ⊢
    obtain ⟨⟨x, hO, hx⟩, hHp, fx, fp, ctrl, tt, cp, nch, addr, hF, hin⟩ := ho
    exact ⟨⟨x, outAt_keep hi hHp hO (hagO i hi), hx⟩, heap_keep hi hHp (hagO i hi), fx, fp,
      ctrl, tt, cp, nch, addr,
      fixups_keep hi hF hin fun x hx ↦ hagO i hi x
        (hx.imp_right .inl), hin⟩
  · obtain ⟨hdj, hm1, hm2, hm3⟩ := hH.objs
    exact ⟨hdj, fun i hi ↦ hk _ (hm1 i hi), fun i hi ↦ hk _ (hm2 i hi), fun i hi ↦ hk _ (hm3 i hi)⟩
  · -- output `j`'s streams' block: the frame's words `24`, `16` and the outputs' block kept
    obtain ⟨_, _, _, _, _, _, -, -, hg, -, -, -, -, hob, -, h24, -, -, -, -⟩ := hH.model
    exact StreamsOff.agree hH.strOff (fa (o := 24) (k := 8) (by omega) (by omega))
      (fa (o := 16) (k := 8) (by omega) (by omega)) h24 (List.getElem?_eq_some_iff.mp hg).1
      fun x hx ↦ agLive _ (List.mem_append_right _ hob) x hx

/-- **Output `j`'s bytes are in a live block** (output `j` at `o`, the frame's word `176`: the
outputs' block, one of the function's). -/
theorem HeadB.out_live [ObPin] {xb : List Region} {σ : RtState} {d : DataMem}
    (hH : HeadB c s t yp p n j es' bl own xb σ tb d) {o : BitVec 64}
    (h176 : WordAt d (c.R + 176#64) 8 o.toNat) :
    ∀ i < 584, ∃ x ∈ σ.live, InRange x.1 x.2 (o + BitVec.ofNat 64 i) := by
  obtain ⟨_, gs, _, _, ob, _, -, -, hg, -, -, -, -, hob, -, -, -, -, -, h176'⟩ := hH.model
  have e : o = slot ob j := BitVec.eq_of_toNat_eq (h176.2.symm.trans h176'.2)
  have hj : j < gs.length := (List.getElem?_eq_some_iff.mp hg).1
  intro i hi
  refine ⟨_, (hH.ownLive _ (List.mem_append_left _ hob)).1, ?_⟩
  rw [e]
  exact slot_in hj (show i < outBytes by unfold outBytes; omega)

end

/-! ## The checks' values -/

theorem pow32_lt_pow64 : (2 : Nat) ^ 32 < 2 ^ 64 := by norm_num

theorem pow32_dvd_pow64 : (2 : Nat) ^ 32 ∣ 2 ^ 64 := Nat.pow_dvd_pow 2 (by norm_num)

/-- An addition at 32 bits. -/
theorem add32_toNat (x y : BitVec 64) :
    (BinOp.apply .add .W32 x y).toNat = (x.toNat + y.toNat) % 2 ^ 32 := by
  show ((x.setWidth 32 + y.setWidth 32).setWidth 64).toNat = _
  rw [BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_setWidth, BitVec.toNat_setWidth,
    ← Nat.add_mod, Nat.mod_eq_of_lt (Nat.lt_trans (Nat.mod_lt _ (by norm_num)) pow32_lt_pow64)]

/-- A product at 32 bits. -/
theorem mul32_toNat (x y : BitVec 64) :
    (BinOp.apply .mul .W32 x y).toNat = (x.toNat * y.toNat) % 2 ^ 32 := by
  show ((x.setWidth 32 * y.setWidth 32).setWidth 64).toNat = _
  rw [BitVec.toNat_setWidth, BitVec.toNat_mul, BitVec.toNat_setWidth, BitVec.toNat_setWidth,
    ← Nat.mul_mod, Nat.mod_eq_of_lt (Nat.lt_trans (Nat.mod_lt _ (by norm_num)) pow32_lt_pow64)]

/-- A word's low four bytes. -/
theorem bytes4_toNat (x : BitVec 64) :
    (UnOp.apply (.bytes 0 4) .W64 x).toNat = x.toNat % 2 ^ 32 := by
  show (BitVec.ofNat 64 (x.toNat / 2 ^ (8 * 0) % 2 ^ 32)).toNat = _
  rw [BitVec.toNat_ofNat, Nat.mul_zero, Nat.pow_zero, Nat.div_one,
    Nat.mod_eq_of_lt (Nat.lt_trans (Nat.mod_lt _ (by norm_num)) pow32_lt_pow64)]

/-- A value's low 32 bits. -/
theorem low32_toNat' (x : BitVec 64) : (low .W32 x).toNat = x.toNat % 2 ^ 32 := by
  show (x.setWidth 32).toNat = _
  rw [BitVec.toNat_setWidth]

section

variable [Kraken.Labels]

/-- **The predicted frame at 32 bits** (`wCmp`'s `fp + stride (b - 2)`): the frame's words `896`
and `700` (region `0`'s `904`, `708`), `b ≥ 2` the ghost `50`. -/
theorem fp32_eval {E : Env} {a s b : Nat} (hb : 2 ≤ b) (h50 : E.vars 50 = BitVec.ofNat 64 b)
    (hx : E.load 0 904 4 = BitVec.ofNat 64 a) (ha : a < 2 ^ 32)
    (hy : E.load 0 708 4 = BitVec.ofNat 64 s) (hs : s < 2 ^ 32) :
    ((Sym.bin .add .W32 (.load 0 904 4) (.bin .mul .W32 (.load 0 708 4) b2)).eval E).toNat =
      (a + (b - 2) * s) % 2 ^ 32 := by
  have e2 : BitVec.ofNat 64 b + BitVec.ofNat 64 18446744073709551614 = BitVec.ofNat 64 (b - 2) :=
    ProverX64V3Clmul.Execute.SegRun.sub2_val hb
  have hm : (BinOp.apply .mul .W32 (E.load 0 708 4)
      (BinOp.apply .add .W64 (E.vars 50) (BitVec.ofNat 64 18446744073709551614))).toNat =
      s * ((b - 2) % 2 ^ 64) % 2 ^ 32 := by
    rw [mul32_toNat, ProverX64V3Clmul.Trace.add_apply, h50, e2, hy, BitVec.toNat_ofNat,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans hs pow32_lt_pow64)]
  show (BinOp.apply .add .W32 (E.load 0 904 4) (BinOp.apply .mul .W32 (E.load 0 708 4)
    (BinOp.apply .add .W64 (E.vars 50) (BitVec.ofNat 64 18446744073709551614)))).toNat = _
  rw [add32_toNat, hm, hx, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans ha pow32_lt_pow64),
    Nat.add_mod_mod, Nat.mul_comm (b - 2) s]
  exact (Nat.ModEq.refl a).add
    (((Nat.mod_modEq (b - 2) (2 ^ 64)).of_dvd pow32_dvd_pow64).mul_left s)

/-- **The predicted `next_free` at 32 bits** (`wCmp`'s `next_free + (b - 2) dnf`): the frame's
words `696` and `692` (region `0`'s `704`, `700`). -/
theorem nf32_eval {E : Env} {a s b : Nat} (hb : 2 ≤ b) (h50 : E.vars 50 = BitVec.ofNat 64 b)
    (hx : E.load 0 704 4 = BitVec.ofNat 64 a) (ha : a < 2 ^ 32)
    (hy : E.load 0 700 4 = BitVec.ofNat 64 s) (hs : s < 2 ^ 32) :
    ((Sym.bin .add .W32 (.load 0 704 4) (.bin .mul .W32 b2 (.load 0 700 4))).eval E).toNat =
      (a + (b - 2) * s) % 2 ^ 32 := by
  have e2 : BitVec.ofNat 64 b + BitVec.ofNat 64 18446744073709551614 = BitVec.ofNat 64 (b - 2) :=
    ProverX64V3Clmul.Execute.SegRun.sub2_val hb
  have hm : (BinOp.apply .mul .W32
      (BinOp.apply .add .W64 (E.vars 50) (BitVec.ofNat 64 18446744073709551614))
      (E.load 0 700 4)).toNat = (b - 2) % 2 ^ 64 * s % 2 ^ 32 := by
    rw [mul32_toNat, ProverX64V3Clmul.Trace.add_apply, h50, e2, hy, BitVec.toNat_ofNat,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans hs pow32_lt_pow64)]
  show (BinOp.apply .add .W32 (E.load 0 704 4) (BinOp.apply .mul .W32
    (BinOp.apply .add .W64 (E.vars 50) (BitVec.ofNat 64 18446744073709551614))
    (E.load 0 700 4))).toNat = _
  rw [add32_toNat, hm, hx, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans ha pow32_lt_pow64),
    Nat.add_mod_mod]
  exact (Nat.ModEq.refl a).add
    (((Nat.mod_modEq (b - 2) (2 ^ 64)).of_dvd pow32_dvd_pow64).mul_right s)

/-- **A 32-bit equality test, negated** (`cmp`, `jne`): `false` exactly when the two values agree
in their low 32 bits. -/
theorem cond_ne32 {E : Env} {x y : Sym} {b : Bool}
    (h : (SBool.not (.cmp .eq .W32 x y)).eval E = b) :
    (x.eval E).toNat % 2 ^ 32 = (y.eval E).toNat % 2 ^ 32 ↔ b = false := by
  subst h
  show _ ↔ (!(low .W32 (x.eval E) == low .W32 (y.eval E))) = false
  rw [Bool.not_eq_false', beq_iff_eq, ← low32_toNat', ← low32_toNat', BitVec.toNat_inj]

/-- **A 64-bit equality test, negated**: `false` exactly when the two values are equal. -/
theorem cond_ne64 {E : Env} {x y : Sym} {b : Bool}
    (h : (SBool.not (.cmp .eq .W64 x y)).eval E = b) : x.eval E = y.eval E ↔ b = false := by
  subst h
  show _ ↔ (!(low .W64 (x.eval E) == low .W64 (y.eval E))) = false
  rw [Bool.not_eq_false', beq_iff_eq, low_W64, low_W64]

/-- **`test %eax, %eax`, `jne`**: `false` exactly when EAX (`bcmp`'s `int`) is zero. -/
theorem cond_eax {E : Env} {b : Bool}
    (h : (SBool.not (.cmp .eq .W32 (.bin .and .W32 (.reg .rax) (.reg .rax)) (.lit 0))).eval E =
      b) :
    (E.regs .rax).toNat % 2 ^ 32 = 0 ↔ b = false := by
  have e : (BinOp.apply .and .W32 (E.regs .rax) (E.regs .rax)).toNat =
      (E.regs .rax).toNat % 2 ^ 32 := by
    show (((E.regs .rax).setWidth 32 &&& (E.regs .rax).setWidth 32).setWidth 64).toNat = _
    rw [BitVec.and_self, BitVec.toNat_setWidth, BitVec.toNat_setWidth,
      Nat.mod_eq_of_lt (Nat.lt_trans (Nat.mod_lt _ (by norm_num)) pow32_lt_pow64)]
  have h1 := cond_ne32 h
  have e0 : ((Sym.lit 0).eval E).toNat = 0 := by
    show (BitVec.ofNat 64 0).toNat = 0
    rw [BitVec.toNat_ofNat, Nat.zero_mod]
  rw [show ((Sym.bin .and .W32 (.reg .rax) (.reg .rax)).eval E).toNat =
      (E.regs .rax).toNat % 2 ^ 32 from e, e0, Nat.mod_mod, Nat.zero_mod] at h1
  exact h1

end

/-- **A 32-bit word is zero in its low half** exactly when its `toNat` is, modulo `2 ^ 32`. -/
theorem setWidth32_eq_zero (x : BitVec 64) : x.setWidth 32 = 0 ↔ x.toNat % 2 ^ 32 = 0 := by
  constructor
  · intro h
    have e := congrArg BitVec.toNat h
    rw [BitVec.toNat_setWidth] at e
    exact e
  · intro h
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth]
    exact h

/-! ## Words and bytes -/

/-- **A word read at `a'`** where memory from `a'` reads as from `a`. -/
theorem wordAt_shift {d : DataMem} {a a' : BitVec 64} {n v : Nat} (h : WordAt d a n v)
    (he : ∀ i < n, d.get? (a' + BitVec.ofNat 64 i) = d.get? (a + BitVec.ofNat 64 i)) :
    WordAt d a' n v := by
  refine ⟨fun i hi ↦ by rw [he i hi]; exact h.1 i hi, ?_⟩
  rw [← h.2]
  unfold wordOf
  congr 1
  exact List.map_congr_left fun i hi ↦ by rw [he i (List.mem_range.mp hi)]

/-- **Four bytes written little-endian** from `x`: the word `x mod 2 ^ 32`. -/
theorem wordAt_low4 {d : DataMem} {a x : BitVec 64}
    (h : ∀ i < 4, d.get? (a + BitVec.ofNat 64 i) = some (Sym.byteOf x i)) :
    WordAt d a 4 (x.toNat % 2 ^ 32) := by
  refine wordAt_of_digits (Nat.lt_of_lt_of_eq (Nat.mod_lt _ (by norm_num)) (by norm_num))
    fun i hi ↦ ?_
  rw [h i hi, Sym.byteOf]
  congr 1
  apply UInt8.toNat_inj.mp
  rw [UInt8.toNat_ofNat', UInt8.toNat_ofNat']
  have e1 : (2 : Nat) ^ 32 = 2 ^ (8 * i) * 2 ^ (8 * (4 - i)) := by
    rw [← Nat.pow_add]
    congr 1
    omega
  have e2 : (256 : Nat) ^ i = 2 ^ (8 * i) := by rw [Nat.pow_mul]
  have hd : 2 ^ 8 ∣ 2 ^ (8 * (4 - i)) := Nat.pow_dvd_pow 2 (by omega)
  rw [e1, e2, Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd _ hd]

/-- **Eight bytes written little-endian** from `x`: the word `x`. -/
theorem wordAt_full8 {d : DataMem} {a x : BitVec 64}
    (h : ∀ i < 8, d.get? (a + BitVec.ofNat 64 i) = some (Sym.byteOf x i)) :
    WordAt d a 8 x.toNat :=
  wordAt_of_digits x.isLt fun i hi ↦ by
    rw [h i hi, Sym.byteOf, Nat.pow_mul]

/-- **Equal words give equal bytes**: `n` words of `8` bytes from `a` and from `b`, each with
the same value, are the same `8 n` bytes. -/
theorem bytes_of_words {d : DataMem} {a b : BitVec 64} {n : Nat}
    (h : ∀ i < n, ∃ v, WordAt d (a + BitVec.ofNat 64 (8 * i)) 8 v ∧
      WordAt d (b + BitVec.ofNat 64 (8 * i)) 8 v) :
    NativeRustcX64.bytesOf d a (8 * n) = NativeRustcX64.bytesOf d b (8 * n) := by
  unfold NativeRustcX64.bytesOf
  refine List.map_congr_left fun k hk ↦ ?_
  have hk' := List.mem_range.mp hk
  obtain ⟨v, ha, hb⟩ := h (k / 8) (by omega)
  have e : ∀ x : BitVec 64, x + BitVec.ofNat 64 k =
      x + BitVec.ofNat 64 (8 * (k / 8)) + BitVec.ofNat 64 (k % 8) := fun x ↦ by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.div_add_mod]
  rw [e a, e b, ProverX64V3Clmul.Hints.get?_of_wordAt ha (Nat.mod_lt _ (by decide)),
    ProverX64V3Clmul.Hints.get?_of_wordAt hb (Nat.mod_lt _ (by decide))]

/-- **Equal bytes give equal words**: the `8 n` bytes from `a` and from `b` the same, the words
at index `i < n` are equal. -/
theorem words_of_bytes {d : DataMem} {a b : BitVec 64} {n : Nat}
    (h : NativeRustcX64.bytesOf d a (8 * n) = NativeRustcX64.bytesOf d b (8 * n)) {i : Nat}
    (hi : i < n) {v w : Nat} (ha : WordAt d (a + BitVec.ofNat 64 (8 * i)) 8 v)
    (hb : WordAt d (b + BitVec.ofNat 64 (8 * i)) 8 w) : v = w := by
  rw [← ha.2, ← hb.2]
  unfold wordOf
  congr 1
  refine List.map_congr_left fun t ht ↦ ?_
  have ht' := List.mem_range.mp ht
  have e : (NativeRustcX64.bytesOf d a (8 * n))[8 * i + t]? =
      (NativeRustcX64.bytesOf d b (8 * n))[8 * i + t]? := by rw [h]
  unfold NativeRustcX64.bytesOf at e
  rw [List.getElem?_map, List.getElem?_map, List.getElem?_range (by omega)] at e
  have e' : (d.get? (a + BitVec.ofNat 64 (8 * i + t))).getD 0 =
      (d.get? (b + BitVec.ofNat 64 (8 * i + t))).getD 0 := Option.some.inj e
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, BitVec.add_assoc, ← BitVec.ofNat_add, e']

/-- The bytes of a range where memory agrees on it. -/
theorem bytesOf_agree {d d' : DataMem} {a : BitVec 64} {n : Nat}
    (h : ∀ i < n, d'.get? (a + BitVec.ofNat 64 i) = d.get? (a + BitVec.ofNat 64 i)) :
    NativeRustcX64.bytesOf d' a n = NativeRustcX64.bytesOf d a n := by
  unfold NativeRustcX64.bytesOf
  exact List.map_congr_left fun i hi ↦ by rw [h i (List.mem_range.mp hi)]

/-! ## The start check -/

/-- Two starts with the same frame, `next_free` and cursors. -/
theorem start_ext {x y : Start} (h1 : x.fp = y.fp) (h2 : x.nextFree = y.nextFree)
    (h3 : x.cursors = y.cursors) : x = y := by
  cases x
  cases y
  dsimp only at h1 h2 h3
  subst h1 h2 h3
  rfl

/-- `start(b)` has `min(at2.cursors.len(), dcur.len())` cursors. -/
theorem start_len (p : Prediction Arg) (b : Nat) :
    (p.start b).cursors.length = min p.at2.cursors.length p.dcur.length := by
  simp only [Prediction.start, List.length_zipWith]

/-- `start_of(r)` has as many cursors as `r` has streams. -/
theorem runStart_len (r : Run) : (runStart r).cursors.length = r.streams.size := by
  simp only [runStart, Array.length_toList, Array.size_map]

/-- `start_of(r)`'s cursor `i` is stream `i`'s. -/
theorem runStart_getD (r : Run) {i : Nat} (hi : i < r.streams.size) :
    (runStart r).cursors.getD i 0 = r.streams[i].next := by
  have hl : i < (runStart r).cursors.length := by rw [runStart_len]; exact hi
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl, Option.getD_some]
  simp only [runStart, Array.getElem_toList, Array.getElem_map]

section

variable [Kraken.Labels]

/-- **Output `j`'s run starts at `start(b)` exactly when `ok`** (memory `d`): every `Run` held at
the address at the frame's word `176` (output `j`'s, `RunAt`) has `start_of` equal to
`start(b)` exactly when `ok` holds (`segments.rs:374`, `start_of(r) == end`, as the walks
decide it). -/
@[expose] def StartIs (c : Ctx) (p : Prediction Arg) (b : Nat) (d : DataMem) (ok : Prop) : Prop :=
  ∀ (o : BitVec 64) (hs : VecHdr) (es : Nat → BitVec 64 × Nat) (hc : VecHdr) (pcs : Nat) (r : Run),
    WordAt d (c.R + 176#64) 8 o.toNat → RunAt d o hs es hc pcs r → (runStart r = p.start b ↔ ok)

variable {c : Ctx} {p : Prediction Arg} {b : Nat}

/-- **The frames differ**: output `j` at `o` (the frame's word `176`), its run's frame (its word
`276`) `v` not `start(b)`'s. -/
theorem startIs_fp {d : DataMem} {o : BitVec 64} {v : Nat}
    (h176 : WordAt d (c.R + 176#64) 8 o.toNat) (hv : WordAt d (o + 276#64) 4 v)
    (hne : v ≠ (p.start b).fp) : StartIs c p b d False := by
  intro o' hs es hc pcs r h176' hR
  have e : o' = o := BitVec.eq_of_toNat_eq (h176'.2.symm.trans h176.2)
  subst e
  exact iff_false_intro fun he ↦ hne ((hv.2.symm.trans hR.fp.2).trans (congrArg Start.fp he))

/-- **The `next_free`s differ** (output `j`'s word `280`). -/
theorem startIs_nf {d : DataMem} {o : BitVec 64} {v : Nat}
    (h176 : WordAt d (c.R + 176#64) 8 o.toNat) (hv : WordAt d (o + 280#64) 4 v)
    (hne : v ≠ (p.start b).nextFree) : StartIs c p b d False := by
  intro o' hs es hc pcs r h176' hR
  have e : o' = o := BitVec.eq_of_toNat_eq (h176'.2.symm.trans h176.2)
  subst e
  exact iff_false_intro fun he ↦
    hne ((hv.2.symm.trans hR.nextFree.2).trans (congrArg Start.nextFree he))

/-- **The counts differ**: the streams' count (output `j`'s word `16`) not `start(b)`'s cursors'. -/
theorem startIs_len {d : DataMem} {o : BitVec 64} {len : Nat}
    (h176 : WordAt d (c.R + 176#64) 8 o.toNat) (hv : WordAt d (o + 16#64) 8 len)
    (hne : len ≠ min p.at2.cursors.length p.dcur.length) : StartIs c p b d False := by
  intro o' hs es hc pcs r h176' hR
  have e : o' = o := BitVec.eq_of_toNat_eq (h176'.2.symm.trans h176.2)
  subst e
  refine iff_false_intro fun he ↦ hne ?_
  rw [← start_len p b, ← he, runStart_len]
  exact hv.2.symm.trans hR.streams.2.2.1.2

/-- **The start check as `bcmp` decides it**: output `j` at `o` (the frame's word `176`) with
`start(b)`'s frame and `next_free` (its words `276`, `280`), its streams at `sp` (word `8`), `len`
of them (word `16`), as many as `start(b)`'s cursors; `B` at `bb` holding the streams' cursors
(`BFill`), `A` at `a` holding `start(b)`'s: the run starts at `start(b)` exactly when the `8 len`
bytes of `B` and `A` are equal. -/
theorem startIs_bytes {d : DataMem} {o sp bb a : BitVec 64} {len : Nat}
    (h176 : WordAt d (c.R + 176#64) 8 o.toNat) (hfp : WordAt d (o + 276#64) 4 (p.start b).fp)
    (hnf : WordAt d (o + 280#64) 4 (p.start b).nextFree) (hsp : WordAt d (o + 8#64) 8 sp.toNat)
    (hlen : WordAt d (o + 16#64) 8 len) (hnn : len = (p.start b).cursors.length)
    (hB : BFill sp bb d len)
    (hA : ∀ i < len, WordAt d (a + BitVec.ofNat 64 (8 * i)) 8 ((p.start b).cursors.getD i 0)) :
    StartIs c p b d
      (NativeRustcX64.bytesOf d bb (8 * len) = NativeRustcX64.bytesOf d a (8 * len)) := by
  intro o' hs es hc pcs r h176' hR
  have e : o' = o := BitVec.eq_of_toNat_eq (h176'.2.symm.trans h176.2)
  subst e
  have hsz : r.streams.size = len := hR.streams.2.2.1.2.symm.trans hlen.2
  have hptr : hs.ptr = sp := BitVec.eq_of_toNat_eq (hR.streams.2.1.2.symm.trans hsp.2)
  -- `B`'s entry `i`: stream `i`'s cursor
  have hBi : ∀ i (hi : i < r.streams.size),
      WordAt d (bb + BitVec.ofNat 64 (8 * i)) 8 r.streams[i].next := fun i hi ↦ by
    have hn := (hR.stream i hi).next
    rw [hptr, BitVec.add_assoc, ← BitVec.ofNat_add] at hn
    obtain ⟨v, h1, h2⟩ := hB i (by omega)
    rw [h1.2.symm.trans hn.2] at h2
    exact h2
  constructor
  · intro he
    refine bytes_of_words fun i hi ↦ ⟨(r.streams[i]'(by omega)).next, hBi i (by omega), ?_⟩
    have h := hA i hi
    rw [← he, runStart_getD r (by omega)] at h
    exact h
  · intro hb
    refine start_ext (hR.fp.2.symm.trans hfp.2) (hR.nextFree.2.symm.trans hnf.2) ?_
    apply List.ext_getElem
    · rw [runStart_len, hsz, hnn]
    · intro i h1 h2
      have hi : i < len := by
        rw [runStart_len, hsz] at h1
        exact h1
      have e1 := words_of_bytes hb hi (hBi i (by omega)) (hA i hi)
      have g1 : (runStart r).cursors.getD i 0 = (runStart r).cursors[i] := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1, Option.getD_some]
      have g2 : (p.start b).cursors.getD i 0 = (p.start b).cursors[i] := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2, Option.getD_some]
      rw [← g1, ← g2, runStart_getD r (by omega)]
      exact e1

end

/-! ## The start check on the model -/

/-- **Segment `j` stops where `b = bounds[j + 1]` starts** (`segments.rs:374`, `start_of(r) == end`
holds): of the segments' runs `gs`, output `j`'s run starts as `Prediction::start(b)`. The model's
fact alone (`HeadOk`'s second half), so no write touches it. -/
@[expose] def StartOk [Kraken.Labels] (c : Ctx) (p : Prediction Arg) (n j : Nat)
    (yp : WalkState GPow) : Prop :=
  ∀ (s' : WalkState GPow) (gs : List SegOut) (g : SegOut),
    RunSegs (segMachine c.plan) p (Pass.bs n c.threads) 0 yp (some (s', gs)) → gs[j]? = some g →
    runStart g.1 = p.start (bnd n c.threads j)

/-- **`StartOk` as the walks decide it** (`StartIs` at a memory with `HeadB`): output `j`'s run is
the model's segment `j` (`HeadB.model`), the segments' runs are unique (`RunSegs.det`). -/
theorem HeadB.startOk_iff [ObPin] [Host] {c : Ctx} {s t yp : WalkState GPow} {p : Prediction Arg}
    {n j : Nat} {es' : List ProverAsm.Model.Trace.Emit} {bl own xb : List Region} {σ : RtState}
    {tb : Option GPowHdr} {d : DataMem} (hH : HeadB c s t yp p n j es' bl own xb σ tb d) {ok : Prop}
    (h : StartIs c p (bnd n c.threads j) d ok) : StartOk c p n j yp ↔ ok := by
  obtain ⟨s', gs, _, g, ob, _, hrs, -, hg, -, -, -, hoth, -, -, -, -, -, -, h176⟩ := hH.model
  have ho := hoth j g hg
  dsimp only at ho
  rw [ite_eq_right (Nat.lt_irrefl j)] at ho
  obtain ⟨⟨x, hO, -⟩, -⟩ := ho
  have e := h _ _ _ _ _ _ h176 hO.run
  refine ⟨fun hs ↦ e.mp (hs s' gs g hrs hg), fun hk s2 gs2 g2 hrs2 hg2 ↦ ?_⟩
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (hrs.det hrs2))
  obtain rfl := Option.some.inj (hg.symm.trans hg2)
  exact e.mpr hk

end

end ProverX64V3Clmul.Execute.SegRun.Top.Merge

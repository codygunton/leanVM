module

public import ProverAsm.Witness.X64.BlockLanes.StepsLoop
public import ProverAsm.Runtime.X64.CallRule
public meta import ProverAsm.Witness.X64.BlockLanes.Walks

/-!
# `block_lanes_into`'s body: the frees and the return

- `Ok.freeEff`: `free` of the function's newest live block, as `At2.call` asks for it;
- `c618_step`, `c624_step`: `free` of `u`, then of the state; the segments stay;
- `c626_exit`: the epilogue writes the `Vec` at the result and returns, `BlockLanesPost`.
-/

namespace ProverAsm.Witness.X64.BlockLanes.Into

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverX64V3Clmul.KeccakGkr.WitnessBlockLanesInto
open ProverAsm.Witness.X64.Tramp (stateBytes BufIs)
open ProverAsm.Witness.X64.Tramp.Run (inRange_add)
open ProverAsm.Witness.X64.Tramp.Round (not_inRange_apart)
open ProverAsm.Contract.KeccakGkr (BlockLanesPost)
open ProverAsm.Statement.Commit (off)

-- One declaration at a time, to bound the memory of this module's kernel checks.
set_option Elab.async false

@[expose] public section

section
variable [Host] {k : Nat} {x : Ctx}

/-- **`free` of the function's newest live block** at a call from a cut: what it did, and the
runtime with the block off. -/
theorem Ok.freeEff (hx : Ok x) {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st st1 st2 : MachineState} {S : SState}
    (hA : At2 k x.m0 48 x.Out (Hs x) A P g st (rtRel x.σ0.own)) (hrs : A.rs = rs) (hborn : A.born = [])
    (hB : BaseG x g) (hm : Match (A.envAt k g st.data) S st1.data)
    (hr : rspOf st1.data = x.fr - 8#64) {σ : RtState} {b : BitVec 64} {n : Nat}
    {bs : List (BitVec 64 × Nat)} (hlive : σ.live = ((b, n) :: bs) ++ x.σ0.live)
    (hown : ∀ p, σ.own p → x.σ0.own p ∨ Unm x.m0 p)
    (hborn' : ∀ c ∈ (b, n) :: bs, ∀ i < c.2,
      x.σ0.own (c.1 + BitVec.ofNat 64 i) ∨ Unm x.m0 (c.1 + BitVec.ofNat 64 i))
    (hh : ∀ q, InHole q → Unm x.m0 q → (st1.data.dmem.get? q).isNone) (hthr : SameThreads x.σ0 σ)
    (hrdi : reg st1.data .rdi = b) (hb0 : b ≠ 0) (hpost : FreePost x.rt x.S' σ n st1.data st2.data)
    {B : Cut2} {g' : Nat → BitVec 64} {p : Nat} :
    CallEff (A.envAt k g st.data) x.Out x.m0 B g' p []
        (fun a ↦ σ.own a ∨ scratch st1.data x.S' a ∨ InRange b n a ∨
          (st1.data.dmem.get? a).isNone) st1.data st2.data (rtRel x.σ0.own) ∧
      RtNow x bs st2.data.dmem ∧
      SameOutside st1.data.dmem st2.data.dmem (fun a ↦ σ.own a ∨ scratch st1.data x.S' a ∨
        InRange b n a ∨ (st1.data.dmem.get? a).isNone) := by
  have hk1 : KeptOff x.σ0.own x.m0.dmem st1.data.dmem :=
    (hA.kept.trans (hm.kept_ro hA.wf)).off
  obtain ⟨σ', hrp, hrt2⟩ := Tramp.RtNow.free (tls0 _ _) (tls0 _ _) hlive hown hthr hborn' hk1 hh noCell
    hrdi hb0 hpost
  have hG : ∀ a, InRange b n a → x.σ0.own a ∨ Unm x.m0 a := fun a h ↦ by
    obtain ⟨j, hj, rfl⟩ := Tramp.eq_add_of_inRange h
    exact hborn' _ List.mem_cons_self _ hj
  exact ⟨hx.callEff hA hrs hborn hB hm hr hrp.2.2.2.1 hrp.1.1
    (rtKept hown hrp.1.2 fun a h ↦ ⟨h, hG a h⟩) fun a h ↦ rtFoot hown hG h, hrt2, hrp.2.2.2.1⟩

/-- **The slot's rounds survive a `free`** of a block of the function. -/
theorem Ok.slotCall (hx : Ok x) {d1 : MachineData} {d' : DataMem} (hr : rspOf d1 = x.fr - 8#64)
    (hk : KeptOff x.σ0.own x.m0.dmem d1.dmem) {σ : RtState} {b : BitVec 64} {n : Nat}
    {bs : List (BitVec 64 × Nat)} (hown : ∀ p, σ.own p → x.σ0.own p ∨ Unm x.m0 p)
    (hborn : ∀ c ∈ (b, n) :: bs, ∀ i < c.2,
      x.σ0.own (c.1 + BitVec.ofNat 64 i) ∨ Unm x.m0 (c.1 + BitVec.ofNat 64 i))
    (hs : SameOutside d1.dmem d' (fun a ↦ σ.own a ∨ scratch d1 x.S' a ∨ InRange b n a ∨
      (d1.dmem.get? a).isNone)) (h : SlotDone x 25 d1.dmem) : SlotDone x 25 d' :=
  h.keep hs (fun p hp hw ↦ by
    have ho := hx.slotOff hp
    have no : ¬ (x.σ0.own p ∨ Unm x.m0 p) := fun h ↦ h.elim ho.2.1.1 ho.2.1.2.1
    rcases hw with hw | hw | hw | hw
    · exact no (hown p hw)
    · exact ho.1 (hx.calleeRet hr (by simp only [scratch, scratchRet, InRange] at hw ⊢; omega))
    · obtain ⟨j, hj, rfl⟩ := Tramp.eq_add_of_inRange hw
      exact no (hborn _ List.mem_cons_self j hj)
    · exact no (Tramp.own_or_unm hk hw)) (Nat.le_refl _)

/-- Two live blocks of the function: apart, not wrapping. -/
theorem live2 {b1 b2 : BitVec 64 × Nat} {d : DataMem} (h : RtNow x [b1, b2] d) :
    Apart b1.1 b1.2 b2.1 b2.2 ∧ NoWrap b1.1 b1.2 ∧ NoWrap b2.1 b2.2 := by
  obtain ⟨σ, hrtσ, -, hlive, -⟩ := h
  have hm1 : b1 ∈ σ.live := by rw [hlive]; simp
  have hm2 : b2 ∈ σ.live := by rw [hlive]; simp
  have hp := hrtσ.2.1.2.1
  unfold LiveDisjoint at hp
  rw [hlive, List.pairwise_append] at hp
  exact ⟨(List.pairwise_pair (R := fun b b' : BitVec 64 × Nat ↦ Apart b.1 b.2 b'.1 b'.2)).mp hp.1,
    (hrtσ.2.1.2.2 _ hm1).2.1, (hrtσ.2.1.2.2 _ hm2).2.1⟩

/-- **The first free**: `free` of `u`. -/
theorem c618_step (hp : Placed code k) (hx : Ok x) (hfs : FreeSpec x.rt x.S')
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k x.m0 48 x.Out (Hs x) (c618 x.tag) (P618 x) g st (rtRel x.σ0.own)) :
    Eventually (step1 Host.exe)
      (fun st' ↦ ∃ g', At2 k x.m0 48 x.Out (Hs x) (c624 x.tag) (P624 x) g' st' (rtRel x.σ0.own)) st := by
  obtain ⟨⟨hbuf, h23, h24, h27, hrt⟩, hseg, hsd⟩ := hA.p
  have hB := hbuf.1.1
  have h21 := hB.2.2.2.2.2.2
  obtain ⟨S0, hw, chk_618⟩ := walk_618 x.tag
  refine At2.walk hp hA (cuts := cuts) (jt := jt) hw ⟨rfl, trivial⟩
    ⟨fun st1 ⟨hm, _, hpc⟩ ↦ ?_, trivial⟩
  let env := (c618 x.tag).envAt k g st.data
  have hk1 : KeptOff x.σ0.own x.m0.dmem st1.data.dmem :=
    (hA.kept.trans (hm.kept_ro hA.wf)).off
  obtain ⟨hrt1, -, hseg1, hsd1⟩ := hx.leafKeep hA rfl hB hrt hm chk_618.1
  have hseg1 := hseg1 (Nat.le_refl _) hseg
  have hr : rspOf st1.data = x.fr - 8#64 := (rsp_call rfl hm chk_618.2.1).trans h21
  have hrdi : reg st1.data .rdi = g 24 := hm.regs .rdi (.var 24) chk_618.2.2.1
  obtain ⟨-, -, -, huW, -, hbW, -, hub, -⟩ := Ok.liveFacts hx hrt1
  obtain ⟨σ, hrtσ, htls, hlive, hown, hborn, hh1, hthr⟩ := id hrt1
  have hmem : (g 24, stateBytes) ∈ σ.live := by rw [hlive]; simp
  refine (At2.call hA hm hpc (B := c624 x.tag) (hfs σ stateBytes)
    ⟨freePre_live (hx.rtPre hr hk1 hrtσ hown)
      (by rw [show st1.data.regs.get64 .rdi = _ from hrdi]; exact hmem) fun i hi h ↦
      (hx.blockByte hrt1 (b := (g 24, stateBytes)) (by simp) (Tramp.Run.inRange_add hi)).2
        (hx.calleeRet hr (by rw [← hrdi]; exact h)),
      .of (by have := hx.fr_toNat; rw [hr, BitVec.toNat_sub, BitVec.toNat_ofNat]; omega) (hm.df.trans hbuf.1.2.2)⟩
    rfl (σ := []) (res := []) (resM := []) (p := 7) (lim := L6') (clim := []) (cp := [])
    (Rc := fun a ↦ σ.own a ∨ scratch st1.data x.S' a ∨ InRange (g 24) stateBytes a ∨
      (st1.data.dmem.get? a).isNone) chk_618.2.2.2 fun st2 ⟨hpost, hdf2⟩ ↦ ?_).mono
    fun st2 h ↦ ⟨_, h⟩
  obtain ⟨heff, hrt2, hso⟩ := hx.freeEff hA rfl rfl hB hm hr hlive hown hborn hh1 hthr hrdi h24 hpost
  have hseg2 : SegDone x (g 22) x.q st2.data.dmem := hseg1.keep hso
    fun mm hmm l hl w hw z hz i hi ↦ by
      obtain ⟨o, ho, e⟩ := seg_in (x := x) (buf := g 22) hmm hl hw hz hi
      rw [e]
      exact hx.blockNotCall hrtσ hlive hborn hr buf_mem (Tramp.Run.inRange_add ho)
        (not_inRange_apart hub huW hbW ho)
  exact ⟨heff, (fun c hc ↦ by cases hc), fresh2_none (Nat.le_refl _), (fun q hq ↦ by cases hq),
    frameAlign_ok hx rfl rfl h21,
    fun a h ↦ (covered_cov (gC_gok [] [] [] env st2.data) rfl
      (H' := Hs x (gC [] [] [] env st2.data)) (fun a h ↦ h) a h).elim .inl
        fun h ↦ .inr (.inl h),
    ⟨⟨⟨hB, hbuf.1.2.1, hdf2⟩, hbuf.2⟩, h23, h27, hrt2, hseg2,
      hx.slotCall hr hk1 hown hborn hso (hsd1 (by decide) hsd)⟩⟩

/-- **The second free**: `free` of the state. -/
theorem c624_step (hp : Placed code k) (hx : Ok x) (hfs : FreeSpec x.rt x.S')
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k x.m0 48 x.Out (Hs x) (c624 x.tag) (P624 x) g st (rtRel x.σ0.own)) :
    Eventually (step1 Host.exe)
      (fun st' ↦ ∃ g', At2 k x.m0 48 x.Out (Hs x) (c626 x.tag) (P626 x) g' st' (rtRel x.σ0.own)) st := by
  obtain ⟨hbuf, h23, h27, hrt, hseg, hsd⟩ := hA.p
  have hB := hbuf.1.1
  have h21 := hB.2.2.2.2.2.2
  obtain ⟨S0, hw, chk_624⟩ := walk_624 x.tag
  refine At2.walk hp hA (cuts := cuts) (jt := jt) hw ⟨rfl, trivial⟩
    ⟨fun st1 ⟨hm, _, hpc⟩ ↦ ?_, trivial⟩
  let env := (c624 x.tag).envAt k g st.data
  have hk1 : KeptOff x.σ0.own x.m0.dmem st1.data.dmem :=
    (hA.kept.trans (hm.kept_ro hA.wf)).off
  have hW := hm.sameOutside_within hA.wf chk_624.1
  have hrt1 := rtNow_leaf hx rfl h21 hA hm hW hrt
  have hseg1 : SegDone x (g 22) x.q st1.data.dmem := hseg.keep hW
    fun mm hmm l hl w hw z hz i hi ↦ by
      obtain ⟨o, ho, e⟩ := seg_in (x := x) (buf := g 22) hmm hl hw hz hi
      rw [e]
      exact hx.blockNotLeaf rfl h21 hrt (b := (g 22, 8 * x.len)) (by simp) (Tramp.Run.inRange_add ho)
  have hr : rspOf st1.data = x.fr - 8#64 := (rsp_call rfl hm chk_624.2.1).trans h21
  have hrdi : reg st1.data .rdi = g 23 := hm.regs .rdi (.var 23) chk_624.2.2.1
  obtain ⟨hsb, hstW, hbW⟩ := live2 hrt1
  obtain ⟨σ, hrtσ, htls, hlive, hown, hborn, hh1, hthr⟩ := id hrt1
  have hmem : (g 23, stateBytes) ∈ σ.live := by rw [hlive]; simp
  refine (At2.call hA hm hpc (B := c626 x.tag) (hfs σ stateBytes)
    ⟨freePre_live (hx.rtPre hr hk1 hrtσ hown)
      (by rw [show st1.data.regs.get64 .rdi = _ from hrdi]; exact hmem) fun i hi h ↦
      (hx.blockByte hrt1 (b := (g 23, stateBytes)) (by simp) (Tramp.Run.inRange_add hi)).2
        (hx.calleeRet hr (by rw [← hrdi]; exact h)),
      .of (by have := hx.fr_toNat; rw [hr, BitVec.toNat_sub, BitVec.toNat_ofNat]; omega) (hm.df.trans hbuf.1.2.2)⟩
    rfl (σ := []) (res := []) (resM := []) (p := 7) (lim := L6') (clim := []) (cp := [])
    (Rc := fun a ↦ σ.own a ∨ scratch st1.data x.S' a ∨ InRange (g 23) stateBytes a ∨
      (st1.data.dmem.get? a).isNone) chk_624.2.2.2 fun st2 ⟨hpost, hdf2⟩ ↦ ?_).mono
    fun st2 h ↦ ⟨_, h⟩
  obtain ⟨heff, hrt2, hso⟩ := hx.freeEff hA rfl rfl hB hm hr hlive hown hborn hh1 hthr hrdi h23 hpost
  have hseg2 : SegDone x (g 22) x.q st2.data.dmem := hseg1.keep hso
    fun mm hmm l hl w hw z hz i hi ↦ by
      obtain ⟨o, ho, e⟩ := seg_in (x := x) (buf := g 22) hmm hl hw hz hi
      rw [e]
      exact hx.blockNotCall hrtσ hlive hborn hr (b := (g 22, 8 * x.len)) (by simp)
        (Tramp.Run.inRange_add ho) (not_inRange_apart hsb hstW hbW ho)
  exact ⟨heff, (fun c hc ↦ by cases hc), fresh2_none (Nat.le_refl _), (fun q hq ↦ by cases hq),
    frameAlign_ok hx rfl rfl h21,
    fun a h ↦ (covered_cov (gC_gok [] [] [] env st2.data) rfl
      (H' := Hs x (gC [] [] [] env st2.data)) (fun a h ↦ h) a h).elim .inl
        fun h ↦ .inr (.inl h),
    ⟨⟨⟨hB, hbuf.1.2.1, hdf2⟩, hbuf.2⟩, h27, hrt2, hseg2,
      hx.slotCall hr hk1 hown hborn hso (hx.slotLeaf rfl h21 hW (by decide) hsd)⟩⟩

/-- A word a walk writes. -/
theorem wordAt_of_write {env : Env} {S : SState} {m : MachineData} (hm : Match env S m) {r o : Nat}
    {b : BitVec 64} {sz : Nat} (hb : env.regions[r]? = some (b, sz)) (hle : o + 8 ≤ sz) {v : Sym}
    (hw : ∀ i < 8, findWrite r (o + i) S.mem = some (v, i)) :
    WordAt m.dmem (b + BitVec.ofNat 64 o) 8 (v.eval env).toNat := by
  refine ProverAsm.Runtime.wordAt_of_digits (v.eval env).isLt fun i hi ↦ ?_
  have := hm.bytesAt_write hb hle hw i (by simp; exact hi)
  rw [this, List.getElem_map, List.getElem_range, Sym.byteOf, Nat.pow_mul]

/-- A byte of the result: none of the runtime's, data memory, off its GOT slots. -/
theorem Ok.resOff (hx : Ok x) {p : BitVec 64} (h : InRange x.res 24 p) :
    ¬ x.σ0.own p ∧ ¬ Unm x.m0 p ∧ OffRt x.σ0 0 (fun _ ↦ 0) 0 (fun _ ↦ (0, 0)) p := by
  obtain ⟨j, hj, rfl⟩ := Tramp.eq_add_of_inRange h
  have hr := (hx.argOff res_mem).2 j hj
  refine ⟨hr.2.1, fun hu ↦ ?_, hr.2.1, fun l hl i hi hin ↦ hr.2.2 l hl i hi
    (Tramp.inRange_one.mp hin).symm, fun _ hi ↦ absurd hi (Nat.not_lt_zero _)⟩
  have := hx.resMapped j hj
  unfold Unm at hu
  rw [Option.isNone_iff_eq_none.mp hu] at this
  cases this

/-- **The return**: the epilogue writes the `Vec` (the capacity and the length `len`, the buffer)
at the result and returns, with `BlockLanesPost`. -/
theorem c626_exit (hp : Placed code k) (hx : Ok x) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k x.m0 48 x.Out (Hs x) (c626 x.tag) (P626 x) g st (rtRel x.σ0.own)) :
    Eventually (step1 Host.exe) (fun st' ↦ st'.pc = retOf x.m0 ∧
      rspOf st'.data = rspOf x.m0 + 8#64 ∧
      BlockLanesPost x.rt x.S x.σ0 x.depth x.sl x.m0 st'.data) st := by
  obtain ⟨hbuf, h27, hrt, hseg, hsd⟩ := hA.p
  have hB := hbuf.1.1
  have h21 := hB.2.2.2.2.2.2
  obtain ⟨S0, hw, chk_626⟩ := walk_626 x.tag
  refine At2.walk hp hA (cuts := cuts) (jt := jt) hw ⟨trivial, trivial⟩
    ⟨fun st' ⟨hm, _, hpc⟩ ↦ ?_, trivial⟩
  obtain ⟨h1, h2, h3, h4⟩ := hA.exit hm hpc (lim := [(1, 0, 24)]) chk_626.1
  have hso := hm.sameOutside_within hA.wf (lim := [(1, 0, 24)]) chk_626.2.1
  have hk := hm.kept_ro hA.wf
  -- the result's region
  have hb1 : ((c626 x.tag).envAt k g st.data).regions[1]? = some (x.res, 24) := by
    show ((c626 x.tag).regions g)[1]? = _
    rw [Cut.regions_get]
    show some (g 5, 24) = _
    rw [hB.2.1]
  have hres : ∀ a, InLim ((c626 x.tag).envAt k g st.data) [(1, 0, 24)] a → InRange x.res 24 a := by
    rintro a ⟨q, hq, b, sz, hb, h1, h2⟩
    simp only [List.mem_singleton] at hq
    subst hq
    rw [hb1] at hb
    simp only [Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    obtain ⟨hnw, -⟩ := hx.argOff res_mem
    unfold NoWrap at hnw
    rw [inRange_iff hnw]
    simp only at h1 h2
    omega
  have hrt' : RtNow x [(g 22, 8 * x.len)] st'.data.dmem :=
    hrt.keep hk hso fun a h ↦ hx.resOff (hres a h)
  have hseg' : SegDone x (g 22) x.q st'.data.dmem := hseg.keep hso
    fun mm hmm l hl w hw z hz i hi h ↦ by
      obtain ⟨o, ho, e⟩ := seg_in (x := x) (buf := g 22) hmm hl hw hz hi
      rw [e] at h
      have hb := hx.blockByte hrt (b := (g 22, 8 * x.len)) (by simp) (Tramp.Run.inRange_add ho)
      have hr := hx.resOff (hres _ h)
      rcases hb.1 with h' | h'
      · exact hr.1 h'
      · exact hr.2.1 h'
  -- the result's words
  have hw : ∀ {o : Nat} {v : Sym}, o + 8 ≤ 24 → (∀ i < 8, findWrite 1 (o + i) S0.mem = some (v, i)) →
      WordAt st'.data.dmem (x.res + BitVec.ofNat 64 o) 8
        (v.eval ((c626 x.tag).envAt k g st.data)).toNat := fun ho hv ↦ wordAt_of_write hm hb1 ho hv
  have e27 : (Sym.var 27).eval ((c626 x.tag).envAt k g st.data) = BitVec.ofNat 64 x.len := h27
  have hlen : (BitVec.ofNat 64 x.len).toNat = x.len := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt len_lt]
  obtain ⟨-, -, w0, w8, w16⟩ := chk_626
  have hcap := hw (o := 0) (by decide) w0
  rw [e27, hlen, BitVec.add_zero] at hcap
  have hptr := hw (o := 8) (by decide) w8
  have hlen' := hw (o := 16) (by decide) w16
  rw [e27, hlen] at hlen'
  refine .done _ ⟨h1, h2, post_of hx hrt' hbuf.2.2 hbuf.2.1 h3 (hm.df.trans hbuf.1.2.2) ?_
    hcap hptr hlen' hseg' (hsd.keep hso (fun p hp hw ↦ (hx.slotOff hp).2.2.1 (hres p hw)) (Nat.le_refl _))⟩
  refine (h4.mono fun q h ↦ ?_)
  rcases h with h | h | h | h
  · rcases inLim_append.mp h with h | h
    · exact .inl (hx.dirtyScratch rfl rfl hB.1 h21 h)
    · exact .inr (.inr (.inr (.inl (hres q h))))
  · exact .inr (.inr (.inr (.inr h)))
  · rcases h with h | h
    · exact .inl (hx.scratchOf (by
        have := hx.outLow_lt h
        have hfr := hx.fr_toNat
        have hlo := hx.lo_toNat
        have e : (x.fr - 8#64 - x.lo).toNat = x.fr.toNat - 8 - x.lo.toNat := by
          simp only [Ctx.lo, Ctx.rsp0] at *; bv_omega
        simp only [InRange] at h
        rw [e, BitVec.toNat_sub] at h
        have := q.isLt
        omega) (by have := hx.outLow_lt h; have := hx.fr_toNat; omega))
    · exact .inr (.inl h)
  · exact .inr (.inr (.inl h))

end

end

end ProverAsm.Witness.X64.BlockLanes.Into

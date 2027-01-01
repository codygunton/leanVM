module

public import ProverAsm.Witness.X64.FromCommitted.Tail.Steps
public import ProverAsm.Runtime.Word
public meta import ProverAsm.Witness.X64.FromCommitted.Tail.Walks

/-!
# `from_committed` after the tasks: the padding block

`t344_step`: from the padding's extent, `block_lanes_into(depth, &[], Some(slot))` by its contract
(`BlockLanesSpec`): `Ok.blockLanesPre` is its precondition at the call, `Ok.laneEff` what it leaves: the lanes'
`Vec` live, the extent's words the model's (`PadDone`), the runtime as before.
-/

namespace ProverAsm.Witness.X64.FromCommitted.Tail

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverX64V3Clmul.KeccakGkr.WitnessFromCommitted
open ProverAsm.Statement.Commit (off UsizeAt)
open ProverAsm.Statement.Commit.X64 (InRegions)
open ProverAsm.Contract.KeccakGkr (BlockLanesSpec BlockLanesPre BlockLanesPost slotRegions)
open ProverAsm.Witness.X64.BlockLanes.Into (tabs tls0 usizeAt_of_wordAt wordAt_of_usizeAt wordAt_of_write eq_of_test)
open ProverAsm.Witness.X64.Tramp (eq_add_of_inRange own_or_unm)
open ProverAsm.Witness.X64.Tramp.Run (inRange_add apart_of_ne)

-- One declaration at a time, to bound the memory of this module's kernel checks.
set_option Elab.async false

@[expose] public section

section
variable [Host] {k : Nat} {x : Ctx} {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop}
  {g : Nat → BitVec 64} {st st1 st2 : MachineState} {S : SState}

omit [Host] in
/-- `n` bytes of the frame at offset `o`: their place, and each clean. -/
theorem Ok.frSub [Kraken.Labels] (hx : Ok x) {o n : Nat} (h : o + n ≤ 232) (hn : 0 < n) :
    (x.fr + BitVec.ofNat 64 o).toNat = x.fr.toNat + o ∧ NoWrap (x.fr + BitVec.ofNat 64 o) n ∧
      ∀ i < n, scratchRet x.m0 x.S (x.fr + BitVec.ofNat 64 o + BitVec.ofNat 64 i) := by
  have e := (hx.frameByte (i := o) (by omega)).1
  have hf := hx.fr_toNat
  refine ⟨e, by unfold NoWrap; rw [e]; omega, fun i hi ↦ ?_⟩
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact (hx.frameByte (by omega)).2.1

/-- **A read-only byte** is as at the entry after a leaf. -/
theorem Ok.sameAt (hx : Ok x) (hA : At2 k x.m0 224 x.Out Hn A P g st (rtRel x.own)) (hrs : A.rs = rs)
    (hd : A.dirty = t362.dirty) (hB : BaseG x g) (hm : Match (A.envAt k g st.data) S st1.data)
    {lim : List (Nat × Nat × Nat)} (hl : ∀ q ∈ lim, q ∈ [(0, 0, 224), (1, 0, 88), (2, 0, 1), (5, 0, 40)])
    (hw : writesWithin S lim = true) {p : BitVec 64} (ho : ¬ x.own p) (hp0 : (x.m0.dmem.get? p).isSome) (hs : ¬ scratchRet x.m0 x.S p)
    (hr : ¬ InRange x.res 88 p) (hi : ¬ InRange x.it 1 p) : st1.data.dmem.get? p = x.m0.dmem.get? p := by
  have no : ¬ (scratch x.m0 x.S p ∨ InRange x.res 88 p ∨ InRange x.it 1 p ∨
      (A.rs = rs ++ [(36, 40)] ∧ InRange (g 36) 40 p)) := by
    rintro (h | h | h | h)
    · exact hs (by unfold scratch scratchRet InRange at *; omega)
    · exact hr h
    · exact hi h
    · exact rs_ne (hrs.symm.trans h.1)
  refine (hm.sameOutside_within hA.wf hw p fun h ↦ no (hx.limCases (.inl hrs) hB hl h)).trans
    (hA.frame p fun h ↦ ?_)
  rcases h with h | h | h | h
  · exact no (hx.limCases (.inl hrs) hB (by rw [hd]; decide) h)
  · exact h
  · exact h.elim (fun h ↦ hs (outLow h).2) ho
  · exact not_unm hp0 h

/-- A table's byte: none of the runtime's, data memory, off the stack. -/
theorem Ok.tabByte (hx : Ok x) {t : Label × List UInt8} (ht : t ∈ tabs) {i : Nat} (hi : i < t.2.length) :
    ¬ x.own ((Kraken.label! t.1).toBitVec + BitVec.ofNat 64 i) ∧
      (x.m0.dmem.get? ((Kraken.label! t.1).toBitVec + BitVec.ofNat 64 i)).isSome ∧
      ¬ scratchRet x.m0 x.S ((Kraken.label! t.1).toBitVec + BitVec.ofNat 64 i) := by
  obtain ⟨-, hmap, hnw, hap⟩ := hx.tables t ht
  have hst := hx.stack
  unfold StackOk at hst
  have hsnw : NoWrap (rspOf x.m0 - BitVec.ofNat 64 x.S) (x.S + 8) := by
    unfold NoWrap
    rw [Tramp.Round.toNat_sub_ofNat hst.1]
    omega
  exact ⟨(hx.tabOff t ht i hi).1, hmap i hi, Tramp.Round.not_inRange_apart (Or.symm hap) hsnw hnw hi⟩

/-- **The tables at the call.** -/
theorem Ok.tablesAt (hx : Ok x) (hA : At2 k x.m0 224 x.Out Hn A P g st (rtRel x.own)) (hrs : A.rs = rs)
    (hd : A.dirty = t362.dirty) (hB : BaseG x g) (hm : Match (A.envAt k g st.data) S st1.data)
    {lim : List (Nat × Nat × Nat)} (hl : ∀ q ∈ lim, q ∈ [(0, 0, 224), (1, 0, 88), (2, 0, 1), (5, 0, 40)])
    (hw : writesWithin S lim = true) (hr : rspOf st1.data = x.fr) :
    ProverAsm.Statement.TablesAt st1.data x.S' tabs := fun t ht ↦ by
  have same : ∀ i < t.2.length, st1.data.dmem.get? ((Kraken.label! t.1).toBitVec + BitVec.ofNat 64 i) =
      x.m0.dmem.get? ((Kraken.label! t.1).toBitVec + BitVec.ofNat 64 i) := fun i hi ↦
    have hb := hx.tabByte ht hi
    hx.sameAt hA hrs hd hB hm hl hw hb.1 hb.2.1 hb.2.2 (hx.tabOff t ht i hi).2.1 (hx.tabOff t ht i hi).2.2
  obtain ⟨⟨hby, hal⟩, hmap, hnw, hap⟩ := hx.tables t ht
  refine ⟨⟨fun i hi ↦ by rw [same i hi]; exact hby i hi, hal⟩, fun i hi ↦ by rw [same i hi]; exact hmap i hi, hnw, ?_⟩
  obtain ⟨h1, h2, h3⟩ := hx.fr_toNat
  have hlo := hx.lo_toNat
  have hst := hx.stack
  unfold StackOk at hst
  unfold Apart ProverAsm.Statement.stackOf at hap ⊢
  rw [hr, Tramp.Round.toNat_sub_ofNat (by omega)]
  rw [Tramp.Round.toNat_sub_ofNat hst.1] at hap
  simp only [Ctx.rsp0] at *
  omega

/-- **`block_lanes_into`'s precondition** at its call: the slot's words in the frame at `80`, the result's at `40`, the
padding's extent the function's only live block. -/
theorem Ok.blockLanesPre (hx : Ok x) {b : BitVec 64} {m : MachineData} {σ : RtState} (hr : rspOf m = x.fr)
    (hk : KeptOff x.own x.m0.dmem m.dmem) (hrtσ : RtAt x.rt σ m.dmem)
    (hown : ∀ p, σ.own p → x.σ0.own p ∨ Unm x.m0 p) (hlive : σ.live = [(b, 2560000)] ++ x.σ0.live)
    (hrt : RtNow x [(b, 2560000)] m.dmem) (hdf : m.df = false)
    (hrdi : reg m .rdi = x.fr + BitVec.ofNat 64 48) (hrsi : (reg m .rsi).toNat = x.depth)
    (hrdx : reg m .rdx = x.fr + BitVec.ofNat 64 88)
    (hs0 : WordAt m.dmem (x.fr + BitVec.ofNat 64 88) 8 1)
    (hs8 : WordAt m.dmem (x.fr + BitVec.ofNat 64 96) 8 b.toNat)
    (hs16 : WordAt m.dmem (x.fr + BitVec.ofNat 64 104) 8 12800)
    (htab : ProverAsm.Statement.TablesAt m x.S' tabs) : BlockLanesPre x.rt x.S' σ x.depth (some b) m := by
  obtain ⟨h1, h2, h3⟩ := hx.fr_toNat
  have hal := hx.align
  have hlo := hx.lo_toNat
  obtain ⟨hbM, hbW, hbG⟩ := hrt.blockAt (List.mem_singleton_self _)
  have hf1 := hx.frSub (o := 48) (n := 24) (by decide) (by decide)
  have hf2 := hx.frSub (o := 88) (n := 24) (by decide) (by decide)
  have nown : ∀ {p}, Clean x p → ¬ σ.own p := fun hc ho ↦ hc.notNew ((hown _ ho).imp_left .inl)
  have mapped : ∀ {a : BitVec 64} {n : Nat}, (∀ i < n, scratchRet x.m0 x.S (a + BitVec.ofNat 64 i)) →
      Mapped m.dmem a n := fun h i hi ↦ hk _ (hx.stackClean (h i hi)).1 (hx.stackClean (h i hi)).2.1
  have hS : (rspOf m - BitVec.ofNat 64 x.S').toNat = x.fr.toNat - x.S' := by
    rw [hr, Tramp.Round.toNat_sub_ofNat (by omega)]
  have padClean : ∀ {p}, Clean x p → ¬ InRange b 2560000 p := fun hc h ↦
    hc.notNew ((hrt.block (List.mem_singleton_self _) h).imp_left .inl)
  -- a frame area as one of the call's regions
  have area : ∀ {o : Nat}, 8 ≤ o → o + 24 ≤ 232 →
      ProverAsm.Statement.Commit.X64.OffStack m x.S' (x.fr + BitVec.ofNat 64 o) 24 ∧
        (∀ i < 24, ¬ σ.own (off (x.fr + BitVec.ofNat 64 o) i)) ∧ GotApart (x.fr + BitVec.ofNat 64 o) 24 :=
    fun {o} ho h ↦ by
      obtain ⟨e, hnw, hb⟩ := hx.frSub h (by decide : 0 < 24)
      refine ⟨⟨hnw, ?_⟩, fun i hi ↦ nown (hx.stackClean (hb i hi)), fun l hl i hi hin ↦ ?_⟩
      · unfold Apart; rw [e, hS]; omega
      · obtain ⟨j, hj, e'⟩ := eq_add_of_inRange hin
        exact hx.gotOff l hl i hi (e' ▸ hb j hj)
  have apPad : ∀ {o : Nat}, o + 24 ≤ 232 → Apart (x.fr + BitVec.ofNat 64 o) 24 b 2560000 := fun h ↦
    apart_of_ne (by decide) (by decide) fun i hi j hj e ↦
      padClean (hx.stackClean ((hx.frSub h (by decide)).2.2 i hi)) (e ▸ Tramp.Run.inRange_add hj)
  refine ⟨hx.rtPre hr hk hrtσ hown, by rw [hr]; omega, hdf, hrsi, hx.depthPos, hx.depthDvd, ?_, ?_, ?_, ⟨?_, ?_⟩, htab,
    (htab (ProverAsm.Statement.Keccak.rcLabel, ProverAsm.Statement.Keccak.rcBytes)
      (List.mem_append_right _ (List.mem_singleton_self _))).1.1, fun r hr' i hi ↦ ?_⟩
  · rw [hrdx]
    refine ⟨usizeAt_of_wordAt hs0, usizeAt_of_wordAt ?_, usizeAt_of_wordAt ?_, hbM⟩
    · unfold off; rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact hs8
    · unfold off; rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact hs16
  · rw [hrdx]; exact mapped hf2.2.2
  · rw [hrdi]; exact mapped hf1.2.2
  · intro r hr'
    simp only [slotRegions, Option.toList_some, List.map_cons, List.map_nil, List.cons_append, List.nil_append,
      List.mem_cons, List.not_mem_nil, or_false] at hr'
    rcases hr' with rfl | rfl | rfl
    · rw [hrdi]; exact area (by decide) (by decide)
    · rw [hrdx]; exact area (by decide) (by decide)
    · refine ⟨⟨hbW, apart_of_ne (show 0 < 2560000 by decide) (by omega) fun i hi j hj e ↦ ?_⟩, fun i hi ↦ ?_, hbG⟩
      · exact padClean (hx.stackClean (hx.calleeRet hr (Tramp.Run.inRange_add hj))) (e ▸ Tramp.Run.inRange_add hi)
      · exact hrtσ.2.1.1 (b, 2560000) (by rw [hlive]; exact List.mem_cons_self) i hi
  · simp only [slotRegions, Option.toList_some, List.map_cons, List.map_nil, List.cons_append, List.nil_append,
      List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, List.Pairwise.nil,
      and_true, IsEmpty.forall_iff, implies_true]
    rw [hrdi, hrdx]
    refine ⟨⟨?_, apPad (by decide)⟩, apPad (by decide)⟩
    unfold Apart; rw [hf1.1, hf2.1]; omega
  · obtain ⟨t, ht, rfl⟩ : ∃ t ∈ tabs, r = ((Kraken.label! t.1).toBitVec, t.2.length) := by
      rcases List.mem_append.mp hr' with h | h
      · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp h
        exact ⟨t, List.mem_append_left _ ht, rfl⟩
      · have hl : ProverAsm.Statement.Keccak.rcBytes.length = 192 := by decide +kernel
        refine ⟨(ProverAsm.Statement.Keccak.rcLabel, ProverAsm.Statement.Keccak.rcBytes),
          List.mem_append_right _ (List.mem_singleton_self _), ?_⟩
        rw [List.mem_singleton.mp h]
        simp only [hl]
    have hb := hx.tabByte ht hi
    have no : ¬ (x.σ0.own ((Kraken.label! t.1).toBitVec + BitVec.ofNat 64 i) ∨
        Unm x.m0 ((Kraken.label! t.1).toBitVec + BitVec.ofNat 64 i)) :=
      fun h ↦ h.elim (fun h ↦ hb.1 (.inl h)) (not_unm hb.2.1)
    refine ⟨fun ho ↦ no (hown _ ho), fun ⟨q, hq, hin⟩ ↦ ?_⟩
    simp only [slotRegions, Option.toList_some, List.map_cons, List.map_nil, List.mem_singleton] at hq
    subst hq
    exact no (hrt.block (List.mem_singleton_self _) hin)

/-- The function's live blocks after `block_lanes_into`, from what its return says. -/
theorem lanesNow {b : BitVec 64} {m m' : MachineData} {σ σ' : RtState} {ptr : BitVec 64} {cap : Nat}
    {G : BitVec 64 → Prop} (hk : KeptOff x.σ0.own x.m0.dmem m.dmem) (hlive : σ.live = [(b, 2560000)] ++ x.σ0.live)
    (hown : ∀ p, σ.own p → x.σ0.own p ∨ Unm x.m0 p) (hrt : RtNow x [(b, 2560000)] m.dmem) (hthr : SameThreads x.σ0 σ)
    (hh : ∀ q, InHole q → Unm x.m0 q → (m.dmem.get? q).isNone) (hrp : RtPost x.rt x.S' σ σ' G m m')
    (hng : NoGift σ σ' m) (hhk : HoleKept m m') (hl' : σ'.live = (ptr, 8 * cap) :: σ.live)
    (hfr : ProverAsm.Statement.Commit.X64.Fresh x.S' σ σ' m m' ptr (8 * cap)) :
    RtNow x [(ptr, 8 * cap), (b, 2560000)] m'.dmem := by
  refine ⟨σ', hrp.rtAt, tls0 _ _, by rw [hl', hlive]; rfl, fun p h ↦ ?_, fun c hc i hi ↦ ?_,
    fun q hq hu ↦ hhk q hq (hh q hq hu), hrp.threads.1.trans hthr.1, hrp.threads.2.trans hthr.2⟩
  · exact (hng p h).elim (hown p) (own_or_unm hk)
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · rcases (hfr.1.2.2 i hi).1 with h | h | h
      · exact hown _ h
      · exact own_or_unm hk h
      · exact h.elim
    · exact hrt.block (List.mem_singleton_self _) (Tramp.Run.inRange_add hi)

/-- **The padding block**: `block_lanes_into` with the extent's slot, or `malloc`'s failure. -/
theorem t344_step (hp : Placed code k) (hx : Ok x) (hbl : BlockLanesSpec x.rt x.S') {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k x.m0 224 x.Out Hn t344 (P344 x) g st (rtRel x.own)) :
    Eventually (step1 Host.exe) (fun st' ↦ AtStop st' ∨
      ∃ g', At2 k x.m0 224 x.Out Hn t354 (P354 x) g' st' (rtRel x.own)) st := by
  obtain ⟨⟨hB, h30, hdf⟩, hlt, h⟩ := hA.p
  refine At2.walk hp hA (cuts := cuts) (jt := jt) v344 ⟨trivial, rfl, trivial⟩
    ⟨fun st1 ⟨hm, _, hpc⟩ ↦ (stop_leaf hA rfl hm chk_344.1 (stop_617 hp) hpc).mono fun _ h ↦ .inl h, fun st1 ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  have h33 : g 33 ≠ 0 := fun h0 ↦ by
    have h : (SBool.cmp .eq .W64 (.bin .and .W64 (.var 33) (.var 33)) (.lit 0)).eval
        (t344.envAt k g st.data) = false := hc.1
    simp only [SBool.eval, Sym.eval, CmpOp.apply, BinOp.apply, low, ext, Width.bits, BitVec.setWidth_eq,
      BitVec.and_self] at h
    exact beq_eq_false_iff_ne.mp h h0
  obtain ⟨-, hal8, hrt⟩ := h.resolve_left h33
  obtain ⟨-, hw, hrsp, hrdi, hrsi, hrdx, ⟨w0, w8, w16⟩, hok⟩ := chk_344
  have hl := hx.leaf5 hA rfl hB hm (lim := LF) (by decide) hw
  have hr := rsp_call (.inl rfl) hB hm hrsp
  have hk0 := hA.kept.trans (hm.kept_ro hA.wf)
  have hrt1 := hrt.leaf (hm.kept_ro hA.wf) hl
  have hk1 := hx.keptOwn hk0.off hrt1
  obtain ⟨σ, hrtσ, -, hlive, hown, hborn, hh, hthr⟩ := id hrt1
  have hb0 : (t344.envAt k g st.data).regions[0]? = some (x.fr, 232) := by
    show (t344.regions g)[0]? = _
    rw [Cut.regions_get]
    show some (g 17, 232) = _
    rw [hB.1.1]
  have ptr0 : ∀ {r : Reg64} {o : Nat}, v344.S1.reg r = some (.ptr 0 o) →
      reg st1.data r = x.fr + BitVec.ofNat 64 o := fun h ↦ by
    rw [show reg st1.data _ = _ from hm.regs _ _ h]
    show (t344.envAt k g st.data).base 0 + BitVec.ofInt 64 _ = _
    rw [Env.base_eq (env := t344.envAt k g st.data) hb0, BitVec.ofInt_natCast]
  have e1 := ptr0 (o := 48) hrdi
  have e2 := ptr0 (o := 88) hrdx
  have hd24 := Nat.le_of_dvd (by decide) hx.depthDvd
  have e3 : (reg st1.data .rsi).toNat = x.depth := by
    rw [show reg st1.data .rsi = _ from hm.regs .rsi _ hrsi]
    show (g 26).toNat = _
    rw [hB.2.2.2.2.1, BitVec.toNat_ofNat]; omega
  have hpre := hx.blockLanesPre hr hk0.off hrtσ hown hlive hrt1 (hm.df.trans hdf) e1 e3 e2
    (wordAt_of_write hm hb0 (by decide) w0) (wordAt_of_write hm hb0 (by decide) w8)
    (wordAt_of_write hm hb0 (by decide) w16) (hx.tablesAt hA rfl rfl hB hm (lim := LF) (by decide) hw hr)
  refine Eventually.mono (At2.callS (Stp := AtStop) hA hm hpc (B := t354) (hbl σ x.depth (some (g 33))) hpre rfl
    (σ := []) (res := []) (resM := [(0, 48, 34), (0, 56, 35)]) (p := 5) (lim := LF) (clim := LR) (cp := [])
    (Rc := Rc x σ (InRange (g 33) 2560000) st1.data) hok fun st2 hpost ↦ ?_)
    fun st2 h ↦ h.elim (fun h ↦ .inr ⟨_, h⟩) .inl
  obtain ⟨σ', ptr, cap, hrp, hng, hhk, hl', hdf2, hv, hcap, hfr, -, hext⟩ := hpost
  let g' := gC [] [] [(0, 48, 34), (0, 56, 35)] (t344.envAt k g st.data) st2.data
  have hrt2 := lanesNow hk1 hlive hown hrt1 hthr hh hrp hng hhk hl' hfr
  have hB' : BaseG x g' := hB.congr fun j hj ↦ by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  -- the lanes' capacity and buffer
  obtain ⟨cap', hc1, hc2, -, hle, hc63, hptr0, -⟩ := hv
  have ecap : cap' = cap := (wordAt_of_usizeAt hc1).2.symm.trans (wordAt_of_usizeAt hcap).2
  subst ecap
  have h34 : g' 34 = BitVec.ofNat 64 cap' := by
    show word st2.data.dmem ((t344.envAt k g st.data).base 0 + BitVec.ofNat 64 48) = _
    rw [Env.base_eq (env := t344.envAt k g st.data) hb0, ← e1]
    exact word_of_wordAt (wordAt_of_usizeAt hcap)
  have h35 : g' 35 = ptr := by
    show word st2.data.dmem ((t344.envAt k g st.data).base 0 + BitVec.ofNat 64 56) = _
    rw [Env.base_eq (env := t344.envAt k g st.data) hb0,
      show x.fr + BitVec.ofNat 64 56 = off (reg st1.data .rdi) 8 by
        rw [e1]; unfold off; rw [BitVec.add_assoc, ← BitVec.ofNat_add]]
    exact (word_of_wordAt (wordAt_of_usizeAt hc2)).trans ((BitVec.ofNat_toNat _ _).trans (BitVec.setWidth_eq _))
  have e34 : (g' 34).toNat = cap' := by rw [h34, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hcap0 : 0 < cap' := by
    refine Nat.lt_of_lt_of_le ?_ hle
    have : 0 < 24 / x.depth := Nat.div_pos hd24 hx.depthPos
    unfold ProverAsm.Contract.Layout.blockLanesWords
    omega
  have ho := out_of_own hown
  have hpadB : ∀ a, InRange (g 33) 2560000 a → x.σ0.own a ∨ Unm x.m0 a := fun a h ↦
    hrt1.block (List.mem_singleton_self _) h
  refine ⟨CallEff.of_rt_mix hrp hk0 ho.1 ho.2 (fun a h ↦ .inl (.inl (hx.calleeStack hr h))) (fun a h ↦ ?_)
      (fun a h ↦ (hpadB a h).imp_left fun h ↦ .inr (.inl h))
      (fun r b n hb i hi ↦ (hx.callRegions hA rfl hB hm hr hown hb hi).1)
      (fun r b n hb i hi h ↦ by
        have hc := hx.callRegions hA rfl hB hm hr hown hb hi
        rcases h with h | h | h
        · exact hc.2.1 (.inl h)
        · exact hc.2.1 (.inr h)
        · exact hc.2.2 (hpadB _ h)),
    (fun c hc ↦ by cases hc), fresh2_none (Nat.le_refl _), (fun q hq ↦ by cases hq),
    frameAlign_ok hx (.inl rfl) rfl hB',
    fun a h ↦ (covered_cov (gC_gok [] [] [(0, 48, 34), (0, 56, 35)] (t344.envAt k g st.data) st2.data) rfl
      (H' := Hn g') (fun a h ↦ h) a h).elim .inl fun h ↦ .inr (.inl h),
    ⟨⟨hB', h30, hdf2⟩, hlt, h33, hal8, fun i hi ↦ hext (g 33) rfl i hi⟩, fun h0 ↦ ?_, ?_, ?_⟩
  · -- what the callee was given: its result in the frame, and the extent
    rcases h with h | ⟨q, hq, h⟩
    · refine .inl ⟨(0, 48, 72), List.mem_singleton_self _, x.fr, 232, hb0, ?_⟩
      have hf := hx.fr_toNat
      have e := (hx.frameByte (i := 48) (by decide)).1
      rw [e1, inRange_iff (by rw [e]; omega), e] at h
      simp only; omega
    · simp only [slotRegions, Option.toList_some, List.map_cons, List.map_nil, List.mem_singleton] at hq
      subst hq
      exact .inr h
  · have := congrArg BitVec.toNat h0
    rw [e34] at this
    simp at this; omega
  · show g' 35 ≠ 0
    rw [h35]; exact hptr0
  · show RtNow x [(g' 35, 8 * (g' 34).toNat), (g 33, 2560000)] st2.data.dmem
    rw [h35, e34]; exact hrt2

end

end

end ProverAsm.Witness.X64.FromCommitted.Tail

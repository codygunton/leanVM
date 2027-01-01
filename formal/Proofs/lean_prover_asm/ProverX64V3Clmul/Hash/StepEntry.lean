module

public import ProverX64V3Clmul.Hash.StepCalls
public import ProverAsm.Runtime.Word
public import ProverAsm.Runtime.X64.CallRule
import ProverAsm.Runtime.X64.CallRuleTac

/-!
# hashbrown's `reserve_rehash` copies, x86v3clmul: the entry

`step0`: the items and one more at most half the capacity, the preparation's first group or groups; else
`fallible_with_capacity`, whose empty table is the resize's (`empty_table`).
-/

namespace ProverX64V3Clmul.Hash

set_option linter.unusedSectionVars false

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Runtime.HashTable ProverAsm.Runtime.HashTable.RawTable ProverAsm.Statement.TranscriptTier

public section

section
variable [Kraken.Labels] {C : Copy} {c : Ctx C}

theorem cur_zero (t : Tab C) (nm : Nat) : cur t nm 0 = N0 C nm := by
  unfold cur; rw [done_zero]; rfl

/-- **The new table**: `fallible_with_capacity`'s, empty, the old one kept. -/
theorem empty_table (he : Entry c) {σ' : RtState} {ctrl : BitVec 64} {mask : Nat} {d1 d2 : MachineData}
    (hd : rspOf d1 = c.base) (hk1 : Kept c.m0.dmem d1.dmem) (hw1 : Wr c (fun _ => False) c.m0 d1)
    {x1 x2 x3 nk ng : BitVec 64} (hnk : nk.toNat = mask) (hng : ng.toNat = capOf mask)
    (hb : Base c x1 x2 x3 d2)
    (hpost : RtPost c.rt c.S c.σ σ' (InRange (c.base + BitVec.ofNat 64 32) 32) d1 d2)
    (hown : ∀ p, σ'.own p → c.σ.own p ∨ (d1.dmem.get? p).isNone)
    (hp : ∃ b, mask + 1 = 2 ^ b) (h3 : 3 ≤ mask) (hcap : c.t.items + 1 ≤ capOf mask) (hal : ctrl.toNat % 16 = 0)
    (hct : ∀ j < mask + 1 + 16, d2.dmem.get? (ctrl + BitVec.ofNat 64 j) = some ctrlEmpty)
    (hh : Handed c.S c.σ σ' (fun _ ↦ False) d1 d2 (blkOf C.esz ctrl mask).1 (blkOf C.esz ctrl mask).2)
    (hlive : σ'.live = blkOf C.esz ctrl mask :: c.σ.live) : Cp c x1 x2 x3 ctrl nk ng d2 0 := by
  subst hnk
  have hheap : ∀ i < (blkOf C.esz ctrl nk.toNat).2, Heapish c ((blkOf C.esz ctrl nk.toNat).1 + BitVec.ofNat 64 i) :=
    fun i hi => by
      rcases (hh.2.2 i hi).1 with h | h | h
      · exact .inl h
      · exact .inr (unm_of_kept hk1 h)
      · exact h.elim
  have hold : c.t.mask ≠ 0 → TabAt d2.dmem c.ctrl c.t := fun h0 => by
    have hbl := blk_eq he h0
    have hW1 := win_oldBlk he ⟨_, _, (rt_entry he).wr he hw1 fun _ h => h.elim⟩ h0
    have hN := old_blkN he h0
    have hW0 := win_oldBlk he ⟨_, _, rt_entry he⟩ h0
    refine TabAt.same (d := c.m0) he.ok ⟨he.tab.ctrlBytes, he.tab.elems⟩ hN fun a ha => ?_
    have hin : InRegions c.blk a := ⟨_, by rw [hbl]; exact List.mem_singleton_self _, ha⟩
    rw [hpost.2.2.2.1 a ?_, hw1.win he.frame_clean.1 hW0 ha fun h => h]
    obtain ⟨i, hi, rfl⟩ := inRange_off ha
    rintro (h | h | h | h)
    · exact he.liveApart.1 _ (he.live _ (by rw [hbl]; exact List.mem_singleton_self _)).1 i hi h
    · exact blk_scr he hd hin h
    · refine apart_not_mem (hW1.apart (c.base, 120) (by simp [baseRegs])) hW1.noWrap he.frame_clean.1 hi ?_
      have hf := he.frame_clean.1
      unfold NoWrap at hf
      obtain ⟨j, hj, he'⟩ := inRange_off h
      rw [addr_add] at he'
      simp only
      rw [he']
      exact inRange_add _ (by omega)
    · have := hW1.mapped i hi
      rw [Option.isNone_iff_eq_none.mp h] at this
      cases this
  refine ⟨hb, hng, ⟨hp, h3, hcap, hal, ⟨σ', ⟨hpost.2.1, hpost.2.2.1, hpost.2.2.2.2.2.1⟩, fun p hp' => ?_,
    hpost.2.2.2.2.2.2, hlive,
    fun b hb' => ?_⟩, hold⟩, ?_⟩
  · rcases hown p hp' with h | h
    · exact .inl (.inl h)
    · exact .inl (.inr (unm_of_kept hk1 h))
  · rw [List.mem_singleton] at hb'
    subst hb'
    refine ⟨hh.1, hh.2.1, fun i hi => ⟨?_, (hh.2.2 i hi).2.1, he.not_scratchRet_of_heapish (hheap i hi)⟩⟩
    rcases hheap i hi with h | h
    · exact .inl h
    · exact .inr (.inl h)
  · rw [cur_zero]
    exact ⟨fun j hj => hct j (by have : j < nk.toNat + 16 := hj; omega), fun i _ hf => absurd hf empty_not_full⟩

end

variable [Host] {k : Nat} {C : Copy} {c : Ctx C} {code : List Directive} {jt : List (Nat × Nat)}
  {g : Nat → BitVec 64} {st st' : MachineState}

theorem cutE : CutOk C (node C 0) [] := ⟨rfl, rfl, rfl, rfl⟩

variable (hE : c.E.Ok) (hp : Placed code k) (W : Walks C code jt) (he : Entry c)
include hE hp W he

/-- **The entry.** -/
theorem step0 {lim : Nat} (hfc : FallibleFor c.E c.Stp lim c.rt c.S) (hlim : 2 * c.t.items + 2 ≤ lim) (hA : AtC k c 0 g st) : Goal k c 0 g st := by
  have hst : st.data = c.m0 := hA.p.1
  have h17 : g 17 = c.base := hA.fixed.base_eq
  have h5 : g 5 = c.hdr := hA.fixed.regs .rdi
  have hml := mask_lt he
  have hil := items_lt he
  have hT := TT_pos
  have hld : ∀ {o v : Nat}, WordAt c.m0.dmem (c.hdr + BitVec.ofNat 64 o) 8 v → v < 2 ^ 64 →
      ((Sym.load 1 o 8).eval ((node C 0).envAt k g st.data)).toNat = v := fun {o v} h hv => by
    show (((node C 0).envAt k g st.data).load 1 o 8).toNat = v
    rw [ProverX64V3Clmul.Mle.EqEval.load_eq_wordOf',
      show ((node C 0).envAt k g st.data).base 1 = g 5 from rfl, h5,
      show ((node C 0).envAt k g st.data).mem0 = st.data.dmem from rfl, hst, h.2, toNat_lt64 hv]
  have hM := hld (o := 8) he.tab.mask (by omega)
  have hI := hld (o := 24) he.tab.items (by omega)
  have hC : (Sym.load 1 0 8).eval ((node C 0).envAt k g st.data) = c.ctrl := BitVec.eq_of_toNat_eq
    (hld (o := 0) (by rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]; exact he.tab.ptr) c.ctrl.isLt)
  have hB := eB_eval hM hml
  have hCap := eC_eval hM hml
  have hIn := eIn_eval hM hml hI hil
  have hG := eG_eval hM hml
  have hN := eN_eval hI hil
  have hbase : ∀ {st' : MachineState}, Wr c (fun _ => False) st.data st'.data →
      Base c ((Sym.load 1 0 8).eval ((node C 0).envAt k g st.data)) (eM.eval ((node C 0).envAt k g st.data))
        ((Sym.load 1 24 8).eval ((node C 0).envAt k g st.data)) st'.data := fun hw =>
    hw.base ⟨hC, hM, hI, by rw [hst]; exact he.df.df, by rw [hst]; exact HoleKept.refl _⟩
  have hip : ∀ {st' : MachineState}, Wr c (fun _ => False) st.data st'.data →
      eIn.eval ((node C 0).envAt k g st.data) = true →
      Ip c ((Sym.load 1 0 8).eval ((node C 0).envAt k g st.data)) (eM.eval ((node C 0).envAt k g st.data))
        ((Sym.load 1 24 8).eval ((node C 0).envAt k g st.data)) (eC.eval ((node C 0).envAt k g st.data)) st'.data ∧
      Prep c st'.data 0 := fun {st'} hw hin => by
    have hpath := of_decide_eq_true (hIn.symm.trans hin)
    have h0 : c.t.mask ≠ 0 := fun h0 => by rw [h0] at hpath; simp [capOf] at hpath
    have hIp : Ip c ((Sym.load 1 0 8).eval ((node C 0).envAt k g st.data)) (eM.eval ((node C 0).envAt k g st.data))
        ((Sym.load 1 24 8).eval ((node C 0).envAt k g st.data)) (eC.eval ((node C 0).envAt k g st.data)) st.data :=
      ⟨⟨hC, hM, hI, by rw [hst]; exact he.df.df, by rw [hst]; exact HoleKept.refl _⟩, hpath,
        by rw [hst]; exact rt_entry he, hCap⟩
    have hW := win_oldBlk he (show Alive c st.data from ⟨c.σ, [], by rw [hst]; exact rt_entry he⟩) h0
    have hNb := old_blkN he h0
    have ht : TabAt st'.data.dmem c.ctrl c.t := TabAt.same (d := st.data) he.ok
      (by rw [hst]; exact ⟨he.tab.ctrlBytes, he.tab.elems⟩) hNb fun a ha =>
        hw.win he.frame_clean.1 hW ha fun h => h
    exact ⟨hIp.frame he hw, fun j hj => by rw [ht.1 j hj]; simp [prepF], ht.2⟩
  obtain ⟨S0, S1, S2, S3, S4, hw, hok1, hok2, hok3⟩ := W.wE
  simp only [Bool.and_eq_true] at hok1 hok2
  refine walkC hE hp he hA hw ⟨trivial, trivial, trivial, trivial, rfl, trivial⟩ ⟨fun st' ⟨_, hc, _⟩ => ?_,
    fun st' ⟨_, hc, _⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, fun st1 ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · exfalso
    have := of_decide_eq_true (eq0.symm.trans hc.1)
    omega
  · exfalso
    have := of_decide_eq_true (tst64.symm.trans hc.1)
    omega
  · -- two groups or more
    have hne : ¬(eG.eval ((node C 0).envAt k g st.data)).toNat = 1 :=
      of_decide_eq_false (eqv.symm.trans (not_cond hc.1))
    rw [hG] at hne
    have L : Leave k c 0 g st S2 st' Copy.σE161 [(0, (64, 112))] [] 12 :=
      ⟨cutE, hA, hm, hpc, hok1.1, fun a h => no_win rfl h, fun a h => h.elim⟩
    obtain ⟨hI', hP'⟩ := hip (L.fr he.ok rfl) hc.2.2.1
    have hgl : (c.t.mask + 1 + 15) / 16 < 2 ^ 61 := by omega
    have h46 : (BinOp.apply .and .W64 (BitVec.ofNat 64 2305843009213693950)
        (eG.eval ((node C 0).envAt k g st.data))).toNat = (c.t.mask + 1 + 15) / 16 / 2 * 2 := by
      rw [and64, BitVec.toNat_and, hG, Nat.land_comm]
      exact and_high (s := 1) (k := 61) (by decide) hgl
    refine to161 he L rfl ⟨hI', hB, hG, rfl, ?_, ?_, ?_, hP'⟩ ?_
    · show 0 / 16 + (BinOp.apply .and .W64 (BitVec.ofNat 64 2305843009213693950)
        (eG.eval ((node C 0).envAt k g st.data))).toNat = _
      rw [h46]; unfold grps; omega
    · show (BinOp.apply .and .W64 (BitVec.ofNat 64 2305843009213693950)
        (eG.eval ((node C 0).envAt k g st.data))).toNat % 2 = 0
      rw [h46]; omega
    · show 2 ≤ (BinOp.apply .and .W64 (BitVec.ofNat 64 2305843009213693950)
        (eG.eval ((node C 0).envAt k g st.data))).toNat
      rw [h46]; omega
    · show 7 * TT + (BinOp.apply .and .W64 (BitVec.ofNat 64 2305843009213693950)
        (eG.eval ((node C 0).envAt k g st.data))).toNat < 10 * TT
      rw [h46]
      have : 2 ^ 135 ≤ TT := Nat.le_trans (Nat.pow_le_pow_right (by decide) (by decide)) TT_big
      omega
  · -- one group
    have hne : (eG.eval ((node C 0).envAt k g st.data)).toNat = 1 :=
      of_decide_eq_true (eqv.symm.trans (not_cond hc.1))
    rw [hG] at hne
    have L : Leave k c 0 g st S3 st' Copy.σE173 [(0, (64, 112))] [] 13 :=
      ⟨cutE, hA, hm, hpc, hok1.2, fun a h => no_win rfl h, fun a h => h.elim⟩
    obtain ⟨hI', hP'⟩ := hip (L.fr he.ok rfl) hc.2.2.1
    refine to173 he L rfl ⟨hI', hB, ?_, hP'⟩ ?_
    · show 0 + 16 = 16 * grps c
      unfold grps; omega
    · show 6 * TT + 2 < 10 * TT
      omega
  · -- the resize
    have hww : writesWithin S4 [(0, (0, 112))] = true := by
      have h := hok3
      simp only [callOk2, Bool.and_eq_true] at h
      exact h.1.1.1.1.2
    have hWr := wr_fr he cutE hA hm hww (by simp)
    have hrsp := rsp_call ⟨[], rfl⟩ h17 hm hok2.1.1.1
    have hk1 : Kept c.m0.dmem st1.data.dmem := by rw [← hst]; exact hWr.kept
    have hrt1 := (rt_entry he).wr he (B := fun _ => False) (d' := st1.data) (by rw [← hst]; exact hWr)
      fun _ h => h.elim
    obtain ⟨hr1, hr2, hr3, hr4⟩ := he.rsp
    have hF : frameSize = 112 := rfl
    have hn : c.n = c.S + 112 := rfl
    have hf := he.frame_clean
    have hfw := hf.1
    unfold NoWrap at hfw
    have hout : reg st1.data .rdi = c.base + BitVec.ofNat 64 32 := by
      rw [show reg st1.data .rdi = _ from hm.regs .rdi _ (of_decide_eq_true hok2.1.1.2)]
      show ((node C 0).envAt k g st.data).base 0 + BitVec.ofInt 64 32 = _
      rw [show ((node C 0).envAt k g st.data).base 0 = g 17 from rfl, h17]
      rfl
    have hoN : (c.base + BitVec.ofNat 64 32).toNat = c.base.toNat + 32 := toNat_add_ofNat _ _ (by omega)
    have hrsi : reg st1.data .rsi = BitVec.ofNat 64 C.esz := hm.regs .rsi _ (of_decide_eq_true hok2.1.2)
    have hrdx : c.t.items + 1 ≤ (reg st1.data .rdx).toNat := by
      rw [show reg st1.data .rdx = _ from hm.regs .rdx _ (of_decide_eq_true hok2.2)]
      exact eR_eval hM hml hI hil
    have hrdx2 : (reg st1.data .rdx).toNat ≤ lim := by
      rw [show reg st1.data .rdx = _ from hm.regs .rdx _ (of_decide_eq_true hok2.2)]
      exact (eR_le hM hml hI hil hc.1).trans hlim
    have he1 := he.ok.e1
    have he2 := he.ok.e2
    have hsz : (reg st1.data .rsi).toNat = C.esz := by rw [hrsi, toNat_lt64 (by omega)]
    have hrf : ((node C 0).envAt k g st.data).regions[0]? = some (c.base, 120) := by
      rw [← h17]; rfl
    refine Eventually.monoR (call_stop (B := node C 1) (H' := heap c 1) (P' := factW c 1) hA hm hpc
      (hfc c.σ) ⟨⟨⟨⟨?_, he.rtPre_call hrt1 hrsp (Kept.toRel hk1), ?_, ?_, ?_, ?_, by omega⟩, hrdx2, by omega⟩, ?_, ?_⟩, he.onStk hrsp⟩ rfl
      (σ := Copy.σE33) (res := []) (resM := [(0, 32, 24), (0, 40, 25), (0, 48, 26)]) (p := 5)
      (lim := [(0, (0, 112))]) (clim := [(0, (32, 64))])
      (Rc := fun a => c.σ.own a ∨ scratch st1.data c.S a ∨ (st1.data.dmem.get? a).isNone) hok3 ?_) fun st2 h2 => ?_
    · have hd1 : st1.data.df = false := by rw [hWr.df, hst]; exact he.df.df
      call_rule hd1
    · rw [hout]
      intro i hi
      rw [addr_add]
      exact hk1 _ (hf.2.1 _ (by omega))
    · rw [hout]; unfold NoWrap; omega
    · rw [hout]
      intro p hp'
      obtain ⟨i, hi, rfl⟩ := inRange_off hp'
      rw [addr_add]
      refine ⟨fun h => hf.2.2 _ (by omega) (.inl h), fun h => ?_⟩
      unfold scratchRet at h
      rw [hrsp, he.base_sub, inRange_iff (by omega), toNat_add_ofNat _ _ (by omega)] at h
      omega
    · rw [hout]
      intro l hl i hi h
      have hap := he.frame_got hl
      obtain ⟨j, hj, he'⟩ := inRange_off h
      rw [addr_add] at he'
      exact apart_not_mem hap.symm (he.got_clean hl).1 hf.1 hi (by rw [he']; exact inRange_add _ (by omega))
    · rw [hout]
      intro d p hp'
      obtain ⟨i, hi, rfl⟩ := inRange_off hp'
      rw [addr_add]
      exact hE.stk _ _ (he.stk _ (he.frame_scratch (by omega)))
    · rw [hout]
      refine he.thaw.call (same_leaf he hA hm hww (by simp [BaseLim])) fun q hq => foot_in he ?_
      rcases hq with h | h | h | h
      · exact .inr (.inl (.inl (.inl h)))
      · exact .inr (.inr (.inl (he.scratch_out hrsp h)))
      · refine .inl (.inl ?_)
        obtain ⟨i, hi, rfl⟩ := inRange_off h
        rw [addr_add]
        exact inRange_add _ (by omega)
      · exact .inr (.inr (.inr (unm_of_kept hk1 h)))
    · rintro st2 ⟨hdf2, hhk, σ', ctrl, mask, hpost, hown, hw0, hw8, hw16, -, hpow, h3, hcap, -, hal, hct, hh, hlive⟩
      rw [hsz, ctrlOff16 he.ok.e16] at hh hlive
      rw [hout] at hpost hw0 hw8 hw16
      have hh' : Handed c.S c.σ σ' (fun _ ↦ False) st1.data st2.data (blkOf C.esz ctrl mask).1 (blkOf C.esz ctrl mask).2 := hh
      have hN' := blkN_of he.ok.e1 hh'.2.1
      have hsz' := hN'.sz
      have g24 : gC Copy.σE33 [] [(0, 32, 24), (0, 40, 25), (0, 48, 26)] ((node C 0).envAt k g st.data) st2.data 24 =
          ctrl := by
        apply BitVec.eq_of_toNat_eq
        show (word st2.data.dmem (((node C 0).envAt k g st.data).base 0 + BitVec.ofNat 64 32)).toNat = _
        rw [show ((node C 0).envAt k g st.data).base 0 = g 17 from rfl, h17]
        exact word_at hw0 ctrl.isLt
      have g25 : (gC Copy.σE33 [] [(0, 32, 24), (0, 40, 25), (0, 48, 26)] ((node C 0).envAt k g st.data) st2.data
          25).toNat = mask := by
        show (word st2.data.dmem (((node C 0).envAt k g st.data).base 0 + BitVec.ofNat 64 40)).toNat = _
        rw [show ((node C 0).envAt k g st.data).base 0 = g 17 from rfl, h17]
        rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, addr_add] at hw8
        exact word_at hw8 (by omega)
      have hcl : capOf mask ≤ mask + 1 := by unfold capOf; split <;> omega
      have g26 : (gC Copy.σE33 [] [(0, 32, 24), (0, 40, 25), (0, 48, 26)] ((node C 0).envAt k g st.data) st2.data
          26).toNat = capOf mask := by
        show (word st2.data.dmem (((node C 0).envAt k g st.data).base 0 + BitVec.ofNat 64 48)).toNat = _
        rw [show ((node C 0).envAt k g st.data).base 0 = g 17 from rfl, h17]
        rw [show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, addr_add] at hw16
        exact word_at hw16 (by omega)
      refine ⟨CallEff.of_rt_in hpost (Kept.toRel hk1) (fun a ha => .inl (.inl ha)) (fun _ => rel_out) (fun a ha => .inl (he.scratch_out hrsp ha))
        (fun a ha => ?_) (fun r b n hr i hi => hWr.kept _ (hA.wf.mapped r b n hr i hi)) (fun r b n hr i hi h => ?_),
        fresh2_none (Nat.le_refl 5), (fun q hq => by cases hq), (fun q hq => by cases hq),
        fun a ha => ?_, ?_⟩
      · obtain ⟨i, hi, rfl⟩ := inRange_off ha
        rw [addr_add]
        refine ⟨(0, 32, 64), List.mem_singleton_self _, c.base, 120, hrf, ?_, ?_⟩ <;>
          rw [toNat_add_ofNat _ _ (by omega)] <;> simp only <;> omega
      · obtain ⟨h1, h2, -⟩ := clean_call he hrt1.own hrsp (base_call he cutE hA hr) hi
        exact h.elim h1 h2
      · rcases ha with ⟨q, hq, b, sz, hb, h1, h2⟩ | h
        · refine .inl ⟨(0, 0, 112), List.mem_cons_self, ?_⟩
          have hq' : q = (0, 0, 112) ∨ q = (0, 32, 64) := by simpa [node, Copy.entry] using hq
          rcases hq' with rfl | rfl
          · exact ⟨b, sz, hb, h1, h2⟩
          · exact ⟨b, sz, hb, by simp only at h1 ⊢; omega, by simp only at h2 ⊢; omega⟩
        · exact h.elim
      · refine ⟨?_, accW_nil rfl⟩
        show Cp c _ _ _ (gC Copy.σE33 [] [(0, 32, 24), (0, 40, 25), (0, 48, 26)] ((node C 0).envAt k g st.data) st2.data 24)
          _ _ _ 0
        rw [g24]
        have hb1 := hbase hWr
        exact empty_table he hrsp hk1 (by rw [← hst]; exact hWr) g25 g26
          ⟨hb1.ctrl, hb1.mask, hb1.items, hdf2, hb1.hole.trans hhk⟩ hpost hown hpow h3 (by omega) hal hct hh' hlive
    · rcases h2 with h2 | h2
      · exact .inr ⟨1, _, h2, show 9 * TT < 10 * TT by omega⟩
      · exact .inl (.inr h2)

end

end ProverX64V3Clmul.Hash

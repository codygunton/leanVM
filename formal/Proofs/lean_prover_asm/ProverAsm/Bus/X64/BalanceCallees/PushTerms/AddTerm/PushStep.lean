module

public import ProverAsm.Bus.X64.BalanceCallees.PushTerms.AddTerm.Grow

/-!
# `leaf::add_term`: the steps from `push` and `grown`

`push_step`: room in the `Vec`, to `slot`; else `grow_one` (`TermGrowOneSpec`), which stops or returns to
`grown` with the buffer grown. `grown_step`: to `slot`.
-/

namespace ProverAsm.Bus.X64.BalanceCallees.PushTerms.AddTerm

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Commit.X64.Finish ProverAsm.Contract.Bus.Callees ProverAsm.Contract.Bus.BalanceCallees
open ProverAsm.Statement.RawVec ProverAsm.Statement.TranscriptTier
open ProverAsm.Model.Bus.Leaves (Term Source addTerm swapRemove)
open ProverAsm.Commit.X64 (toNat_sub_ofNat unm_of_kept)
open ProverAsm.Bus.X64.Coarsen (eq64 add64 sub64 load_usize df_leaf)
open ProverX64V3Clmul.Bus.LeafAddTerm

set_option Elab.async false

@[expose] public section

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ0 : RtState} {ts : Array Term} {t : Term}
  {tp : BitVec 64} {cap : Nat} {m0 : MachineData}

/-- The slot's alias: the buffer (ghost 18) plus `48 · len` (ghost 19) is region 3's base, ghost 32. -/
theorem slot_alias {g' : Nat → BitVec 64} {d : MachineData}
    (h : g' 32 = BinOp.apply .add .W64 (g' 18) ((times48 (.var 19)).eval (slot.envAt k g' d))) :
    ∀ q ∈ slot.aliases, q.1.eval (slot.envAt k g' d) = (slot.envAt k g' d).base q.2.1 + BitVec.ofInt 64 q.2.2 := by
  intro q hq
  simp only [slot, List.mem_singleton] at hq
  subst hq
  show BinOp.apply .add .W64 (g' 18) ((times48 (.var 19)).eval (slot.envAt k g' d)) =
    (slot.envAt k g' d).base 3 + BitVec.ofInt 64 0
  rw [Env.base_eq (b := g' 32) (n := 48) rfl, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero, h]

/-- **At `push`**: room in the `Vec`, to `slot`; else `grow_one`, which stops or returns to `grown`. -/
theorem push_step (hp : Placed code k) (hS : 32 ≤ S) (hpre : AddTermPre rt S σ0 ts t tp cap m0) {Sg : Nat}
    (hgrow : TermGrowOneSpec rt Sg) (hSg : Sg + 32 ≤ S) {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtA k m0 σ0 S tp cap push (PPush rt σ0 m0 ts t tp cap) g st) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨
      (∃ g', AtA k m0 σ0 S tp cap grown (PGrown rt σ0 m0 ts t tp cap S) g' st') ∨
      ∃ g', AtA k m0 σ0 S tp cap slot (PSlot rt σ0 m0 ts t tp cap S) g' st') st := by
  obtain ⟨⟨hdf, hσ, h0, ⟨e18, e19, e20⟩, -⟩, hn⟩ := hA.p
  obtain ⟨w0, w8, w16, hle, hc63, hp0, hp8⟩ := pre_vec hpre
  have h63 := (len_bound hpre).2
  have hfx := hA.fixed
  obtain ⟨hS0, hS1⟩ := stack_facts hpre.2.1
  obtain ⟨⟨⟨hnR, apR⟩, -, -⟩, ⟨⟨hnS, apS⟩, -, -⟩, -, apRS, apRB, apSB⟩ := pre_regions hpre
  have hb1 : (push.envAt k g st.data).regions[1]? = some (reg m0 .rdi, 24) := by
    show [(g 17, 40), (g 5, 24), (g 4, 48)][1]? = _; rw [show g 5 = reg m0 .rdi from hfx.regs .rdi]; rfl
  have hl0 : (Sym.load 1 0 8).eval (push.envAt k g st.data) = BitVec.ofNat 64 cap :=
    load_usize hb1 (vec_at hS hpre h0 (w0_off hpre) (by omega))
  have hv19 : (Sym.var 19).eval (push.envAt k g st.data) = BitVec.ofNat 64 ts.size := e19
  have hpr : (push.envAt k g st.data).regions = (entry.envAt k (g0 m0) st.data).regions := by
    rw [entry_regions]
    show [(g 17, 40), (g 5, 24), (g 4, 48)] = _
    rw [base17 hA, show g 5 = reg m0 .rdi from hfx.regs .rdi, show g 4 = reg m0 .rsi from hfx.regs .rsi]
  have hregOk : ∀ r b n, (push.envAt k g st.data).regions[r]? = some (b, n) →
      RegOk σ0 S m0 (Xb tp cap) 32 b n := fun r b n h => entry_regOk (k := k) (d := st.data) hpre (hpr ▸ h)
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTargets) wPush ⟨rfl, trivial, trivial⟩ ?_
  refine ⟨fun st1 ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · -- full: `grow_one`
    have hfull := cmpv hc.1 hv19 hl0 (by omega) (by omega)
    simp only [decide_eq_true_eq] at hfull
    obtain ⟨h01, hσ1, hT1, hc1, hp1, hel1⟩ := push_leaf hS hpre hA hm (ww_of_call push_grown) (by decide)
    have hk1 : Kept m0.dmem st1.data.dmem := hA.kept.trans (hm.kept_ro hA.wf)
    have hrsp : rspOf st1.data = rspOf m0 - BitVec.ofNat 64 32 := by
      rw [show rspOf st1.data = _ from hm.regs .rsp (.ptr 0 0) push_call_regs.1]
      show (push.envAt k g st.data).base 0 + BitVec.ofInt 64 0 = _
      rw [Env.base_eq (env := push.envAt k g st.data) (b := g 17) (n := 40) rfl, base17 hA]
      exact BitVec.add_zero _
    have hrdi : reg st1.data .rdi = reg m0 .rdi := by
      rw [show reg st1.data .rdi = _ from hm.regs .rdi (.ptr 1 0) push_call_regs.2]
      show (push.envAt k g st.data).base 1 + BitVec.ofInt 64 0 = _
      rw [Env.base_eq hb1]; exact BitVec.add_zero _
    have hdf1 : st1.data.df = false := (df_leaf hm).trans hdf
    have hcn : (BitVec.ofNat 64 cap).toNat = cap := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    -- the old block, the entry's buffer
    have hblk : ∀ a, Statement.TranscriptTier.InRegions ((⟨BitVec.ofNat 64 cap, tp⟩ : VecHdr).block 48) a → Xb tp cap a := by
      rintro a ⟨x, hx, hin⟩
      unfold VecHdr.block at hx
      split at hx
      · cases hx
      · rw [List.mem_singleton] at hx; subst hx; rw [hcn] at hin; exact hin
    -- the regions of `push` miss the call's footprint
    have hap : ∀ r b n, (push.envAt k g st.data).regions[r]? = some (b, n) → ∀ i < n,
        ¬(σ0.own (b + BitVec.ofNat 64 i) ∨ scratch st1.data Sg (b + BitVec.ofNat 64 i) ∨
          Statement.TranscriptTier.InRegions ((⟨BitVec.ofNat 64 cap, tp⟩ : VecHdr).block 48) (b + BitVec.ofNat 64 i) ∨
          (st1.data.dmem.get? (b + BitVec.ofNat 64 i)).isNone) := fun r b n hr i hi h => by
      have hX := (hregOk r b n hr).call_apart hpre.2.1 hSg (buf_off hpre) hσ1 hrsp hblk hi
      rcases h with h | h | h | h
      · exact hX (.inl h)
      · exact hX (.inr (.inl h))
      · exact hX (.inr (.inr h))
      · have := hm.kept_ro hA.wf _ (hA.wf.mapped r b n hr i hi)
        rw [Option.isNone_iff_eq_none.mp h] at this; cases this
    refine Eventually.mono (At2.callS (Stp := AtStop) hA hm hpc (hgrow σ0 ⟨BitVec.ofNat 64 cap, tp⟩)
      (grow_pre hS hpre hSg hrsp hk1 hdf1 hσ1 hrdi hc1 hp1) rfl
      (σ := []) (res := []) (resM := [(1, 0, 30), (1, 8, 31)]) (p := 3) (lim := [(0, 0, 8)])
      (clim := [(1, 0, 16)]) (cp := [])
      (Rc := fun a => σ0.own a ∨ scratch st1.data Sg a ∨
        Statement.TranscriptTier.InRegions ((⟨BitVec.ofNat 64 cap, tp⟩ : VecHdr).block 48) a ∨ (st1.data.dmem.get? a).isNone)
      push_grown ?_) fun st2 h => h.elim (fun h => .inr (.inl ⟨_, h⟩)) .inl
    intro st2 hpost
    obtain ⟨σ', h', hrp, hraw, hcap', h63', hal8, hbl, hby, hlive', hmov, hno, -, hdf2⟩ := hpost
    rw [hcn] at hcap' hby
    have hc'pos : 0 < h'.cap.toNat := by omega
    have hblk' : h'.block 48 = [(h'.ptr, 48 * h'.cap.toNat)] := by
      unfold VecHdr.block
      rw [ite_eq_right (fun h0 => by rw [h0] at hc'pos; exact absurd hc'pos (by decide))]
    have hlv : (h'.ptr, 48 * h'.cap.toNat) ∈ σ'.live := (hbl _ (by rw [hblk']; exact List.mem_singleton_self _)).1
    obtain ⟨-, -, hp0', -, -, hend'⟩ := hrp.2.2.1.2.2 _ hlv
    rw [hrdi] at hraw hno
    have hw30 : gC [] [] [(1, 0, 30), (1, 8, 31)] (push.envAt k g st.data) st2.data 30 = h'.cap := by
      show word st2.data.dmem ((push.envAt k g st.data).base 1 + BitVec.ofNat 64 0) = _
      rw [Env.base_eq hb1, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero,
        ProverAsm.Bus.X64.word_of_usizeAt (ProverAsm.Bus.X64.usizeAt_of_wordAt hraw.1 h'.cap.isLt),
        BitVec.ofNat_toNat, BitVec.setWidth_eq]
    have hw31 : gC [] [] [(1, 0, 30), (1, 8, 31)] (push.envAt k g st.data) st2.data 31 = h'.ptr := by
      show word st2.data.dmem ((push.envAt k g st.data).base 1 + BitVec.ofNat 64 8) = _
      rw [Env.base_eq hb1, ProverAsm.Bus.X64.word_of_usizeAt (ProverAsm.Bus.X64.usizeAt_of_wordAt hraw.2 h'.ptr.isLt),
        BitVec.ofNat_toNat, BitVec.setWidth_eq]
    -- the runtime after the call
    have hRt : RtIn rt σ0 m0 (Xb tp cap) σ' st2.data := ⟨hrp.2.1, hrp.2.2.1, hrp.2.2.2.2.2, fun a ha => by
      rcases hrp.2.2.2.2.1 a ha with h | h | h | h
      · exact .inl h
      · exact .inr (.inl (unm_of_kept hk1 h))
      · exact absurd ha (hno a ⟨_, List.mem_singleton_self _, by rw [hrdi] at h; exact h⟩)
      · exact .inr (.inr (hblk a h))⟩
    -- a byte of the `Vec` or the term is no part of the call's
    have hvt : ∀ a, (InRange (reg m0 .rdi) 24 a ∨ InRange (reg m0 .rsi) 48 a) →
        st2.data.dmem.get? a = st1.data.dmem.get? a ∨ InRange (reg m0 .rdi) 16 a := fun a ha => by
      by_cases h16 : InRange (reg m0 .rdi) 16 a
      · exact .inr h16
      refine .inl (hrp.2.2.2.1 a fun h => ?_)
      have ho := own0_of_range hS hpre ha
      rcases h with h | h | (h | h) | h
      · exact ho.2.1 h
      · exact regs_not_callee hpre hSg hrsp (.inr ha) h
      · rw [hrdi] at h; exact h16 h
      · exact ho.2.2 (hblk a h)
      · have := ho.1; rw [Option.isNone_iff_eq_none.mp (unm_of_kept hk1 h)] at this; cases this
    have hT2 : TermAt st2.data.dmem (reg m0 .rsi) t := TermAt.move hT1 fun i hi => by
      have hin : InRange (reg m0 .rsi) 48 (reg m0 .rsi + BitVec.ofNat 64 i) := by
        rw [inRange_iff hnS, toNat_add_ofNat _ _ (by unfold NoWrap at hnS; omega)]; omega
      rcases hvt _ (.inr hin) with h | h
      · exact h
      · unfold Apart at apRS
        unfold NoWrap at hnR hnS
        rw [inRange_iff (show (reg m0 .rdi).toNat + 16 ≤ 2 ^ 64 by omega), toNat_add_ofNat _ _ (by omega)] at h
        omega
    refine ⟨⟨(hrp.2.2.2.1.mono fun a h => ?_), fun a h => ?_, fun r b n hr i hi => hap r b n hr i hi,
      hrp.1.2, hrp.1.1⟩, (fun c hc => by cases hc), fresh2_none (by decide), (fun q hq => by cases hq),
      (fun q hq => by cases hq),
      fun a h => h.elim (fun h => .inl (covered_all (ex := exOf [] [(1, 0, 30), (1, 8, 31)])
        (gC_gok _ _ _ _ _) push_cov_grown h)) (fun h => h.elim),
      hdf2, e19, hn, hT2, σ', hRt, ?_⟩
    · rcases h with h | h | (h | h) | h
      · exact .inr (.inl (.inl h))
      · exact .inr (.inl (.inr (.inl h)))
      · rw [hrdi] at h
        exact .inl (inLim_of_inRange hb1 (by unfold NoWrap at hnR ⊢; omega) h)
      · exact .inr (.inl (.inr (.inr (.inl h))))
      · exact .inr (.inl (.inr (.inr (.inr h))))
    · rcases h with h | h | h | h
      · exact .inl (.inl h)
      · exact .inl (callee_out hpre.2.1 hSg hrsp h).1
      · exact .inl (.inr (.inr (hblk a h)))
      · exact .inr (unm_of_kept hk1 h)
    · -- the buffer, grown
      rw [hw30, hw31]
      refine ⟨by omega, hlv, h63', hp0', hal8, ProverAsm.Bus.X64.usizeAt_of_wordAt hraw.1 h'.cap.isLt,
        ProverAsm.Bus.X64.usizeAt_of_wordAt hraw.2 h'.ptr.isLt, fun i hi => ?_, fun b hb hne => ?_, .inr ?_⟩
      · obtain ⟨-, hmB, -, -, -⟩ := pre_buf hpre (by omega)
        refine TermAt.move (hel1 i hi) fun b hb => ?_
        rw [off, off, addr_add, addr_add]
        exact get_of_bytesOf hby (hmB.of_kept hk1) (by omega)
      · rw [hlive', hblk']
        refine List.mem_cons_of_mem _ ?_
        unfold VecHdr.block
        by_cases hc0 : cap = 0
        · have : (⟨BitVec.ofNat 64 cap, tp⟩ : VecHdr).cap = 0 := by subst hc0; rfl
          rw [ite_eq_left this]; exact hb
        · have : (⟨BitVec.ofNat 64 cap, tp⟩ : VecHdr).cap ≠ 0 := fun h0 => by
            have h1 := congrArg BitVec.toNat (show BitVec.ofNat 64 cap = 0 from h0)
            rw [hcn] at h1; exact hc0 h1
          rw [ite_eq_right this]
          exact List.mem_erase_of_ne (by rw [hcn]; exact hne) |>.mpr hb
      · rcases hmov with he | hh
        · rw [hblk'] at he
          unfold VecHdr.block at he
          split at he
          · cases he
          · simp only [List.cons.injEq, Prod.mk.injEq, and_true] at he
            omega
        · have hH := hh _ (by rw [hblk']; exact List.mem_singleton_self _)
          refine ⟨hH.1, hH.2.1, fun i hi => ⟨?_, (hH.2.2 i hi).2.1, fun hs => ?_⟩⟩
          · rcases (hH.2.2 i hi).1 with h | h | h
            · exact .inl h
            · exact .inr (.inl (unm_of_kept hk1 h))
            · exact .inr (.inr (hblk _ h))
          · obtain ⟨hmS, hoS⟩ := stack_ok hpre.2.1 hs
            rcases (hH.2.2 i hi).1 with h | h | h
            · exact hoS h
            · have := hk1 _ hmS; rw [Option.isNone_iff_eq_none.mp h] at this; cases this
            · exact buf_off hpre _ (hblk _ h) hs
  · -- room: the slot
    have hroom := cmpv hc.1 hv19 hl0 (by omega) (by omega)
    simp only [decide_eq_false_iff_not] at hroom
    obtain ⟨h0', hσ', hT', hc', hp', hel'⟩ := push_leaf hS hpre hA hm (ww_of_edge push_slot) (by decide)
    obtain ⟨hlB, hmB, hnwB, -, -⟩ := pre_buf hpre (by omega)
    have h32 : gOf σSlot (push.envAt k g st.data) 32 = tp + BitVec.ofNat 64 (48 * ts.size) := by
      show BinOp.apply .add .W64 (g 18) ((times48 (.var 19)).eval (push.envAt k g st.data)) = _
      rw [add64, e18, times48_eval (x := .var 19) (env := push.envAt k g st.data) e19 (by omega)]
    have hbuf : BufOk σ0 m0 ts tp cap S σ0 st'.data (g 18) cap := by
      rw [e18]
      exact ⟨by omega, hlB, h63, hp0, hp8, hc', hp', hel', fun b hb _ => hb, .inl ⟨rfl, rfl⟩⟩
    exact .done _ (.inr (.inr ⟨_, hA.next (B := slot) hm hpc push_slot
      (slot_fresh (g' := gOf σSlot (push.envAt k g st.data)) hS hpre (show g 17 = _ from base17 hA)
        (hfx.regs .rdi) (hfx.regs .rsi) (j := ts.size) (cap' := cap) (by omega) (newB_entry hpre) hnwB (hmB.of_kept (hA.kept.trans (hm.kept_ro hA.wf))) h32)
      (slot_alias rfl) (fun q hq => by cases hq)
      (fun a h => h.elim (fun h => .inl (covered_all (ex := []) (fun _ _ => rfl) push_cov_slot h)) .inr)
      ⟨(df_leaf hm).trans hdf, e19, hn, hT', σ0, cap, hσ', hbuf⟩⟩))

/-- **At `grown`**: to `slot`. -/
theorem grown_step (hp : Placed code k) (hS : 32 ≤ S) (hpre : AddTermPre rt S σ0 ts t tp cap m0)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtA k m0 σ0 S tp cap grown (PGrown rt σ0 m0 ts t tp cap S) g st) :
    Eventually (step1 Host.exe) (fun st' => ∃ g', AtA k m0 σ0 S tp cap slot (PSlot rt σ0 m0 ts t tp cap S) g' st')
      st := by
  obtain ⟨hdf, e19, hn, hT, σ, hσ, hB⟩ := hA.p
  have hfx := hA.fixed
  have hnb := hB.newB hpre
  obtain ⟨hlt, hlive, h63, -, -, -, -, -, -, -⟩ := id hB
  obtain ⟨hmB, hnwB, -, -, -, -⟩ := hσ.2.1.2.2 _ hlive
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTargets) wGrown ⟨trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  have hw := ww_of_edge grown_slot
  have hso : SameOutside st.data.dmem st'.data.dmem (fun _ => False) :=
    (hm.sameOutside_within hA.wf hw).mono fun a ⟨q, hq, _⟩ => by cases hq
  have hk := hm.kept_ro hA.wf
  have h32 : gOf σGrownSlot (grown.envAt k g st.data) 32 = g 31 + BitVec.ofNat 64 (48 * ts.size) := by
    show BinOp.apply .add .W64 (g 31) ((times48 (.var 19)).eval (grown.envAt k g st.data)) = _
    rw [add64, times48_eval (x := .var 19) (env := grown.envAt k g st.data) e19 (by omega)]
  exact .done _ ⟨_, hA.next (B := slot) hm hpc grown_slot
    (slot_fresh (g' := gOf σGrownSlot (grown.envAt k g st.data)) hS hpre (show g 17 = _ from base17 hA) (hfx.regs .rdi) (hfx.regs .rsi) (j := ts.size)
      (cap' := (g 30).toNat) hlt hnb hnwB (hmB.of_kept hk) h32)
    (slot_alias rfl) (fun q hq => by cases hq)
    (fun a h => h.elim (fun h => .inl (covered_all (ex := []) (fun _ _ => rfl) grown_cov_slot h)) .inr)
    ⟨(df_leaf hm).trans hdf, e19, hn, TermAt.move hT fun i hi => hso _ id, σ, (g 30).toNat,
      rtIn_write hpre hσ hso hk (fun _ h => h.elim), BufOk.keep hB hso hk (fun _ _ h => h) fun _ _ _ _ h => h⟩⟩

end

end

end ProverAsm.Bus.X64.BalanceCallees.PushTerms.AddTerm

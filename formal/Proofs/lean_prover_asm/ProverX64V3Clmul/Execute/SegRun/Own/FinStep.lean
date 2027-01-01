module

public import ProverX64V3Clmul.Execute.SegRun.Own.Fin
public import ProverAsm.Runtime.X64.CallRule
import ProverAsm.Runtime.X64.CallRuleTac

/-!
# `Prediction::own` (x86-64): the last two cuts

- `fin_step`: at the result, the return with no cursors (`OwnPost`), else the call of `free(B)`,
  then `tail` with the result's words (ghosts 45, 46);
- `tail_step`: the tail call of `free(A)` returns to the caller with `OwnPost`.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Own

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverX64V3Clmul.Execute.PredictionOwn (code)
open ProverX64V3Clmul.Execute.SegRun.Fr (not_own_clean heapish_not_clean)
open ProverX64V3Clmul.KeccakGkr (Frame Frame.trans Frame.mono Frame.get_eq RtPre.of_frame
  scratch_iff scratchRet_iff)
open ProverX64V3Clmul.Runtime (retOf_congr)

public section

variable {A : Type} {c : Call A}

theorem exitOk_within {fsz : Nat} {A0 : Cut} {S : SState} {a : Sym} {lim : List (Nat × Nat × Nat)}
    (h : exitOk fsz A0 S a lim = true) : writesWithin S lim = true := by
  simp only [exitOk, Bool.and_eq_true] at h
  exact h.2

theorem fin_lim : ∀ q ∈ limF, q = (0, 0, frameSize) ∨ q = (1, 0, 16) := by decide
theorem tail_lim : ∀ q ∈ tail.dirty, q = (0, 0, frameSize) ∨ q = (1, 0, 16) := by decide

/-- A contract at a state at its entry. -/
theorem specR_at {tr : MachineState → (MachineState → Prop) → Prop} {entry : Int64} {P : MachineData → Prop} {Q : MachineData → MachineData → Prop}
    (h : SpecR tr entry P Q) {st : MachineState} (hpc : st.pc = entry) (hP : P st.data) :
    Eventually tr (fun st' ↦ st'.pc = retOf st.data ∧ rspOf st'.data = rspOf st.data + 8#64 ∧ Q st.data st'.data) st := by
  obtain ⟨m, pc⟩ := st
  subst hpc
  exact h m hP

variable [Host] {k : Nat}

/-- The frame's and the result's writes are safe. -/
theorem res_writes (he : Entry c) {B : Cut2} {more : List (Nat × Nat)}
    (hrs : B.rs = baseRs ++ more) {H : (Nat → BitVec 64) → BitVec 64 → Prop}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 frameSize (Out c) H B P g st c.fr.rel) {σ' : RtState} {bl : List (BitVec 64 × Nat)}
    {d : MachineData} (hrt : RtNow c σ' bl d) :
    ∀ q ∈ limF, ∀ b n, (B.envAt k g st.data).regions[q.1]? = some (b, n) →
      q.2.2 ≤ n ∧ ∀ i < n, ByteSafe σ' (b + BitVec.ofNat 64 i) := fun q hq b n hb => by
  simp only [limF, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · have h0 := hb
    rw [region0 hrs hA, Option.some.injEq, Prod.mk.injEq] at h0
    obtain ⟨-, rfl⟩ := h0
    exact ⟨by simp [frameSize], writes_safe he hrs hA hrt (.inl rfl) hb⟩
  · have h1 := hb
    rw [region1 hrs hA, Option.some.injEq, Prod.mk.injEq] at h1
    obtain ⟨-, rfl⟩ := h1
    exact ⟨le_refl _, writes_safe he hrs hA hrt (.inr (.inl rfl)) hb⟩

/-- **At the result**: with no cursors the return, `OwnPost`; else `free(B)`, then `tail`. -/
theorem fin_step (he : Entry c) {ρ : RunCfg} (hρ : On ρ c) {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k c.m0 frameSize (Out c) (heap c 7) fin (Pf c) g st c.fr.rel)
    (hp : Placed code k) : Goal ρ k c 7 g st := by
  obtain ⟨hokX, hokC, hcvC, hrspC, hrdiC, hlo, hhi⟩ := ok_fin
  have hP := hA.p
  have hbase := hP.base
  have hbg : BaseG c g := BaseG.of fin_rs fin_labels hA
  have hnn : c.nn < 2 ^ 60 := he.cursors
  have hnn64 : c.nn < 2 ^ 64 := Nat.lt_trans hnn (by decide)
  set E := fin.envAt k g st.data with hE
  have h1 : E.regions[1]? = some (c.out, 16) := region1 fin_rs hA
  obtain ⟨eLo, eHi⟩ := eval_res (c := c) (B := fin) (k := k) (d := st.data) hA.fixed
  have hz : ∀ b : Bool,
      (SBool.cmp .eq .W64 (.bin .and .W64 (.var 22) (.var 22)) (.lit 0)).eval E = b →
      (c.nn = 0 ↔ b = true) := fun b h => by
    rw [← cond_nz h]
    show c.nn = 0 ↔ g 22 = 0
    rw [hbase.g22, show (0 : BitVec 64) = BitVec.ofNat 64 0 from rfl, ofNat_inj hnn64 (by decide)]
  refine At2.walkE hρ.ok hp hA (hρ.cut0 he fin_rs fin_labels (fun _ h => h) hA) wFin ⟨trivial, rfl, trivial⟩
    ⟨fun st' ⟨hm, hc, hpc⟩ => ?_, fun st1 ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · -- no cursors: the return
    have hm : Match E wFin.S0 st'.data := hm
    have hpc : st'.pc = Int64.ofBitVec ((Sym.var 16).eval E) := hpc
    have hn0 : c.nn = 0 := (hz _ hc.1).mpr rfl
    obtain ⟨σ', hrt⟩ := hP.rt
    have hrt0 : RtNow c σ' [] st.data := by
      rcases hrt with ⟨-, -, -, h⟩ | ⟨h, -⟩
      · exact h
      · omega
    obtain ⟨e1, e2, e3, -⟩ := hA.exit hm hpc (lim := limF) hokX
    have hrt1 : RtNow c σ' [] st'.data :=
      RtNow.leaf hA hrt0 hm (exitOk_within hokX) (res_writes he fin_rs hA hrt0)
    have hf := frame_of hrt1 e3.kept (leaf_same he fin_rs hA fin_lim hm (exitOk_within hokX) fin_lim)
    have bl := hm.bytesAt_write h1 (o := 0) (by decide) hlo
    have bh := hm.bytesAt_write h1 (o := 8) (by decide) hhi
    refine .done _ (.inl (.inl ⟨e1, e2, own_post he e3.regs (he.out_clean.mapped e3.kept) hf hrt1.own (by rw [hrt1.list]; rfl)
      hbase.g25 hbase.g26 (fun i hi => ?_) (fun i hi => ?_) (hm.df.trans hbase.df) hrt1.hole⟩))
    · have := bl i (by simpa using hi)
      rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, eLo] at this
      simpa using this
    · have := bh i (by simpa using hi)
      rw [eHi] at this
      simpa using this
  · -- `free(B)`
    have hm : Match E wFin.S1 st1.data := hm
    have hpc : Stop.Ok E k st1 (.call "free" 103) := hpc
    have hn0 : c.nn ≠ 0 := fun h => absurd ((hz _ hc.1).mp h) (by decide)
    obtain ⟨σ', hrt⟩ := hP.rt
    obtain ⟨hpos, ha0, hb0, hrt0⟩ : 0 < c.nn ∧ g 21 ≠ 0 ∧ g 35 ≠ 0 ∧
        RtNow c σ' [(g 35, c.blk), (g 21, c.blk)] st.data := by
      rcases hrt with ⟨h, -⟩ | h
      · exact absurd h hn0
      · exact h
    have hrt1 : RtNow c σ' [(g 35, c.blk), (g 21, c.blk)] st1.data :=
      RtNow.leaf hA hrt0 hm (callOk2_within hokC) (res_writes he fin_rs hA hrt0)
    have hk1 : c.fr.Keeps st1.data := hA.kept.trans (hm.kept_ro hA.wf)
    have hb : rspOf st1.data = c.base := by
      rw [rsp_of fin_rs hA hm hrspC]; exact BitVec.add_zero _
    have hrdi : reg st1.data .rdi = g 35 := hm.regs .rdi _ hrdiC
    have hq : (g 35, c.blk) ∈ [(g 35, c.blk), (g 21, c.blk)] := List.mem_cons_self ..
    have hs1 : Same c st1.data := leaf_same he fin_rs hA fin_lim hm (callOk2_within hokC) fin_lim
    have hlive1 : (g 35, c.blk) ∈ σ'.live := (hrt1.live _).mpr (.inl hq)
    have hPc := show (RtPre c.rt c.S σ' st1.data ∧ (reg st1.data .rdi, c.blk) ∈ σ'.live ∧
        (∀ i < c.blk, ¬scratchRet st1.data c.S (reg st1.data .rdi + BitVec.ofNat 64 i)) ∧ CallRule st1.data ∧
        ∀ q, InRange (reg st1.data .rdi) c.blk q → ¬ρ.Frozen st1.data.dmem q) ∧ ρ.OnStk c.S st1.data from
      ⟨⟨he.rtPre_call hrt1 hb hk1, by rw [hrdi]; exact hlive1,
        fun i hi h => he.not_scratchRet_of_heapish (hrt1.heapish hq i hi) (he.scratch_sub hb (by rwa [hrdi] at h)),
        (by call_rule hm.df.trans hbase.df), fun q h => hρ.unfrozen hs1 hrt1 hq (by rwa [hrdi] at h)⟩, hρ.onStk he hb⟩
    refine (At2.callR (B := tail) (P' := Pt c) (H' := heap c 8) hA hm hpc (hρ.free σ' c.blk) hPc rfl
      (σ := σRes) (res := []) (resM := []) (p := 6) (lim := limF) (clim := []) (cp := [])
      (Rc := rtFoot c σ' st1.data (InRange (g 35) c.blk)) hokC
      fun st2 ⟨⟨σ'', hpost⟩, hdf2⟩ => ?_).monoR fun st2 h => .inr ⟨8, _, h, by simp [μ]⟩
    have hh2 : HoleKept st1.data st2.data := hpost.2
    obtain ⟨hp2, hl2⟩ : RtPostRel c.rt c.S σ' σ'' (InRange (g 35) c.blk) (InRange (g 35) c.blk) st1.data st2.data ∧
        σ''.live = σ'.live.erase (g 35, c.blk) := by
      rcases hpost.1 with ⟨h0', -⟩ | ⟨-, h2, h3⟩
      · exact absurd (hrdi ▸ h0') hb0
      · rw [hrdi] at h2 h3; exact ⟨h2, h3⟩
    have hG : ∀ a, InRange (g 35) c.blk a → Heapish c a := fun a h => hrt1.heapish_in hq h
    set g' := gC σRes [] [] E st2.data with hg'
    have hg : ∀ j, j < 45 → g' j = g j := fun j hj =>
      gC_keep rfl (lookup_lt (m := 45) (by decide) hj)
    have hbg' : BaseG c g' := hbg.keep fun j hj => hg j (by
      simp at hj; rcases hj with rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
    refine ⟨callEff_rt he hrt1 hb hk1 hG (fun _ h => h) hp2
        (fun r b n hr i hi => hm.kept_ro hA.wf _ (hA.wf.mapped r b n hr i hi))
        (fun r b n hr i hi => ?_),
      (fun c hc => by cases hc), fresh2_none (by decide), (fun q hq => by cases hq),
      align_ok he (reg0_of tail_rs hbg'.g17),
      fun a h => h.elim (fun h => .inl (covered_all (gC_gok _ _ _ _ _) hcvC h))
        (fun h => .inr (.inl h)), ?_⟩
    · have hr6 : r < 6 := by
        have := regions_lt (B := fin.toCut) hr
        simpa [fin_rs, baseRs] using this
      have hcl := base_clean he fin_rs fin_labels hA hr6 hr
      exact ⟨not_own_clean hrt1.own hcl hi, he.not_scratch_clean hb hcl hi,
        fun h => heapish_not_clean (hG _ h) hcl hi rfl⟩
    · have hrt2 : RtNow c σ'' [(g 21, c.blk)] st2.data := RtNow.free hrt1 hk1 hp2 hl2 hh2
      have e45 : g' 45 = resLo.eval E := rfl
      have e46 : g' 46 = resHi.eval E := rfl
      refine ⟨⟨hdf2, by rw [hg 22 (by decide)]; exact hbase.g22,
          by rw [hg 23 (by decide)]; exact hbase.g23, by rw [hg 24 (by decide)]; exact hbase.g24,
          by rw [hg 25 (by decide)]; exact hbase.g25, by rw [hg 26 (by decide)]; exact hbase.g26⟩,
        hpos, by rw [hg 21 (by decide)]; exact ha0, ⟨σ'', by rw [hg 21 (by decide)]; exact hrt2⟩,
        ?_, ?_⟩
      · rw [e45, eLo]; simp only [resLoV, hg 25 (by decide), hg 26 (by decide)]
      · rw [e46, eHi]; simp only [resHiV, hg 25 (by decide), hg 26 (by decide)]

/-- **The tail call of `free(A)`**: `free` returns to the caller, `OwnPost` (from `tail`, at any
index of the table past `fin`). -/
theorem tail_step (he : Entry c) {ρ : RunCfg} (hρ : On ρ c) {j : Nat} {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k c.m0 frameSize (Out c) (heap c j) tail (Pt c) g st c.fr.rel)
    (hp : Placed code k) : Goal ρ k c j g st := by
  obtain ⟨hrspT, hrdiT, hsvT, hmemT⟩ := ok_tail
  have hP := hA.p
  have hbase := hP.base
  have hbg : BaseG c g := BaseG.of tail_rs tail_labels hA
  obtain ⟨r1, r2, r3, r4⟩ := he.rsp_toNat
  have hF : frameSize = 128 := rfl
  have hO : ownFrame = 128 := rfl
  obtain ⟨σ', hrt⟩ := hP.rt
  set E := tail.envAt k g st.data with hE
  have h1 : E.regions[1]? = some (c.out, 16) := region1 tail_rs hA
  refine At2.walkE hρ.ok hp hA (hρ.cut0 he tail_rs tail_labels (fun _ h => h) hA) wTail ⟨trivial, trivial⟩ ⟨fun st' ⟨hm, _, hpc⟩ => ?_, trivial⟩
  have hm : Match E wTail.S0 st'.data := hm
  have hpc : st'.pc = Kraken.label! "free" := hpc
  -- the leaf writes nothing
  have hW : writesWithin wTail.S0 [] = true := by simp [writesWithin, hmemT]
  have hsame := hm.sameOutside_within hA.wf hW
  have hdeq : ∀ a, st'.data.dmem.get? a = st.data.dmem.get? a :=
    fun a => hsame a fun ⟨q, hq, _⟩ => by cases hq
  have hk1 : c.fr.Keeps st'.data := hA.kept.trans (hm.kept_ro hA.wf)
  have hrt1 : RtNow c σ' [(g 21, c.blk)] st'.data :=
    RtNow.keep hrt hsame (hm.kept_ro hA.wf) (fun a ⟨q, hq, _⟩ => by cases hq) fun a ⟨q, hq, _⟩ => by cases hq
  have hrsp : rspOf st'.data = rspOf c.m0 := by
    rw [rsp_of tail_rs hA hm hrspT, ← hA.fixed.base, hbg.g17]
  have hrdi : reg st'.data .rdi = g 21 := hm.regs .rdi _ hrdiT
  have hs1 : Same c st'.data := fun a ha => (hdeq a).trans (cut_same he tail_rs hA tail_lim a ha)
  have hf1 := frame_of hrt1 hk1 hs1
  have hpre : RtPre c.rt c.S σ' st'.data :=
    RtPre.of_frame he.rt hf1 hrsp (by omega) fun p h => out_gift he h
  -- the return address is the entry's
  have hret : retOf st'.data = retOf c.m0 := by
    refine retOf_congr hrsp fun j hj => ?_
    have hfr := he.frame_clean
    have hj' : rspOf c.m0 + BitVec.ofNat 64 j = c.base + BitVec.ofNat 64 (frameSize + j) := by
      apply BitVec.eq_of_toNat_eq
      have := hfr.1
      unfold NoWrap at this
      rw [toNat_add_ofNat _ _ (by omega), toNat_add_ofNat _ _ (by omega)]
      omega
    rw [hj']
    refine Frame.get_eq hf1 (fun h => hfr.2.2 _ (by simp [frameSize]; omega) (.inl h)) (fun h => ?_)
      (fun h => out_gift he h ?_) (hfr.2.1 _ (by simp [frameSize]; omega))
    · rw [scratch_iff (by omega), ← hj'] at h
      rw [toNat_add_ofNat _ _ (by omega)] at h
      omega
    · unfold scratchRet
      rw [← hj', inRange_iff (by rw [r3]; omega), r3, toNat_add_ofNat _ _ (by omega)]
      omega
  have hq : (g 21, c.blk) ∈ [(g 21, c.blk)] := List.mem_singleton_self _
  have hlive : (g 21, c.blk) ∈ σ'.live := (hrt1.live _).mpr (.inl hq)
  -- the callee's stack is on the function's
  have hdown : ∀ a, scratchRet st'.data c.S a → scratchRet c.m0 (c.S + ownFrame) a := fun a h => by
    rw [scratchRet_iff (by rw [hrsp]; omega) (by rw [hrsp]; omega), hrsp] at h
    exact (scratchRet_iff r1 r2).mpr ⟨by omega, h.2⟩
  refine (specR_at (hρ.free σ' c.blk) hpc ⟨⟨hpre, by rw [hrdi]; exact hlive,
    fun i hi h => he.not_scratchRet_of_heapish (hrt1.heapish hq i hi) (hdown _ (by rwa [hrdi] at h)),
    (by call_rule hm.df.trans hbase.df), fun q h => hρ.unfrozen hs1 hrt1 hq (by rwa [hrdi] at h)⟩, fun a h => hρ.stk a (hdown a h)⟩).monoR
    fun st2 ⟨hpc2, hrsp2, ⟨σ'', hpost, hh2⟩, hdf2⟩ => .inl (.inl ⟨by rw [hpc2, hret], by rw [hrsp2, hrsp], ?_⟩)
  obtain ⟨hp2, hl2⟩ : RtPostRel c.rt c.S σ' σ'' (InRange (g 21) c.blk) (InRange (g 21) c.blk) st'.data st2.data ∧
      σ''.live = σ'.live.erase (g 21, c.blk) := by
    rcases hpost with ⟨h0', -⟩ | ⟨-, h2, h3⟩
    · exact absurd (hrdi ▸ h0') hP.a0
    · rw [hrdi] at h2 h3; exact ⟨h2, h3⟩
  have hf2 := Frame.of_postRel hp2 fun _ h => h
  -- the result's bytes, in the cut's words and kept by `free`
  have hkeep : ∀ i < 16, st2.data.dmem.get? (c.out + BitVec.ofNat 64 i) =
      st.data.dmem.get? (c.out + BitVec.ofNat 64 i) := fun i hi => by
    rw [← hdeq]
    refine Frame.get_eq hf2 (not_own_clean hrt1.own he.out_clean hi) (fun h => ?_)
      (fun h => heapish_not_clean (hrt1.heapish_in hq h) he.out_clean hi rfl)
      (he.out_clean.mapped hk1 i hi)
    refine out_off_stack he hi ?_
    rw [scratch_iff (by rw [hrsp]; omega), hrsp] at h
    unfold scratchRet
    rw [inRange_iff (by rw [r3]; omega), r3]
    omega
  have k45 : ∀ i < 8, st.data.dmem.get? (c.out + BitVec.ofNat 64 (0 + i)) =
      some (Sym.byteOf (g 45) i) := fun i hi => by
    have := hA.m.known ⟨1, 0, 8, .var 45⟩ (by decide) i hi
    rwa [Env.base_eq h1] at this
  have k46 : ∀ i < 8, st.data.dmem.get? (c.out + BitVec.ofNat 64 (8 + i)) =
      some (Sym.byteOf (g 46) i) := fun i hi => by
    have := hA.m.known ⟨1, 8, 8, .var 46⟩ (by decide) i hi
    rwa [Env.base_eq h1] at this
  have hsv : ∀ r, calleeSaved r = true → st2.data.regs.get64 r = c.m0.regs.get64 r := by
    intro r hr
    rw [hp2.1.1 r hr]
    have hreg : wTail.S0.reg r = some (.var r.idx) := by
      have := List.all_eq_true.mp hsvT r (by cases r <;> simp_all [calleeSaved])
      simpa using this
    rw [hm.regs r _ hreg]
    exact hA.fixed.regs r
  refine own_post he hsv (fun i hi => by rw [hkeep i hi]; exact he.out_clean.mapped hA.kept i hi)
    (Frame.shrink ((hf1.trans hf2).mono (fun p h => h.elim id fun h => ?_) fun _ h => h)
      fun p h => h.elim .inl fun h => (hrt1.heapish_in hq h).elim (fun h => .inr (.inl h))
        fun h => .inr (.inr h))
    (fun p hp => (hf2.2.2.2.2.1 p hp).elim (hrt1.own p) fun h => h.elim
      (Fr.Keeps.heapish hk1) (hrt1.heapish_in hq))
    (by rw [hl2, hrt1.list, List.cons_append, List.nil_append, List.erase_cons_head])
    hbase.g25 hbase.g26 (fun i hi => ?_) (fun i hi => ?_) hdf2 (hrt1.hole.trans hh2)
  · rw [scratch_iff (by rw [hrsp]; omega), hrsp] at h
    exact (scratch_iff (by omega)).mpr ⟨by omega, h.2⟩
  · rw [hkeep i (by omega), ← hP.lo]
    simpa using k45 i hi
  · rw [BitVec.add_assoc, show (8#64 : BitVec 64) + BitVec.ofNat 64 i = BitVec.ofNat 64 (8 + i) by
      rw [BitVec.ofNat_add], hkeep (8 + i) (by omega), ← hP.hi]
    exact k46 i hi

end

end ProverX64V3Clmul.Execute.SegRun.Own

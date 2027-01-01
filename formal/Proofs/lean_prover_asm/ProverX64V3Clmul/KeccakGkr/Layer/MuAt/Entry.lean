module

public import ProverX64V3Clmul.KeccakGkr.Layer.MuAt.Frame
public import ProverX64V3Clmul.Runtime.StopCall
public import ProverX64V3Clmul.Field.Powers
public import ProverX64V3Clmul.KeccakGkr.PolyEval.Run

/-!
# `mu_at`'s entry and `powers`' call

`to_mid`: from the entry, the pushes and the call `powers(&vec, s, 24)` (`wEntry`), then `powers`'
contract (`powers_spec`, with `powers` placed); at its return (directive 8) `Mid` holds, RSP is
the frame's (`fa m0 8`), R14 is `out`, the other callee-saved registers but RBX are the entry's,
and `s^b`, `b < 24`, is at `buf + 24 b` — or `powers` stops.
-/

namespace ProverX64V3Clmul.KeccakGkr.Layer.MuAt

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.FieldE
open ProverX64V3Clmul.Field.Powers ProverX64V3Clmul.KeccakGkr ProverX64V3Clmul.KeccakGkr.ProtocolMuAt

@[expose] public section

/-- The callee-saved registers the function does not touch. -/
abbrev untouched : List Reg64 := [.rbp, .r12, .r13, .r15]

/-- **At `powers`' return**, directive 8. -/
structure AtSums [Host] (k : Nat) (rt : Runtime) (S : Nat) (σ : RtState) (s : F192)
    (m0 : MachineData) (buf : BitVec 64) (σc : RtState) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 8)
  rsp : rspOf st.data = fa m0 8
  df : st.data.df = false
  r14 : reg st.data .r14 = reg m0 .rdi
  regs : ∀ r ∈ untouched, reg st.data r = reg m0 r
  mid : Mid rt S σ m0 buf σc st.data
  pw : ∀ b < 24, ∃ e : F192, F192At st.data.dmem (buf + BitVec.ofNat 64 (24 * b)) e ∧
    e.toE = s.toE ^ b

end

public section

variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ : RtState} {s : F192} {m0 : MachineData}

/-- The entry walk's environment: the frame, the return address `powers` returns to. -/
abbrev entEnv (k : Nat) (m0 : MachineData) : Env :=
  Env.ofMachine m0 [(base m0, frameBytes)] (fun _ ↦ 0) (Host.addrOf (k + 8)).toBitVec

theorem entEnv_wf (P : MuAtPre rt S σ s m0) : (entEnv k m0).WF := by
  have hb := base_toNat P
  have := P.T
  have := P.top
  refine Env.wf_of ⟨⟨fun i hi ↦ ?_, ?_⟩, trivial⟩ (List.pairwise_singleton _ _)
  · rw [show base m0 + BitVec.ofNat 64 i = fa m0 i from rfl]
    exact stack_mapped P (fa_scratchRet P (by unfold frameBytes muFrame at hi; omega))
  · unfold NoWrap frameBytes muFrame
    dsimp only
    rw [hb]
    omega

/-- The entry walk writes only the frame below the return address. -/
theorem ent_written (P : MuAtPre rt S σ s m0) {p : BitVec 64}
    (h : Written (entEnv k m0) wEntry.S0 p) : InRange (base m0) muFrame p := by
  obtain ⟨w, hw, b, sz, hbs, h1, h2⟩ := h
  have hb := base_toNat P
  have := P.top
  rw [entry_ok.1] at hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rw [inRange_iff (by rw [hb]; unfold muFrame; omega)]
  rcases hw with rfl | rfl | rfl <;>
    simp only [entEnv, Env.ofMachine, List.getElem?_cons_zero, Option.some.injEq,
      Prod.mk.injEq] at hbs <;> obtain ⟨rfl, rfl⟩ := hbs <;> dsimp only at h1 h2 <;>
    unfold muFrame <;> omega

theorem frame_scratch (P : MuAtPre rt S σ s m0) {p : BitVec 64}
    (h : InRange (base m0) muFrame p) : scratch m0 (Tt S) p := by
  have hb := base_toNat P
  have hT := P.T
  have htop := P.top
  rw [inRange_iff (by rw [hb]; unfold muFrame; omega), hb] at h
  rw [scratch_iff P.T]
  unfold Tt muFrame powersFrame at hT ⊢
  unfold muFrame at h
  constructor <;> omega

/-- A byte of the frame's range `[o, o + n)` is on the stack. -/
theorem fa_range_scratchRet (P : MuAtPre rt S σ s m0) {o n : Nat} (h : o + n ≤ 440) {q : BitVec 64}
    (hq : InRange (fa m0 o) n q) : scratchRet m0 (Tt S) q := by
  have hn : 0 < n := by unfold InRange at hq; omega
  have hT := P.T
  have htop := P.top
  have hfa := fa_toNat P (o := o) (by omega)
  rw [inRange_iff (by rw [hfa]; unfold Tt muFrame powersFrame at hT; omega), hfa] at hq
  rw [scratchRet_iff P.T P.top]
  unfold Tt muFrame powersFrame at hT ⊢
  constructor <;> omega

/-- A byte of the frame's range `[o, o + n)` below the return address is on the scratch stack. -/
theorem fa_range_scratch (P : MuAtPre rt S σ s m0) {o n : Nat} (h : o + n ≤ 432) {q : BitVec 64}
    (hq : InRange (fa m0 o) n q) : scratch m0 (Tt S) q := by
  have hn : 0 < n := by unfold InRange at hq; omega
  have hT := P.T
  have htop := P.top
  have hfa := fa_toNat P (o := o) (by omega)
  rw [inRange_iff (by rw [hfa]; simp only [Tt, muFrame, powersFrame] at hT; omega), hfa] at hq
  rw [scratch_iff P.T]
  simp only [Tt, muFrame, powersFrame] at hT ⊢
  constructor <;> omega

omit [Host] in
theorem untouched_saved : ∀ r ∈ untouched, calleeSaved r = true := by decide

/-- `powers`' scratch stack, below the frame, is on the stack. -/
theorem below_scratch (P : MuAtPre rt S σ s m0) {d : MachineData} (hr : rspOf d = base m0)
    {q : BitVec 64} (hq : scratch d (S + powersFrame) q) : scratch m0 (Tt S) q := by
  have hT := P.T
  have hb := base_toNat P
  rw [scratch_iff (by rw [hr, hb]; simp only [Tt, muFrame, powersFrame] at hT ⊢; omega), hr, hb] at hq
  rw [scratch_iff P.T]
  simp only [Tt, muFrame, powersFrame] at hT hq ⊢
  constructor <;> omega

/-- A byte at or above the frame's base is not on `powers`' scratch stack. -/
theorem not_below (P : MuAtPre rt S σ s m0) {d : MachineData} (hr : rspOf d = base m0)
    {q : BitVec 64} (hq : (base m0).toNat ≤ q.toNat) : ¬ scratch d (S + powersFrame) q := by
  have hT := P.T
  have hb := base_toNat P
  rw [scratch_iff (by rw [hr, hb]; simp only [Tt, muFrame, powersFrame] at hT ⊢; omega), hr]
  omega

/-- A byte of an area is not on `powers`' scratch stack. -/
theorem area_not_below (P : MuAtPre rt S σ s m0) {d : MachineData} (hr : rspOf d = base m0)
    {a q : BitVec 64} {n : Nat} (h : Area (S + muFrame) σ m0 a n) (hq : InRange a n q) :
    ¬ scratch d (S + powersFrame) q := fun h' ↦
  area_not_stack P h hq (scratch_ret' (below_scratch P hr h'))
where
  scratch_ret' {q : BitVec 64} (h : scratch m0 (Tt S) q) : scratchRet m0 (Tt S) q := by
    unfold scratch InRange at h
    unfold scratchRet InRange
    omega

/-- A byte of an area is not in the frame's range `[o, o + n)`. -/
theorem area_not_fa (P : MuAtPre rt S σ s m0) {a q : BitVec 64} {n o len : Nat}
    (h : Area (S + muFrame) σ m0 a n) (hq : InRange a n q) (ho : o + len ≤ 440) :
    ¬ InRange (fa m0 o) len q := fun h' ↦ area_not_stack P h hq (fa_range_scratchRet P ho h')

omit [Host] in
/-- The stack is in its scratch stack and return address. -/
theorem scr {q : BitVec 64} (h : scratch m0 (Tt S) q) : scratchRet m0 (Tt S) q := by
  unfold scratch InRange at h
  unfold scratchRet InRange
  omega

/-- The return address is on the stack. -/
theorem ret_scratchRet (P : MuAtPre rt S σ s m0) {j : Nat} (hj : j < 8) :
    scratchRet m0 (Tt S) (rspOf m0 + BitVec.ofNat 64 j) := by
  have := P.T
  have := P.top
  rw [scratchRet_iff P.T P.top, toNat_add_of_lt (by omega)]
  constructor <;> omega

/-- **The entry to `powers`' return**, or a stop. -/
theorem to_mid (hp : Placed code k) {kp : Nat}
    (hpp : Placed ProverX64V3Clmul.Field.FieldPowers.code kp)
    (hmal : MallocSpec rt S) (P : MuAtPre rt S σ s m0) {R : MachineState → Prop}
    (hstop : ∀ st, ProverX64V3Clmul.Runtime.AllocAbort st → R st)
    (cont : ∀ st buf σc, AtSums k rt S σ s m0 buf σc st → Eventually (step1 Host.exe) R st) :
    Eventually (step1 Host.exe) R ⟨m0, Kraken.Labels.label! muAtLabel⟩ := by
  rw [show muAtLabel = entryLabel from rfl, hp.label entry_at,
    show entryOffset = 0 from rfl]
  have hb := base_toNat P
  have hT := P.T
  have htop := P.top
  have hwf := entEnv_wf (k := k) P
  have hm : Match (entEnv k m0) entS m0 := by
    refine match_ofMachine ⟨rfl, trivial⟩ ⟨?_, trivial⟩ trivial trivial trivial
    show rspOf m0 = base m0 + BitVec.ofInt 64 ((muFrame : Nat) : Int)
    rw [base, BitVec.ofInt_natCast, BitVec.sub_add_cancel]
  refine (walk_df hp wEntry hwf.toWFRo (fun lf hlf ↦ by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hlf
    subst hlf; rfl) rfl hm).bind fun st1 ⟨lf, hlf, hh, hdf1⟩ ↦ ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hlf
  subst hlf
  obtain ⟨hm1, -, hpc1, hret1⟩ := hh
  obtain ⟨hmem1, hrsp1', hrdi1', hrdx1', hr14', hrsi'⟩ := entry_ok
  obtain ⟨d1, pc1⟩ := st1
  simp only at hm1 hdf1 hpc1 hret1
  have hrsp1 : rspOf d1 = base m0 := by
    show d1.regs.get64 .rsp = _
    rw [hm1.regs .rsp _ hrsp1']
    show base m0 + BitVec.ofInt 64 0 = _
    rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
  have hrdi1 : reg d1 .rdi = fa m0 8 := hm1.regs .rdi _ hrdi1'
  have hrdx1 : reg d1 .rdx = 24#64 := hm1.regs .rdx _ hrdx1'
  have hr14 : reg d1 .r14 = reg m0 .rdi := hm1.regs .r14 _ hr14'
  have hrsi : reg d1 .rsi = reg m0 .rsi := hm1.regs .rsi _ hrsi'
  have hun : ∀ r ∈ untouched, reg d1 r = reg m0 r := fun r hr ↦
    hm1.regs r _ ((keep_ok r hr).1)
  have hso1 : SameOutside m0.dmem d1.dmem (InRange (base m0) muFrame) :=
    (hm1.sameOutside_ro hwf.toWFRo).mono fun p h ↦ ent_written P h
  have hk1 : Kept m0.dmem d1.dmem := hm1.kept hwf
  have hb0 : (entEnv k m0).regions[0]? = some (base m0, frameBytes) := rfl
  have hw416 : KeccakF.WordAt d1.dmem (fa m0 416) (reg m0 .rbx) :=
    hm1.bytesAt_write hb0 (o := 416) (n := 8) (v := .reg .rbx) (by decide) fun i hi ↦ by
      rw [hmem1]; interval_cases i <;> rfl
  have hw424 : KeccakF.WordAt d1.dmem (fa m0 424) (reg m0 .r14) :=
    hm1.bytesAt_write hb0 (o := 424) (n := 8) (v := .reg .r14) (by decide) fun i hi ↦ by
      rw [hmem1]; interval_cases i <;> rfl
  -- An area's bytes, the same at `powers`' entry.
  have harea : ∀ {a : BitVec 64} {n : Nat}, Area (S + muFrame) σ m0 a n → ∀ {q}, InRange a n q →
      d1.dmem.get? q = m0.dmem.get? q := fun h q hq ↦ hso1 q fun h' ↦
    area_not_stack P h hq (fa_range_scratchRet P (o := 0) (n := muFrame) (by decide) (by rw [fa_zero]; exact h'))
  have hstk : RtPre rt (S + powersFrame + muFrame) σ m0 := by
    rw [show S + powersFrame + muFrame = S + muFrame + powersFrame by omega]; exact P.rt
  have hpre : PowersPre rt S σ s d1 := by
    refine ⟨ProverX64V3Clmul.Runtime.RtPre.of_push hstk hrsp1 hk1 hso1, hdf1.trans P.df, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      P.spill16, ?_, ?_, ?_⟩
    · rw [hrsp1, hb]; have := P.rsp16; unfold Tt muFrame powersFrame at hT; omega
    · rw [hrdx1]; decide
    · rw [hrdi1]
      refine ⟨fun i hi ↦ hk1 _ (by rw [fa_add]; exact stack_mapped P (fa_scratchRet P (by omega))),
        by unfold NoWrap; rw [fa_toNat P (by omega)]; omega, ?_,
        fun i hi ↦ P.rt.2.2.2.1 _ (by rw [fa_add]; exact fa_scratchRet P (by omega))⟩
      unfold Apart
      rw [hrsp1, toNat_sub_of_le (by rw [hb]; simp only [Tt, muFrame, powersFrame] at hT ⊢; omega), hb,
        fa_toNat P (by omega)]
      left; simp only [Tt, muFrame, powersFrame] at hT ⊢; omega
    · rw [hrdi1]
      exact fun l hl i hi h ↦ P.rt.2.2.2.2.2 l hl i hi (fa_range_scratchRet P (by decide) h)
    · rw [hrsi]; exact Area.shift P P.xp hk1 hrsp1
    · rw [hrsi]
      exact PolyEval.F192At.of_same (X := InRange (base m0) muFrame) hso1 P.x fun i hi h ↦
        area_not_stack' P P.xp hi (fa_range_scratchRet P (o := 0) (n := muFrame) (by decide) (by rw [fa_zero]; exact h))
    · exact Area.shift P P.one hk1 hrsp1
    · exact bytes_same P.oneBytes fun i hi ↦ harea P.one (inRange_of_lt (by simpa using hi))
    · exact Area.shift P P.spill hk1 hrsp1
    · exact bytes_same P.spillBytes fun i hi ↦ harea P.spill (inRange_of_lt (by simpa [spillBytes] using hi))
    · rw [hrdi1, hrsi]; exact area_apart_fa P P.xp (by decide) (by decide)
    · rw [hrdi1]; exact area_apart_fa P P.one (by decide) (by decide)
    · rw [hrdi1]; exact area_apart_fa P P.spill (by decide) (by decide)
  have hpc1' : pc1 = Kraken.Labels.label! ProverX64V3Clmul.Field.FieldPowers.entryLabel := hpc1
  subst hpc1'
  refine Eventually.bind (powers_abort hpp hmal σ s d1 hpre) fun st2 h ↦ ?_
  rcases h with ⟨hpc2, hrsp2, hpost⟩ | hst
  · obtain ⟨σ2, buf, hf12, h0, h8, h16, hel, hc⟩ := powers_frame hpre hpost
    have hsv := hpost.1.regs
    have hn : (reg d1 .rdx).toNat = 24 := by rw [hrdx1]; rfl
    rcases hc with ⟨h0', -⟩ | ⟨-, hlive, hfr⟩
    · omega
    rw [hn] at hlive hfr hel
    rw [hrdi1, hrdx1] at h0 h16
    rw [hrdi1] at h8
    -- `Fresh` at `powers`' entry is `Fresh` at the entry.
    have hfresh : ∀ {p}, Fresh σ d1 p → Fresh σ m0 p := fun h ↦
      h.elim .inl fun h ↦ .inr (isNone_of_kept hk1 h)
    -- A byte `powers` keeps: not the runtime's, mapped, off its stack and its `Vec`.
    have hkeep : ∀ {p}, ¬ σ.own p → (d1.dmem.get? p).isSome →
        ¬ scratch d1 (S + powersFrame) p → ¬ InRange (fa m0 8) 24 p →
        st2.data.dmem.get? p = d1.dmem.get? p := fun ho hm hs hv ↦
      Frame.get_eq hf12 ho (fun h ↦ h.elim hs fun h ↦ h.elim (by rw [hrdi1]; exact hv)
        fun h ↦ h.elim ho (not_isNone_of_isSome hm)) id hm
    -- The frame's bytes from 32 on.
    have hframe : ∀ {o}, 32 ≤ o → o < 440 → st2.data.dmem.get? (fa m0 o) = d1.dmem.get? (fa m0 o) :=
      fun {o} h1 h2 ↦ hkeep (P.rt.2.2.2.1 _ (fa_scratchRet P h2))
        (hk1 _ (stack_mapped P (fa_scratchRet P h2)))
        (not_below P hrsp1 (by rw [fa_toNat P h2, hb]; omega))
        (fun h ↦ by
          rw [inRange_iff (by rw [fa_toNat P (by omega)]; omega), fa_toNat P h2,
            fa_toNat P (by omega)] at h
          omega)
    -- An area's bytes.
    have harea2 : ∀ {a : BitVec 64} {n : Nat}, Area (S + muFrame) σ m0 a n → ∀ {q}, InRange a n q →
        st2.data.dmem.get? q = m0.dmem.get? q := fun h q hq ↦
      (hkeep (by rw [inRange_eq hq]; exact h.2.2.2 _ hq) (hk1 _ (Mapped.of_inRange h.1 hq))
        (area_not_below P hrsp1 h hq) (area_not_fa P h hq (by decide))).trans (harea h hq)
    have hgot : ∀ l ∈ runtimeSyms, ∀ i < 8, ¬ scratchRet m0 (Tt S) (gotAddr l + BitVec.ofNat 64 i) :=
      P.rt.2.2.2.2.2
    refine cont st2 buf σ2 ⟨hpc2.trans hret1, ?_, hpost.2.1, ?_, fun r hr ↦ ?_, ⟨?_, ?_, ?_, h0, ?_, ?_,
      ?_, ?_, ?_, ?_, ?_⟩, fun b hb' ↦ hel b hb'⟩
    · rw [hrsp2, hrsp1, show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl]; rfl
    · exact (hsv .r14 rfl).trans hr14
    · exact (hsv r (untouched_saved r hr)).trans (hun r hr)
    · refine ((Frame.of_writes P.rt hk1 hso1 fun p hp ↦ ?_).trans hf12).mono (fun p hp ↦ ?_)
        fun _ h ↦ h.elim id id
      · exact fa_range_scratchRet P (o := 0) (n := muFrame) (by decide) (by rw [fa_zero]; exact hp)
      · rcases hp with hp | hp | hp | hp
        · exact .inl (.inl (frame_scratch P hp))
        · exact .inl (.inl (below_scratch P hrsp1 hp))
        · rw [hrdi1] at hp
          exact .inl (.inl (fa_range_scratch P (by decide) hp))
        · exact .inr (hfresh hp)
    · rw [hlive]
    · exact fun i hi ↦ hfresh (hfr i hi)
    · rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, fa_add] at h8; exact h8
    · rw [show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, fa_add] at h16; exact h16
    · exact bytes_same hw416 fun i hi ↦ by rw [fa_add]; exact hframe (by omega) (by simp at hi; omega)
    · exact bytes_same hw424 fun i hi ↦ by rw [fa_add]; exact hframe (by omega) (by simp at hi; omega)
    · intro j hj
      have hT' := hT
      simp only [Tt, muFrame, powersFrame] at hT'
      refine (hkeep (P.rt.2.2.2.1 _ (ret_scratchRet P hj)) (hk1 _ (stack_mapped P (ret_scratchRet P hj)))
        (not_below P hrsp1 ?_) ?_).trans (hso1 _ ?_)
      · rw [hb, toNat_add_of_lt (by omega)]; omega
      · intro h
        rw [inRange_iff (by rw [fa_toNat P (by omega)]; omega), fa_toNat P (by omega),
          toNat_add_of_lt (by omega)] at h
        omega
      · intro h
        rw [inRange_iff (by rw [hb]; unfold muFrame; omega), hb, toNat_add_of_lt (by omega)] at h
        unfold muFrame at h
        omega
    · exact bytes_same P.emb fun i hi ↦ harea2 P.rmfe (by
        rw [show (2048#64 : BitVec 64) = BitVec.ofNat 64 2048 from rfl, PolyEval.add_ofNat_add']
        exact inRange_of_lt (by simp [embBytes, LeanVM.Protocol.Verifier.rmfeEmbed] at hi; unfold rmfeBytes; omega))
    · intro l hl i hi
      have hl' : l ∈ runtimeSyms := by
        simp only [gotSyms, List.mem_cons, List.not_mem_nil, or_false] at hl
        rcases hl with rfl | rfl <;> decide
      have hown : ¬ σ.own (gotAddr l + BitVec.ofNat 64 i) := (P.rt.2.2.2.2.1.1 l hl').2.2 i hi
      have hmap := GotAt.mapped P.got hl i hi
      refine (hkeep hown (hk1 _ hmap) (fun h ↦ hgot l hl' i hi (scr (below_scratch P hrsp1 h)))
        (fun h ↦ hgot l hl' i hi (fa_range_scratchRet P (by decide) h))).trans ((hso1 _ fun h ↦
          hgot l hl' i hi (fa_range_scratchRet P (o := 0) (n := muFrame) (by decide)
            (by rw [fa_zero]; exact h))).trans (GotAt.byte P.got hl hi))
  · exact .done _ (hstop _ hst)

end

end ProverX64V3Clmul.KeccakGkr.Layer.MuAt

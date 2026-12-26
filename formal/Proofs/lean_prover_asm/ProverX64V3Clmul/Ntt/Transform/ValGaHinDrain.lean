module

public import ProverX64V3Clmul.Ntt.Transform.ValGaHin
public import ProverX64V3Clmul.Ntt.Transform.ValGaJobDrain

/-!
# A gathered pass's dispatch: its head and its segment

`Call.ga_hin`: the kit's facts (`KitIn`) at a gathered pass's head (`c602`), from the pool's contract for race-free jobs
(`DrainSpecRaceFree`) by `ga_drain`, and the closure's contract. `Call.seg_ga`: the segment, with its end (`Call.ga_hout`).
The pool's contract is only here, so that the definitions and the job's lemmas in `ValGaHin` do not depend on its form.
-/

namespace ProverX64V3Clmul.Ntt.Transform

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Model.Ntt LeanVM.Parameters
open ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverX64V3Clmul.DispKit
open ProverAsm.Contract.Commit.TransformJobs

@[expose] public section

section
variable [Host] {c : Call}

/-- **A gathered pass's dispatch's head**: the kit's facts (`KitIn`) at `c602`, from the fact there, under the
pass's closure's contract (`GatheredRunSpec`, `Sd` bytes of stack for the claims), the pool's for race-free jobs
(`DrainSpecRaceFree`), the futex wake's (`FutexWakeSpec`, `Sw` bytes), the entry's facts (`Call.GaOk`) and the
stacks within `transform`'s below its
frame. -/
theorem Call.ga_hin {k Sd Sw : Nat} (h : Pre c) (hG : c.GaOk) (hd : DrainSpecRaceFree c.rt Sd c.cell c.sc.off)
    (hs : GatheredRunSpec c.rt Sd c.cell c.sc.tbs c.sc.off) (hw : FutexWakeSpec Sw)
    (hSd : Sd + drainFrame + 8 + fsz ≤ c.S) (hSw : Sw + 8 + fsz ≤ c.S)
    (g : Nat → BitVec 64) (st : MachineState)
    (hA : At2 k c.m0 fsz c.Out (c.heap 602) c602 (fact c c.pm 602) g st) :
    KitIn gaK k c.Out c.gaBf (c.gaVal g) (c.gaPreD Sd g) (c.gaPreI Sd g) g (g 8) c.rt c.tpX (c.GaHd g) st.data := by
  obtain ⟨⟨-, hb⟩, -, h17, h8, hmem⟩ := hA.p
  have hG : c.GPh (g 80).toNat st.data := by
    simpa only [Call.memAt, show (602 : Nat) = 461 ∨ (602 : Nat) = 602 from .inr rfl, or_true, ↓reduceIte] using hmem
  obtain ⟨⟨pool, f, z, hT, σc, lines, hdn, hJH, hit, hwf, hro⟩, hmsg⟩ := hG
  have ha := hb.seg.2.1 rfl
  obtain ⟨i81, stream, hm, h84, htag, -, -, -, -, -, hws, h131, hal⟩ := ha
  have hS : fsz + 8 ≤ c.S := by unfold drainFrame at hSd; omega
  have hD := hdn.choose_spec.1
  obtain ⟨w0, hw0, hlt⟩ := hD.2.2.1.1.2.2.1
  have hI : HeadInv gaK (c.kctx w0) σc lines st.data := h.headInv hS rfl gaK_vt hdn hit hro hw0 hlt
  have hkS : (c.kctx w0).S = c.S - fsz := rfl
  have hok := h.gpOk hm
  have hn0 := h.num_pos
  have hnw := h.win_noWrap
  have hN : gaN (c.gaGp g) ≤ 2 ^ 64 := by
    unfold NoWrap at hnw; show 8 * (c.a.windowRows * c.a.numNtts) ≤ _; omega
  have hsg : (c.gaSrc g).staged = true → 8 ∣ (c.gaGp g).numNtts ∧ 3 ≤ (c.gaGp g).logStep := fun hs' ↦
    let h' := Call.ga_staged hm hs'
    ⟨Nat.dvd_of_mod_eq_zero h'.2, h'.1⟩
  have hstep := h.ga_step (L := (g 80).toNat) (g := (g 83).toNat)
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    -, -, -, -, -, hIDP, hTI, hDt, hCxa, -⟩ := h.pre
  -- worker `0`'s `SCRATCH` cell: one of the scratches' regions, none of a safe byte's or the claims' stack's
  have hsc : ∀ p, ScratchCellByte (c.sc.tbs 0) c.sc.off p → InRegions (c.sc.regions c.T) p := fun p hc ↦
    ⟨_, List.mem_flatMap.mpr ⟨0, List.mem_range.mpr h.T_pos, List.mem_cons_self⟩, hc⟩
  have hcell := h.cell_off hS (K := gaK) rfl hdn w0
  -- `SCRATCH`'s `tls_index`: read-only, safe, apart from the GOT slots and off the window's words
  have tlsRo : ∀ q, InRange (addrOf scratchTlsIndexLabel) 16 q →
      c.ArgSafe q ∧ GotApart q 1 ∧ ¬ InRange c.a.w (8 * (c.a.windowRows * c.a.numNtts)) q := fun q hq ↦
    let hro' := h.argSafe_ro ⟨_, List.mem_append_right _ (List.mem_singleton_self _), hq⟩
    ⟨hro'.1, (h.jobByte (.inr (.inr (by rw [tlsIndex_eq]; exact hq)))).2, hro'.2⟩
  -- the output's bytes: safe, off the call's stack and the shared bytes, or worker `0`'s cell
  have hbf : ∀ q, c.gaBf q → ¬ gaK.Stk (c.kctx w0) q ∧ ¬ (c.kctx w0).X.Shared lines st.data.dmem q :=
    fun q hq ↦ hq.elim (fun hw ↦ let hsf := h.argSafe (.inl hw)
      ⟨hsf.notStk hS rfl w0, hsf.notShared hdn w0⟩) fun hc ↦ hcell 0 h.T_pos q hc
  have hBfA : ∀ q, c.gaBf q → c.ArgSafe q → ¬ InRange c.a.w (8 * (c.a.windowRows * c.a.numNtts)) q → False :=
    fun _ hq hsf hnw' ↦ hq.elim hnw' fun hc ↦ hsf.scr (hsc _ hc)
  have hwcell : ∀ p, InRange c.a.w (gaN (c.gaGp g)) p → ¬ ScratchCellByte (c.sc.tbs 0) c.sc.off p :=
    fun p hp hc ↦ (h.argSafe (.inl hp)).scr (hsc p hc)
  -- `WORKER_ID`'s cell off the window
  have hwc : ∀ i < 8, ¬ InRange c.a.w (gaN (c.gaGp g)) (c.cell + BitVec.ofNat 64 i) := fun i hi hq ↦
    (h.argSafe (.inl hq)).reads (.inr (.inr (.inr (.inl (ProverAsm.Commit.X64.inRange_add _ hi)))))
  -- the read-only regions as at the entry: the table, the window's header and the tables
  obtain ⟨ev, tb, hok', hntt, htabs, hwinA⟩ := Call.TabAt.parts h hmsg.2 hdn.choose_spec.2.2.2
  have hstr : (g 131).toNat % 256 = if stream then 1 else 0 := h131
  have hfr : ∀ q, InRange c.tpB 632 q → st.data.dmem.get? q = st.data.dmem.get? q := fun _ _ ↦ rfl
  -- the job's invariant at the head
  have tlsSt : TlsIndexAt st.data.dmem (addrOf scratchTlsIndexLabel) := by
    have hro' : ∀ i < 16, st.data.dmem.get? (addrOf scratchTlsIndexLabel + BitVec.ofNat 64 i) =
        c.m0.dmem.get? (addrOf scratchTlsIndexLabel + BitVec.ofNat 64 i) := fun i hi ↦
      hro _ ⟨_, List.mem_append_right _ (List.mem_singleton_self _), ProverAsm.Commit.X64.inRange_add _ hi⟩
    refine ⟨fun i hi ↦ by rw [hro' i hi]; exact hTI.1 i hi, hTI.2.1,
      ProverAsm.Runtime.WordAt.of_agree hTI.2.2 fun i hi ↦ ?_⟩
    have := hro' (8 + i) (by omega)
    rwa [BitVec.ofNat_add, ← BitVec.add_assoc] at this
  have hInv0 : c.gaInv g stream ev tb st.data.dmem := by
    refine ⟨c.ga_env hA h17 (hb.seg.2.1 rfl) hstr hws hwinA hfr, hntt, hG.tablesAt hmsg.2 htabs, tlsSt, ?_⟩
    show match c.gaSrc g with | .lanes m len _ => KsAt st.data.dmem m c.a.msg.toArray.toList ∧
          c.a.msg.toArray.size = len | _ => True
    unfold Call.gaSrc Call.gsrc
    split_ifs
    · exact ⟨by simpa using hmsg.1, by simp⟩
    · trivial
    · trivial
  -- a frame byte of the job's
  have frameB : ∀ {o n : Nat}, 88 ≤ o → o + n ≤ 624 → ∀ q, InRange (c.tpB + BitVec.ofNat 64 o) n q →
      ∃ o', 88 ≤ o' ∧ o' < 624 ∧ q = c.tpB + BitVec.ofNat 64 o' := fun h1 h2 q hq ↦ by
    obtain ⟨o', h3, h4, rfl⟩ := h.frameByte (by omega) hq
    exact ⟨o', by omega, by omega, rfl⟩
  have eE : c.gaEnv = c.tpB + BitVec.ofNat 64 216 := kbase_off (fun _ ↦ c.tpB) 216
  -- the job's bytes: the frame's, or safe bytes off the window's words
  have hR3 : ∀ p, InRegions (c.gaRs g ev tb) p →
      (∃ o', 88 ≤ o' ∧ o' < 624 ∧ p = c.tpB + BitVec.ofNat 64 o') ∨
        (c.ArgSafe p ∧ GotApart p 1 ∧ (¬ InRange c.a.w (8 * (c.a.windowRows * c.a.numNtts)) p ∨ c.gaBf p)) := by
    rintro p ⟨r, hr, hin⟩
    simp only [tlsIndexRegions, List.map_cons, List.map_nil, List.mem_append, List.mem_cons, List.not_mem_nil,
      or_false] at hr
    rcases hr with ((((rfl | rfl | rfl | rfl | rfl) | hr) | hr) | rfl) | hr
    · exact .inl (frameB (o := 216) (n := 32) (by omega) (by omega) p (eE ▸ hin))
    · exact .inl (frameB (o := 328) (n := 193) (by omega) (by omega) p hin)
    · obtain ⟨s1, s2, s3, -⟩ := hok'.safe p ⟨_, List.mem_cons_self, hin⟩
      exact .inr ⟨s1, s2, .inl s3⟩
    · exact .inl (frameB (o := 88) (n := 8) (by omega) (by omega) p hin)
    · exact .inr ⟨h.argSafe (.inl hin), h.win_got hin, .inr (.inl hin)⟩
    · obtain ⟨s1, s2, s3, -⟩ := hok'.safe p ⟨r, List.mem_cons_of_mem _ (List.mem_append_left _ hr), hin⟩
      exact .inr ⟨s1, s2, .inl s3⟩
    · obtain ⟨s1, s2, s3, -⟩ := hG.tables hok' hr hin
      exact .inr ⟨s1, s2, .inl s3⟩
    · obtain ⟨s1, s2, s3⟩ := tlsRo p hin
      exact .inr ⟨s1, s2, .inl s3⟩
    · revert hr
      unfold Call.gaSrc Call.gsrc gaMsgR
      split_ifs <;> simp only [List.mem_singleton, List.not_mem_nil, IsEmpty.forall_iff]
      rintro rfl
      exact .inr ⟨h.argSafe (.inr hin), h.msg_got hin, .inl fun hw' ↦ h.msg_win hin hw'⟩
  -- the job's invariant in any memory that keeps the head's bytes off the call's stack and the shared bytes, and
  -- the frame's bytes the dispatch does not write
  have hInv : ∀ d : DataMem, (∀ q, (¬ gaK.Stk (c.kctx w0) q ∧ ¬ (c.kctx w0).X.Shared lines st.data.dmem q) ∨
      (InRange (c.kctx w0).base gaK.fsz q ∧ ¬ DispW gaK (c.kctx w0) st.data q) →
      d.get? q = st.data.dmem.get? q) → Kept st.data.dmem d → c.gaInv g stream ev tb d := by
    intro d hag hk
    refine GaInv.congr hInv0 (fun p hp ↦ hag p ?_) fun _ _ hm ↦ hk _ hm
    have hp' : InRegions (c.gaRs g ev tb) p := by
      obtain ⟨r, hr, hin⟩ := hp
      refine ⟨r, ?_, hin⟩
      simp only [gaInvR, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr ⊢
      rcases hr with ((((h1 | h1 | h1 | h1) | h1) | h1) | h1) | h1
      · exact .inl (.inl (.inl (.inl (.inl h1))))
      · exact .inl (.inl (.inl (.inl (.inr (.inl h1)))))
      · exact .inl (.inl (.inl (.inl (.inr (.inr (.inl h1))))))
      · exact .inl (.inl (.inl (.inl (.inr (.inr (.inr (.inl h1)))))))
      · exact .inl (.inl (.inl (.inr h1)))
      · exact .inl (.inl (.inr h1))
      · exact .inl (.inr h1)
      · exact .inr h1
    rcases hR3 p hp' with ⟨o', h1, h2, rfl⟩ | ⟨hsf, -, -⟩
    · exact .inr ⟨(ga_notDispW hI h1 (by omega)).2, (ga_notDispW hI h1 (by omega)).1⟩
    · exact .inl ⟨hsf.notStk hS rfl w0, hsf.notShared hdn w0⟩
  -- the job's bytes for `drain` and the trampoline
  have hJ : ∀ p, InRegions (c.gaRs g ev tb) p →
      (¬ gaK.Stk (c.kctx w0) p ∧ OffRt σc (c.kctx w0).X.T (c.kctx w0).X.tbs (c.kctx w0).X.off lines p) ∨
      ∃ o, 16 ≤ o ∧ o < gaK.fsz ∧ p = (c.kctx w0).base + BitVec.ofNat 64 o := fun p hp ↦ by
    rcases hR3 p hp with ⟨o', h1, h2, rfl⟩ | ⟨hsf, hg, -⟩
    · exact .inr ⟨o' + 8, by omega, by show o' + 8 < 640; omega, (kbase_off (fun _ ↦ c.tpB) o').symm⟩
    · exact .inl ⟨hsf.notStk hS rfl w0, hsf.offRt hg hdn⟩
  -- the job's invariant's regions apart from the window's words
  have hap : ∀ ev' tb', c.TabOk ev' tb' → ∀ p, InRegions (gaInvR (c.gaGp g) (c.gaSrc g) c.gaEnv
      (c.tpB + BitVec.ofNat 64 328) c.a.win (reg c.m0 .rsi) (c.tpB + BitVec.ofNat 64 88) ev' tb') p →
      ¬ InRange c.a.w (gaN (c.gaGp g)) p := by
    intro ev' tb' hok'' p ⟨r, hr, hin⟩ hw'
    have frameNo : ∀ {o n : Nat}, 88 ≤ o → o + n ≤ 624 → InRange (c.tpB + BitVec.ofNat 64 o) n p → False :=
      fun h1 h2 hq ↦ by
        obtain ⟨o', -, h4, rfl⟩ := frameB h1 h2 p hq
        exact (h.win_apart hw').1 (h.frame_scratch (ProverAsm.Commit.X64.inRange_add _ h4))
    simp only [gaInvR, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with ((((rfl | rfl | rfl | rfl) | hr) | hr) | hr) | hr
    · exact frameNo (o := 216) (n := 32) (by omega) (by omega) (eE ▸ hin)
    · exact frameNo (o := 328) (n := 193) (by omega) (by omega) hin
    · exact (hok''.safe p ⟨_, List.mem_cons_self, hin⟩).2.2.1 hw'
    · exact frameNo (o := 88) (n := 8) (by omega) (by omega) hin
    · exact (hok''.safe p ⟨r, List.mem_cons_of_mem _ (List.mem_append_left _ hr), hin⟩).2.2.1 hw'
    · exact (hG.tables hok'' hr hin).2.2.1 hw'
    · simp only [tlsIndexRegions, List.map_cons, List.map_nil, List.mem_singleton] at hr
      subst hr
      exact (tlsRo p hin).2.2 hw'
    · revert hr
      unfold Call.gaSrc Call.gsrc gaMsgR
      split_ifs <;> simp only [List.mem_singleton, List.not_mem_nil, IsEmpty.forall_iff]
      rintro rfl
      exact h.msg_win hin hw'
  -- the job's invariant's regions off worker `0`'s `SCRATCH` cell
  have hicell : ∀ ev' tb', c.TabOk ev' tb' → ∀ p, InRegions (gaInvR (c.gaGp g) (c.gaSrc g) c.gaEnv
      (c.tpB + BitVec.ofNat 64 328) c.a.win (reg c.m0 .rsi) (c.tpB + BitVec.ofNat 64 88) ev' tb') p →
      ¬ ScratchCellByte (c.sc.tbs 0) c.sc.off p := by
    intro ev' tb' hok'' p ⟨r, hr, hin⟩ hc
    have frameNo : ∀ {o n : Nat}, o + n ≤ 632 → InRange (c.tpB + BitVec.ofNat 64 o) n p → False :=
      fun h1 hq ↦ hIDP.2.1 p (hsc p hc) (h.frame_sr h1 hq)
    simp only [gaInvR, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with ((((rfl | rfl | rfl | rfl) | hr) | hr) | hr) | hr
    · exact frameNo (o := 216) (n := 32) (by omega) (eE ▸ hin)
    · exact frameNo (o := 328) (n := 193) (by omega) hin
    · exact (hok''.safe p ⟨_, List.mem_cons_self, hin⟩).1.scr (hsc p hc)
    · exact frameNo (o := 88) (n := 8) (by omega) hin
    · exact (hok''.safe p ⟨r, List.mem_cons_of_mem _ (List.mem_append_left _ hr), hin⟩).1.scr (hsc p hc)
    · exact (hG.tables hok'' hr hin).1.scr (hsc p hc)
    · simp only [tlsIndexRegions, List.map_cons, List.map_nil, List.mem_singleton] at hr
      subst hr
      exact (tlsRo p hin).1.scr (hsc p hc)
    · revert hr
      unfold Call.gaSrc Call.gsrc gaMsgR
      split_ifs <;> simp only [List.mem_singleton, List.not_mem_nil, IsEmpty.forall_iff]
      rintro rfl
      exact (h.argSafe (.inr hin)).scr (hsc p hc)
  -- what the closure needs of the pass (`GRunOk`)
  have hrun : ∀ (stream' : Bool) ev' tb', c.TabOk ev' tb' → (stream' = true → 8 ∣ c.a.numNtts) →
      GRunOk (c.gaGp g) (c.gaSrc g) stream' (winRegion c.a.w (c.gaGp g).numNtts (c.gaGp g).held)
        (gaInvR (c.gaGp g) (c.gaSrc g) c.gaEnv (c.tpB + BitVec.ofNat 64 328) c.a.win (reg c.m0 .rsi)
          (c.tpB + BitVec.ofNat 64 88) ev' tb') :=
    fun _ ev' tb' hok2 h8 ↦ h.ga_run hG hok2 h8 (hap ev' tb' hok2)
  -- the pass's numbers
  have hn : (c.gaN' g) ≤ (g 84).toNat := by rw [h84]; exact Nat.div_le_self _ _
  have hnLt : c.gaN' g < 2 ^ 64 := Nat.lt_of_le_of_lt hn (g 84).isLt
  have hSd' : Sd + drainFrame + 8 ≤ (c.kctx w0).S := by rw [hkS]; omega
  have hSi : Sd + 8 ≤ (c.kctx w0).S := by rw [hkS]; unfold drainFrame at hSd; omega
  have hu := ga_upTo (src := (c.gaSrc g).model c.a.msg.toArray) (batch := gaBatch (c.gaSrc g)) hok hN hwcell
  obtain ⟨hcf, -, -⟩ := ga_race (src := (c.gaSrc g).model c.a.msg.toArray) (batch := gaBatch (c.gaSrc g)) hok hN hwc
  refine ⟨c.kctx w0, σc, lines, c.gaN' g, Sd, Sd, Sw, ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
    by unfold kbase; rw [h17]; rfl, hI, hb.b0.df, ?_, ?_, hnLt, hSd', by rw [hkS]; omega, hw, hbf, ?_,
    fun st' hA' ↦ ⟨stream, ev, tb, hok', hal,
      drainIn_of_head hI hA' hSd' (fun d hag hk ↦ ⟨hInv d hag hk, fun _ _ _ ↦ trivial⟩) hJ hcell hbf⟩,
    c.kit_cov h hS rfl (by decide) hdn hI hbf hBfA h17, c.kit_keep h hS rfl (by decide) hdn hI hbf hBfA h8⟩,
    ⟨hSi, ?_, fun st' hA' ↦ ⟨stream, ev, tb, hok', hal, trampIn_of_head hI hA' hSi
      (fun d hag hk ↦ ⟨hInv d hag hk, fun _ _ ↦ trivial⟩) hJ hcell hbf⟩, fun hn0' ↦ ?_⟩,
    h, by rw [hkS]; have := h.stack; omega, hdn, hJH, ⟨pool, f, z, hT, hwf⟩, hro, hmsg⟩
  · -- `IN_TASK`'s address: the frame's word at the kit's `16`, ghost `81`
    have hb0 : (gaK.headEnv (c.kctx w0) st.data).base 0 = (c.kctx w0).base := rfl
    have e16 : (c.kctx w0).base + BitVec.ofNat 64 16 = g 17 + BitVec.ofNat 64 8 := by
      rw [h17]; exact kbase_off (fun _ ↦ c.tpB) 8
    have h81 : WordAt st.data.dmem (g 17 + BitVec.ofNat 64 8) 8 (g 81).toNat :=
      ProverX64V3Clmul.Trace.wordAt_of_bytesAt fun i hi ↦ by
        simp only [List.length_map, List.length_range] at hi
        rw [List.getElem_map, List.getElem_range, add_add_ofNat]
        exact hA.m.known (⟨0, 8, 8, .var 81⟩ : Write) (by decide) i hi
    show (gaK.headEnv (c.kctx w0) st.data).load 0 16 8 = c.itA
    rw [ProverX64V3Clmul.Trace.eval_load (by rw [hb0, e16]; exact h81), ProverX64V3Clmul.Trace.ofNat_toNat', i81]
  · -- the count: R14 shifted by the batch's
    have hr13 : (gaK.headEnv (c.kctx w0) st.data).regs .r13 = 0#64 := hA.m.regs .r13 _ rfl
    have hr14 : (gaK.headEnv (c.kctx w0) st.data).regs .r14 = g 84 := hA.m.regs .r14 _ rfl
    have hrbx : (gaK.headEnv (c.kctx w0) st.data).regs .rbx = g 85 := hA.m.regs .rbx _ rfl
    have hbb : ((gaK.headEnv (c.kctx w0) st.data).regs .rbx).toNat % 256 =
        if (c.gaSrc g).staged then 1 else 0 := by
      rw [hrbx]
      split
      · next hs' => simp only [hs', ↓reduceIte] at htag; exact htag.1
      · next hs' => simp only [hs', Bool.false_eq_true, ↓reduceIte] at htag; exact htag.1
    have e := gaN_eval hr13 hbb (by split <;> omega)
    apply BitVec.eq_of_toNat_eq
    rw [e, hr14, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnLt, h84]
    show _ = (c.gaGp g).step / (if (c.gaSrc g).staged then 8 else 1)
    split <;> rfl
  · -- `drain`'s contract
    intro m ⟨hpre, stream', ev', tb', hok2, hal', hin⟩
    have hkl := ga_keepsLive (T := c.T) (env := c.gaEnv) (pass := c.tpB + BitVec.ofNat 64 328) (win := c.a.win)
      (ntt := reg c.m0 .rsi) (basep := c.tpB + BitVec.ofNat 64 88) (ev := ev') (tb := tb') (msg := c.a.msg.toArray)
      hs hok hn0 hsg hstep (fun h ↦ (hal' h).1) hN hDt hCxa (hrun stream' ev' tb' hok2 fun h ↦ (hal' h).2)
    refine (ga_drain (w0 := (c.kctx w0).X.w0) (σ := σc) (lines := lines) hd hs hok hn0 hsg hstep (fun h ↦ (hal' h).1) hN
      hDt hCxa (hrun stream' ev' tb' hok2 fun h ↦ (hal' h).2) (hap ev' tb' hok2) hwc hwcell
      (hicell ev' tb' hok2) h.cellsGot m ⟨hpre, hin⟩).mono fun _ hpo ↦ hpo.imp_left
      fun ⟨h1, h2, hq⟩ ↦ ⟨h1, h2, dispPost_mono (fun _ _ _ _ hv ↦ jobVal_keep hkl hv) hq⟩
  · -- the trampoline's contract
    intro m ⟨h1, h2, h3, h4, h5, h6, h7, h8', h9, stream', ev', tb', hok2, hal', hin⟩
    have hkl := ga_keepsLive (T := c.T) (env := c.gaEnv) (pass := c.tpB + BitVec.ofNat 64 328) (win := c.a.win)
      (ntt := reg c.m0 .rsi) (basep := c.tpB + BitVec.ofNat 64 88) (ev := ev') (tb := tb') (msg := c.a.msg.toArray)
      (stream := stream') hs hok hn0 hsg hstep (fun h ↦ (hal' h).1) hN hDt hCxa
      (hrun stream' ev' tb' hok2 fun h ↦ (hal' h).2)
    exact kit_tramp (Keep := True) (Free := fun _ ↦ False) (w0 := w0) hkl hu hcf.1 hnLt
      (fun q hq ↦ ⟨fun _ hw' ↦ hq (.inl hw'.1), fun _ h ↦ h, fun h ↦ hq (.inr h)⟩) h.cellsGot m
      ⟨h1, h2, h3, h4, h5, h6, h7, h8', h9, hin⟩
  · -- no task: no claim
    refine ⟨⟨[], st.data.dmem, by rw [hn0']; exact Nat.le_refl 0, fun _ _ ↦ rfl, fun _ _ _ _ ↦ rfl⟩,
      ProverAsm.Runtime.jobHeap_nil, fun _ b hb' hnew ↦ ?_⟩
    rcases hnew with hnew | hl
    · exact absurd hb' hnew
    · exact .inr hl

/-- **A gathered pass's segment** (`c602` to `c457`), from its head (`Call.ga_hin`) and its end (`Call.ga_hout`). -/
theorem Call.seg_ga {k Sd Sw : Nat} (hk : Placed code k) (h : Pre c) (hG : c.GaOk)
    (hd : DrainSpecRaceFree c.rt Sd c.cell c.sc.off)
    (hs : GatheredRunSpec c.rt Sd c.cell c.sc.tbs c.sc.off) (hw : FutexWakeSpec Sw)
    (hSd : Sd + drainFrame + 8 + fsz ≤ c.S) (hSw : Sw + 8 + fsz ≤ c.S) :
    SegSpecSame k c.m0 c.Out c.heap (fact c c.pm) AtStop c602 c457 :=
  ga_seg gaD gaI hk (fun g st hA ↦ c.ga_hin h hG hd hs hw hSd hSw g st hA)
    (fun g d hf ↦ by
      obtain ⟨-, -, -, -, htag, -⟩ := hf.1.2.seg.2.1 rfl
      split at htag
      · exact .inl htag
      · exact .inr htag)
    (fun g st d hA hK ↦ c.ga_hout g st d hA hK) (fun _ _ h ↦ h) fun _ h ↦ h

end

end

end ProverX64V3Clmul.Ntt.Transform

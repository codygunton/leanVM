module

public import ProverX64V3Clmul.Execute.SegRun.Top.LaunchFence
public import ProverAsm.Model.Segments.WalkRowsNever
public import ProverX64V3Clmul.Execute.SegRun.Top.Serial.Mark
public import ProverX64V3Clmul.Execute.SegRun.Top.Serial.WalksN
import all ProverX64V3Clmul.Execute.SegRun.Top.Serial.WalksN
public import ProverAsm.Model.Segments.SegEmits
/-!
# `segments::run`'s serial part (x86-64): the return of the second walk

`w2_next`: `walk::<Mem>` to `Stop::At(pc, mark, 1)` returned (directive 98). An error and the
program's end go to the epilogue (`Ret`); at iteration 1 the code goes on at 126 (`Iter1`), where it
copies the cursors. Neither the path without streams (306) nor the frame test before it (44) is
reached: the mark's stream is one of the run's.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Serial

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier (Region)
open ProverAsm.Model.Execute (WalkState walkEmits interpMark Stream)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Segments (Walk Loops LoopsRows execInterp execDriver segMachine prep walk_walk
  walk_rows_emits)
open ProverX64V3Clmul.Hints (GPowHdr)
open ProverX64V3Clmul.Execute.WalkMem
open ProverX64V3Clmul.Execute.ExecOnce
open ProverX64V3Clmul.Execute.SegmentsRun (code)

@[expose] public section

/-- **At iteration 1** (directive 126, `w2n`): the walk from `s` stopped at the mark's state `y`,
the walk from there at `t`, once the mark's stream popped an entry. -/
def Iter1 [Host] (c : Ctx) (it : BitVec 64) (s : WalkState GPow)
    (es' : List ProverAsm.Model.Trace.Emit) (st : MachineState) : Prop :=
  ∃ (y t : WalkState GPow) (mk : Nat) (e : BitVec 64 × Nat) (sm : Stream) (g : Nat → BitVec 64),
    Walk (execInterp c.plan) .first s (.ok (true, y)) ∧
    interpMark c.plan y.2.1.pc = some mk ∧ y.2.1.streams[mk]? = some sm ∧
    t.2.1.entries = y.2.1.entries ∧ sm.entries.isSome = (e.1 != 0) ∧
    (∀ a, sm.entries = some a → a.size = e.2) ∧ MkG y mk e g ∧
    Walk (execInterp c.plan) (.at y.2.1.pc mk 1) y (.ok (true, t)) ∧
    (g 61).toNat / 2 ^ 32 = t.2.1.fp ∧ (g 62).toNat % 2 ^ 32 = t.2.1.nextFree ∧
    (g 64).toNat = t.2.1.streams.size ∧ 0 < t.2.1.streams.size ∧
    ∃ σ bl tb, At2 c.k c.m0 frameSize (Out c) NoH w2n (fun g m ↦ BaseG c it g ∧ m.df = false ∧
      Sofar c σ bl tb m.dmem ∧ PoolAt c σ tb bl m.dmem ∧
      SegRunPre c.K c.E c.rt c.S σ c.plan c.prog c.threads t
        (c.es0 ++ es' ++ walkEmits c.plan c.prog .first s.2.2 s.1 s.2.1 ++
          walkEmits c.plan c.prog (.at y.2.1.pc mk 1) y.2.2 y.1 y.2.1) bl tb (c.virt m.dmem)) g st c.rel

end

public section

/-- The test of a count that is not `0`. -/
theorem nz_eval [Host] {E : Env} {j : Nat}
    (h : (SBool.not (.cmp .eq .W64 (.bin .and .W64 (.var j) (.var j)) (.lit 0))).eval E = false) :
    E.vars j = 0#64 := by
  simpa only [SBool.eval, Sym.eval, BinOp.apply, CmpOp.apply, low_W64, ext_W64, BitVec.and_self,
    Bool.not_eq_false', beq_iff_eq] using h

variable [Host] {c : Ctx} {it : BitVec 64} {σ : RtState} {bl : List Region} {tb : Option GPowHdr}
  {st : MachineState} {s y : WalkState GPow} {es' : List ProverAsm.Model.Trace.Emit}

/-- **From the second walk's return** (directive 98) to the epilogue, or to iteration 1. -/
theorem w2_next [LanesPin] (hp : PlacedBut 2006 code c.k) (hpre0 : Leave.EntryPre c) (hL : Layout c) (hcont : Cont c s) (hE : ContE c s es')
    (hcl : s.1.Clean) (hwk1 : Walk (execInterp c.plan) .first s (.ok (true, y)))
    (hit : it = c.σ0.tls 0 + addrOf inTaskDtpoffLabel)
    (hR : SecondRet c it y
      (c.es0 ++ es' ++ walkEmits c.plan c.prog .first s.2.2 s.1 s.2.1) σ bl tb st) :
    Eventually (step1 Host.exe) (fun st' ↦ (AtRetPin c st' ∧ PassEnds c s) ∨
      Iter1 c it s es' st') st := by
  obtain ⟨mk, e, sm, g, d, hmk, hsm, -, hpr, hsz, hMk, hA⟩ := hR
  obtain ⟨hg, m1, σ', nb, tb', -, hW, hPm⟩ := hA.p
  have hso : Sofar c σ' nb tb' st.data.dmem := hW.back.after
  have hb : Base c 98 σ' nb tb' st := base_of_at2 hA (C := w2) rfl hL hW.df hso
  have hs := sc_headSlots hA (C := w2) rfl hg
  have hP : PoolAt c σ' tb' nb st.data.dmem := hW.pool hPm (by have := hs.inTask; rwa [hit] at this)
  have h0 : (w2.envAt c.k g st.data).base 0 = c.R - 8#64 := (sc_at hA (C := w2) rfl).2
  have hwR : w2.regions g = baseRegions c := by
    have h : w2.regions g = _ := hg.regions _ _ _ [] _ _ _ _ _ _ _ _
    exact h.trans (List.append_nil _)
  obtain ⟨h59, h60, h60'⟩ := ret_words (a := 59) (b := 60) hA h0
    (List.mem_append_right _ (by simp)) (List.mem_append_right _ (by simp))
  have htag := ret_tag hW h59
  have hres := hW.res
  have hwk : Walk (execInterp c.plan) (.at y.2.1.pc mk 1) y
      ((ProverAsm.Model.Execute.walk c.plan (.at y.2.1.pc mk 1)
        y.2.2 y.1 y.2.1).map fun y ↦ (y.1, y.2.1, y.2.2.1, y.2.2.2)) :=
    walk_walk c.plan (.at y.2.1.pc mk 1) _ y.2.2 y.1 y.2.1 le_rfl
  have hD : (execDriver (T := GPow) c.plan).mark ((execDriver (T := GPow) c.plan).pc y) = some mk := hmk
  -- the mark's stream is one of the run's
  have hpos : ∀ {t : WalkState GPow} {es : List ProverAsm.Model.Trace.Emit},
      SegRunPre c.K c.E c.rt c.S σ' c.plan c.prog c.threads t es nb tb' (c.virt st.data.dmem) →
      0 < t.2.1.streams.size := fun h ↦ by
    obtain ⟨l, hl, hlm⟩ := Option.bind_eq_some_iff.mp hmk
    exact Nat.lt_of_lt_of_le (Nat.lt_of_le_of_lt (Nat.zero_le _)
      ((h.planWF.streams _ l hl).2 mk hlm)) h.streamsLen
  obtain ⟨e0, esp, ecx, eax⟩ := w2_err
  obtain ⟨d0, dsp⟩ := w2_done
  obtain ⟨gw, gsp, ged, gcv⟩ := w2_go
  cases hw : ProverAsm.Model.Execute.walk c.plan (.at y.2.1.pc mk 1) y.2.2 y.1 y.2.1 with
  | error err =>
    rw [hw] at hwk htag
    have hwk' : Walk (execInterp c.plan) (.at y.2.1.pc mk 1) y (.error err) := hwk
    have hprep : prep (execDriver c.plan) c.threads y (.exit (.err err)) :=
      (prep_eq (execDriver c.plan) c.threads hD _).mpr (walkThen_err hwk')
    refine At2.walkB hp hA wW2x ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩
      ⟨fun st1 ⟨hm1, _, hpc⟩ ↦ ?_, fun _ ⟨_, hc, _⟩ ↦ absurd (tag_eq hc.2.1) htag,
        fun _ ⟨_, hc, _⟩ ↦ absurd (tag_eq hc.2.2.1) htag,
        fun _ ⟨_, hc, _⟩ ↦ absurd (tag_eq hc.2.2.2.1) htag,
        fun _ ⟨_, hc, _⟩ ↦ absurd (tag_eq hc.2.2.2.1) htag, trivial⟩
    obtain ⟨hd, hb1⟩ := quiet_leaf hA h0 hb hm1 e0 esp hpc
    exact (ret_err hp hL hg hW hw (hcont _ (Loops.err hwk1 (body_of_exit hprep))) hd hb1 (hd ▸ hP) (hd ▸ hs)
      h59 h60 (hm1.regs .rcx _ ecx) (hm1.regs .rax _ eax)).mono fun _ h ↦ .inl ⟨h, .second hwk1 hmk hwk' nofun⟩
  | ok r =>
    obtain ⟨b, t⟩ := r
    rw [hw] at hres hwk htag
    obtain ⟨-, hfl, hpre⟩ := hres
    have hwk' : Walk (execInterp c.plan) (.at y.2.1.pc mk 1) y (.ok (b, t)) := hwk
    have hfl' : (g 60).toNat % 256 = if b then 1 else 0 := h60'.trans hfl.2
    have h4 : (w2.envAt c.k g st.data).base 4 = c.ra :=
      Env.base_eq (n := 288) (by show (w2.regions g)[4]? = _; rw [hwR]; rfl)
    have h64 : (g 64).toNat = t.2.1.streams.size :=
      (run_ghost (j := 64) (o := 16) hA h4 (List.mem_append_right _ (by simp))).2.symm.trans
        (run_words hpre).2.2.2
    have hnz : (w2.envAt c.k g st.data).vars 64 ≠ 0#64 := fun h ↦ by
      have h' : g 64 = 0#64 := h
      have := hpos hpre
      rw [← h64, h'] at this
      exact absurd this (by decide)
    refine At2.walkB hp hA wW2x ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩
      ⟨fun _ ⟨_, hc, _⟩ ↦ absurd htag (tag_ne hc.1), fun st1 ⟨hm1, hc, hpc1⟩ ↦ ?_,
        fun st1 ⟨hm1, hc, hpc1⟩ ↦ ?_, fun _ ⟨_, hc, _⟩ ↦ absurd (nz_eval hc.2.1) hnz,
        fun _ ⟨_, hc, _⟩ ↦ absurd (nz_eval hc.2.1) hnz, trivial⟩
    · -- the program's end
      have hbf : b = false := by
        have := flag_iff (E := w2.envAt c.k g st.data) hfl' hc.1
        cases b
        · rfl
        · exact absurd (this.mp rfl) (by decide)
      subst hbf
      have hprep : prep (execDriver c.plan) c.threads y (.exit (.brk t)) :=
        (prep_eq (execDriver c.plan) c.threads hD _).mpr (walkThen_brk hwk')
      obtain ⟨hd, hb1⟩ := quiet_leaf hA h0 hb hm1 d0 dsp hpc1
      obtain ⟨rs, rfl, hE⟩ := hE
      obtain ⟨rs1, hrs1, he1⟩ := walk_rows_emits (prog := c.prog) hwk1 hcl
      obtain ⟨rs2, hrs2, he2⟩ := walk_rows_emits (prog := c.prog) hwk'
        (ProverAsm.Model.Segments.walk_clean hwk1 hcl)
      refine (done_exit hp hL hg hb1 (hd ▸ hP) (hd ▸ hs) (y := t) (rows := rs ++ (rs1 ++ rs2)) ?_
        (hcont _ (Loops.brk hwk1 (body_of_exit hprep)))
        (hE _ _ (LoopsRows.brk hwk1 hrs1 hprep (hrs2.never_of_halt hwk')))).mono
        fun _ h ↦ .inl ⟨h, .second hwk1 hmk hwk' nofun⟩
      rw [List.map_append, List.map_append, he1, he2, ← List.append_assoc, ← List.append_assoc, hd]
      exact hpre
    · -- iteration 1
      have hbt : b = true := by
        have := flag_iff (E := w2.envAt c.k g st.data) hfl' hc.2.1
        cases b
        · exact absurd (this.mpr rfl) (by decide)
        · rfl
      subst hbt
      have hB0 : (w2.regions g)[0]? = some (c.R - 8#64, 2456) := by rw [hwR]; rfl
      have hl := Prep.leaf_of hA hB0 hso hm1 gw limN_fr
      have h61 := (run_ghost (j := 61) (o := 272) hA h4 (List.mem_append_right _ (by simp))).2
      have h62 := (run_ghost (j := 62) (o := 280) hA h4 (List.mem_append_right _ (by simp))).2
      obtain ⟨w1, w2', w3, -⟩ := run_words hpre
      have hv := wordOf_halves st.data.dmem (c.ra + 272#64)
      rw [w1, w2'] at hv
      have hfp : (g 61).toNat / 2 ^ 32 = t.2.1.fp := by
        rw [← h61]
        have : wordOf st.data.dmem (c.ra + BitVec.ofNat 64 272) 8 =
            t.2.1.pc + 2 ^ 32 * t.2.1.fp := hv.1
        rw [this]
        omega
      have hnf : (g 62).toNat % 2 ^ 32 = t.2.1.nextFree := by
        rw [← h62, WalkMem.wordOf_eight_mod]
        exact w3
      obtain ⟨hA1, -⟩ := sc_next hL hg (B := w2n) rfl hA hm1 (σs := []) (lim := limN)
        (fun q hq ↦ absurd hq List.not_mem_nil) ged gcv hpc1
        (P' := fun g m ↦ BaseG c it g ∧ m.df = false ∧ Sofar c σ' nb tb' m.dmem ∧ PoolAt c σ' tb' nb m.dmem ∧
          SegRunPre c.K c.E c.rt c.S σ' c.plan c.prog c.threads t
            (c.es0 ++ es' ++ walkEmits c.plan c.prog .first s.2.2 s.1 s.2.1 ++
              walkEmits c.plan c.prog (.at y.2.1.pc mk 1) y.2.2 y.1 y.2.1) nb tb'
            (c.virt m.dmem))
        ⟨hg.of_gOf (fun q hq ↦ absurd hq List.not_mem_nil) fun _ ↦ rfl, hm1.df.trans hW.df,
          hl.sofar, hP.leaf hL hso hl (by decide),
          hpre.leaf (own := []) hpre0 hL (by simp) hso hl⟩
      exact .done _ (.inr ⟨y, t, mk, e, sm, _, hwk1, hmk, hsm,
        ProverAsm.Model.Segments.walk_entries c.plan (.at y.2.1.pc mk 1) y.2.2 y.1 y.2.1 hw,
        hpr, hsz, ⟨hMk.pc, hMk.fp, hMk.nextFree, hMk.mark, hMk.markLt, hMk.ents, hMk.len⟩, hwk', hfp, hnf, h64,
        hpos hpre, _, _, _, hA1⟩)

end

end ProverX64V3Clmul.Execute.SegRun.Top.Serial

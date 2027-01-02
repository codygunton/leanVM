module

public import ProverX64V3Clmul.Execute.SegRun.Top.LaunchFence
public import ProverX64V3Clmul.Execute.WalkMem.CellStore
public import ProverX64V3Clmul.Execute.SegRun.Top.Serial.NoReady
public import ProverX64V3Clmul.Execute.SegRun.Top.Serial.RetKit
import all ProverX64V3Clmul.Execute.SegRun.Top.Serial.WalksE

/-!
# `segments::run`'s serial part (x86-64): the return of the first walk

`w1_next`: `walk::<Mem>` to `Stop::First` returned (directive 56). An error and the program's end go
to the epilogue (`Ret`, by `err_exit` and `done_exit`); at a marked pc the code goes on at 66
(`Marked`). The bound panic is not reached: the mark's pc is one of the program's.

Open hypothesis: `s.1.Clean` at the loop's head (no cell past `used` is written), for the rows'
emits. Producers: `execute_once`'s fresh memory, `walk_clean` along the serial part and
`segMerge_clean` across a dispatch, carried like `CountsBy`.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Serial

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier (Region InRegions)
open ProverAsm.Model.Execute (WalkState walkEmits)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Segments (Walk Interp execInterp walk_walk walk_rows_emits Loops LoopsRows)
open ProverX64V3Clmul.Hints (GPowHdr)
open ProverX64V3Clmul.Execute.WalkMem
open ProverX64V3Clmul.Execute.ExecOnce
open ProverX64V3Clmul.Execute.SegmentsRun (code)

@[expose] public section

/-- **At a mark** (directive 66): the walk from `s` stopped at `y`, a marked pc, whose bound is
checked; the marks' table in RAX, the pc in RBX. -/
structure Marked [Host] (c : Ctx) (it : BitVec 64) (s y : WalkState GPow)
    (es' : List ProverAsm.Model.Trace.Emit) (bl : List Region) (σ : RtState)
    (tb : Option GPowHdr) (st : MachineState) : Prop where
  base : Base c 66 σ bl tb st
  slots : HeadSlots c it st.data.dmem
  pre : SegRunPre c.K c.E c.rt c.S σ c.plan c.prog c.threads y
    (c.es0 ++ es' ++ walkEmits c.plan c.prog .first s.2.2 s.1 s.2.1) bl tb (c.virt st.data.dmem)
  site : PoolAt c σ tb bl st.data.dmem
  walk : Walk (execInterp c.plan) .first s (.ok (true, y))
  pcLt : y.2.1.pc < c.plan.prog.size
  rax : (st.data.regs.get64 .rax).toNat = wordOf c.m0.dmem (c.pl + 8#64) 8
  rbx : st.data.regs.get64 .rbx = BitVec.ofNat 64 y.2.1.pc
  r13 : st.data.regs.get64 .r13 = c.ma
  r15 : st.data.regs.get64 .r15 = c.ra

end

public section

variable [Host] {c : Ctx} {it : BitVec 64} {g : Nat → BitVec 64} {σ : RtState}
  {bl : List Region} {tb : Option GPowHdr} {st : MachineState} {s : WalkState GPow}
  {es' : List ProverAsm.Model.Trace.Emit}

/-- **From the first walk's return** (directive 56) to the epilogue, or to 66 at a mark. -/
theorem w1_next [LanesPin] (hp : PlacedBut 2006 code c.k) (hL : Layout c) (hcont : Cont c s) (hE : ContE c s es')
    (hcl : s.1.Clean) (hit : it = c.σ0.tls 0 + addrOf inTaskDtpoffLabel)
    {lim : List (Nat × Nat × Nat)} {d : DataMem}
    (hA : At2 c.k c.m0 frameSize (Out c) NoH w1
      (AfterWalk c it s (c.es0 ++ es') .first σ bl [] tb lim d) g st c.rel) :
    Eventually (step1 Host.exe) (fun st' ↦ (AtRetPin c st' ∧ PassEnds c s) ∨
      ∃ y bl σ tb, Marked c it s y es' bl σ tb st') st := by
  obtain ⟨hg, m1, σ', nb, tb', -, hW, hPm⟩ := hA.p
  have hso : Sofar c σ' nb tb' st.data.dmem := hW.back.after
  have hb : Base c 56 σ' nb tb' st := base_of_at2 hA (C := w1) rfl hL hW.df hso
  have hs := sc_headSlots hA (C := w1) rfl hg
  have hP : PoolAt c σ' tb' nb st.data.dmem := hW.pool hPm (by have := hs.inTask; rwa [hit] at this)
  have h0 : (w1.envAt c.k g st.data).base 0 = c.R - 8#64 := (sc_at hA (C := w1) rfl).2
  have hwR : w1.regions g = baseRegions c := by
    have h : w1.regions g = _ := hg.regions _ _ _ [] [] [] [] [] 98 [] [] []
    exact h.trans (List.append_nil _)
  obtain ⟨h45, h46, h46'⟩ := ret_words (a := 45) (b := 46) hA h0
    (List.mem_append_right _ (by simp)) (List.mem_append_right _ (by simp))
  have htag := ret_tag hW h45
  have hres := hW.res
  have hwk : Walk (execInterp c.plan) .first s ((ProverAsm.Model.Execute.walk c.plan .first
      s.2.2 s.1 s.2.1).map fun y ↦ (y.1, y.2.1, y.2.2.1, y.2.2.2)) :=
    walk_walk c.plan .first _ s.2.2 s.1 s.2.1 le_rfl
  obtain ⟨e0, esp, ecx, eax⟩ := w1_err
  obtain ⟨d0, dsp⟩ := w1_done
  obtain ⟨m0, msp, max, mbx, m13, m15⟩ := w1_mark
  cases hw : ProverAsm.Model.Execute.walk c.plan .first s.2.2 s.1 s.2.1 with
  | error e =>
    rw [hw] at hwk
    have hwk' : Walk (execInterp c.plan) .first s (.error e) := hwk
    rw [hw] at htag
    refine At2.walkB hp hA wW1x ⟨trivial, trivial, trivial, trivial, trivial⟩
      ⟨fun st1 ⟨hm1, _, hpc⟩ ↦ ?_, fun _ ⟨_, hc, _⟩ ↦ absurd (tag_eq hc.2.1) htag,
        fun _ ⟨_, hc, _⟩ ↦ absurd (tag_eq hc.2.2.1) htag,
        fun _ ⟨_, hc, _⟩ ↦ absurd (tag_eq hc.2.2.1) htag, trivial⟩
    obtain ⟨hd, hb1⟩ := quiet_leaf hA h0 hb hm1 e0 esp hpc
    exact (ret_err hp hL hg hW hw (hcont _ (Loops.fault hwk')) hd hb1 (hd ▸ hP) (hd ▸ hs) h45 h46
      (hm1.regs .rcx _ ecx) (hm1.regs .rax _ eax)).mono fun _ h ↦ .inl ⟨h, .first hwk' nofun⟩
  | ok r =>
    obtain ⟨b, y⟩ := r
    rw [hw] at hres hwk htag
    obtain ⟨-, hfl, hpre⟩ := hres
    have hwk' : Walk (execInterp c.plan) .first s (.ok (b, y)) := hwk
    have hfl' : (g 46).toNat % 256 = if b then 1 else 0 := h46'.trans hfl.2
    obtain ⟨h16, hpos, hfit⟩ := plan16_eq hso hpre
    -- the pc's word
    have hpc : (g 47).toNat % 2 ^ 32 = y.2.1.pc := by
      have h4 : (w1.envAt c.k g st.data).base 4 = c.ra :=
        Env.base_eq (n := 288) (by show (w1.regions g)[4]? = _; rw [hwR]; rfl)
      have h47 := run_ghost (j := 47) (o := 272) hA h4 (List.mem_append_right _ (by simp))
      rw [← h47.2, WalkMem.wordOf_eight_mod]
      exact (run_words hpre).1
    refine At2.walkB hp hA wW1x ⟨trivial, trivial, trivial, trivial, trivial⟩
      ⟨fun _ ⟨_, hc, _⟩ ↦ absurd htag (tag_ne hc.1), fun st1 ⟨hm1, hc, hpc1⟩ ↦ ?_,
        fun st1 ⟨_, hc, _⟩ ↦ ?_, fun st1 ⟨hm1, hc, hpc1⟩ ↦ ?_, trivial⟩
    · -- the program's end
      have hbf : b = false := by
        have := flag_iff (E := w1.envAt c.k g st.data) hfl' hc.1
        cases b
        · rfl
        · exact absurd (this.mp rfl) (by decide)
      subst hbf
      obtain ⟨hd, hb1⟩ := quiet_leaf hA h0 hb hm1 d0 dsp hpc1
      obtain ⟨rs, rfl, hE⟩ := hE
      obtain ⟨rs1, hrs1, he1⟩ := walk_rows_emits (prog := c.prog) hwk' hcl
      refine (done_exit hp hL hg hb1 (hd ▸ hP) (hd ▸ hs) (y := y) (rows := rs ++ rs1) ?_
        (hcont _ (Loops.done hwk')) (hE _ _ (LoopsRows.done hwk' hrs1))).mono
        fun _ h ↦ .inl ⟨h, .first hwk' nofun⟩
      rw [List.map_append, he1, ← List.append_assoc, hd]
      exact hpre
    · -- the bound panic
      have hbt : b = true := by
        have := flag_iff (E := w1.envAt c.k g st.data) hfl' hc.2.1
        cases b
        · exact absurd (this.mpr rfl) (by decide)
        · rfl
      subst hbt
      have h1 := bound_fail (E := w1.envAt c.k g st.data)
        (lt_trans (stopped_pc hpos hwk') hfit) (lo32_eval hpc) hc.1
      have h2 : ((w1.envAt c.k g st.data).vars 41).toNat = c.plan.prog.size :=
        hg.plan16.trans h16
      have := stopped_pc hpos hwk'
      omega
    · -- at a mark
      have hbt : b = true := by
        have := flag_iff (E := w1.envAt c.k g st.data) hfl' hc.2.1
        cases b
        · exact absurd (this.mpr rfl) (by decide)
        · rfl
      subst hbt
      obtain ⟨hd, hb1⟩ := quiet_leaf hA h0 hb hm1 m0 msp hpc1
      have hreg : ∀ r a n, (baseRegions c)[r]? = some (a, n) →
          (Sym.ptr r 0).eval (w1.envAt c.k g st.data) = a := fun r a n ha ↦ by
        show (w1.envAt c.k g st.data).base r + BitVec.ofInt 64 0 = a
        rw [Env.base_eq (n := n) (by
          show (w1.regions g)[r]? = _
          rw [hwR]
          exact ha), show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
      refine .done _ (.inr ⟨y, nb, σ', tb', hb1, hd ▸ hs, hd ▸ hpre, hd ▸ hP, hwk',
        stopped_pc hpos hwk', ?_, (hm1.regs .rbx _ mbx).trans (lo32_eval hpc),
        (hm1.regs .r13 _ m13).trans (hreg 3 c.ma 768 rfl),
        (hm1.regs .r15 _ m15).trans (hreg 4 c.ra 288 rfl)⟩)
      rw [show st1.data.regs.get64 .rax = g 40 from hm1.regs .rax _ max]
      exact hg.plan8

end

end ProverX64V3Clmul.Execute.SegRun.Top.Serial

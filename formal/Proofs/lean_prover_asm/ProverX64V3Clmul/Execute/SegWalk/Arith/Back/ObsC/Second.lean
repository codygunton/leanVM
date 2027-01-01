module

public import ProverX64V3Clmul.Execute.SegWalk.Arith.Back.ObsC.First
public import ProverX64V3Clmul.Execute.SegWalk.Arith.Back.ObsAB.GenEvent
public import ProverX64V3Clmul.Execute.SegWalk.Arith.Back.ObsC.Entry
import ProverAsm.Heavy

/-!
# `walk::<Segment>`'s `Xor`/`Mul` handler (x86-64), `back` for `MUL`: `written(c)`, the rest

`c` in the second own range (`P2`, `K2`) or another segment's (`KO`, after `over(c)`): the cell's
state decides, as `observe_own` and `observe_over` do: written, `a`'s first own range's test to
6275 or 6287; an own cell linked, or another's linked inside the next segment's first frame,
given up on; an own cell unwritten, kept; another's unwritten or linked outside, the event
`Unwritten(c)` (`G0`, `G`, after `grow_one<Event>` if the events are full), to `reads`' entry.

- `to_exit`, `to_abandon`: a leaf to an exit, memory kept or the flag set;
- `written_exit`: the written cell's leaves to 6275 / 6287;
- `via_event`: from `G0` with room for one event, the event pushed, to `reads`' entry;
- `from_P2`, `from_K2`, `from_KO`; `obsC_spec`: `ObsCSpec`.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Arith.Back.ObsC

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegmentsSegment (code)
open ProverX64V3Clmul.Execute.SegWalk.Arith.Back.ObsAB (PC AtP Lo32 gh_of leaf_kept' leaf_none
  fresh_le base2 above32 atLeast32 seg_load segWords flag_same flag_byte QO QE QS AtP.toEvent
  AtP.pushEvent AtP.callGrow QG zext8_eval trunc32_eval cellAl_alias cell_region)
open ProverAsm.Model.Segments (SegMem inRange)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Execute (maxCells CellState)

@[expose] public section

/-- At `K2` (5246): `c` own in the second range, region 2 its cell, BL zero. -/
def QK2 [Kraken.Labels] (r : PC) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  GhC r g ∧ MulMid r.c r.aa r.ab r.ac r.s d ∧ r.s.own r.ac = true ∧ r.ac / 65536 < r.c.n ∧
    g 63 = cellAddr r.c.pg r.ac ∧ low .W8 (g 65) = 0#8

/-- The cell's state byte, zero-extended. -/
def stB : Sym := .un (.zext .W8) .W32 (.load 2 28 1)

/-- The cell unwritten (`testl`, state `0`). -/
def cUnw : SBool := SBool.cmp .eq .W32 (.bin .and .W32 stB stB) (.lit 0)

/-- The cell linked (state `1`). -/
def cLnk : SBool := SBool.cmp .eq .W32 stB (.lit 1)

/-- BL zero: the cell own. -/
def cBL : SBool := SBool.cmp .eq .W8 (.bin .and .W8 (.var 65) (.var 65)) (.lit 0)

/-- The ghost `x`'s `u32` below `L`. -/
def cBelow (L : Sym) (x : Nat) : SBool :=
  (SBool.cmp .ult .W32 L (.var x)).not.and (SBool.cmp .eq .W32 L (.var x)).not

/-- The ghost `x`'s `u32` at least `L`. -/
def cPast (x : Nat) (L : Sym) : SBool := (SBool.cmp .ult .W32 (.var x) L).not

/-- The events full: length equal to the capacity. -/
def cFull : SBool := SBool.cmp .eq .W64 (.load 1 16 8) (.load 1 0 8)

end

public section

section
variable [Kraken.Labels] {env : Env}

/-- BL's test (`testb %bl, %bl`), BL in a ghost. -/
theorem blv_eval {j : Nat} {f : Bool} (hr : low .W8 (env.vars j) = if f then 1#8 else 0#8) :
    (SBool.cmp .eq .W8 (.bin .and .W8 (.var j) (.var j)) (.lit 0)).eval env = !f := by
  show (low .W8 (BinOp.apply .and .W8 (env.vars j) (env.vars j)) == low .W8 (BitVec.ofNat 64 0))
    = _
  rw [low8_and, hr]
  cases f <;> decide

end


section
variable [Kraken.Labels] {env : Env} {st : CellState}

theorem cUnw_eval (hx : (Sym.load 2 28 1).eval env = BitVec.ofNat 64 (stateCode st)) :
    cUnw.eval env = decide (st = .unwritten) := Get.st0_eval hx

theorem cLnk_eval (hx : (Sym.load 2 28 1).eval env = BitVec.ofNat 64 (stateCode st)) :
    cLnk.eval env = decide (st = .linked) := by
  have := Get.st1_eval (env := env) hx
  show (SBool.cmp .eq .W32 stB (.lit 1)).eval env = _
  have e : (SBool.cmp .eq .W32 stB (.lit 1)).not.eval env = !decide (st = .linked) := this
  revert e
  show (!(SBool.cmp .eq .W32 stB (.lit 1)).eval env) = _ → _
  cases (SBool.cmp .eq .W32 stB (.lit 1)).eval env <;> cases decide (st = .linked) <;> simp

theorem not_eval (b : SBool) : b.not.eval env = !b.eval env := rfl

omit [Kraken.Labels] in
/-- The state decided: neither unwritten nor linked is written. -/
theorem written_of (h0 : decide (st = .unwritten) = false) (h1 : decide (st = .linked) = false) :
    st = .written := by
  cases st <;> simp_all

end

variable [Host] {ρ : RunCfg} {k : Nat} {r : PC} {g : Nat → BitVec 64} {st : MachineState}

section Exits
variable {A B : Cut2} {Q : (Nat → BitVec 64) → MachineData → Prop} {more : List (Nat × Nat)}
  {S : SState} {st1 : MachineState} {σ : List (Nat × Sym)} {s1 : SegMem GPow}

/-- **A leaf to an exit**, nothing written: `MulMid` kept, R10 the segment. -/
theorem to_exit (P : r.Pre) (hA : AtP k r A Q g st) (hAk : ObsAB.CutOk A more) (hg : r.Gh g)
    (M : MulMid r.c r.aa r.ab r.ac s1 st.data) (hm : Match (A.envAt k g st.data) S st1.data)
    (hpc : st1.pc = Host.addrOf (k + B.i)) (hok : edgeOk2 σ A B 2 S A.dirty = true)
    (hBk : ObsAB.CutOk B []) (hal : B.aliases = [])
    (hσ : σ.lookup 17 = none ∧ σ.lookup 20 = none ∧ σ.lookup 56 = none ∧ σ.lookup 57 = none)
    (h10 : B.S.reg .r10 = some (.ptr 1 0)) (hw : writesWithin S [] = true) :
    MulMid r.c r.aa r.ab r.ac s1 st1.data ∧ reg st1.data .r10 = r.c.sa := by
  have hB := AtP.step (Q' := fun _ d ↦ MulMid r.c r.aa r.ab r.ac s1 d) hA hm hpc hok hAk hBk
    (fresh_le (by rw [hBk.rs]; decide)) (no_alias hal) (gh_of hg hσ)
    fun hr hdf h12 hbp h15 ↦ MulMid.frame P.op M (leaf_kept' hA hm)
      (fun p _ ↦ leaf_none hA hm hw p) hr (hdf.trans M.df) h12 hbp h15
  exact ⟨hB.p, exit_r10 hB hBk.rs (gh_of hg hσ) h10⟩

/-- **A leaf to an exit setting the abandoned flag**: `MulMid` at `s1.abandon`, R10 the
segment. -/
theorem to_abandon (P : r.Pre) (hA : AtP k r A Q g st) (hAk : ObsAB.CutOk A more) (hg : r.Gh g)
    (M : MulMid r.c r.aa r.ab r.ac s1 st.data) (hm : Match (A.envAt k g st.data) S st1.data)
    (hpc : st1.pc = Host.addrOf (k + B.i)) (hok : edgeOk2 σ A B 2 S A.dirty = true)
    (hBk : ObsAB.CutOk B []) (hal : B.aliases = [])
    (hσ : σ.lookup 17 = none ∧ σ.lookup 20 = none ∧ σ.lookup 56 = none ∧ σ.lookup 57 = none)
    (h10 : B.S.reg .r10 = some (.ptr 1 0))
    (hw : writesWithin S [(1, 264, 265)] = true ∧ findWrite 1 264 S.mem = some (.lit 1, 0)) :
    MulMid r.c r.aa r.ab r.ac s1.abandon st1.data ∧ reg st1.data .r10 = r.c.sa := by
  have hB := AtP.step (Q' := fun _ d ↦ MulMid r.c r.aa r.ab r.ac s1.abandon d) hA hm hpc hok hAk
    hBk (fresh_le (by rw [hBk.rs]; decide)) (no_alias hal) (gh_of hg hσ)
    fun hr hdf h12 hbp h15 ↦ MulMid.abandon P.op M (leaf_kept' hA hm)
      ((flag_same hA hAk.rs hg hm hw.1).mono fun _ h ↦ .inr h)
      (flag_byte hAk.rs hg hm hw.2) hr (hdf.trans M.df) h12 hbp h15
  exact ⟨hB.p, exit_r10 hB hBk.rs (gh_of hg hσ) h10⟩

/-- **A written cell's exits**: `a`'s first own range's test decided (`hin`), nothing written, to
6275 if `a` is in it, 6287 if not. -/
theorem written_exit (P : r.Pre) (hA : AtP k r A Q g st) (hAk : ObsAB.CutOk A more)
    (hg : r.Gh g) {s1 : SegMem GPow} (M : MulMid r.c r.aa r.ab r.ac s1 st.data)
    (hobs : r.s.observe r.ac = ((r.s.observe r.ac).1, s1))
    (hwr : (r.s.observe r.ac).1.state = .written) (hm : Match (A.envAt k g st.data) S st1.data)
    {B : Cut2} (hB : (B = X1 ∧ inRange s1.seg.own.1 r.aa = true) ∨
      (B = X2 ∧ inRange s1.seg.own.1 r.aa = false))
    (hpc : st1.pc = Host.addrOf (k + B.i)) (hok : edgeOk2 [] A B 2 S A.dirty = true)
    (hw : writesWithin S [] = true) :
    Post ρ k r.c r.aa r.ab r.ac r.s st1 := by
  have hex := exits_r10
  rcases hB with ⟨rfl, hin⟩ | ⟨rfl, hin⟩
  · obtain ⟨M1, h10⟩ := to_exit (B := X1) P hA hAk hg M hm hpc hok X1_ok rfl ⟨rfl, rfl, rfl, rfl⟩
      hex.2.1 hw
    exact .inr (.inl ⟨.inl ⟨hpc, by rw [hobs]; exact hin⟩, hwr,
      by rw [hobs]; exact obsAPre_of M1 h10⟩)
  · obtain ⟨M1, h10⟩ := to_exit (B := X2) P hA hAk hg M hm hpc hok X2_ok rfl ⟨rfl, rfl, rfl, rfl⟩
      hex.2.2 hw
    exact .inr (.inl ⟨.inr ⟨hpc, by rw [hobs, hin]; decide⟩, hwr,
      by rw [hobs]; exact obsAPre_of M1 h10⟩)

end Exits

/-- **The event pushed**: from `G0` with room for one event (`QE` at `s0`), `ac` in ghost 58:
the event `Unwritten(ac)`, then `reads`' entry with `MulMid` at `s0.event (.unwritten ac)` and R10
the segment. -/
theorem via_event (Y : r.Run ρ) (hp : Placed code k) (P : r.Pre) {s0 : SegMem GPow} {Q}
    (hA : AtP k r G0 Q g st) (hQ : QE r s0 g st.data) (h58 : g 58 = BitVec.ofNat 64 r.ac) :
    Eventually ρ.tr (fun st' ↦ st'.pc = Host.addrOf (k + 8895) ∧
      MulMid r.c r.aa r.ab r.ac (s0.event (.unwritten r.ac)) st'.data ∧
      reg st'.data .r10 = r.c.sa) st := by
  have hac32 : r.ac < 2 ^ 32 := by
    have := P.pre.acLt; unfold maxCells at this; omega
  refine At2.walkE Y.ok hp hA (Y.cut0 hQ.1 rfl) wG0 ⟨trivial, trivial⟩ ⟨fun st1 hl ↦ ?_, trivial⟩
  obtain ⟨hm, -, hpc⟩ := hl
  have hB := AtP.toEvent (B := G) (Q' := fun g' d ↦ QS r s0 g' d ∧ g' 58 = BitVec.ofNat 64 r.ac)
    P hA hQ G0_ok G_ok rfl hm hpc ok_G0_G.1 wr_none2.2.2.2.2.2.2.2.1
    fun d h ↦ ⟨h, (ObsAB.gOf_var rfl).trans h58⟩
  change AtP k r G (fun g' d ↦ QS r s0 g' d ∧ g' 58 = BitVec.ofNat 64 r.ac)
    (gOf σev (G0.envAt k g st.data)) st1 at hB
  obtain ⟨hS, h58'⟩ := hB.p
  refine At2.walkE Y.ok hp hB (Y.cut_ev hS rfl) wG ⟨trivial, trivial⟩ ⟨fun st2 hl ↦ ?_, trivial⟩
  obtain ⟨hm2, -, hpc2⟩ := hl
  obtain ⟨hw, hlen, htag, hcell⟩ := wr_G
  have hv : ((Sym.un .trunc .W32 (.var 58)).eval
      (G.envAt k (gOf σev (G0.envAt k g st.data)) st1.data)).toNat = r.ac := by
    have hx : Lo32 ((G.envAt k (gOf σev (G0.envAt k g st.data)) st1.data).vars 58) r.ac := by
      rw [ObsAB.envAt_vars, h58']
      exact ObsAB.Lo32.ofNat hac32
    rw [trunc32_eval hx]
    exact FrameAddress.toNat_ofNat_lt (by omega)
  have hC := AtP.pushEvent (C := XR) (Q' := fun _ d ↦ MulMid r.c r.aa r.ab r.ac
    (s0.event (.unwritten r.ac)) d) (σ := []) P hB hS G_ok XR_ok rfl hm2 hpc2
    (exit_edge ok_G_XR) ⟨rfl, rfl, rfl, rfl⟩ hw hlen htag hcell hv hac32 id
  exact .done _ ⟨hpc2, hC.p, exit_r10 hC XR_ok.rs (gh_of hS.1 ⟨rfl, rfl, rfl, rfl⟩) exits_r10.1⟩

/-- **To `G0`**, nothing written, the events' length and capacity read (`σlen`): `QE` there if
the events are not full. -/
theorem to_G0 (P : r.Pre) {A : Cut2} {Q} {more : List (Nat × Nat)} (hA : AtP k r A Q g st)
    (hAk : ObsAB.CutOk A more) (hg : r.Gh g) {s0 : SegMem GPow}
    (M : MulMid r.c r.aa r.ab r.ac s0 st.data) {S : SState} {st1 : MachineState}
    (hm : Match (A.envAt k g st.data) S st1.data) (hpc : st1.pc = Host.addrOf (k + G0.i))
    (hok : edgeOk2 σlen A G0 2 S A.dirty = true) (hw : writesWithin S [] = true)
    (hfull : (SBool.cmp .eq .W64 (.load 1 16 8) (.load 1 0 8)).not.eval (A.envAt k g st.data) =
      true) (h58 : g 58 = BitVec.ofNat 64 r.ac) :
    AtP k r G0 (fun g' d ↦ QE r s0 g' d ∧ g' 58 = BitVec.ofNat 64 r.ac)
      (gOf σlen (A.envAt k g st.data)) st1 := by
  obtain ⟨σ1, h1, tb1, H, hF⟩ := M.held
  have W := segWords H
  -- the event's leaves: directly to `G0`, or through `grow_one<Event>`
  have evDirect : ∀ {S : SState} {st1 : MachineState},
      (r.s.observe r.ac = ((r.s.observe r.ac).1, s1.event (.unwritten r.ac))) →
      (r.s.observe r.ac).1.state ≠ .written →
      Match E S st1.data → st1.pc = Host.addrOf (k + G0.i) →
      cFull.not.eval E = true → edgeOk2 σlen KO G0 2 S KO.dirty = true →
      writesWithin S [] = true →
      Eventually ρ.tr (Post ρ k r.c r.aa r.ab r.ac r.s) st1 :=
    fun hobs hnw hm hpc hfull hok hw ↦
      ev hobs hnw (to_G0 P hA KO_ok hg M hm hpc hok hw hfull h58)
  have evGrow : ∀ {S : SState} {st1 : MachineState},
      (r.s.observe r.ac = ((r.s.observe r.ac).1, s1.event (.unwritten r.ac))) →
      (r.s.observe r.ac).1.state ≠ .written →
      Match E S st1.data →
      Stop.Ok E k st1 (.call ProverAsm.Statement.RawVec.eventGrowOneSym G0.i) →
      callOk2 σlen [] [] KO G0 2 S limR climC [] = true →
      S.reg .rsp = some (.ptr 0 0) → S.reg .r12 = some (.var 12) →
      S.reg .rbp = some (.var 7) → S.reg .r15 = some (.var 15) → S.reg .rdi = some (.ptr 1 0) →
      Eventually ρ.tr (Post ρ k r.c r.aa r.ab r.ac r.s) st1 :=
    fun hobs hnw hm hpc hok hrsp h12 hbp h15 hrdi ↦
      AtP.callGrow Y hG P hA KO_ok G0_ok hg M hm hpc hok ⟨rfl, rfl, rfl, rfl⟩
        (fun q hq ↦ by simp only [limR, List.mem_singleton] at hq; subst hq; decide)
        hrsp h12 hbp h15 hrdi rfl
        (fun st2 hB ↦ by
          obtain ⟨hg2, M2, hroom⟩ := hB.p
          have h66 : gC σlen [] [] E st2.data 66 = BitVec.ofNat 64 s1.seg.events.size := by
            rw [ObsAB.gC_sv (by decide) rfl]
            exact seg_load KO_ok.rs hg W.2.2.2.2.2.2.2.2.2.2.1
          have h58' : gC σlen [] [] E st2.data 58 = BitVec.ofNat 64 r.ac := by
            rw [ObsAB.gC_var (by decide) rfl]; exact h58
          exact ev hobs hnw (hB.withQ ⟨⟨hg2, M2, hroom, h66⟩, h58'⟩))
        fun st2 h ↦ .done _ (.inr (.inr h))
  refine At2.walkE Y.ok hp hA (Y.cut_cell Y.ranges hg rfl hcl) wKO ⟨trivial, trivial, rfl, trivial, trivial, trivial, trivial, trivial, rfl,
    trivial, rfl, trivial, trivial⟩ ⟨fun st1 hl ↦ ?_, fun st1 hl ↦ ?_, fun st1 hl ↦ ?_,
    fun st1 hl ↦ ?_, fun st1 hl ↦ ?_, fun st1 hl ↦ ?_, fun st1 hl ↦ ?_, fun st1 hl ↦ ?_,
    fun st1 hl ↦ ?_, fun st1 hl ↦ ?_, fun st1 hl ↦ ?_, fun st1 hl ↦ ?_, trivial⟩
  · exact bl hl.2.1.1
  · -- unwritten: the event
    obtain ⟨hm, hc, hpc⟩ := hl
    have c2 : cUnw.eval E = true := hc.2.2.1
    rw [hU] at c2
    have hun : (r.s.slot r.ac).1.state = .unwritten := by simpa using c2
    exact evDirect (obs_over_unw hown hun) (by rw [hfst, hun]; decide) hm hpc hc.1
      (exit_edge ok_KO.2.1) wr_none2.2.2.2.1
  · -- unwritten, the events full: `grow_one<Event>`
    obtain ⟨hm, hc, hpc⟩ := hl
    have c2 : cUnw.eval E = true := hc.2.2.1
    rw [hU] at c2
    have hun : (r.s.slot r.ac).1.state = .unwritten := by simpa using c2
    obtain ⟨hok, -, hrsp, h12, hbp, hrdi, -⟩ := ok_KO_grow
    have h15 := ok_KO_grow15.1
    exact evGrow (obs_over_unw hown hun) (by rw [hfst, hun]; decide) hm hpc hok hrsp h12 hbp
      h15 hrdi
  · -- written, `a` below the first own range: 6287
    obtain ⟨hm, hc, hpc⟩ := hl
    have c0 : (cBelow (.load 1 224 4) 12).eval E = true := hc.1
    rw [hBe] at c0
    exact wr (B := X2) hm hpc hc.2.1 hc.2.2.1 (.inr ⟨rfl, notInRange_below rfl c0⟩)
      (exit_edge ok_KO.2.2.2.1) wr_none2.2.2.2.2.1
  · -- written, `a` past it: 6287
    obtain ⟨hm, hc, hpc⟩ := hl
    have c0 : (cPast 12 (.load 1 228 4)).eval E = true := hc.1
    rw [hPa] at c0
    exact wr (B := X2) hm hpc hc.2.2.1 hc.2.2.2.1 (.inr ⟨rfl, notInRange_past rfl c0⟩)
      (exit_edge ok_KO.2.2.2.2.1) wr_none2.2.2.2.2.2.1
  · -- written, `a` in it: 6275
    obtain ⟨hm, hc, hpc⟩ := hl
    have c0 : (cPast 12 (.load 1 228 4)).eval E = false := hc.1
    have c1 : (cBelow (.load 1 224 4) 12).eval E = false := hc.2.1
    rw [hPa] at c0
    rw [hBe] at c1
    exact wr (B := X1) hm hpc hc.2.2.1 hc.2.2.2.1 (.inl ⟨rfl, inRange_of_tests rfl c1 c0⟩)
      (exit_edge ok_KO.2.2.2.2.2.1) wr_none2.2.2.2.2.2.1
  · exact bl hl.2.1.1
  · -- linked, below the next segment's first frame: the event
    obtain ⟨hm, hc, hpc⟩ := hl
    have c1 : (cBelow (.load 1 240 4) 58).eval E = true := hc.2.1
    have c3 : (!cLnk.eval E) = false := hc.2.2.2.1
    rw [hNb] at c1
    rw [hL] at c3
    have hlk : (r.s.slot r.ac).1.state = .linked := by simpa using c3
    exact evDirect (obs_over_out hown hlk (notInRange_below rfl c1)) (by rw [hfst, hlk]; decide)
      hm hpc hc.1 (exit_edge ok_KO.2.2.2.2.2.2.2.1) wr_none2.2.2.2.2.2.2.1
  · -- the same, the events full
    obtain ⟨hm, hc, hpc⟩ := hl
    have c1 : (cBelow (.load 1 240 4) 58).eval E = true := hc.2.1
    have c3 : (!cLnk.eval E) = false := hc.2.2.2.1
    rw [hNb] at c1
    rw [hL] at c3
    have hlk : (r.s.slot r.ac).1.state = .linked := by simpa using c3
    obtain ⟨-, hok, -, -, -, -, hrsp, h12, hbp, hrdi⟩ := ok_KO_grow
    have h15 := ok_KO_grow15.2
    exact evGrow (obs_over_out hown hlk (notInRange_below rfl c1)) (by rw [hfst, hlk]; decide)
      hm hpc hok hrsp h12 hbp h15 hrdi
  · -- linked, past the next segment's first frame: the event
    obtain ⟨hm, hc, hpc⟩ := hl
    have c1 : (cPast 58 (.load 1 244 4)).eval E = true := hc.2.1
    have c4 : (!cLnk.eval E) = false := hc.2.2.2.2.1
    rw [hNp] at c1
    rw [hL] at c4
    have hlk : (r.s.slot r.ac).1.state = .linked := by simpa using c4
    exact evDirect (obs_over_out hown hlk (notInRange_past rfl c1)) (by rw [hfst, hlk]; decide)
      hm hpc hc.1 (exit_edge ok_KO.2.2.2.2.2.2.2.1) wr_none2.2.2.2.2.2.2.1
  · -- the same, the events full
    obtain ⟨hm, hc, hpc⟩ := hl
    have c1 : (cPast 58 (.load 1 244 4)).eval E = true := hc.2.1
    have c4 : (!cLnk.eval E) = false := hc.2.2.2.2.1
    rw [hNp] at c1
    rw [hL] at c4
    have hlk : (r.s.slot r.ac).1.state = .linked := by simpa using c4
    obtain ⟨-, hok, -, -, -, -, hrsp, h12, hbp, hrdi⟩ := ok_KO_grow
    have h15 := ok_KO_grow15.2
    exact evGrow (obs_over_out hown hlk (notInRange_past rfl c1)) (by rw [hfst, hlk]; decide)
      hm hpc hok hrsp h12 hbp h15 hrdi
  · -- linked inside the next segment's first frame: given up on
    obtain ⟨hm, hc, hpc⟩ := hl
    have c0 : (cPast 58 (.load 1 244 4)).eval E = false := hc.1
    have c1 : (cBelow (.load 1 240 4) 58).eval E = false := hc.2.1
    have c3 : (!cLnk.eval E) = false := hc.2.2.2.1
    rw [hNp] at c0
    rw [hNb] at c1
    rw [hL] at c3
    have hlk : (r.s.slot r.ac).1.state = .linked := by simpa using c3
    obtain ⟨M1, h10⟩ := to_abandon (B := XR) P hA KO_ok hg M hm hpc
      (exit_edge ok_KO.2.2.2.2.2.2.2.2.2) XR_ok rfl ⟨rfl, rfl, rfl, rfl⟩ exits_r10.1 wr_flag2.2
    exact .done _ (post_reads hpc (obs_over_in hown hlk (inRange_of_tests rfl c1 c0))
      (by rw [hfst, hlk]; decide) M1 h10)

/-- **`written(c)`'s contract** (`ObsCSpec`): from `back`'s entry (4567) for `MUL`, the
stores and the tag's test (`entry_spec`), then `observe(c)` from `C0`. -/
theorem obsC_spec (hR : ρ.Ok) (hFu : ρ.Full) {c : OpCtx} (hIn : HIn ρ c.toHCtx) (hp : Placed code k) (hO : OverE ρ c.rt c.S)
    (hG : GrowOneE ρ ProverAsm.Statement.RawVec.eventGrowOneSym 32 8
      c.rt c.S) : ObsCSpec ρ k c := by
  intro aa ab ac m H hF haa hab hac hBP hfit
  refine Eventually.bindR (entry_spec hR hIn hp H hF haa hab hac hBP hfit) fun st ⟨hpc, hOA⟩ ↦ ?_
  obtain ⟨d, pc⟩ := st
  dsimp only at hpc hOA
  subst hpc
  let r : PC := ⟨c, aa, ab, ac, c.s, d⟩
  have P : r.Pre := ⟨H, hF, hOA⟩
  have Y : r.Run ρ := ⟨hR, hFu, hIn, .refl _⟩
  have hA := PC.entry_at (k := k) P (Q := QC0 r) ⟨PC.gC0_gh P, hOA.toMulMid⟩
  exact from_C0 Y hp P hO hA (from_P2 Y hp P) (from_KO Y hp P hG)

#guard_axioms obsC_spec

end

end ProverX64V3Clmul.Execute.SegWalk.Arith.Back.ObsC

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
  have hcapW : WordAt st.data.dmem (r.c.sa + BitVec.ofNat 64 0) 8 h1.x.events.cap.toNat := by
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]; exact W.2.2.2.2.2.2.2.2.1
  have hlenL := seg_load (k := k) (A := A) hAk.rs hg W.2.2.2.2.2.2.2.2.2.2.1
  have hcapL := seg_load (k := k) (A := A) hAk.rs hg hcapW
  have hcap64 : h1.x.events.cap.toNat < 2 ^ 64 := h1.x.events.cap.isLt
  have hle := W.2.2.2.2.2.2.2.2.2.2.2
  rw [show (SBool.cmp .eq .W64 (.load 1 16 8) (.load 1 0 8)).not.eval (A.envAt k g st.data) =
      !(SBool.cmp .eq .W64 (.load 1 16 8) (.load 1 0 8)).eval (A.envAt k g st.data) from rfl,
    Get.cap_eval hlenL hcapL (by omega) hcap64] at hfull
  have hlt : s0.seg.events.size < h1.x.events.cap.toNat := by
    have : s0.seg.events.size ≠ h1.x.events.cap.toNat := by simpa using hfull
    omega
  have hsame := leaf_none hA hm hw
  refine AtP.step hA hm hpc hok hAk G0_ok (fresh_le (by decide)) (no_alias rfl)
    (gh_of hg ⟨rfl, rfl, rfl, rfl⟩) fun hr hdf h12 hbp h15 ↦ ⟨⟨gh_of hg ⟨rfl, rfl, rfl, rfl⟩,
      MulMid.frame P.op M (leaf_kept' hA hm) (fun p _ ↦ hsame p) hr (hdf.trans M.df) h12 hbp h15,
      ⟨_, W.2.2.2.2.2.2.2.2.1.of_agree fun _ _ ↦ hsame _, hlt⟩, hlenL⟩,
      (ObsAB.gOf_var rfl).trans h58⟩

/-! ## The model's `observe` case by case -/

section Obs
variable {s : SegMem GPow} {c : Nat}

omit [Host] in
theorem obs_fst_own (h : s.own c = true) : (s.observe c).1 = (s.slot c).1 := by
  rw [observe_own h, slot_own_fst h]

omit [Host] in
theorem obs_fst_over (h : s.own c = false) : (s.observe c).1 = (s.slot c).1 := by
  rw [observe_over h, slot_over_eq h]

omit [Host] in
theorem obs_own_kept (h : s.own c = true) (hl : ¬ (s.slot c).1.state = .linked) :
    s.observe c = ((s.observe c).1, s) := by
  rw [slot_own_fst h] at hl
  rw [observe_own h]
  simp [hl]

omit [Host] in
theorem obs_own_ab (h : s.own c = true) (hl : (s.slot c).1.state = .linked) :
    s.observe c = ((s.observe c).1, s.abandon) := by
  rw [slot_own_fst h] at hl
  rw [observe_own h]
  simp [hl]

omit [Host] in
theorem obs_over_wr (h : s.own c = false) (hw : (s.slot c).1.state = .written) :
    s.observe c = ((s.observe c).1, (s.slot c).2) := by
  rw [slot_over_eq h] at *
  rw [observe_over h]
  simp [hw]

omit [Host] in
theorem obs_over_unw (h : s.own c = false) (hw : (s.slot c).1.state = .unwritten) :
    s.observe c = ((s.observe c).1, (s.slot c).2.event (.unwritten c)) := by
  rw [slot_over_eq h] at *
  rw [observe_over h]
  simp [hw]

omit [Host] in
theorem obs_over_out (h : s.own c = false) (hw : (s.slot c).1.state = .linked)
    (hn : inRange (s.slot c).2.seg.next c = false) :
    s.observe c = ((s.observe c).1, (s.slot c).2.event (.unwritten c)) := by
  rw [slot_over_eq h] at *
  rw [observe_over h]
  simp [hw, hn]

omit [Host] in
theorem obs_over_in (h : s.own c = false) (hw : (s.slot c).1.state = .linked)
    (hn : inRange (s.slot c).2.seg.next c = true) :
    s.observe c = ((s.observe c).1, (s.slot c).2.abandon) := by
  rw [slot_over_eq h] at *
  rw [observe_over h]
  simp [hw, hn]

end Obs

/-- `c` not written and the machine `s1` at `reads`' entry: `Post`. -/
theorem post_reads {s1 : SegMem GPow} {st1 : MachineState}
    (hpc : st1.pc = Host.addrOf (k + 8895))
    (hobs : r.s.observe r.ac = ((r.s.observe r.ac).1, s1))
    (hnw : (r.s.observe r.ac).1.state ≠ .written)
    (M : MulMid r.c r.aa r.ab r.ac s1 st1.data) (h10 : reg st1.data .r10 = r.c.sa) :
    Post ρ k r.c r.aa r.ab r.ac r.s st1 :=
  .inl ⟨hpc, hnw, by rw [hobs]; exact readsPre_of M h10⟩

omit [Host] in
/-- The written cell's range test: `inRange` of the first own range from the two tests. -/
theorem inRange_of_tests {lo hi a : Nat} {rg : Nat × Nat} (hrg : rg = (lo, hi))
    (hb : decide (a < lo) = false) (hp : decide (hi ≤ a) = false) : inRange rg a = true := by
  subst hrg
  rw [inRange_eq]
  simp only [decide_eq_false_iff_not] at hb hp
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  omega

omit [Host] in
theorem notInRange_below {lo hi a : Nat} {rg : Nat × Nat} (hrg : rg = (lo, hi))
    (hb : decide (a < lo) = true) : inRange rg a = false := by
  subst hrg
  rw [inRange_eq]
  simp only [decide_eq_true_eq] at hb
  simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]
  omega

omit [Host] in
theorem notInRange_past {lo hi a : Nat} {rg : Nat × Nat} (hrg : rg = (lo, hi))
    (hp : decide (hi ≤ a) = true) : inRange rg a = false := by
  subst hrg
  rw [inRange_eq]
  simp only [decide_eq_true_eq] at hp
  simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]
  omega

/-- **From `K2`**: `c` own in the second range, its state decides: written, `a`'s first own
range's test; linked, given up on; unwritten, kept. BL is zero: the not-own leaves are excluded. -/
theorem from_K2 (Y : r.Run ρ) (hp : Placed code k) (P : r.Pre) (hA : AtP k r K2 (QK2 r) g st) :
    Eventually ρ.tr (Post ρ k r.c r.aa r.ab r.ac r.s) st := by
  obtain ⟨hg, M, hown, hpg, h63, h65⟩ := hA.p
  obtain ⟨σ1, h1, tb1, H, hF⟩ := M.held
  obtain ⟨-, hcell, -⟩ := slot_own H hown hpg
  set E := K2.envAt k g st.data with hE
  have hrs : K2.rs = ObsAB.rsFS ++ ObsAB.cellR := rfl
  have hst : (Sym.load 2 28 1).eval E = BitVec.ofNat 64 (stateCode (r.s.slot r.ac).1.state) :=
    Get.load_of ((base2 hrs).trans h63) hcell.state
  have hU := cUnw_eval hst
  have hL := cLnk_eval hst
  have hfst := obs_fst_own hown
  have hBL : cBL.eval E = true :=
    blv_eval (f := false) (show low .W8 (E.vars 65) = _ by rw [ObsAB.envAt_vars]; exact h65)
  have W := segWords H
  have b32 : ∀ {o v : Nat}, WordAt st.data.dmem (r.c.sa + BitVec.ofNat 64 o) 4 v → v < 2 ^ 32 :=
    fun h ↦ (FrameAddress.wordAt_lt h).trans_eq (by norm_num)
  have hx12 : Lo32 (E.vars 12) r.aa := ObsAB.lo_aa P hA
  have hBe : (cBelow (.load 1 224 4) 12).eval E = decide (r.aa < r.s.seg.own.1.1) :=
    above32 hx12 (seg_load K2_ok.rs hg.toGh W.2.2.1) (b32 W.2.2.1)
  have hPa : (cPast 12 (.load 1 228 4)).eval E = decide (r.s.seg.own.1.2 ≤ r.aa) :=
    atLeast32 hx12 (seg_load K2_ok.rs hg.toGh W.2.2.2.1) (b32 W.2.2.2.1)
  -- written: kept, `a`'s test decides the exit
  have wr : ∀ {S : SState} {st1 : MachineState} {B : Cut2},
      Match E S st1.data → st1.pc = Host.addrOf (k + B.i) →
      (!cLnk.eval E) = true → (!cUnw.eval E) = true →
      ((B = X1 ∧ inRange r.s.seg.own.1 r.aa = true) ∨
        (B = X2 ∧ inRange r.s.seg.own.1 r.aa = false)) →
      edgeOk2 [] K2 B 2 S K2.dirty = true → writesWithin S [] = true →
      Eventually ρ.tr (Post ρ k r.c r.aa r.ab r.ac r.s) st1 :=
    fun hm hpc c1 c2 hB hok hw ↦ by
      rw [hL] at c1
      rw [hU] at c2
      have hlk : ¬ (r.s.slot r.ac).1.state = .linked := by simpa using c1
      have hw' : (r.s.slot r.ac).1.state = .written :=
        written_of (by simpa using c2) (by simpa using c1)
      exact .done _ (written_exit P hA K2_ok hg.toGh M (obs_own_kept hown hlk)
        (by rw [hfst]; exact hw') hm hB hpc hok hw)
  have bl : ∀ {st1 : MachineState}, cBL.eval E = false →
      Eventually ρ.tr (Post ρ k r.c r.aa r.ab r.ac r.s) st1 :=
    fun h ↦ by rw [hBL] at h; cases h
  refine At2.walkE Y.ok hp hA (Y.cut_own (Y.ranges) hg.toGh rfl hown hpg h63) wK2 ⟨trivial, trivial, trivial, trivial, trivial, rfl, trivial, rfl, trivial,
    trivial, trivial, rfl, trivial⟩ ⟨fun st1 hl ↦ ?_, fun st1 hl ↦ ?_, fun st1 hl ↦ ?_,
    fun st1 hl ↦ ?_, fun st1 hl ↦ ?_, fun st1 hl ↦ ?_, fun st1 hl ↦ ?_, fun st1 hl ↦ ?_,
    fun st1 hl ↦ ?_, fun st1 hl ↦ ?_, fun st1 hl ↦ ?_, fun st1 hl ↦ ?_, trivial⟩
  · -- written, `a` below the first own range: 6287
    obtain ⟨hm, hc, hpc⟩ := hl
    have c0 : (cBelow (.load 1 224 4) 12).eval E = true := hc.1
    rw [hBe] at c0
    exact wr (B := X2) hm hpc hc.2.1 hc.2.2.1 (.inr ⟨rfl, notInRange_below rfl c0⟩)
      (exit_edge ok_K2.1) wr_none2.1
  · -- written, `a` past it: 6287
    obtain ⟨hm, hc, hpc⟩ := hl
    have c0 : (cPast 12 (.load 1 228 4)).eval E = true := hc.1
    rw [hPa] at c0
    exact wr (B := X2) hm hpc hc.2.2.1 hc.2.2.2.1 (.inr ⟨rfl, notInRange_past rfl c0⟩)
      (exit_edge ok_K2.2.1) wr_none2.2.1
  · -- written, `a` in it: 6275
    obtain ⟨hm, hc, hpc⟩ := hl
    have c0 : (cPast 12 (.load 1 228 4)).eval E = false := hc.1
    have c1 : (cBelow (.load 1 224 4) 12).eval E = false := hc.2.1
    rw [hPa] at c0
    rw [hBe] at c1
    exact wr (B := X1) hm hpc hc.2.2.1 hc.2.2.2.1 (.inl ⟨rfl, inRange_of_tests rfl c1 c0⟩)
      (exit_edge ok_K2.2.2.1) wr_none2.2.1
  · -- linked: given up on
    obtain ⟨hm, hc, hpc⟩ := hl
    have c1 : (!cLnk.eval E) = false := hc.2.1
    rw [hL] at c1
    have hlk : (r.s.slot r.ac).1.state = .linked := by simpa using c1
    obtain ⟨M1, h10⟩ := to_abandon (B := XR) P hA K2_ok hg.toGh M hm hpc
      (exit_edge ok_K2.2.2.2.1) XR_ok rfl ⟨rfl, rfl, rfl, rfl⟩ exits_r10.1 wr_flag2.1
    exact .done _ (post_reads hpc (obs_own_ab hown hlk) (by rw [hfst, hlk]; decide) M1 h10)
  · exact bl hl.2.1.2.2.1
  · exact bl hl.2.1.2.2.1
  · exact bl hl.2.1.2.2.2.1
  · exact bl hl.2.1.2.2.2.1
  · exact bl hl.2.1.2.2.1
  · -- unwritten: kept
    obtain ⟨hm, hc, hpc⟩ := hl
    have c1 : (!cUnw.eval E) = false := hc.2.1
    rw [hU] at c1
    have hun : (r.s.slot r.ac).1.state = .unwritten := by simpa using c1
    have hlk : ¬ (r.s.slot r.ac).1.state = .linked := by rw [hun]; decide
    obtain ⟨M1, h10⟩ := to_exit (B := XR) P hA K2_ok hg.toGh M hm hpc
      (exit_edge ok_K2.2.2.2.2.2.2.2.1) XR_ok rfl ⟨rfl, rfl, rfl, rfl⟩ exits_r10.1 wr_none2.2.2.1
    exact .done _ (post_reads hpc (obs_own_kept hown hlk) (by rw [hfst, hun]; decide) M1 h10)
  · exact bl hl.2.1.2.1
  · exact bl hl.2.1.2.1

/-- **From `P2`**: the page's pointer, `c`'s cell (`K2`). -/
theorem from_P2 (Y : r.Run ρ) (hp : Placed code k) (P : r.Pre) (hA : AtP k r P2 (QP2 r) g st) :
    Eventually ρ.tr (Post ρ k r.c r.aa r.ab r.ac r.s) st := by
  obtain ⟨hg, M, hown, -, hi, h60, -, h65⟩ := hA.p
  obtain ⟨σ1, h1, tb1, H, hF⟩ := M.held
  obtain ⟨hslot, -, -⟩ := slot_own H hown hi
  have hptr : (Sym.load 2 0 8).eval (P2.envAt k g st.data) = r.c.pg (r.ac / 65536) := by
    have hw : WordAt st.data.dmem (g 60 + BitVec.ofNat 64 0) 8 (r.c.pg (r.ac / 65536)).toNat := by
      rw [h60, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, ← pageCells_eq]
      exact hslot
    rw [Get.load_of (base2 P2_ok.rs) hw, ofNat_toNat]
  have hac : r.ac < 2 ^ 64 := by
    have := P.pre.acLt; unfold maxCells at this; omega
  have hcell : (cellA 58).eval (P2.envAt k g st.data) = cellAddr r.c.pg r.ac := by
    show BinOp.apply .add .W64 ((Sym.load 2 0 8).eval _) ((ObsAB.offS 58).eval _) = _
    rw [hptr, ObsAB.offS_eval (show (P2.envAt k g st.data).vars 58 = _ from hg.ac) hac,
      cellAddr_eq]
    simp only [BinOp.apply, low_W64, ext_W64]
  refine At2.walkE Y.ok hp hA (Y.cut_slot hg.toGh rfl hi h60) wP2 ⟨trivial, trivial⟩ ⟨fun st1 hl ↦ ?_, trivial⟩
  obtain ⟨hm, -, hpc⟩ := hl
  have hk := leaf_kept' hA hm
  have hsame := leaf_none hA hm wr_none2.2.2.2.2.2.2.2.2
  have h63 : gOf [(63, cellA 58)] (P2.envAt k g st.data) 63 = cellAddr r.c.pg r.ac := hcell
  have h58 : gOf [(63, cellA 58)] (P2.envAt k g st.data) 58 = BitVec.ofNat 64 r.ac := hg.ac
  have h65' : low .W8 (gOf [(63, cellA 58)] (P2.envAt k g st.data) 65) = 0#8 := h65
  have hg' : r.Gh (gOf [(63, cellA 58)] (P2.envAt k g st.data)) :=
    gh_of hg.toGh ⟨rfl, rfl, rfl, rfl⟩
  exact from_K2 Y hp P (AtP.toNew hA P2_ok K2_ok hg.toGh hm hpc ok_P2_K2.1
    ⟨rfl, rfl, rfl, rfl⟩ h63 (cell_region H hF hi) (no_alias rfl)
    fun hr hdf h12 hbp h15 ↦ ⟨⟨hg', h58⟩, MulMid.frame P.op M hk (fun p _ ↦ hsame p) hr
      (hdf.trans M.df) h12 hbp h15, hown, hi, h63, h65'⟩)

/-- **From `KO`**, after `over(c)`: `c` not own (BL one), its state decides: written, `a`'s first
own range's test; unwritten, or linked outside the next segment's first frame, the event
`Unwritten(c)` (after `grow_one<Event>` if the events are full); linked inside it, given up on. -/
theorem from_KO (Y : r.Run ρ) (hp : Placed code k) (P : r.Pre)
    (hG : GrowOneE ρ ProverAsm.Statement.RawVec.eventGrowOneSym 32 8
      r.c.rt r.c.S)
    (hA : AtP k r KO (QKO r) g st) :
    Eventually ρ.tr (Post ρ k r.c r.aa r.ab r.ac r.s) st := by
  obtain ⟨⟨hg, M, h63, hcell, hcl⟩, h58, hown, h65⟩ := hA.p
  obtain ⟨σ1, h1, tb1, H, hF⟩ := M.held
  set s1 := (r.s.slot r.ac).2 with hs1
  set E := KO.envAt k g st.data with hE
  have hrs : KO.rs = ObsAB.rsFS ++ ObsAB.cellR := rfl
  have hst : (Sym.load 2 28 1).eval E = BitVec.ofNat 64 (stateCode (r.s.slot r.ac).1.state) :=
    Get.load_of (base2 hrs) hcell.state
  have hU := cUnw_eval hst
  have hL := cLnk_eval hst
  have hfst := obs_fst_over hown
  have hBL : cBL.eval E = false :=
    blv_eval (f := true) (show low .W8 (E.vars 65) = _ by rw [ObsAB.envAt_vars]; exact h65)
  have W := segWords H
  have b32 : ∀ {o v : Nat}, WordAt st.data.dmem (r.c.sa + BitVec.ofNat 64 o) 4 v → v < 2 ^ 32 :=
    fun h ↦ (FrameAddress.wordAt_lt h).trans_eq (by norm_num)
  have hac32 : r.ac < 2 ^ 32 := by
    have := P.pre.acLt; unfold maxCells at this; omega
  have hx12 : Lo32 (E.vars 12) r.aa := ObsAB.lo_aa P hA
  have hx58 : Lo32 (E.vars 58) r.ac := by
    rw [ObsAB.envAt_vars, h58]; exact ObsAB.Lo32.ofNat hac32
  have hBe : (cBelow (.load 1 224 4) 12).eval E = decide (r.aa < s1.seg.own.1.1) :=
    above32 hx12 (seg_load KO_ok.rs hg W.2.2.1) (b32 W.2.2.1)
  have hPa : (cPast 12 (.load 1 228 4)).eval E = decide (s1.seg.own.1.2 ≤ r.aa) :=
    atLeast32 hx12 (seg_load KO_ok.rs hg W.2.2.2.1) (b32 W.2.2.2.1)
  have hNb : (cBelow (.load 1 240 4) 58).eval E = decide (r.ac < s1.seg.next.1) :=
    above32 hx58 (seg_load KO_ok.rs hg W.2.2.2.2.2.2.1) (b32 W.2.2.2.2.2.2.1)
  have hNp : (cPast 58 (.load 1 244 4)).eval E = decide (s1.seg.next.2 ≤ r.ac) :=
    atLeast32 hx58 (seg_load KO_ok.rs hg W.2.2.2.2.2.2.2.1) (b32 W.2.2.2.2.2.2.2.1)
  have bl : ∀ {st1 : MachineState}, cBL.eval E = true →
      Eventually ρ.tr (Post ρ k r.c r.aa r.ab r.ac r.s) st1 :=
    fun h ↦ by rw [hBL] at h; cases h
  -- written: kept, `a`'s test decides the exit
  have wr : ∀ {S : SState} {st1 : MachineState} {B : Cut2},
      Match E S st1.data → st1.pc = Host.addrOf (k + B.i) →
      (!cLnk.eval E) = true → cUnw.eval E = false →
      ((B = X1 ∧ inRange s1.seg.own.1 r.aa = true) ∨
        (B = X2 ∧ inRange s1.seg.own.1 r.aa = false)) →
      edgeOk2 [] KO B 2 S KO.dirty = true → writesWithin S [] = true →
      Eventually ρ.tr (Post ρ k r.c r.aa r.ab r.ac r.s) st1 :=
    fun hm hpc c1 c2 hB hok hw ↦ by
      rw [hL] at c1
      rw [hU] at c2
      have hw' : (r.s.slot r.ac).1.state = .written := written_of c2 (by simpa using c1)
      exact .done _ (written_exit P hA KO_ok hg M (obs_over_wr hown hw')
        (by rw [hfst]; exact hw') hm hB hpc hok hw)
  -- the event, with room: `G0` then `reads`' entry
  have ev : ∀ {st1 : MachineState} {g' : Nat → BitVec 64},
      (r.s.observe r.ac = ((r.s.observe r.ac).1, s1.event (.unwritten r.ac))) →
      (r.s.observe r.ac).1.state ≠ .written →
      AtP k r G0 (fun g' d ↦ QE r s1 g' d ∧ g' 58 = BitVec.ofNat 64 r.ac) g' st1 →
      Eventually ρ.tr (Post ρ k r.c r.aa r.ab r.ac r.s) st1 :=
    fun hobs hnw hB ↦ (via_event Y hp P hB hB.p.1 hB.p.2).monoR fun _ ⟨hpc, M1, h10⟩ ↦
      post_reads hpc hobs hnw M1 h10
  have hcapW : WordAt st.data.dmem r.c.sa 8 h1.x.events.cap.toNat := H.full.seg.events.1
  have hle := W.2.2.2.2.2.2.2.2.2.2.2
  have hfe : cFull.not.eval E = false → s1.seg.events.size = h1.x.events.cap.toNat := fun h ↦ by
    have e : cFull.eval E = decide (s1.seg.events.size = h1.x.events.cap.toNat) :=
      Get.cap_eval (seg_load KO_ok.rs hg W.2.2.2.2.2.2.2.2.2.2.1)
        (seg_load (off := 0) KO_ok.rs hg (by rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]; exact hcapW))
        (lt_of_le_of_lt hle h1.x.events.cap.isLt) h1.x.events.cap.isLt
    have h' : (!cFull.eval E) = false := h
    rw [e] at h'
    simpa using h'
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
      Match E S st1.data → cFull.not.eval E = false →
      Stop.Ok E k st1 (.call ProverAsm.Statement.RawVec.eventGrowOneSym G0.i) →
      callOk2 σlen [] [] KO G0 2 S limR climC [] = true →
      S.reg .rsp = some (.ptr 0 0) → S.reg .r12 = some (.var 12) →
      S.reg .rbp = some (.var 7) → S.reg .r15 = some (.var 15) → S.reg .rdi = some (.ptr 1 0) →
      Eventually ρ.tr (Post ρ k r.c r.aa r.ab r.ac r.s) st1 :=
    fun hobs hnw hm hfull hpc hok hrsp h12 hbp h15 hrdi ↦
      AtP.callGrow Y hG P hA KO_ok G0_ok hg M ((Y.room.uses (n := 2) (k := 0) (r := 1) (j := 0) (.slot r.s r.ac)).mono (by decide) (Nat.le_refl _))
        (hfe hfull ▸ hcapW) hm hpc hok ⟨rfl, rfl, rfl, rfl⟩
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
    exact evGrow (obs_over_unw hown hun) (by rw [hfst, hun]; decide) hm hc.1 hpc hok hrsp h12 hbp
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
      hm hc.1 hpc hok hrsp h12 hbp h15 hrdi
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
      hm hc.1 hpc hok hrsp h12 hbp h15 hrdi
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
      c.rt c.S) (hroom : Room ρ c.s 2 1) : ObsCSpec ρ k c := by
  intro aa ab ac m H hF haa hab hac hBP hfit
  refine Eventually.bindR (entry_spec hR hIn hp H hF haa hab hac hBP hfit) fun st ⟨hpc, hOA⟩ ↦ ?_
  obtain ⟨d, pc⟩ := st
  dsimp only at hpc hOA
  subst hpc
  let r : PC := ⟨c, aa, ab, ac, c.s, d⟩
  have P : r.Pre := ⟨H, hF, hOA⟩
  have Y : r.Run ρ := ⟨hR, hFu, hIn, .refl _, hroom⟩
  have hA := PC.entry_at (k := k) P (Q := QC0 r) ⟨PC.gC0_gh P, hOA.toMulMid⟩
  exact from_C0 Y hp P hO hA (from_P2 Y hp P) (from_KO Y hp P hG)

#guard_axioms obsC_spec

end

end ProverX64V3Clmul.Execute.SegWalk.Arith.Back.ObsC

module

public import ProverX64V3Clmul.Execute.SegRun.Worker.Steps33

/-!
# The segment worker (x86-64): the output decided (nodes 35, 36, 40, 41, 42)

Each step ends at `fr1` (both cursors' blocks to free, `n ≠ 0`) or `free2` (none, `n = 0`), with
the output's tag in ghost 165 (`Decided`): `Some(out)`'s first word from `mc3`, `None` (`-1`)
from the drops and the error's frees. An error's site's and message's blocks are freed first
(`free_call`).

- `mc3_step` (35), `dropOk_step` (36), `dropE_step` (40), `fE1_step` (41), `fE2_step` (42).
-/

namespace ProverX64V3Clmul.Execute.SegRun.Worker

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier (VecHdr InRegions Region VecHdrAt)
open ProverAsm.Model.Execute (Plan WalkState GPowTable Cell ExecError)
open ProverAsm.Model.Segments (Prediction Arg SegOut SharedGPowTable segOut segMachine)
open ProverX64V3Clmul.Execute.SegRun
open ProverX64V3Clmul.Execute.ExecuteRunClosure0 (code)

public section

variable {T : Type}

/-- A cut's facts weakened to `P'`. -/
theorem At2.withP [Host] {k : Nat} {m0 : MachineData} {fsz : Nat} {Out : BitVec 64 → Prop}
    {H : (Nat → BitVec 64) → BitVec 64 → Prop} {B : Cut2}
    {P P' : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 fsz Out H B P g st) (h : P g st.data → P' g st.data) :
    At2 k m0 fsz Out H B P' g st :=
  { hA with p := h hA.p }

/-- `n ≠ 0` from the test `n = 0` failing. -/
theorem nn_pos {c : Call T} {b : Bool} (h : c.nn = 0 ↔ b = true) (hb : b = false) : 0 < c.nn :=
  Nat.pos_of_ne_zero fun h0 ↦ absurd (h.mp h0) (by rw [hb]; decide)

/-! ## The tests -/

section
variable [Kraken.Labels]

/-- The test `n = 0` (ghost 39). -/
theorem cond_n {c : Call T} {E : Env} (h39 : E.vars 39 = BitVec.ofNat 64 c.nn)
    (hlt : c.nn < 2 ^ 60) {b : Bool}
    (h : (SBool.cmp .eq .W64 (.bin .and .W64 (.var 39) (.var 39)) (.lit 0)).eval E = b) :
    c.nn = 0 ↔ b = true := by
  rw [← h, nz_eval (x := .var 39) h39 (Nat.lt_trans hlt (by decide)), decide_eq_true_iff]

/-- The test `n ≠ 0` (ghost 39). -/
theorem cond_nn {c : Call T} {E : Env} (h39 : E.vars 39 = BitVec.ofNat 64 c.nn)
    (hlt : c.nn < 2 ^ 60) {b : Bool}
    (h : (SBool.not (.cmp .eq .W64 (.bin .and .W64 (.var 39) (.var 39)) (.lit 0))).eval E = b) :
    c.nn = 0 ↔ b = false := by
  rw [← h]
  show _ ↔ (!(SBool.cmp .eq .W64 (.bin .and .W64 (.var 39) (.var 39)) (.lit 0)).eval E) = false
  rw [nz_eval (x := .var 39) h39 (Nat.lt_trans hlt (by decide)), Bool.not_eq_false',
    decide_eq_true_iff]

/-- The test `(ghost 150) = -1`. -/
theorem cond_ok {E : Env} {g : Nat → BitVec 64} (hv : E.vars 150 = g 150) {b : Bool}
    (h : (SBool.cmp .eq .W64 (.var 150) (.lit 18446744073709551615)).eval E = b) :
    g 150 = BitVec.ofNat 64 (2 ^ 64 - 1) ↔ b = true := by
  subst h
  simp only [SBool.eval, CmpOp.apply, Sym.eval, low_W64, hv, beq_iff_eq]
  rfl

/-- The test `(ghost j) = 0`, as `x & x = 0` or `x = 0`. -/
theorem cond_zero {E : Env} {g : Nat → BitVec 64} {j : Nat} (hv : E.vars j = g j) {b : Bool}
    (h : (SBool.cmp .eq .W64 (.bin .and .W64 (.var j) (.var j)) (.lit 0)).eval E = b) :
    g j = 0 ↔ b = true := by
  subst h
  simp only [SBool.eval, CmpOp.apply, Sym.eval, BinOp.apply, low_W64, ext_W64, BitVec.and_self,
    hv, beq_iff_eq]
  rfl

theorem cond_zero' {E : Env} {g : Nat → BitVec 64} {j : Nat} (hv : E.vars j = g j) {b : Bool}
    (h : (SBool.cmp .eq .W64 (.var j) (.lit 0)).eval E = b) : g j = 0 ↔ b = true := by
  subst h
  simp only [SBool.eval, CmpOp.apply, Sym.eval, low_W64, hv, beq_iff_eq]
  rfl

/-- The test of a `Witness` fault's tag (ghost 153's low `u32`, `5`). -/
theorem cond_tag {E : Env} {g : Nat → BitVec 64} (hv : E.vars 153 = g 153) {b : Bool}
    (h : (SBool.not (.cmp .eq .W32 (.un (.bytes 0 4) .W64 (.var 153)) (.lit 5))).eval E = b) :
    (g 153).toNat % 2 ^ 32 = 5 ↔ b = false := by
  subst h
  simp only [SBool.eval, CmpOp.apply, Sym.eval, UnOp.apply, hv, Sym.bytesOf, low]
  rw [Bool.not_eq_false', beq_iff_eq, ← BitVec.toNat_inj]
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  simp [Width.bits]

end

/-! ## The output decided -/

section
variable [GPowTable T] [SharedGPowTable T] [Kraken.Labels] {c : Call T}

/-- A block of the segment's is not at address `0`. -/
theorem InSeg.ne_zero {g : Nat → BitVec 64} {cc : Nat} {xb : List Region} {F : Option (Nat → Cell)}
    {d : MachineData} (h : InSeg c g cc xb F d) {b : Region} (hb : b ∈ xb) : b.1 ≠ 0 := by
  obtain ⟨-, -, -, -, σ', bl, hmid⟩ := h
  exact (hmid.rt.at'.2.1.2.2 b ((hmid.rt.live b).mpr (.inl (List.mem_append_left _ hb)))).2.2.1

omit [GPowTable T] [SharedGPowTable T] [Kraken.Labels] in
/-- The cursors' blocks with `n = 0`: none. -/
theorem CursB.nil {g : Nat → BitVec 64} {cb : List Region} (h : CursB c g cb) (hn : c.nn = 0) :
    cb = [] := h.elim (fun h ↦ h.2) fun h ↦ absurd hn (by omega)

end

section
variable [GPowTable T] [SharedGPowTable T] {c : Call T} [Host] {k : Nat}

/-- **`None` decided**: from a later cut's leaf that writes nothing and sets the tag `-1`, to `fr1`
or `free2` (`B`, its cursors' blocks `cbOf` those left), the walk with no output. -/
theorem none_dec (he : c.Entry) {A B : Cut2} {j j' : Nat}
    {P : (Nat → BitVec 64) → MachineData → Prop}
    {cbOf : Nat → BitVec 64 → List Region → List Region} {g : Nat → BitVec 64}
    {st st' : MachineState} (hA : At2 k c.m0 frameSize c.Out (heap c j) A P g st) {S : SState}
    (hm : Match (A.envAt k g st.data) S st'.data) (hpc : st'.pc = Host.addrOf (k + B.i))
    (hok : edgeL [(165, noneTag)] A B 16 S [] = true) (hBrs : B.rs = segRs)
    (hal : B.aliases = segAl) (hbd : B.bounds = segBd) {cc : Nat} {cb : List Region}
    {r : Except ExecError (Bool × (WalkState T × SegOut))}
    {y : WalkState T × SegOut} {eb : List Region} (hseg : InSeg c g cc cb (cellsOf y) st.data)
    (hpost : PostG c g cb) (hgone : Gone c g cc r y eb)
    (hcb : cbOf c.nn (g 41) cb = cb) :
    At2 k c.m0 frameSize c.Out (heap c j') B (Pdec cbOf c)
      (gOf [(165, noneTag)] (A.envAt k g st.data)) st' := by
  set E := A.envAt k g st.data
  have hd : st'.data.dmem = st.data.dmem := hm.dmem_eq_ro hA.wf (mem_nil_of_edgeL hok)
  have hk : ∀ j ∈ keepIdx, gOf [(165, noneTag)] E j = g j := fun j hj ↦ gOf_keep (by decide) E j hj
  have hg : ∀ j, j ≠ 165 → gOf [(165, noneTag)] E j = g j := fun j hj ↦ by
    rw [gOf_none (by simp [hj])]; rfl
  have hpost' := hpost.keep (hg 39 (by decide)) (hg 41 (by decide)) (hg 42 (by decide))
  refine seg_nextN hA hm hpc hok hBrs hal hbd (hseg.gh.keep hk) hpost'.n hpost.nlt
    ⟨cc, cb, r, y, [], st.data.dmem, ?_, hpost', hgone.walk, ?_⟩
  · rw [List.nil_append, hg 41 (by decide), hcb]
    exact hseg.same he hd (hm.df.trans hseg.df) hk
  · rw [hgone.none]
    exact ⟨rfl, rfl⟩


/-- **`Some(out)` decided** (`mc3`, node 35): the tag its first word, to `fr1` or `free2`. -/
theorem mc3_step (he : c.Entry) {ρ : RunCfg} (hρ : On ρ c) (hp : Placed code k) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 frameSize c.Out (heap c 35) mc3 (Pmc3 c) g st) : Goal k ρ c 35 g st := by
  obtain ⟨-, -, -, -, -, -, -, ok7, ok8, -⟩ := ok_outs
  obtain ⟨cc, cb, r, y, bo, dw, hout, hpost, rfl, hna, himg, h164⟩ := hA.p
  set E := mc3.envAt k g st.data with hE
  have hg : ∀ j, j ≠ 165 → gOf [(165, .var 164)] E j = g j := fun j hj ↦ by
    rw [gOf_none (by simp [hj])]; rfl
  have hk : ∀ j ∈ keepIdx, gOf [(165, .var 164)] E j = g j := fun j hj ↦ gOf_keep (by decide) E j hj
  have hpost' := hpost.keep (hg 39 (by decide)) (hg 41 (by decide)) (hg 42 (by decide))
  -- the facts at `fr1` or `free2`, the cursors' blocks `cbOf` those left
  have dec : ∀ {B : Cut2} {j' : Nat} {cbOf : Nat → BitVec 64 → List Region → List Region}
      {S : SState} {st' : MachineState}, Match E S st'.data →
      st'.pc = Host.addrOf (k + B.i) → edgeL [(165, .var 164)] mc3 B 16 S [] = true →
      B.rs = segRs → B.aliases = segAl → B.bounds = segBd → cbOf c.nn (g 41) cb = cb →
      At2 k c.m0 frameSize c.Out (heap c j') B (Pdec cbOf c) (gOf [(165, .var 164)] E) st' :=
    fun {B j' cbOf S st'} hm hpc hok hrs hal hbd hcb ↦ by
      have hd : st'.data.dmem = st.data.dmem := hm.dmem_eq_ro hA.wf (mem_nil_of_edgeL hok)
      refine seg_nextN hA hm hpc hok hrs hal hbd (hout.seg.gh.keep hk) hpost'.n hpost.nlt
        ⟨cc, cb, .ok (true, y), y, bo, dw, ?_, hpost', hout.walked.walk, ?_⟩
      · rw [hg 41 (by decide), hcb]
        exact hout.seg.same he hd (hm.df.trans hout.seg.df) hk
      · rw [segOut_kept hna]
        refine ⟨⟨true, rfl⟩, hout.walked.objs, (List.append_nil bo) ▸ hout.walked.disj,
          fun p hp ↦ by rw [hd]; exact hout.keep p (hp.imp_left fun ⟨b, hb, h⟩ ↦
            ⟨b, List.mem_append_left _ hb, h⟩), hout.walked.ro,
          fun i h1 h2 ↦ by rw [hd]; exact himg i h1 h2, ?_⟩
        exact ⟨h164, hout.walked.kept ⟨_, rfl⟩⟩
  refine At2.walkE hρ.ok hp hA (hρ.cut16 he hA rfl rfl (by decide) hout.seg.gh hout.seg.hi) wMc3 ⟨trivial, trivial, trivial⟩
    ⟨fun st' ⟨hm, hc, hpc⟩ ↦ ?_, fun st' ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  · have hn : c.nn = 0 := (cond_n hpost.n hpost.nlt hc.1).mpr rfl
    exact .done _ (.inr ⟨45, _, dec hm hpc ok8 rfl rfl rfl (by rw [hpost.curs.nil hn]; rfl),
      μ_lt (by decide) (by decide) (by decide) (by decide) (by decide) (hg 26 (by decide))⟩)
  · have hnn := nn_pos (cond_n hpost.n hpost.nlt hc.1) rfl
    exact .done _ (.inr ⟨43, _, At2.withP (B := fr1) (P := Pdec cbAll c) (P' := PdecN cbAll c) (dec hm hpc ok7 rfl rfl rfl rfl) fun h ↦ ⟨h, hnn⟩,
      μ_lt (by decide) (by decide) (by decide) (by decide) (by decide) (hg 26 (by decide))⟩)

/-- **An abandoned out dropped** (`dropOk`, node 36): `None`, to `fr1` or `free2`. -/
theorem dropOk_step (he : c.Entry) {ρ : RunCfg} (hρ : On ρ c) (hp : Placed code k) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 frameSize c.Out (heap c 36) dropOk (PdropOk c) g st) : Goal k ρ c 36 g st := by
  obtain ⟨-, -, -, -, -, -, -, -, -, ok9, ok10, -⟩ := ok_outs
  obtain ⟨cc, cb, r, y, hseg, hpost, hgone⟩ := hA.p
  have hg : gOf [(165, noneTag)] (dropOk.envAt k g st.data) 26 = g 26 := by
    rw [gOf_none (by simp)]; rfl
  refine At2.walkE hρ.ok hp hA (hρ.cut16 he hA rfl rfl (by decide) hseg.gh hseg.hi) wDropOk ⟨trivial, trivial, trivial⟩
    ⟨fun st' ⟨hm, hc, hpc⟩ ↦ ?_, fun st' ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  · have hnn : 0 < c.nn := Nat.pos_of_ne_zero fun h0 ↦
      absurd ((cond_nn hpost.n hpost.nlt hc.1).mp h0) (by decide)
    exact .done _ (.inr ⟨43, _, At2.withP (B := fr1) (P := Pdec cbAll c) (P' := PdecN cbAll c) (none_dec he hA hm hpc ok9 rfl rfl rfl hseg hpost hgone
      rfl) fun h ↦ ⟨h, hnn⟩,
      μ_lt (by decide) (by decide) (by decide) (by decide) (by decide) hg⟩)
  · have hn : c.nn = 0 := (cond_nn hpost.n hpost.nlt hc.1).mpr rfl
    exact .done _ (.inr ⟨45, _, none_dec he hA hm hpc ok10 rfl rfl rfl hseg hpost hgone
      (by rw [hpost.curs.nil hn]; rfl),
      μ_lt (by decide) (by decide) (by decide) (by decide) (by decide) hg⟩)

end

end

end ProverX64V3Clmul.Execute.SegRun.Worker

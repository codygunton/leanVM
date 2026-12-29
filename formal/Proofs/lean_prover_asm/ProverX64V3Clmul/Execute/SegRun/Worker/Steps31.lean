module

public import ProverX64V3Clmul.Execute.SegRun.Worker.OutKit

/-!
# The segment worker (x86-64): after `walk::<Segment>` (node 31)

`postWalk_step`: from `postWalk`, the walk's result decides the output. An error or `Ok(false)`
goes to `errO` (`PerrO`); `Ok(true)` copies the run out (`memcpy` to frame 888) and reaches `mc1`
(`Pmc1`), with the segment's `abandoned` byte (frame 488) in ghost 163.

- `ResG.keep`, `res_ok`, `res_err`: the walk's result from its ghosts (150, 151);
- `cond_res`, `cond_byte`: the walk's tests;
- `PostG.of_curs`: the facts past the walk from the head's.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Worker

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier (VecHdr InRegions Region)
open ProverAsm.Model.Execute (Plan WalkState GPowTable Cell ExecError)
open ProverAsm.Model.Segments (Prediction Arg SegOut SharedGPowTable)
open ProverX64V3Clmul.Execute.SegRun
open ProverX64V3Clmul.Execute.ExecuteRunClosure0 (code)

public section

variable {T : Type}

/-! ## The walk's result -/

/-- The result's ghosts (150 to 155) decide `ResG`. -/
theorem ResG.keep {g g' : Nat → BitVec 64} {r : Except ExecError (Bool × (WalkState T × SegOut))}
    {y : WalkState T × SegOut} {eb : List Region} (h : ResG g r y eb)
    (hk : ∀ j, 150 ≤ j → j ≤ 155 → g' j = g j) : ResG g' r y eb := by
  have e : errSite g' ++ errMsg g' = errSite g ++ errMsg g := by
    simp only [errSite, errMsg, hk 150 (by omega) (by omega), hk 151 (by omega) (by omega),
      hk 153 (by omega) (by omega), hk 154 (by omega) (by omega), hk 155 (by omega) (by omega)]
  unfold ResG at h ⊢
  split at h
  · rw [hk 150 (by omega) (by omega), hk 151 (by omega) (by omega)]; exact h
  · rw [hk 150 (by omega) (by omega), e]; exact h

/-- **`Ok`**: the result's first word `-1`. -/
theorem res_ok {g : Nat → BitVec 64} {r : Except ExecError (Bool × (WalkState T × SegOut))}
    {y : WalkState T × SegOut} {eb : List Region} (h : ResG g r y eb)
    (h150 : g 150 = BitVec.ofNat 64 (2 ^ 64 - 1)) :
    ∃ b, r = .ok (b, y) ∧ eb = [] ∧ (g 151).toNat % 256 = if b then 1 else 0 := by
  unfold ResG at h
  split at h
  · rename_i b y'
    obtain ⟨rfl, rfl, -, h⟩ := h
    exact ⟨b, rfl, rfl, h⟩
  · have := h.1
    rw [h150] at this
    exact absurd this (by decide)

/-- **An error**: the result's first word not `-1`. -/
theorem res_err {g : Nat → BitVec 64} {r : Except ExecError (Bool × (WalkState T × SegOut))}
    {y : WalkState T × SegOut} {eb : List Region} (h : ResG g r y eb)
    (h150 : g 150 ≠ BitVec.ofNat 64 (2 ^ 64 - 1)) : ∀ b y', r ≠ .ok (b, y') := by
  rintro b y' rfl
  exact h150 h.2.2.1

section
variable [Kraken.Labels]

/-- The test of the result's first word. -/
theorem cond_res {E : Env} {g : Nat → BitVec 64} (hv : E.vars 150 = g 150) {b : Bool}
    (h : (SBool.not (.cmp .eq .W64 (.var 150) (.lit 18446744073709551615))).eval E = b) :
    g 150 = BitVec.ofNat 64 (2 ^ 64 - 1) ↔ b = false := by
  subst h
  simp only [SBool.eval, CmpOp.apply, Sym.eval, low_W64, hv]
  cases hb : (g 150 == BitVec.ofNat 64 18446744073709551615)
  · simp only [Bool.not_false, Bool.true_eq_false, iff_false]
    intro he
    rw [he] at hb
    exact absurd hb (by decide)
  · simp only [Bool.not_true, iff_true]
    exact beq_iff_eq.mp hb

/-- The test of the result's `bool` (ghost 151's low byte). -/
theorem cond_byte {E : Env} {g : Nat → BitVec 64} (hv : E.vars 151 = g 151) {b : Bool}
    (h : (SBool.cmp .eq .W8 (.un (.bytes 0 1) .W64 (.var 151)) (.lit 0)).eval E = b) :
    (g 151).toNat % 256 = 0 ↔ b = true := by
  subst h
  simp only [SBool.eval, CmpOp.apply, Sym.eval, UnOp.apply, hv, Sym.bytesOf, low]
  rw [beq_iff_eq, ← BitVec.toNat_inj]
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  constructor <;> intro h <;> simp_all

omit [Kraken.Labels] in
/-- `zext` of a byte to 32 bits. -/
theorem zext8_ofNat {v : Nat} (hv : v < 256) :
    (UnOp.zext .W8).apply .W32 (BitVec.ofNat 64 v) = BitVec.ofNat 64 v := by
  apply BitVec.eq_of_toNat_eq
  simp only [UnOp.apply, ext, low, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  simp [Width.bits]
  omega

end

/-! ## The facts past the walk -/

/-- The cursors' blocks, past the walk. -/
theorem CursB.of_curs {c : Call T} {g : Nat → BitVec 64} {cc : Nat} {cb : List Region}
    {d : DataMem} (h : Curs c g cc cb d) : CursB c g cb :=
  h.imp (fun ⟨h1, _, _, h4⟩ ↦ ⟨h1, h4⟩) fun ⟨h1, h2, h3, h4, _⟩ ↦ ⟨h1, h2, h3, h4⟩

/-- The facts past the walk keep their ghosts (39, 41, 42). -/
theorem PostG.keep {c : Call T} {g g' : Nat → BitVec 64} {cb : List Region} (h : PostG c g cb)
    (h39 : g' 39 = g 39) (h41 : g' 41 = g 41) (h42 : g' 42 = g 42) : PostG c g' cb :=
  ⟨h39.trans h.n, h.nlt, by unfold CursB; rw [h41, h42]; exact h.curs⟩

/-! ## The step -/

variable [GPowTable T] [SharedGPowTable T] {c : Call T} [Host] {k : Nat}

/-- **After `walk::<Segment>`**: an error or `Ok(false)` to `errO`, else the run's copy to `mc1`. -/
theorem postWalk_step (he : c.Entry) {ρ : RunCfg} (hρ : On ρ c) (hp : Placed code k)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 frameSize c.Out (heap c 31) postWalk (PpW c) g st) : Goal k ρ c 31 g st := by
  obtain ⟨ok0, ok1, ok2, -⟩ := ok_outs
  obtain ⟨r0, r1, r2, r3, -⟩ := ok_outs_regs
  obtain ⟨cc, cb, r, y, bo, eb, hseg, hpred, hcurs, hw⟩ := hA.p
  set E := postWalk.envAt k g st.data with hE
  have hpost : PostG c g cb := ⟨hpred.n, hpred.nlt, CursB.of_curs hcurs⟩
  have hgk : ∀ σ : List (Nat × Sym), KeepsG σ = true → ∀ j ∈ keepIdx, gOf σ E j = g j :=
    fun σ h j hj ↦ gOf_keep h E j hj
  -- an error or `Ok(false)`: to `errO`, memory unchanged
  have toErr : ∀ {st' : MachineState} {S : SState}, Match E S st'.data →
      st'.pc = Host.addrOf (k + errO.i) → edgeL [] postWalk errO 16 S [] = true →
      (∀ y', r ≠ .ok (true, y')) →
      ∃ g', At2 k c.m0 frameSize c.Out (heap c 37) errO (PerrO c) g' st' ∧
        μ c 37 g' st'.data < μ c 31 g st.data := fun {st' S} hm hpc hok hne ↦ by
    have hd : st'.data.dmem = st.data.dmem := hm.dmem_eq_ro hA.wf (mem_nil_of_edgeL hok)
    have hdf : st'.data.df = false := hm.df.trans hseg.df
    refine ⟨_, seg_nextN hA hm hpc hok rfl rfl rfl (hseg.gh.keep (hgk [] rfl)) hpred.n hpred.nlt
      ⟨cc, cb, r, y, bo, eb, st.data.dmem, ⟨hseg.same he hd hdf (hgk [] rfl), hw,
        fun p _ ↦ by rw [hd], fun i _ ↦ by rw [hd]⟩, hpost, hne⟩,
      μ_lt (by decide) (by decide) (by decide) (by decide) (by decide) rfl⟩
  refine At2.walkE hρ.ok hp hA (hρ.cut16 he hA rfl rfl (by decide) hseg.gh hseg.hi) wPostWalk ⟨trivial, trivial, rfl, trivial⟩
    ⟨fun st' ⟨hm, hc, hpc⟩ ↦ ?_, fun st' ⟨hm, hc, hpc⟩ ↦ ?_, fun st1 ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  · -- an error
    have h150 : g 150 ≠ BitVec.ofNat 64 (2 ^ 64 - 1) := fun h ↦
      absurd ((cond_res rfl hc.1).mp h) (by decide)
    obtain ⟨g', hB, hμ⟩ := toErr hm hpc ok0 fun y' ↦ res_err hw.res h150 true y'
    exact .done _ (.inr ⟨37, g', hB, hμ⟩)
  · -- `Ok(false)`
    have h150 : g 150 = BitVec.ofNat 64 (2 ^ 64 - 1) := (cond_res rfl hc.2.1).mpr rfl
    have h151 : (g 151).toNat % 256 = 0 := (cond_byte rfl hc.1).mpr rfl
    obtain ⟨b, rfl, -, hb⟩ := res_ok hw.res h150
    have hb' : b = false := by cases b <;> simp_all
    subst hb'
    obtain ⟨g', hB, hμ⟩ := toErr hm hpc ok1 fun y' h ↦ by cases h
    exact .done _ (.inr ⟨37, g', hB, hμ⟩)
  · -- `Ok(true)`: the run copied out
    have h150 : g 150 = BitVec.ofNat 64 (2 ^ 64 - 1) := (cond_res rfl hc.2.1).mpr rfl
    have h151 : ¬(g 151).toNat % 256 = 0 := fun h ↦ absurd ((cond_byte rfl hc.1).mp h) (by decide)
    obtain ⟨b, rfl, rfl, hb⟩ := res_ok hw.res h150
    have hb' : b = true := by cases b <;> simp_all
    subst hb'
    rw [List.append_nil] at hseg
    rw [show memcpyLim 459 = [(0, 888, 888 + 288)] from rfl] at ok2
    have hkeep : KeepsG [(163, .un (.zext .W8) .W32 (.load 0 488 1))] = true := by decide
    have hgC : ∀ d j, j ≠ 163 → gC [(163, .un (.zext .W8) .W32 (.load 0 488 1))] [] [] E d j =
        g j := fun d j hj ↦ by
      show gOf _ E j = _
      rw [gOf_none (by simp [hj])]; rfl
    have h0 := region0 (B := postWalk) rfl hA
    have hseg0 : OutAt' c g cc (.ok (true, y)) y bo [] (bo ++ cb) st.data.dmem st.data :=
      ⟨hseg, hw, fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩
    refine (copy_call (A := postWalk) (B := mc1) (j' := 32) (P' := Pmc1 c) (t := 888) (s := 496) (n := 288) he hρ hA rfl rfl rfl rfl rfl hm hpc ok2
      r0 r1 r2 r3 (by decide) (by decide) (by decide) (by decide) (by decide) hseg
      (hseg.gh.keep fun j hj ↦ hgC _ j (by rintro rfl; exact absurd hj (by decide)))
      ((hgC _ 39 (by decide)).trans hpred.n) hpred.nlt
      fun st2 hk hs hcop hdf2 ↦ ?_).monoR fun st2 h ↦ .inr ⟨32, _, h,
        μ_lt (by decide) (by decide) (by decide) (by decide) (by decide) (hgC _ 26 (by decide))⟩
    set g2 := gC [(163, .un (.zext .W8) .W32 (.load 0 488 1))] [] [] E st2.data
    have hab : g2 163 = BitVec.ofNat 64 (if y.2.2.1.abandoned then 1 else 0) := by
      obtain ⟨x, hx⟩ := hw.objs.seg
      have hwd : WordAt E.mem0 (c.fr.base + BitVec.ofNat 64 488) 1
          (if y.2.2.1.abandoned then 1 else 0) := by
        have := hx.abandoned
        rwa [show c.segF + 264#64 = c.fr.base + BitVec.ofNat 64 488 from addr_add _ _ _] at this
      show (Sym.un (.zext .W8) .W32 (.load 0 488 1)).eval E = _
      simp only [Sym.eval]
      rw [load_of (Env.base_eq h0) hwd, zext8_ofNat (by split <;> decide)]
    refine ⟨cc, cb, .ok (true, y), y, bo, st.data.dmem,
      hseg0.frame he (fun b hb ↦ List.mem_append_left _ (by simpa using hb)) hk hs (fun q h ↦ h.frame he (by decide)) (fun i hi ↦ ?_) hdf2
        (fun j hj ↦ hgC _ j (by rintro rfl; exact absurd hj (by decide)))
        (hw.res.keep fun j h1 h2 ↦ hgC _ j (by omega)),
      hpost.keep (hgC _ 39 (by decide)) (hgC _ 41 (by decide)) (hgC _ 42 (by decide)), rfl, hab,
      fun i _ hi ↦ ?_⟩
    · rw [c.src_eq]
      have := srcOff_lt hi
      exact CopyW.not_fb he (by decide) (by omega) (by simp only [frameSize]; omega) (by omega)
    · have e1 : c.outF + BitVec.ofNat 64 i = c.fb 888 + BitVec.ofNat 64 i := rfl
      rw [e1, hcop i hi, c.src_eq, addr_add]
      simp only [srcOff, show i < 288 from hi, ↓reduceIte]

end

end ProverX64V3Clmul.Execute.SegRun.Worker

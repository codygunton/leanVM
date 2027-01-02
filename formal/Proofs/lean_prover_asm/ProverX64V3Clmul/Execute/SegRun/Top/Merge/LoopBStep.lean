module

public import ProverX64V3Clmul.Execute.SegRun.Top.Fences
public import ProverX64V3Clmul.Runtime.AllocAbort
public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.LoopBWin

/-!
# `merge`'s head in `segments::run` (x86-64): the B copy loops, from `cAllocB` to `cCmp`

`start_of(r).cursors` into `B` (`segments.rs:374`): from `cAllocB` (`HeadBP`, `allocB_step`) the
run stops on a null `B`, else it enters the loop of sixteen (`cVecB16`, `len ≥ 17`), of four
(`cVecB4`, `5 ≤ len < 17`) or of one (`cOneB`) at entry `0` (`allocB_loops`); each leaf of
`wVecB16`, `wVecB4` and `wOneB` stores the streams' cursors (`store_pair`, `LoopB.step`) and goes
on (`loopB_next`) or, all `len` entries filled, reaches `cCmp` with `CmpBP` (`LoopB.cmp`,
`out_next`). `vecB16_loop`, `vecB4_loop`, `oneB_loop` and `allocB_toCmp` close the loops by their
remaining entries; `cmpB_at` gives `CmpBP` at `cCmp` from `steps_walk`'s leaf with no streams.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Merge

open ProverX64V3Clmul.Runtime (AllocAbort)
open ProverX64V3Clmul.Execute.SegmentsRun (code)

open ProverAsm.Statement (allocFailureEntries)

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime

open ProverAsm.Statement.TranscriptTier

open ProverAsm.Model.Execute (WalkState)

open ProverAsm.Model.Hints (GPow)

open ProverAsm.Model.Segments (Prediction Arg)

open ProverX64V3Clmul.Hints (GPowHdr inRange_off0)

open ProverX64V3Clmul.Trace (ofNat_toNat')

open ProverAsm.Commit.X64 (InRange.exists)

open ProverX64V3Clmul.Execute.SegRun (slot)

public section

/-! ## The ghosts' values -/

/-- Stream `v`'s offset, `(v + 4 v) 8 = 40 v` (`lea (%rax,%rax,4)`, `shl $3`). -/
theorem stride40_eval (v : Nat) :
    BinOp.apply .mul .W64 (BinOp.apply .add .W64 (BitVec.ofNat 64 v)
      (BinOp.apply .mul .W64 (BitVec.ofNat 64 v) (BitVec.ofNat 64 4))) (BitVec.ofNat 64 8) =
      BitVec.ofNat 64 (40 * v) := by
  rw [Trace.mul_apply, Trace.add_apply, ← BitVec.ofNat_add, Trace.mul_apply]
  congr 1
  omega

/-- **A window's alias** from the edge's ghosts: the window's base `a` is RDX's `b` less `k`. -/
theorem alias_sub {a b : BitVec 64} {k : Nat} (h : a = BinOp.apply .sub .W64 b (BitVec.ofNat 64 k)) :
    b = a + BitVec.ofNat 64 k := by
  rw [h, sub_apply64, BitVec.sub_add_cancel]

/-- A difference that does not wrap. -/
theorem sub_ofNat_toNat {x : BitVec 64} {r : Nat} (hr : r ≤ x.toNat) :
    (BinOp.apply .sub .W64 x (BitVec.ofNat 64 r)).toNat = x.toNat - r := by
  have hr64 : r < 2 ^ 64 := Nat.lt_of_le_of_lt hr x.isLt
  rw [sub_apply64, toNat_sub_of_le _ _ (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hr64]; exact hr),
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt hr64]

section

variable [Host] {c : Ctx} {s t yp : WalkState GPow} {p : Prediction Arg} {n j : Nat}
  {es' : List ProverAsm.Model.Trace.Emit} {bl own : List Region} {tb : Option GPowHdr}
  {lines : Nat → BitVec 64 × Nat}

/-! ## Into the loops -/

/-- **`wAllocB`'s leaves into the loops**: from `cAllocB` with `HeadBP`, a null `B` stops the run
(`hR`); otherwise the machine is at `cVecB16` with `VecB16P` (`k16`), at `cVecB4` with `VecB4P`
(`k4`) or at `cOneB` with `OneBP` (`k1`), entry `0`: `LoopB` with `cAllocB`'s memory as `d0`, the
streams' block (`HeadB.strWin`: the streams' pointer and count output `j`'s words `8` and `16`,
ghosts `51` and `52`). -/
theorem allocB_loops [ObPin] (hp : PlacedBut 3626 code c.k) (hL : Layout c) {it : BitVec 64}
    {g : Nat → BitVec 64} (hg : BaseG c it g) {st : MachineState}
    (hA : At2 c.k c.m0 Serial.frameSize (Out c) NoH cAllocB
      (HeadBP c s t yp p n j es' bl own tb lines) g st c.rel)
    {R : MachineState → Prop} (hR : ∀ st', AllocAbort st' → R st')
    (k16 : ∀ (g' : Nat → BitVec 64) (st' : MachineState), BaseG c it g' →
      At2 c.k c.m0 Serial.frameSize (Out c) NoH cVecB16 (VecB16P c s t yp p n j es' bl own tb lines)
        g' st' c.rel → Eventually (step1 Host.exe) R st')
    (k4 : ∀ (g' : Nat → BitVec 64) (st' : MachineState), BaseG c it g' →
      At2 c.k c.m0 Serial.frameSize (Out c) NoH cVecB4 (VecB4P c s t yp p n j es' bl own tb lines)
        g' st' c.rel → Eventually (step1 Host.exe) R st')
    (k1 : ∀ (g' : Nat → BitVec 64) (st' : MachineState), BaseG c it g' →
      At2 c.k c.m0 Serial.frameSize (Out c) NoH cOneB (OneBP c s t yp p n j es' bl own tb lines)
        g' st' c.rel → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  obtain ⟨g50, h52, hdf, hNF, σ', ab, bb, hbb, hH, hAE, hlo, hoff⟩ := hA.p
  have hrax : reg st.data .rax = g 73 := hA.m.regs .rax (.var 73) rfl
  have hR0 : cAllocB.regions g = Top.baseRegions c ++ [(g 45, 584)] :=
    hg.regions 2339 ((.rax, .var 73) :: startRegs) hw [outR] [outAl] [] [] [] 0 [] [] []
  have hb0 : (cAllocB.envAt c.k g st.data).base 0 = c.R - 8#64 := (sc_at hA rfl).2
  have hb13 : (cAllocB.envAt c.k g st.data).base 13 = g 45 :=
    Env.base_eq (n := 584) (show (cAllocB.regions g)[13]? = _ by rw [hR0]; rfl)
  -- output `j`'s address at the frame's word `176` is ghost `45` (the alias `outAl`)
  obtain ⟨_, _, _, _, ob, _, -, -, -, -, -, -, -, -, -, -, -, -, -, h176'⟩ := hH.model
  have e45 : g 45 = slot ob j := by
    have e := hA.m.aliases (fl 176 8) 13 0 rfl
    have l : (cAllocB.envAt c.k g st.data).load 0 (176 + 8) 8 =
        BitVec.ofNat 64 (slot ob j).toNat := frame_load hb0 h176'
    rw [← ofNat_toNat' (slot ob j), ← l, ← hb13]
    exact (e.trans (BitVec.add_zero _)).symm
  have h176 : WordAt st.data.dmem (c.R + 176#64) 8 (g 45).toNat := by
    rw [e45]
    exact h176'
  -- the streams' pointer and count, output `j`'s words `8` and `16` (`outW`)
  have h51w : WordAt st.data.dmem (g 45 + 8#64) 8 (g 51).toNat :=
    wordAt_of_digits (g 51).isLt fun i hi ↦ by
      have k : st.data.dmem.get? ((cAllocB.envAt c.k g st.data).base 13 +
          BitVec.ofNat 64 (8 + i)) = some (Sym.byteOf (g 51) i) :=
        sc_known hA (w := ⟨13, 8, 8, .var 51⟩) (by decide) (j := i) hi
      rw [hb13, BitVec.ofNat_add, ← BitVec.add_assoc] at k
      rw [k]
      show some (UInt8.ofNat ((g 51).toNat / 2 ^ (8 * i))) = _
      rw [Nat.pow_mul]
  have h52w : WordAt st.data.dmem (g 45 + 16#64) 8 (g 52).toNat :=
    wordAt_of_digits (g 52).isLt fun i hi ↦ by
      have k : st.data.dmem.get? ((cAllocB.envAt c.k g st.data).base 13 +
          BitVec.ofNat 64 (16 + i)) = some (Sym.byteOf (g 52) i) :=
        sc_known hA (w := ⟨13, 16, 8, .var 52⟩) (by decide) (j := i) hi
      rw [hb13, BitVec.ofNat_add, ← BitVec.add_assoc] at k
      rw [k]
      show some (UInt8.ofNat ((g 52).toNat / 2 ^ (8 * i))) = _
      rw [Nat.pow_mul]
  have hlen0 : 0 < (g 52).toNat :=
    Nat.pos_of_ne_zero fun h ↦ h52 (BitVec.eq_of_toNat_eq (by simp [h]))
  have hSW := hH.strWin hlen0 h176 h51w h52w
  have hbbB : g 73 ≠ 0 → bb = [(g 73, 8 * (g 52).toNat)] := fun hnz ↦ by
    rcases hbb with ⟨h0', -⟩ | ⟨-, rfl⟩
    · exact absurd (hrax.symm.trans h0') hnz
    · rw [hrax]
  -- `LoopB` at entry `0`, memory as at `cAllocB` (the leaves write nothing)
  have hLB0 : ∀ {S : SState} {st' : MachineState}, g 73 ≠ 0 →
      Match (cAllocB.envAt c.k g st.data) S st'.data →
      SameOutside st.data.dmem st'.data.dmem (InLim (cAllocB.envAt c.k g st.data) []) →
      LoopB c s t yp p n j es' bl own tb lines 0 g st'.data := fun hnz hm hso' ↦ by
    obtain rfl := hbbB hnz
    exact ⟨σ', ab, st.data.dmem, hnz, hH, hAE, hlo, hoff, hSW, hNF, h176, hm.kept_ro hA.wf,
      hso'.mono fun q hq ↦ (not_inLim_nil hq).elim, g50, Nat.zero_le _, BFill.zero⟩
  refine allocB_step hp hA hH.sofar hR
    (fun h0 ↦ (hbb.resolve_right fun h ↦ h.1 (hrax.trans h0)).2.2) (fun st' h17 hnz hm hso' hpc ↦ ?_)
    (fun st' h5 _ hnz hm hso' hpc ↦ ?_) (fun st' _ hnz hm hso' hpc ↦ ?_)
  · -- `cVecB16`, entry `0`
    have hσ : ∀ q ∈ wAllocB_σ1, 45 ≤ q.1 := by decide
    have hr16 := rest16_spec (L := (g 52).toNat) (by omega)
    have g74 : ((gOf wAllocB_σ1 (cAllocB.envAt c.k g st.data)) 74).toNat = 0 := rfl
    have e77 : (gOf wAllocB_σ1 (cAllocB.envAt c.k g st.data)) 77 =
        BitVec.ofNat 64 (rest 16 (g 52).toNat) := rest16_eval (cAllocB.envAt c.k g st.data)
    have h77 : ((gOf wAllocB_σ1 (cAllocB.envAt c.k g st.data)) 77).toNat = rest 16 (g 52).toNat := by
      rw [e77, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have e76 : (gOf wAllocB_σ1 (cAllocB.envAt c.k g st.data)) 76 =
        BinOp.apply .sub .W64 (g 52) (BitVec.ofNat 64 (rest 16 (g 52).toNat)) :=
      congrArg (BinOp.apply .sub .W64 (g 52)) (rest16_eval (cAllocB.envAt c.k g st.data))
    have h76 : ((gOf wAllocB_σ1 (cAllocB.envAt c.k g st.data)) 76).toNat =
        (g 52).toNat - rest 16 (g 52).toNat := by
      rw [e76]
      exact sub_ofNat_toNat hr16.2.2.1
    have w46 : (gOf wAllocB_σ1 (cAllocB.envAt c.k g st.data)) 46 =
        g 51 + BitVec.ofNat 64 (40 * 0) := by
      show BinOp.apply .sub .W64 (BinOp.apply .add .W64 (g 51) (BitVec.ofNat 64 632))
        (BitVec.ofNat 64 632) = _
      rw [sub_apply64, Trace.add_apply, BitVec.add_sub_cancel, Nat.mul_zero,
        show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
    have w47 : (gOf wAllocB_σ1 (cAllocB.envAt c.k g st.data)) 47 =
        g 73 + BitVec.ofNat 64 (8 * 0) := by
      show BinOp.apply .add .W64 (g 73)
        (BinOp.apply .mul .W64 (BitVec.ofNat 64 0) (BitVec.ofNat 64 8)) = _
      rw [Trace.mul_apply, Trace.add_apply, Nat.zero_mul]
    have hLB : LoopB c s t yp p n j es' bl own tb lines
        ((gOf wAllocB_σ1 (cAllocB.envAt c.k g st.data)) 74).toNat
        (gOf wAllocB_σ1 (cAllocB.envAt c.k g st.data)) st'.data := by
      rw [g74]
      exact (hLB0 hnz hm hso').congr rfl rfl rfl rfl rfl
    have _e52 : ((gOf wAllocB_σ1 (cAllocB.envAt c.k g st.data)) 52).toNat = (g 52).toNat := rfl
    exact k16 _ st' (hg.of_gOf hσ fun _ ↦ rfl) (loopB_next (B := cVecB16) (off := 632) (sw := 640)
      (sb := 128) (x := 0) hL hg hA hm rfl hpc hσ wAllocB_edges.1
      (fun a h ↦ (covered_cov (H := fun _ ↦ False) (H' := fun _ ↦ False) (fun _ _ ↦ rfl)
        wAllocB_cov.1 (fun _ h ↦ h) a h).elim .inl fun h ↦ .inr (.inl h))
      (by decide) (by decide) (by omega) (by omega) (alias_sub rfl) g74 w46 w47 hLB
      ⟨hLB, by rw [g74]; exact w46, by rw [g74]; exact w47, h17, h77, h76, by omega, by omega,
        hm.df.trans hdf⟩)
  · -- `cVecB4`, entry `0`
    have hσ : ∀ q ∈ wAllocB_σ2, 45 ≤ q.1 := by decide
    have hr4 := rest4_spec (L := (g 52).toNat) (by omega)
    have g74 : ((gOf wAllocB_σ2 (cAllocB.envAt c.k g st.data)) 74).toNat = 0 := rfl
    have e76 : (gOf wAllocB_σ2 (cAllocB.envAt c.k g st.data)) 76 =
        BinOp.apply .sub .W64 (g 52) (BitVec.ofNat 64 (rest 4 (g 52).toNat)) :=
      congrArg (BinOp.apply .sub .W64 (g 52)) (rest4_eval (cAllocB.envAt c.k g st.data))
    have h76 : ((gOf wAllocB_σ2 (cAllocB.envAt c.k g st.data)) 76).toNat =
        (g 52).toNat - rest 4 (g 52).toNat := by
      rw [e76]
      exact sub_ofNat_toNat hr4.2.2.1
    have w46 : (gOf wAllocB_σ2 (cAllocB.envAt c.k g st.data)) 46 =
        g 51 + BitVec.ofNat 64 (40 * 0) := by
      show BinOp.apply .sub .W64 (BinOp.apply .add .W64 (BitVec.ofNat 64 152) (g 51))
        (BitVec.ofNat 64 152) = _
      rw [sub_apply64, Trace.add_apply, BitVec.add_comm (BitVec.ofNat 64 152),
        BitVec.add_sub_cancel, Nat.mul_zero, show BitVec.ofNat 64 0 = 0#64 from rfl,
        BitVec.add_zero]
    have w47 : (gOf wAllocB_σ2 (cAllocB.envAt c.k g st.data)) 47 =
        g 73 + BitVec.ofNat 64 (8 * 0) := by
      show BinOp.apply .add .W64 (g 73)
        (BinOp.apply .mul .W64 (BitVec.ofNat 64 0) (BitVec.ofNat 64 8)) = _
      rw [Trace.mul_apply, Trace.add_apply, Nat.zero_mul]
    have hLB : LoopB c s t yp p n j es' bl own tb lines
        ((gOf wAllocB_σ2 (cAllocB.envAt c.k g st.data)) 74).toNat
        (gOf wAllocB_σ2 (cAllocB.envAt c.k g st.data)) st'.data := by
      rw [g74]
      exact (hLB0 hnz hm hso').congr rfl rfl rfl rfl rfl
    have _e52 : ((gOf wAllocB_σ2 (cAllocB.envAt c.k g st.data)) 52).toNat = (g 52).toNat := rfl
    exact k4 _ st' (hg.of_gOf hσ fun _ ↦ rfl) (loopB_next (B := cVecB4) (off := 152) (sw := 160)
      (sb := 32) (x := 0) hL hg hA hm rfl hpc hσ wAllocB_edges.2.1
      (fun a h ↦ (covered_cov (H := fun _ ↦ False) (H' := fun _ ↦ False) (fun _ _ ↦ rfl)
        wAllocB_cov.2.1 (fun _ h ↦ h) a h).elim .inl fun h ↦ .inr (.inl h))
      (by decide) (by decide) (by omega) (by omega) (alias_sub rfl) g74 w46 w47 hLB
      ⟨hLB, by rw [g74]; exact w46, by rw [g74]; exact w47, h5, h76, by omega, by omega,
        hm.df.trans hdf⟩)
  · -- `cOneB`, entry `0`
    have hσ : ∀ q ∈ wAllocB_σ3, 45 ≤ q.1 := by decide
    have g74 : ((gOf wAllocB_σ3 (cAllocB.envAt c.k g st.data)) 74).toNat = 0 := rfl
    have w46 : (gOf wAllocB_σ3 (cAllocB.envAt c.k g st.data)) 46 =
        g 51 + BitVec.ofNat 64 (40 * 0) := by
      show BinOp.apply .sub .W64 (BinOp.apply .add .W64 (BitVec.ofNat 64 32) (g 51))
        (BitVec.ofNat 64 32) = _
      rw [sub_apply64, Trace.add_apply, BitVec.add_comm (BitVec.ofNat 64 32),
        BitVec.add_sub_cancel, Nat.mul_zero, show BitVec.ofNat 64 0 = 0#64 from rfl,
        BitVec.add_zero]
    have w47 : (gOf wAllocB_σ3 (cAllocB.envAt c.k g st.data)) 47 =
        g 73 + BitVec.ofNat 64 (8 * 0) := by
      show BinOp.apply .add .W64 (g 73)
        (BinOp.apply .mul .W64 (BitVec.ofNat 64 0) (BitVec.ofNat 64 8)) = _
      rw [Trace.mul_apply, Trace.add_apply, Nat.zero_mul]
    have hLB : LoopB c s t yp p n j es' bl own tb lines
        ((gOf wAllocB_σ3 (cAllocB.envAt c.k g st.data)) 74).toNat
        (gOf wAllocB_σ3 (cAllocB.envAt c.k g st.data)) st'.data := by
      rw [g74]
      exact (hLB0 hnz hm hso').congr rfl rfl rfl rfl rfl
    have _e52 : ((gOf wAllocB_σ3 (cAllocB.envAt c.k g st.data)) 52).toNat = (g 52).toNat := rfl
    exact k1 _ st' (hg.of_gOf hσ fun _ ↦ rfl) (loopB_next (B := cOneB) (off := 32) (sw := 40)
      (sb := 8) (x := 0) hL hg hA hm rfl hpc hσ wAllocB_edges.2.2
      (fun a h ↦ (covered_cov (H := fun _ ↦ False) (H' := fun _ ↦ False) (fun _ _ ↦ rfl)
        wAllocB_cov.2.2 (fun _ h ↦ h) a h).elim .inl fun h ↦ .inr (.inl h))
      (by decide) (by decide) (by omega) (by omega) (alias_sub rfl) g74 w46 w47 hLB
      ⟨hLB, by rw [g74]; exact w46, by rw [g74]; exact w47, by omega, hm.df.trans hdf⟩)

/-! ## Sixteen at a time -/

/-- **`wVecB16`'s step** from `cVecB16` (`VecB16P`, entry `i`): sixteen entries stored, then
`cVecB16` at `i + 16` (`k16`) while below the loop's end `len - rest 16 len`; at its end `cOneB`
(`k1`, at most four entries left) or `cVecB4` (`k4`). -/
theorem vecB16_step [ObPin] (hp : PlacedBut 3626 code c.k) (hL : Layout c) {it : BitVec 64} {g : Nat → BitVec 64}
    (hg : BaseG c it g) {st : MachineState}
    (hA : At2 c.k c.m0 Serial.frameSize (Out c) NoH cVecB16
      (VecB16P c s t yp p n j es' bl own tb lines) g st c.rel)
    {R : MachineState → Prop}
    (k16 : ∀ (g' : Nat → BitVec 64) (st' : MachineState), BaseG c it g' →
      At2 c.k c.m0 Serial.frameSize (Out c) NoH cVecB16 (VecB16P c s t yp p n j es' bl own tb lines)
        g' st' c.rel → (g' 74).toNat = (g 74).toNat + 16 → g' 76 = g 76 →
        Eventually (step1 Host.exe) R st')
    (k4 : ∀ (g' : Nat → BitVec 64) (st' : MachineState), BaseG c it g' →
      At2 c.k c.m0 Serial.frameSize (Out c) NoH cVecB4 (VecB4P c s t yp p n j es' bl own tb lines)
        g' st' c.rel → Eventually (step1 Host.exe) R st')
    (k1 : ∀ (g' : Nat → BitVec 64) (st' : MachineState), BaseG c it g' →
      At2 c.k c.m0 Serial.frameSize (Out c) NoH cOneB (OneBP c s t yp p n j es' bl own tb lines)
        g' st' c.rel → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  obtain ⟨hLB, g46, g47, h17, h77, h76, hi16, hie, hdf⟩ := hA.p
  obtain ⟨i, hi⟩ : ∃ i, (g 74).toNat = i := ⟨_, rfl⟩
  rw [hi] at hLB g46 g47 hi16 hie
  have g74i : g 74 = BitVec.ofNat 64 i := by rw [← hi, ofNat_toNat']
  obtain ⟨_, ab, hH, -, -, -, -⟩ := hLB.now hL
  have hBx : (g 73, 8 * (g 52).toNat) ∈ ab ++ [(g 73, 8 * (g 52).toNat)] :=
    List.mem_append_right _ (List.mem_singleton_self _)
  have hnwB : NoWrap (g 73) (8 * (g 52).toNat) := hH.objs.1.1 _ (List.mem_append_right _ hBx)
  have hle64 : 8 * (g 52).toNat ≤ 2 ^ 64 := by
    unfold NoWrap at hnwB
    generalize (2 : Nat) ^ 64 = M at hnwB ⊢
    omega
  have hr16 := rest16_spec (L := (g 52).toNat) (by omega)
  have hR : cVecB16.regions g = Top.baseRegions c ++ [(g 45, 584), (g 46, 640), (g 47, 128)] :=
    hg.regions 2363 ((.r12, bS) :: (.rsi, .var 74) :: (.rdx, .var 75) :: (.rax, .var 76) ::
      (.rcx, .var 77) :: startRegs) hw [outR, (46, 640), (47, 128)]
      [outAl, (.var 75, 14, 632), (.bin .add .W64 bS (x8 (.var 74)), 15, 0)] [14] [] [] 0 [] [] []
  have h14 : (cVecB16.envAt c.k g st.data).regions[14]? = some (g 46, 640) :=
    show (cVecB16.regions g)[14]? = _ by rw [hR]; rfl
  have h15 : (cVecB16.envAt c.k g st.data).regions[15]? = some (g 47, 128) :=
    show (cVecB16.regions g)[15]? = _ by rw [hR]; rfl
  have e75 : g 75 = g 46 + BitVec.ofNat 64 632 := by
    have e := hA.m.aliases (.var 75) 14 ((632 : Nat) : Int) rfl
    rw [Env.base_eq h14, BitVec.ofInt_natCast] at e
    exact e
  have hnw47 : NoWrap (g 47) 128 := by
    rw [g47]
    exact noWrap_win hnwB (by decide) (by omega)
  have hwOut : ∀ q, InLim (cVecB16.envAt c.k g st.data) [(15, 0, 128)] q → Out c q :=
    fun q hq ↦ by
      obtain ⟨u, hu, rfl⟩ := InRange.exists (inLim_single h15 hnw47 hq)
      rw [g47, addr_add]
      exact hH.out_xb hL hBx (inRange_off0 (by omega))
  -- a leaf's sixteen stores
  have hleaf : ∀ (S : SState) (st' : MachineState), Match (cVecB16.envAt c.k g st.data) S st'.data →
      (∀ u < 16, ∀ k < 8, findWrite 15 (8 * u + k) S.mem = some (.load 14 (40 * u + 32) 8, k)) →
      writesWithin S [(15, 0, 128)] = true →
      Kept st.data.dmem st'.data.dmem ∧
      SameOutside st.data.dmem st'.data.dmem (fun q ↦ ∃ u < 8 * 16, q = g 47 + BitVec.ofNat 64 u) ∧
      ∀ u < 16, ∃ v, WordAt st.data.dmem (g 46 + BitVec.ofNat 64 (40 * u + 32)) 8 v ∧
        WordAt st'.data.dmem (g 47 + BitVec.ofNat 64 (8 * u)) 8 v := by
    intro S st' hm hst hww
    exact ⟨hm.kept_ro hA.wf, (hm.sameOutside_within hA.wf hww).mono fun q hq ↦
      InRange.exists (inLim_single h15 hnw47 hq),
      fun u hu ↦ store_pair hm hA.wf h14 h15 (by omega) (by omega) (hst u hu)⟩
  have hcv : ∀ {B : Cut2} {σ : List (Nat × Sym)} {st' : MachineState},
      (cVecB16.dirty ++ Serial.writable).all (covered σ [] cVecB16 B) = true →
      ∀ a, InLim (cVecB16.envAt c.k g st.data)
          (cVecB16.dirty ++ (Serial.writable ++ [(15, 0, 128)])) a ∨ NoH g a →
        InLim (B.envAt c.k (gOf σ (cVecB16.envAt c.k g st.data)) st'.data) B.dirty a ∨
          NoH (gOf σ (cVecB16.envAt c.k g st.data)) a ∨ Out c a :=
    fun hck ↦ cov_win (fun a h ↦ (covered_cov (H := fun _ ↦ False) (H' := fun _ ↦ False)
      (fun _ _ ↦ rfl) hck (fun _ h ↦ h) a (.inl h)).resolve_right id) hwOut
  have e1 : (Sym.bin .add .W64 (.lit 16) (.var 74)).eval (cVecB16.envAt c.k g st.data) =
      BitVec.ofNat 64 (i + 16) := by
    show BinOp.apply .add .W64 (BitVec.ofNat 64 16) (g 74) = _
    rw [Trace.add_apply, g74i, ← BitVec.ofNat_add, Nat.add_comm]
  have hx77 : ((Sym.var 77).eval (cVecB16.envAt c.k g st.data)).toNat < 2 ^ 32 := by
    show (g 77).toNat < 2 ^ 32
    omega
  -- at the loop's end, `i + 16` is the end
  have hend : ∀ {bb : Bool}, ((SBool.cmp .eq .W64 (.var 76)
      (.bin .add .W64 (.lit 16) (.var 74))).not.eval (cVecB16.envAt c.k g st.data) = bb) →
      bb = false → (g 76).toNat = i + 16 := fun hc hb ↦ by
    have h := (cond_nev hc).mpr hb
    rw [e1] at h
    rw [show g 76 = BitVec.ofNat 64 (i + 16) from h, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega)]
  refine At2.walkB hp hA wVecB16 ⟨trivial, trivial, trivial, trivial⟩
    ⟨fun st' ⟨hm, hc, hpc⟩ ↦ ?_, fun st' ⟨hm, hc, hpc⟩ ↦ ?_, fun st' ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  · -- `2363` again: the loop's end not reached
    have hne : (g 76).toNat ≠ i + 16 := fun e ↦ absurd ((cond_nev hc.1).mp (by
        show g 76 = (Sym.bin .add .W64 (.lit 16) (.var 74)).eval (cVecB16.envAt c.k g st.data)
        rw [e1, ← e, ofNat_toNat'])) (by decide)
    obtain ⟨hk', hso', hnew⟩ := hleaf _ st' hm wVecB16_stores.1 wVecB16_stores.2.2.2.1
    have hLB' := hLB.step g46 g47 (k := 16) (by omega) hk' hso' hnew
    have hσ : ∀ q ∈ wVecB16_σ0, 45 ≤ q.1 := by decide
    have g74' : ((gOf wVecB16_σ0 (cVecB16.envAt c.k g st.data)) 74).toNat = i + 16 := by
      show ((Sym.bin .add .W64 (.lit 16) (.var 74)).eval (cVecB16.envAt c.k g st.data)).toNat = _
      rw [e1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have w46 : (gOf wVecB16_σ0 (cVecB16.envAt c.k g st.data)) 46 =
        g 51 + BitVec.ofNat 64 (40 * (i + 16)) := by
      show BinOp.apply .sub .W64 (BinOp.apply .add .W64 (BitVec.ofNat 64 640) (g 75))
        (BitVec.ofNat 64 632) = _
      rw [sub_apply64, Trace.add_apply, e75, g46, show 40 * (i + 16) = 40 * i + 640 by omega,
        BitVec.ofNat_add]
      abel
    have w47 : (gOf wVecB16_σ0 (cVecB16.envAt c.k g st.data)) 47 =
        g 73 + BitVec.ofNat 64 (8 * (i + 16)) := by
      show BinOp.apply .add .W64 (g 73) (BinOp.apply .mul .W64
        (BinOp.apply .add .W64 (BitVec.ofNat 64 16) (g 74)) (BitVec.ofNat 64 8)) = _
      rw [g74i, Trace.add_apply (BitVec.ofNat 64 16), ← BitVec.ofNat_add, Trace.mul_apply,
        Trace.add_apply, Nat.add_comm 16 i, Nat.mul_comm (i + 16) 8]
    have hLBx : LoopB c s t yp p n j es' bl own tb lines (i + 16)
        (gOf wVecB16_σ0 (cVecB16.envAt c.k g st.data)) st'.data := hLB'.congr rfl rfl rfl rfl rfl
    have hLB'' : LoopB c s t yp p n j es' bl own tb lines
        ((gOf wVecB16_σ0 (cVecB16.envAt c.k g st.data)) 74).toNat
        (gOf wVecB16_σ0 (cVecB16.envAt c.k g st.data)) st'.data := by
      rw [g74']
      exact hLBx
    have _e52 : ((gOf wVecB16_σ0 (cVecB16.envAt c.k g st.data)) 52).toNat = (g 52).toNat := rfl
    have _e76 : ((gOf wVecB16_σ0 (cVecB16.envAt c.k g st.data)) 76).toNat = (g 76).toNat := rfl
    exact k16 _ st' (hg.of_gOf hσ fun _ ↦ rfl) (loopB_next (B := cVecB16) (off := 632) (sw := 640)
      (sb := 128) (x := i + 16) hL hg hA hm rfl hpc hσ wVecB16_edges.1 (hcv loopB_cov.1)
      (by decide) (by decide) (by omega) (by omega) (alias_sub rfl) g74' w46 w47 hLBx
      ⟨hLB'', by rw [g74']; exact w46, by rw [g74']; exact w47, h17, h77, h76, by omega, by omega,
        hm.df.trans hdf⟩) (by rw [g74', hi]) rfl
  · -- `2430` (`cOneB`): the loop's end (at most four entries left)
    have e76 := hend hc.2.1 rfl
    obtain ⟨hk', hso', hnew⟩ := hleaf _ st' hm wVecB16_stores.2.1 wVecB16_stores.2.2.2.2.1
    have hLB' := hLB.step g46 g47 (k := 16) (by omega) hk' hso' hnew
    have hσ : ∀ q ∈ wVecB16_σ1, 45 ≤ q.1 := by decide
    have g76i : g 76 = BitVec.ofNat 64 (i + 16) := by rw [← e76, ofNat_toNat']
    have g74' : ((gOf wVecB16_σ1 (cVecB16.envAt c.k g st.data)) 74).toNat = i + 16 := e76
    have w46 : (gOf wVecB16_σ1 (cVecB16.envAt c.k g st.data)) 46 =
        g 51 + BitVec.ofNat 64 (40 * (i + 16)) := by
      show BinOp.apply .sub .W64 (BinOp.apply .add .W64 (BitVec.ofNat 64 32)
        (BinOp.apply .add .W64 (g 51) (BinOp.apply .mul .W64 (BinOp.apply .add .W64 (g 76)
          (BinOp.apply .mul .W64 (g 76) (BitVec.ofNat 64 4))) (BitVec.ofNat 64 8))))
        (BitVec.ofNat 64 32) = _
      rw [g76i, stride40_eval, Trace.add_apply, Trace.add_apply, sub_apply64,
        BitVec.add_comm (BitVec.ofNat 64 32), BitVec.add_sub_cancel]
    have w47 : (gOf wVecB16_σ1 (cVecB16.envAt c.k g st.data)) 47 =
        g 73 + BitVec.ofNat 64 (8 * (i + 16)) := by
      show BinOp.apply .add .W64 (g 73) (BinOp.apply .mul .W64 (g 76) (BitVec.ofNat 64 8)) = _
      rw [g76i, Trace.mul_apply, Trace.add_apply, Nat.mul_comm (i + 16) 8]
    have hLBx : LoopB c s t yp p n j es' bl own tb lines (i + 16)
        (gOf wVecB16_σ1 (cVecB16.envAt c.k g st.data)) st'.data := hLB'.congr rfl rfl rfl rfl rfl
    have hLB'' : LoopB c s t yp p n j es' bl own tb lines
        ((gOf wVecB16_σ1 (cVecB16.envAt c.k g st.data)) 74).toNat
        (gOf wVecB16_σ1 (cVecB16.envAt c.k g st.data)) st'.data := by
      rw [g74']
      exact hLBx
    have _e52 : ((gOf wVecB16_σ1 (cVecB16.envAt c.k g st.data)) 52).toNat = (g 52).toNat := rfl
    exact k1 _ st' (hg.of_gOf hσ fun _ ↦ rfl) (loopB_next (B := cOneB) (off := 32) (sw := 40)
      (sb := 8) (x := i + 16) hL hg hA hm rfl hpc hσ wVecB16_edges.2.1 (hcv loopB_cov.2.1)
      (by decide) (by decide) (by omega) (by omega) (alias_sub rfl) g74' w46 w47 hLBx
      ⟨hLB'', by rw [g74']; exact w46, by rw [g74']; exact w47, by omega, hm.df.trans hdf⟩)
  · -- `2413` (`cVecB4`): the loop's end, more than four entries left
    have h4 : ¬ (g 77).toNat ≤ 4 := fun h ↦ absurd ((cond_le4 hx77 hc.1).mp h) (by decide)
    have e76 := hend hc.2.1 rfl
    have hr4 := rest4_spec (L := (g 52).toNat) (by omega)
    obtain ⟨hk', hso', hnew⟩ := hleaf _ st' hm wVecB16_stores.2.2.1 wVecB16_stores.2.2.2.2.2
    have hLB' := hLB.step g46 g47 (k := 16) (by omega) hk' hso' hnew
    have hσ : ∀ q ∈ wVecB16_σ2, 45 ≤ q.1 := by decide
    have g76i : g 76 = BitVec.ofNat 64 (i + 16) := by rw [← e76, ofNat_toNat']
    have g74' : ((gOf wVecB16_σ2 (cVecB16.envAt c.k g st.data)) 74).toNat = i + 16 := e76
    have w46 : (gOf wVecB16_σ2 (cVecB16.envAt c.k g st.data)) 46 =
        g 51 + BitVec.ofNat 64 (40 * (i + 16)) := by
      show BinOp.apply .sub .W64 (BinOp.apply .add .W64 (BitVec.ofNat 64 152)
        (BinOp.apply .add .W64 (g 51) (BinOp.apply .mul .W64 (BinOp.apply .add .W64 (g 76)
          (BinOp.apply .mul .W64 (g 76) (BitVec.ofNat 64 4))) (BitVec.ofNat 64 8))))
        (BitVec.ofNat 64 152) = _
      rw [g76i, stride40_eval, Trace.add_apply, Trace.add_apply, sub_apply64,
        BitVec.add_comm (BitVec.ofNat 64 152), BitVec.add_sub_cancel]
    have w47 : (gOf wVecB16_σ2 (cVecB16.envAt c.k g st.data)) 47 =
        g 73 + BitVec.ofNat 64 (8 * (i + 16)) := by
      show BinOp.apply .add .W64 (g 73) (BinOp.apply .mul .W64 (g 76) (BitVec.ofNat 64 8)) = _
      rw [g76i, Trace.mul_apply, Trace.add_apply, Nat.mul_comm (i + 16) 8]
    have e76' : (gOf wVecB16_σ2 (cVecB16.envAt c.k g st.data)) 76 =
        BinOp.apply .sub .W64 (g 52) (BitVec.ofNat 64 (rest 4 (g 52).toNat)) :=
      congrArg (BinOp.apply .sub .W64 (g 52)) (rest4_eval (cVecB16.envAt c.k g st.data))
    have h76' : ((gOf wVecB16_σ2 (cVecB16.envAt c.k g st.data)) 76).toNat =
        (g 52).toNat - rest 4 (g 52).toNat := by
      rw [e76']
      exact sub_ofNat_toNat hr4.2.2.1
    have hLBx : LoopB c s t yp p n j es' bl own tb lines (i + 16)
        (gOf wVecB16_σ2 (cVecB16.envAt c.k g st.data)) st'.data := hLB'.congr rfl rfl rfl rfl rfl
    have hLB'' : LoopB c s t yp p n j es' bl own tb lines
        ((gOf wVecB16_σ2 (cVecB16.envAt c.k g st.data)) 74).toNat
        (gOf wVecB16_σ2 (cVecB16.envAt c.k g st.data)) st'.data := by
      rw [g74']
      exact hLBx
    have _e52 : ((gOf wVecB16_σ2 (cVecB16.envAt c.k g st.data)) 52).toNat = (g 52).toNat := rfl
    exact k4 _ st' (hg.of_gOf hσ fun _ ↦ rfl) (loopB_next (B := cVecB4) (off := 152) (sw := 160)
      (sb := 32) (x := i + 16) hL hg hA hm rfl hpc hσ wVecB16_edges.2.2 (hcv loopB_cov.2.2.1)
      (by decide) (by decide) (by omega) (by omega) (alias_sub rfl) g74' w46 w47 hLBx
      ⟨hLB'', by rw [g74']; exact w46, by rw [g74']; exact w47, by omega, h76', by omega,
        by omega, hm.df.trans hdf⟩)

/-! ## Four at a time -/

/-- **`wVecB4`'s step** from `cVecB4` (`VecB4P`, entry `i`): four entries stored, then `cVecB4`
at `i + 4` (`k4`) while below the loop's end `len - rest 4 len`; at its end `cOneB` (`k1`). -/
theorem vecB4_step [ObPin] (hp : PlacedBut 3626 code c.k) (hL : Layout c) {it : BitVec 64} {g : Nat → BitVec 64}
    (hg : BaseG c it g) {st : MachineState}
    (hA : At2 c.k c.m0 Serial.frameSize (Out c) NoH cVecB4
      (VecB4P c s t yp p n j es' bl own tb lines) g st c.rel)
    {R : MachineState → Prop}
    (k4 : ∀ (g' : Nat → BitVec 64) (st' : MachineState), BaseG c it g' →
      At2 c.k c.m0 Serial.frameSize (Out c) NoH cVecB4 (VecB4P c s t yp p n j es' bl own tb lines)
        g' st' c.rel → (g' 74).toNat = (g 74).toNat + 4 → g' 76 = g 76 →
        Eventually (step1 Host.exe) R st')
    (k1 : ∀ (g' : Nat → BitVec 64) (st' : MachineState), BaseG c it g' →
      At2 c.k c.m0 Serial.frameSize (Out c) NoH cOneB (OneBP c s t yp p n j es' bl own tb lines)
        g' st' c.rel → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  obtain ⟨hLB, g46, g47, h5, h76, hi4, hie, hdf⟩ := hA.p
  obtain ⟨i, hi⟩ : ∃ i, (g 74).toNat = i := ⟨_, rfl⟩
  rw [hi] at hLB g46 g47 hi4 hie
  have g74i : g 74 = BitVec.ofNat 64 i := by rw [← hi, ofNat_toNat']
  obtain ⟨_, ab, hH, -, -, -, -⟩ := hLB.now hL
  have hBx : (g 73, 8 * (g 52).toNat) ∈ ab ++ [(g 73, 8 * (g 52).toNat)] :=
    List.mem_append_right _ (List.mem_singleton_self _)
  have hnwB : NoWrap (g 73) (8 * (g 52).toNat) := hH.objs.1.1 _ (List.mem_append_right _ hBx)
  have hle64 : 8 * (g 52).toNat ≤ 2 ^ 64 := by
    unfold NoWrap at hnwB
    generalize (2 : Nat) ^ 64 = M at hnwB ⊢
    omega
  have hr4 := rest4_spec (L := (g 52).toNat) (by omega)
  have hR : cVecB4.regions g = Top.baseRegions c ++ [(g 45, 584), (g 46, 160), (g 47, 32)] :=
    hg.regions 2413 ((.r12, bS) :: (.rcx, .var 74) :: (.rdx, .var 75) :: (.rax, .var 76) ::
      startRegs) hw [outR, (46, 160), (47, 32)]
      [outAl, (.var 75, 14, 152), (.bin .add .W64 bS (x8 (.var 74)), 15, 0)] [14] [] [] 0 [] [] []
  have h14 : (cVecB4.envAt c.k g st.data).regions[14]? = some (g 46, 160) :=
    show (cVecB4.regions g)[14]? = _ by rw [hR]; rfl
  have h15 : (cVecB4.envAt c.k g st.data).regions[15]? = some (g 47, 32) :=
    show (cVecB4.regions g)[15]? = _ by rw [hR]; rfl
  have e75 : g 75 = g 46 + BitVec.ofNat 64 152 := by
    have e := hA.m.aliases (.var 75) 14 ((152 : Nat) : Int) rfl
    rw [Env.base_eq h14, BitVec.ofInt_natCast] at e
    exact e
  have hnw47 : NoWrap (g 47) 32 := by
    rw [g47]
    exact noWrap_win hnwB (by decide) (by omega)
  have hwOut : ∀ q, InLim (cVecB4.envAt c.k g st.data) [(15, 0, 32)] q → Out c q :=
    fun q hq ↦ by
      obtain ⟨u, hu, rfl⟩ := InRange.exists (inLim_single h15 hnw47 hq)
      rw [g47, addr_add]
      exact hH.out_xb hL hBx (inRange_off0 (by omega))
  -- a leaf's four stores
  have hleaf : ∀ (S : SState) (st' : MachineState), Match (cVecB4.envAt c.k g st.data) S st'.data →
      (∀ u < 4, ∀ k < 8, findWrite 15 (8 * u + k) S.mem = some (.load 14 (40 * u + 32) 8, k)) →
      writesWithin S [(15, 0, 32)] = true →
      Kept st.data.dmem st'.data.dmem ∧
      SameOutside st.data.dmem st'.data.dmem (fun q ↦ ∃ u < 8 * 4, q = g 47 + BitVec.ofNat 64 u) ∧
      ∀ u < 4, ∃ v, WordAt st.data.dmem (g 46 + BitVec.ofNat 64 (40 * u + 32)) 8 v ∧
        WordAt st'.data.dmem (g 47 + BitVec.ofNat 64 (8 * u)) 8 v := by
    intro S st' hm hst hww
    exact ⟨hm.kept_ro hA.wf, (hm.sameOutside_within hA.wf hww).mono fun q hq ↦
      InRange.exists (inLim_single h15 hnw47 hq),
      fun u hu ↦ store_pair hm hA.wf h14 h15 (by omega) (by omega) (hst u hu)⟩
  have hcv : ∀ {B : Cut2} {σ : List (Nat × Sym)} {st' : MachineState},
      (cVecB4.dirty ++ Serial.writable).all (covered σ [] cVecB4 B) = true →
      ∀ a, InLim (cVecB4.envAt c.k g st.data)
          (cVecB4.dirty ++ (Serial.writable ++ [(15, 0, 32)])) a ∨ NoH g a →
        InLim (B.envAt c.k (gOf σ (cVecB4.envAt c.k g st.data)) st'.data) B.dirty a ∨
          NoH (gOf σ (cVecB4.envAt c.k g st.data)) a ∨ Out c a :=
    fun hck ↦ cov_win (fun a h ↦ (covered_cov (H := fun _ ↦ False) (H' := fun _ ↦ False)
      (fun _ _ ↦ rfl) hck (fun _ h ↦ h) a (.inl h)).resolve_right id) hwOut
  have e1 : (Sym.bin .add .W64 (.lit 4) (.var 74)).eval (cVecB4.envAt c.k g st.data) =
      BitVec.ofNat 64 (i + 4) := by
    show BinOp.apply .add .W64 (BitVec.ofNat 64 4) (g 74) = _
    rw [Trace.add_apply, g74i, ← BitVec.ofNat_add, Nat.add_comm]
  refine At2.walkB hp hA wVecB4 ⟨trivial, trivial, trivial⟩
    ⟨fun st' ⟨hm, hc, hpc⟩ ↦ ?_, fun st' ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  · -- `2413` again: the loop's end not reached
    have hne : (g 76).toNat ≠ i + 4 := fun e ↦ absurd ((cond_nev hc.1).mp (by
        show g 76 = (Sym.bin .add .W64 (.lit 4) (.var 74)).eval (cVecB4.envAt c.k g st.data)
        rw [e1, ← e, ofNat_toNat'])) (by decide)
    obtain ⟨hk', hso', hnew⟩ := hleaf _ st' hm wVecB4_stores.1 wVecB4_stores.2.2.1
    have hLB' := hLB.step g46 g47 (k := 4) (by omega) hk' hso' hnew
    have hσ : ∀ q ∈ wVecB4_σ0, 45 ≤ q.1 := by decide
    have g74' : ((gOf wVecB4_σ0 (cVecB4.envAt c.k g st.data)) 74).toNat = i + 4 := by
      show ((Sym.bin .add .W64 (.lit 4) (.var 74)).eval (cVecB4.envAt c.k g st.data)).toNat = _
      rw [e1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have w46 : (gOf wVecB4_σ0 (cVecB4.envAt c.k g st.data)) 46 =
        g 51 + BitVec.ofNat 64 (40 * (i + 4)) := by
      show BinOp.apply .sub .W64 (BinOp.apply .add .W64 (BitVec.ofNat 64 160) (g 75))
        (BitVec.ofNat 64 152) = _
      rw [sub_apply64, Trace.add_apply, e75, g46, show 40 * (i + 4) = 40 * i + 160 by omega,
        BitVec.ofNat_add]
      abel
    have w47 : (gOf wVecB4_σ0 (cVecB4.envAt c.k g st.data)) 47 =
        g 73 + BitVec.ofNat 64 (8 * (i + 4)) := by
      show BinOp.apply .add .W64 (g 73) (BinOp.apply .mul .W64
        (BinOp.apply .add .W64 (BitVec.ofNat 64 4) (g 74)) (BitVec.ofNat 64 8)) = _
      rw [g74i, Trace.add_apply (BitVec.ofNat 64 4), ← BitVec.ofNat_add, Trace.mul_apply,
        Trace.add_apply, Nat.add_comm 4 i, Nat.mul_comm (i + 4) 8]
    have hLBx : LoopB c s t yp p n j es' bl own tb lines (i + 4)
        (gOf wVecB4_σ0 (cVecB4.envAt c.k g st.data)) st'.data := hLB'.congr rfl rfl rfl rfl rfl
    have hLB'' : LoopB c s t yp p n j es' bl own tb lines
        ((gOf wVecB4_σ0 (cVecB4.envAt c.k g st.data)) 74).toNat
        (gOf wVecB4_σ0 (cVecB4.envAt c.k g st.data)) st'.data := by
      rw [g74']
      exact hLBx
    have _e52 : ((gOf wVecB4_σ0 (cVecB4.envAt c.k g st.data)) 52).toNat = (g 52).toNat := rfl
    have _e76 : ((gOf wVecB4_σ0 (cVecB4.envAt c.k g st.data)) 76).toNat = (g 76).toNat := rfl
    exact k4 _ st' (hg.of_gOf hσ fun _ ↦ rfl) (loopB_next (B := cVecB4) (off := 152) (sw := 160)
      (sb := 32) (x := i + 4) hL hg hA hm rfl hpc hσ wVecB4_edges.1 (hcv loopB_cov.2.2.2.1)
      (by decide) (by decide) (by omega) (by omega) (alias_sub rfl) g74' w46 w47 hLBx
      ⟨hLB'', by rw [g74']; exact w46, by rw [g74']; exact w47, h5, h76, by omega, by omega,
        hm.df.trans hdf⟩) (by rw [g74', hi]) rfl
  · -- `2430` (`cOneB`): the loop's end
    have e76 : (g 76).toNat = i + 4 := by
      have h := (cond_nev hc.1).mpr rfl
      rw [e1] at h
      rw [show g 76 = BitVec.ofNat 64 (i + 4) from h, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega)]
    obtain ⟨hk', hso', hnew⟩ := hleaf _ st' hm wVecB4_stores.2.1 wVecB4_stores.2.2.2
    have hLB' := hLB.step g46 g47 (k := 4) (by omega) hk' hso' hnew
    have hσ : ∀ q ∈ wVecB4_σ1, 45 ≤ q.1 := by decide
    have g76i : g 76 = BitVec.ofNat 64 (i + 4) := by rw [← e76, ofNat_toNat']
    have g74' : ((gOf wVecB4_σ1 (cVecB4.envAt c.k g st.data)) 74).toNat = i + 4 := e76
    have w46 : (gOf wVecB4_σ1 (cVecB4.envAt c.k g st.data)) 46 =
        g 51 + BitVec.ofNat 64 (40 * (i + 4)) := by
      show BinOp.apply .sub .W64 (BinOp.apply .add .W64 (BitVec.ofNat 64 32)
        (BinOp.apply .add .W64 (g 51) (BinOp.apply .mul .W64 (BinOp.apply .add .W64 (g 76)
          (BinOp.apply .mul .W64 (g 76) (BitVec.ofNat 64 4))) (BitVec.ofNat 64 8))))
        (BitVec.ofNat 64 32) = _
      rw [g76i, stride40_eval, Trace.add_apply, Trace.add_apply, sub_apply64,
        BitVec.add_comm (BitVec.ofNat 64 32), BitVec.add_sub_cancel]
    have w47 : (gOf wVecB4_σ1 (cVecB4.envAt c.k g st.data)) 47 =
        g 73 + BitVec.ofNat 64 (8 * (i + 4)) := by
      show BinOp.apply .add .W64 (g 73) (BinOp.apply .mul .W64 (g 76) (BitVec.ofNat 64 8)) = _
      rw [g76i, Trace.mul_apply, Trace.add_apply, Nat.mul_comm (i + 4) 8]
    have hLBx : LoopB c s t yp p n j es' bl own tb lines (i + 4)
        (gOf wVecB4_σ1 (cVecB4.envAt c.k g st.data)) st'.data := hLB'.congr rfl rfl rfl rfl rfl
    have hLB'' : LoopB c s t yp p n j es' bl own tb lines
        ((gOf wVecB4_σ1 (cVecB4.envAt c.k g st.data)) 74).toNat
        (gOf wVecB4_σ1 (cVecB4.envAt c.k g st.data)) st'.data := by
      rw [g74']
      exact hLBx
    have _e52 : ((gOf wVecB4_σ1 (cVecB4.envAt c.k g st.data)) 52).toNat = (g 52).toNat := rfl
    exact k1 _ st' (hg.of_gOf hσ fun _ ↦ rfl) (loopB_next (B := cOneB) (off := 32) (sw := 40)
      (sb := 8) (x := i + 4) hL hg hA hm rfl hpc hσ wVecB4_edges.2 (hcv loopB_cov.2.2.2.2.1)
      (by decide) (by decide) (by omega) (by omega) (alias_sub rfl) g74' w46 w47 hLBx
      ⟨hLB'', by rw [g74']; exact w46, by rw [g74']; exact w47, by omega, hm.df.trans hdf⟩)

/-! ## One at a time -/

/-- **`wOneB`'s step** from `cOneB` (`OneBP`, entry `i`): entry `i` stored, then `cOneB` at
`i + 1` (`k1`) while below `len`, else `cCmp` with `CmpBP` (`kC`, `LoopB.cmp`). -/
theorem oneB_step [ObPin] (hp : PlacedBut 3626 code c.k) (hL : Layout c) {it : BitVec 64} {g : Nat → BitVec 64}
    (hg : BaseG c it g) {st : MachineState}
    (hA : At2 c.k c.m0 Serial.frameSize (Out c) NoH cOneB
      (OneBP c s t yp p n j es' bl own tb lines) g st c.rel)
    {R : MachineState → Prop}
    (k1 : ∀ (g' : Nat → BitVec 64) (st' : MachineState), BaseG c it g' →
      At2 c.k c.m0 Serial.frameSize (Out c) NoH cOneB (OneBP c s t yp p n j es' bl own tb lines)
        g' st' c.rel → (g' 74).toNat = (g 74).toNat + 1 → g' 52 = g 52 →
        Eventually (step1 Host.exe) R st')
    (kC : ∀ (g' : Nat → BitVec 64) (st' : MachineState), BaseG c it g' →
      At2 c.k c.m0 Serial.frameSize (Out c) NoH cCmp (CmpBP c s t yp p n j es' bl own tb lines)
        g' st' c.rel → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  obtain ⟨hLB, g46, g47, hlt, hdf⟩ := hA.p
  obtain ⟨i, hi⟩ : ∃ i, (g 74).toNat = i := ⟨_, rfl⟩
  rw [hi] at hLB g46 g47 hlt
  have g74i : g 74 = BitVec.ofNat 64 i := by rw [← hi, ofNat_toNat']
  obtain ⟨_, ab, hH, -, -, -, -⟩ := hLB.now hL
  have hBx : (g 73, 8 * (g 52).toNat) ∈ ab ++ [(g 73, 8 * (g 52).toNat)] :=
    List.mem_append_right _ (List.mem_singleton_self _)
  have hnwB : NoWrap (g 73) (8 * (g 52).toNat) := hH.objs.1.1 _ (List.mem_append_right _ hBx)
  have hle64 : 8 * (g 52).toNat ≤ 2 ^ 64 := by
    unfold NoWrap at hnwB
    generalize (2 : Nat) ^ 64 = M at hnwB ⊢
    omega
  have hR : cOneB.regions g = Top.baseRegions c ++ [(g 45, 584), (g 46, 40), (g 47, 8)] :=
    hg.regions 2430 ((.r12, bS) :: (.rax, .var 74) :: (.rcx, .var 75) :: startRegs) hw
      [outR, (46, 40), (47, 8)]
      [outAl, (.var 75, 14, 32), (.bin .add .W64 bS (x8 (.var 74)), 15, 0)] [14] [] [] 0 [] [] []
  have h14 : (cOneB.envAt c.k g st.data).regions[14]? = some (g 46, 40) :=
    show (cOneB.regions g)[14]? = _ by rw [hR]; rfl
  have h15 : (cOneB.envAt c.k g st.data).regions[15]? = some (g 47, 8) :=
    show (cOneB.regions g)[15]? = _ by rw [hR]; rfl
  have e75 : g 75 = g 46 + BitVec.ofNat 64 32 := by
    have e := hA.m.aliases (.var 75) 14 ((32 : Nat) : Int) rfl
    rw [Env.base_eq h14, BitVec.ofInt_natCast] at e
    exact e
  have hnw47 : NoWrap (g 47) 8 := by
    rw [g47]
    exact noWrap_win hnwB (by decide) (by omega)
  have hwOut : ∀ q, InLim (cOneB.envAt c.k g st.data) [(15, 0, 8)] q → Out c q := fun q hq ↦ by
    obtain ⟨u, hu, rfl⟩ := InRange.exists (inLim_single h15 hnw47 hq)
    rw [g47, addr_add]
    exact hH.out_xb hL hBx (inRange_off0 (by omega))
  -- the leaf's store (both leaves share their state `wOneB.S0`)
  have hleaf : ∀ st' : MachineState, Match (cOneB.envAt c.k g st.data) wOneB.S0 st'.data →
      Kept st.data.dmem st'.data.dmem ∧
      SameOutside st.data.dmem st'.data.dmem (fun q ↦ ∃ u < 8 * 1, q = g 47 + BitVec.ofNat 64 u) ∧
      ∀ u < 1, ∃ v, WordAt st.data.dmem (g 46 + BitVec.ofNat 64 (40 * u + 32)) 8 v ∧
        WordAt st'.data.dmem (g 47 + BitVec.ofNat 64 (8 * u)) 8 v := fun st' hm ↦
    ⟨hm.kept_ro hA.wf, (hm.sameOutside_within hA.wf wOneB_stores.2).mono fun q hq ↦
      InRange.exists (inLim_single h15 hnw47 hq),
      fun u hu ↦ store_pair hm hA.wf h14 h15 (by omega) (by omega) (wOneB_stores.1 u hu)⟩
  have hcv : ∀ {B : Cut2} {σ : List (Nat × Sym)} {st' : MachineState},
      (cOneB.dirty ++ Serial.writable).all (covered σ [] cOneB B) = true →
      ∀ a, InLim (cOneB.envAt c.k g st.data)
          (cOneB.dirty ++ (Serial.writable ++ [(15, 0, 8)])) a ∨ NoH g a →
        InLim (B.envAt c.k (gOf σ (cOneB.envAt c.k g st.data)) st'.data) B.dirty a ∨
          NoH (gOf σ (cOneB.envAt c.k g st.data)) a ∨ Out c a :=
    fun hck ↦ cov_win (fun a h ↦ (covered_cov (H := fun _ ↦ False) (H' := fun _ ↦ False)
      (fun _ _ ↦ rfl) hck (fun _ h ↦ h) a (.inl h)).resolve_right id) hwOut
  have e1 : (Sym.bin .add .W64 (.var 74) (.lit 1)).eval (cOneB.envAt c.k g st.data) =
      BitVec.ofNat 64 (i + 1) := by
    show BinOp.apply .add .W64 (g 74) (BitVec.ofNat 64 1) = _
    rw [Trace.add_apply, g74i, ← BitVec.ofNat_add]
  refine At2.walkB hp hA wOneB ⟨trivial, trivial, trivial⟩
    ⟨fun st' ⟨hm, hc, hpc⟩ ↦ ?_, fun st' ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  · -- `2430` again: `len ≠ i + 1`
    have hne : (g 52).toNat ≠ i + 1 := fun e ↦ absurd ((cond_nev hc.1).mp (by
        show g 52 = (Sym.bin .add .W64 (.var 74) (.lit 1)).eval (cOneB.envAt c.k g st.data)
        rw [e1, ← e, ofNat_toNat'])) (by decide)
    obtain ⟨hk', hso', hnew⟩ := hleaf st' hm
    have hLB' := hLB.step g46 g47 (k := 1) (by omega) hk' hso' hnew
    have hσ : ∀ q ∈ wOneB_σ0, 45 ≤ q.1 := by decide
    have g74' : ((gOf wOneB_σ0 (cOneB.envAt c.k g st.data)) 74).toNat = i + 1 := by
      show ((Sym.bin .add .W64 (.var 74) (.lit 1)).eval (cOneB.envAt c.k g st.data)).toNat = _
      rw [e1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have w46 : (gOf wOneB_σ0 (cOneB.envAt c.k g st.data)) 46 =
        g 51 + BitVec.ofNat 64 (40 * (i + 1)) := by
      show BinOp.apply .sub .W64 (BinOp.apply .add .W64 (BitVec.ofNat 64 40) (g 75))
        (BitVec.ofNat 64 32) = _
      rw [sub_apply64, Trace.add_apply, e75, g46, show 40 * (i + 1) = 40 * i + 40 by omega,
        BitVec.ofNat_add]
      abel
    have w47 : (gOf wOneB_σ0 (cOneB.envAt c.k g st.data)) 47 =
        g 73 + BitVec.ofNat 64 (8 * (i + 1)) := by
      show BinOp.apply .add .W64 (g 73) (BinOp.apply .mul .W64
        (BinOp.apply .add .W64 (g 74) (BitVec.ofNat 64 1)) (BitVec.ofNat 64 8)) = _
      rw [g74i, Trace.add_apply (BitVec.ofNat 64 i), ← BitVec.ofNat_add, Trace.mul_apply,
        Trace.add_apply, Nat.mul_comm (i + 1) 8]
    have hLBx : LoopB c s t yp p n j es' bl own tb lines (i + 1)
        (gOf wOneB_σ0 (cOneB.envAt c.k g st.data)) st'.data := hLB'.congr rfl rfl rfl rfl rfl
    have hLB'' : LoopB c s t yp p n j es' bl own tb lines
        ((gOf wOneB_σ0 (cOneB.envAt c.k g st.data)) 74).toNat
        (gOf wOneB_σ0 (cOneB.envAt c.k g st.data)) st'.data := by
      rw [g74']
      exact hLBx
    have _e52 : ((gOf wOneB_σ0 (cOneB.envAt c.k g st.data)) 52).toNat = (g 52).toNat := rfl
    exact k1 _ st' (hg.of_gOf hσ fun _ ↦ rfl) (loopB_next (B := cOneB) (off := 32) (sw := 40)
      (sb := 8) (x := i + 1) hL hg hA hm rfl hpc hσ wOneB_edges.1 (hcv loopB_cov.2.2.2.2.2.1)
      (by decide) (by decide) (by omega) (by omega) (alias_sub rfl) g74' w46 w47 hLBx
      ⟨hLB'', by rw [g74']; exact w46, by rw [g74']; exact w47, by omega, hm.df.trans hdf⟩)
      (by rw [g74', hi]) rfl
  · -- `2437` (`cCmp`): `len = i + 1`, all entries filled
    have eL : (g 52).toNat = i + 1 := by
      have h := (cond_nev hc.1).mpr rfl
      rw [e1] at h
      rw [show g 52 = BitVec.ofNat 64 (i + 1) from h, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega)]
    obtain ⟨hk', hso', hnew⟩ := hleaf st' hm
    have hLB' := hLB.step g46 g47 (k := 1) (by omega) hk' hso' hnew
    have hLBL : LoopB c s t yp p n j es' bl own tb lines (g 52).toNat g st'.data := by
      rw [eL]
      exact hLB'
    obtain ⟨_, _, -, -, -, h176, -⟩ := hLBL.now hL
    exact kC _ st' (hg.of_gOf (fun q hq ↦ by cases hq) fun _ ↦ rfl)
      (out_next (B := cCmp) hL hg hA hm rfl hpc (fun q hq ↦ by cases hq) wOneB_edges.2
        (hcv loopB_cov.2.2.2.2.2.2) h176 (hLBL.cmp hL (hm.df.trans hdf)))

/-! ## The loops to `cCmp` -/

/-- **The loop of one reaches `cCmp`**, by its remaining entries `r`. -/
theorem oneB_loop [ObPin] (hp : PlacedBut 3626 code c.k) (hL : Layout c) {it : BitVec 64}
    {R : MachineState → Prop}
    (kC : ∀ (g' : Nat → BitVec 64) (st' : MachineState), BaseG c it g' →
      At2 c.k c.m0 Serial.frameSize (Out c) NoH cCmp (CmpBP c s t yp p n j es' bl own tb lines)
        g' st' c.rel → Eventually (step1 Host.exe) R st') :
    ∀ (r : Nat) (g : Nat → BitVec 64) (st : MachineState), BaseG c it g →
      At2 c.k c.m0 Serial.frameSize (Out c) NoH cOneB (OneBP c s t yp p n j es' bl own tb lines)
        g st c.rel → (g 52).toNat - (g 74).toNat = r → Eventually (step1 Host.exe) R st := by
  intro r
  induction r with
  | zero =>
    intro g st _ hA hr
    obtain ⟨-, -, -, hlt, -⟩ := hA.p
    omega
  | succ r ih =>
    intro g st hg hA hr
    exact oneB_step hp hL hg hA (fun g' st' hg' hB he e52 ↦ ih g' st' hg' hB (by rw [e52]; omega))
      kC

/-- **The loop of four reaches `cCmp`** (through the loop of one), by its remaining blocks of
four entries `r`. -/
theorem vecB4_loop [ObPin] (hp : PlacedBut 3626 code c.k) (hL : Layout c) {it : BitVec 64}
    {R : MachineState → Prop}
    (kC : ∀ (g' : Nat → BitVec 64) (st' : MachineState), BaseG c it g' →
      At2 c.k c.m0 Serial.frameSize (Out c) NoH cCmp (CmpBP c s t yp p n j es' bl own tb lines)
        g' st' c.rel → Eventually (step1 Host.exe) R st') :
    ∀ (r : Nat) (g : Nat → BitVec 64) (st : MachineState), BaseG c it g →
      At2 c.k c.m0 Serial.frameSize (Out c) NoH cVecB4 (VecB4P c s t yp p n j es' bl own tb lines)
        g st c.rel → (g 74).toNat + 4 * r = (g 76).toNat → Eventually (step1 Host.exe) R st := by
  intro r
  induction r with
  | zero =>
    intro g st _ hA hr
    obtain ⟨-, -, -, -, -, -, hie, -⟩ := hA.p
    omega
  | succ r ih =>
    intro g st hg hA hr
    exact vecB4_step hp hL hg hA (fun g' st' hg' hB he e76 ↦ ih g' st' hg' hB (by rw [e76]; omega))
      (fun g' st' hg' hB ↦ oneB_loop hp hL kC _ g' st' hg' hB rfl)

/-- The remaining blocks of four at `cVecB4`. -/
theorem vecB4_rest [ObPin] {g : Nat → BitVec 64} {m : MachineData}
    (h : VecB4P c s t yp p n j es' bl own tb lines g m) :
    (g 74).toNat + 4 * (((g 76).toNat - (g 74).toNat) / 4) = (g 76).toNat := by
  obtain ⟨-, -, -, h5, h76, hi4, hie, -⟩ := h
  have := rest4_spec (L := (g 52).toNat) (by omega)
  omega

/-- **The loop of sixteen reaches `cCmp`** (through the loops of four and one), by its remaining
blocks of sixteen entries `r`. -/
theorem vecB16_loop [ObPin] (hp : PlacedBut 3626 code c.k) (hL : Layout c) {it : BitVec 64}
    {R : MachineState → Prop}
    (kC : ∀ (g' : Nat → BitVec 64) (st' : MachineState), BaseG c it g' →
      At2 c.k c.m0 Serial.frameSize (Out c) NoH cCmp (CmpBP c s t yp p n j es' bl own tb lines)
        g' st' c.rel → Eventually (step1 Host.exe) R st') :
    ∀ (r : Nat) (g : Nat → BitVec 64) (st : MachineState), BaseG c it g →
      At2 c.k c.m0 Serial.frameSize (Out c) NoH cVecB16
        (VecB16P c s t yp p n j es' bl own tb lines) g st c.rel →
      (g 74).toNat + 16 * r = (g 76).toNat → Eventually (step1 Host.exe) R st := by
  intro r
  induction r with
  | zero =>
    intro g st _ hA hr
    obtain ⟨-, -, -, -, -, -, -, hie, -⟩ := hA.p
    omega
  | succ r ih =>
    intro g st hg hA hr
    exact vecB16_step hp hL hg hA
      (fun g' st' hg' hB he e76 ↦ ih g' st' hg' hB (by rw [e76]; omega))
      (fun g' st' hg' hB ↦ vecB4_loop hp hL kC _ g' st' hg' hB (vecB4_rest hB.p))
      (fun g' st' hg' hB ↦ oneB_loop hp hL kC _ g' st' hg' hB rfl)

/-- The remaining blocks of sixteen at `cVecB16`. -/
theorem vecB16_rest [ObPin] {g : Nat → BitVec 64} {m : MachineData}
    (h : VecB16P c s t yp p n j es' bl own tb lines g m) :
    (g 74).toNat + 16 * (((g 76).toNat - (g 74).toNat) / 16) = (g 76).toNat := by
  obtain ⟨-, -, -, h17, -, h76, hi16, hie, -⟩ := h
  have := rest16_spec (L := (g 52).toNat) (by omega)
  omega

/-- **From `cAllocB` to `cCmp`**: `start_of(r).cursors` into `B`, or a stop on a null `B` (`hR`). -/
theorem allocB_toCmp [ObPin] (hp : PlacedBut 3626 code c.k) (hL : Layout c) {it : BitVec 64}
    {g : Nat → BitVec 64} (hg : BaseG c it g) {st : MachineState}
    (hA : At2 c.k c.m0 Serial.frameSize (Out c) NoH cAllocB
      (HeadBP c s t yp p n j es' bl own tb lines) g st c.rel)
    {R : MachineState → Prop} (hR : ∀ st', AllocAbort st' → R st')
    (kC : ∀ (g' : Nat → BitVec 64) (st' : MachineState), BaseG c it g' →
      At2 c.k c.m0 Serial.frameSize (Out c) NoH cCmp (CmpBP c s t yp p n j es' bl own tb lines)
        g' st' c.rel → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st :=
  allocB_loops hp hL hg hA hR
    (fun g' st' hg' hB ↦ vecB16_loop hp hL kC _ g' st' hg' hB (vecB16_rest hB.p))
    (fun g' st' hg' hB ↦ vecB4_loop hp hL kC _ g' st' hg' hB (vecB4_rest hB.p))
    (fun g' st' hg' hB ↦ oneB_loop hp hL kC _ g' st' hg' hB rfl)

/-- **`CmpBP` at `cCmp` with no streams** (`steps_walk`'s leaf, `CmpP`): output `j` at the frame's
word `176` from the alias `outAl` (`cmpB_of_cmpP`). -/
theorem cmpB_at [ObPin] {it : BitVec 64} {g : Nat → BitVec 64} (hg : BaseG c it g) {st : MachineState}
    (hA : At2 c.k c.m0 Serial.frameSize (Out c) NoH cCmp
      (CmpP c s t yp p n j es' bl own tb lines) g st c.rel) :
    At2 c.k c.m0 Serial.frameSize (Out c) NoH cCmp (CmpBP c s t yp p n j es' bl own tb lines) g
      st c.rel := by
  have hR : cCmp.regions g = Top.baseRegions c ++ [(g 45, 584)] :=
    hg.regions 2437 ((.r12, bS) :: startRegs.filter (·.1 != .rbx)) hw [outR] [outAl] [] [] []
      2456 [] [] []
  have hb0 : (cCmp.envAt c.k g st.data).base 0 = c.R - 8#64 := (sc_at hA rfl).2
  have hb13 : (cCmp.envAt c.k g st.data).base 13 = g 45 :=
    Env.base_eq (n := 584) (show (cCmp.regions g)[13]? = _ by rw [hR]; rfl)
  obtain ⟨⟨-, -, _, _, hH, -, -, -⟩, -, -⟩ := id hA.p
  obtain ⟨_, _, _, _, ob, _, -, -, -, -, -, -, -, -, -, -, -, -, -, h176'⟩ := hH.model
  have e45 : g 45 = slot ob j := by
    have e := hA.m.aliases (fl 176 8) 13 0 rfl
    have l : (cCmp.envAt c.k g st.data).load 0 (176 + 8) 8 = BitVec.ofNat 64 (slot ob j).toNat :=
      frame_load hb0 h176'
    rw [← ofNat_toNat' (slot ob j), ← l, ← hb13]
    exact (e.trans (BitVec.add_zero _)).symm
  exact { hA with p := cmpB_of_cmpP hA.p (by rw [e45]; exact h176') }

end

end

end ProverX64V3Clmul.Execute.SegRun.Top.Merge

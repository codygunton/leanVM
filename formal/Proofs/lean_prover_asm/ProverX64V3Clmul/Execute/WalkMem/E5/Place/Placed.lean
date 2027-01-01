module

public import ProverX64V3Clmul.Runtime.Via
public import ProverX64V3Clmul.Execute.WalkMem.E5.Place.Put
public import ProverX64V3Clmul.Execute.WalkMem.E5.Around
import ProverAsm.Heavy

/-!
# `walk::<Mem>`'s `KECCAK` handler (x86-64): the placed write to `OpPost`

With a placed write (`flags.place = some x`), from 5750 (`RoundsDone`, the base in range and in
RCX): the output's cells into a `Vec<u32>` (`cells_run`, to 6085; one past `MAX_CELLS` is the
`OutOfMemory` error, `collect_err`); the prior words' block (`alloc_run`) and the words
(`prior_run`, to 6391); `place_value` (`pv_run`, to 6411); the put loop (`put_run`, to 6538; a
failed put's frees and the error exit, `put_frees`); the three blocks freed (`tail_run`, to 6557);
the row's staging and push (`kpush_ok`), the back edge: `OpPost` (`placed_ok`).

The step's row (`emitOf`) takes its placed fills from the output cells' words at the op's entry,
`place_value` from the prior words past the reads: `KECCAK`'s reads keep the words
(`priorWords_reads`), every cell at or past `used` of word `0`.

- `placedOk`: `E5.PlacedOk`, from the callees' contracts.
-/

namespace ProverX64V3Clmul.Execute.WalkMem.E5.Place

open ProverX64V3Clmul.Runtime (FailStop)
open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.ExecuteMem ProverX64V3Clmul.Execute.WalkMem
open ProverX64V3Clmul.Execute.WalkMem.E2 (isStop ev_at)
open ProverX64V3Clmul.Execute.WalkMem.E3 (slot_load)
open ProverX64V3Clmul.Execute.WalkMem.E5 (KeccakCallees runOp_keccak_write keccakCellAt_ok
  keccakWrite_place keccakWrite_place_error priorWords priorWords_reads)
open ProverX64V3Clmul.Execute.WalkMem.E5.Pre (RoundsDone kWords cellOf cellParts_eq readLimbs)
open ProverX64V3Clmul.Execute.WalkMem.E5.Out (OpExit walkOk_spec readLimbs_eq_words)
open ProverX64V3Clmul.Execute.WalkMem.E5.Row (KStageRun KPushPost kpush_ok)
open ProverAsm.Model.Execute (Op maxCells keccakOffsets keccakFill emitOf placeFillsOf)
open LeanVM.Semantics (KeccakFlags KeccakState)
open LeanVM.Parameters (K)
open ProverAsm.Model.Trace (readCountsN)

@[expose] public section

/-! ## The step's row -/

/-- **`KECCAK`'s row** with a placed write at `c`: on the `Krow` table (`5`), the pc and `fp`, the
placed fills those of the output cells' prior words, the fill `keccak_input`'s (the reads'),
where every cell at or past `used` has word `0`. -/
theorem emit_keccak_placed {prog : LeanVM.Semantics.LeanIsaProgram}
    {x : ProverAsm.Model.Execute.Mem ProverAsm.Model.Hints.GPow} {r : ProverAsm.Model.Execute.Run}
    {mo : Vector Nat 4} {tail b8 cap out : Nat} {xs : Vector Nat 2} {fl : KeccakFlags}
    (hins : OpIns (.keccak mo tail b8 cap out xs fl) (ProverAsm.Model.Trace.insAt prog r.pc))
    (hpc : r.pc < 2 ^ 32) (hfp : r.fp < 2 ^ 32) {c : Fin 8} (hc : fl.place = some c)
    (hW : ∀ a, x.used ≤ a → (x.cells a).word = 0) :
    tableOf (emitOf prog x r (.keccak mo tail b8 cap out xs fl)).ins = 5 ∧
      (emitOf prog x r (.keccak mo tail b8 cap out xs fl)).pc.toNat = r.pc ∧
      (emitOf prog x r (.keccak mo tail b8 cap out xs fl)).fp.toNat = r.fp ∧
      (emitOf prog x r (.keccak mo tail b8 cap out xs fl)).placed =
        placeFillsOf (priorWords x (r.fp + out) fl.written) (2 * c.val) ∧
      (emitOf prog x r (.keccak mo tail b8 cap out xs fl)).fill =
        (keccakFill fl (readLimbs x (keccakOffsets mo tail b8 cap out xs) r.fp)).lane := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · revert hins
    simp only [emitOf]
    cases ProverAsm.Model.Trace.insAt prog r.pc <;> simp [OpIns, tableOf]
  · simp only [emitOf]; exact Nat.mod_eq_of_lt hpc
  · simp only [emitOf]; exact Nat.mod_eq_of_lt hfp
  · simp only [emitOf, hc, priorWords, List.map_map]
    rfl
  · simp only [emitOf]
    rw [readLimbs_eq_words _ _ hW]

/-! ## The frees past the put loop -/

variable [Host] {k : Nat} {c : Ctx} {L : Nat}

/-- **The frees past the put loop** (6538 to 6557): `free` of `place_value`'s block, of the prior
words' and of the cells'; the run holding none, the loop's state but the runtime's as at 6538, the
put loop's words and the written cells' counts' slots kept. -/
theorem tail_run (hpl : Placed ExecuteMem.code k) (hfree : FreeSpec c.rt c.S) {s0 : LS}
    {m0 : MachineData} (h0 : On c s0 L m0) {md : MachineData} {sP : LS} {base n : Nat}
    {ws : List (K × K)} {fills : Vector UInt64 4} {cb pw pv : BitVec 64} {cap : Nat} {s : LS}
    {st : MachineState} (hpc : st.pc = Host.addrOf (k + 6538))
    (h : PutAt c s0 L m0 md sP base n ws fills n cb pw pv cap s st.data)
    {R : MachineState → Prop}
    (hgo : ∀ (st' : MachineState) (s' : LS), st'.pc = Host.addrOf (k + 6557) →
      PRun c s0 L m0 [] s' st'.data →
      s'.mem = s.mem ∧ s'.r = s.r ∧ s'.ks = s.ks ∧ s'.es = s.es ∧ s'.rh = s.rh ∧ s'.hk = s.hk →
      KeepsPut c st.data st'.data →
      (∀ t < 3, ∀ v, WordAt st.data.dmem (c.slot (2276 + 4 * t)) 4 v →
        WordAt st'.data.dmem (c.slot (2276 + 4 * t)) 4 v) → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  have hR := h.run
  have hon := hR.on
  have hfS : "free" ∈ runtimeSyms := by simp [runtimeSyms]
  obtain ⟨-, hn2, hn3, hncap⟩ := h.le
  have hn4 : n < 4 := by omega
  have hap := hR.apart
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq, List.Pairwise.nil, and_true, IsEmpty.forall_iff, implies_true] at hap
  obtain ⟨⟨hacw, hacv⟩, hawv⟩ := hap
  have hcw := ne_of_apart (by decide) hacw
  have hcv := ne_of_apart (by decide) hacv
  have hwv := ne_of_apart (by omega) hawv
  have hfr0 : ∀ q ∈ [((0 : Nat), (0 : Nat), (8 : Nat))], q.1 = 0 ∧ q.2.2 ≤ frameBytes := by decide
  have kf : ∀ {m m' : MachineData}, (∀ {o n v : Nat}, o + 8 + n ≤ frameBytes → 0 < n →
      [((0 : Nat), (0 : Nat), (8 : Nat))].all (fun q ↦ decide (q.2.2 ≤ o + 8) ||
        decide (o + 8 + n ≤ q.2.1)) = true → WordAt m.dmem (c.slot o) n v →
        WordAt m'.dmem (c.slot o) n v) → KeepsPut c m m' :=
    fun hk w hw v hv ↦ hk (putOffs_frame w hw).1 (putOffs_frame w hw).2.1 (by simp) hv
  obtain ⟨m424, m448, m744, m48, m720, m968, -, -, -, -⟩ := putOffs_mem
  -- 6538: `place_value`'s block.
  set env1 := c.env st.data [(gotAddr "free", 8)] [5] (Host.addrOf (k + 6544)).toBitVec
    with henv1
  have hwf1 : env1.WFRo := got_wf hon hfS _
  obtain ⟨lv1, hw1, hok1⟩ := walkOk_spec (freeA_ok n hn4 hn2).1
  have hokL1 : ∀ lf ∈ lv1, free1Ok 6544 lf = true := fun lf hlf ↦ List.all_eq_true.mp hok1 lf hlf
  refine walk_cases hpl hw1 hwf1 (fun lf hlf ↦ ?_) hpc (free_match hon h.w424 h.w744 (by simp))
    fun lf hlf st1 ⟨hm1, hcs1, hpc1⟩ ↦ ?_
  · have h := hokL1 lf hlf
    simp only [free1Ok, Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with ⟨⟨-, h⟩, -⟩ | ⟨-, h⟩
    · rw [(freeCall_spec h).1]; rfl
    · simp only [isStop, decide_eq_true_eq] at h; exact retOk_at h
  have hl := hokL1 lf hlf
  simp only [free1Ok, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hl
  rcases hl with ⟨⟨-, hc⟩, hrbp1⟩ | ⟨hz, -⟩
  swap
  · exfalso
    have := (condIs_eval hcs1 hz).symm.trans (capZ_false h.w968 (by omega))
    exact absurd this (by decide)
  obtain ⟨hs1, hww1, hrsp1, hrdi1⟩ := freeCall_spec hc
  rw [hs1] at hpc1
  have hrdi1' : reg st1.data .rdi = pv := by
    refine (hm1.regs .rdi _ hrdi1).trans ?_
    rw [show (Sym.load 0 728 8).eval env1 = _ from slot_load (o := 720) h.w720,
      BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hrbp1' : reg st1.data .rbp = cb := (hm1.regs .rbp _ hrbp1).trans h.rbp
  have he1 : [(cb, 16), (pw, 16 * n), (pv, 16 * cap)].erase (pv, 16 * cap) =
      [(cb, 16), (pw, 16 * n)] := by
    rw [List.erase_cons_tail (by simpa using hcv), List.erase_cons_tail (by simpa using hwv),
      List.erase_cons_head]
  refine PRun.free_leaf hfree h0 hR hwf1 hm1 hrsp1 hww1 (by decide) hfr0 (by decide) hpc1
    (b := (pv, 16 * cap)) (by simp) hrdi1' fun st2 σ2 hpc2 hR2 hsv2 _ keep2 _ _ ↦ ?_
  rw [he1] at hR2
  have k2 : KeepsPut c st.data st2.data := kf keep2
  have hrbp2 : reg st2.data .rbp = cb := (hsv2 .rbp rfl).trans hrbp1'
  -- 6544: the prior words' block; RBX the cells' capacity `4`.
  set env2 := c.env st2.data [(gotAddr "free", 8)] [5] (Host.addrOf (k + 6551)).toBitVec
    with henv2
  have hwf2 : env2.WFRo := got_wf hR2.on hfS _
  obtain ⟨lv2, hw2, hok2⟩ := walkOk_spec (freeA_ok n hn4 hn2).2.1
  have hokL2 : ∀ lf ∈ lv2, (freeCall 6551 (.load 0 456 8) lf &&
      lf.S.reg .rbx == some (.lit 4) && lf.S.reg .rbp == some (.reg .rbp)) = true :=
    fun lf hlf ↦ List.all_eq_true.mp hok2 lf hlf
  refine walk_cases hpl hw2 hwf2 (fun lf hlf ↦ ?_) hpc2
    (free_match hR2.on (k2 _ m424 _ h.w424) (k2 _ m744 _ h.w744) (by simp))
    fun lf hlf st3 ⟨hm3, _, hpc3⟩ ↦ ?_
  · have h := hokL2 lf hlf
    simp only [Bool.and_eq_true] at h
    rw [(freeCall_spec h.1.1).1]; rfl
  have hl2 := hokL2 lf hlf
  simp only [Bool.and_eq_true, beq_iff_eq] at hl2
  obtain ⟨⟨hc2, hrbx3⟩, hrbp3⟩ := hl2
  obtain ⟨hs3, hww3, hrsp3, hrdi3⟩ := freeCall_spec hc2
  rw [hs3] at hpc3
  have hrdi3' : reg st3.data .rdi = pw := by
    refine (hm3.regs .rdi _ hrdi3).trans ?_
    rw [show (Sym.load 0 456 8).eval env2 = _ from slot_load (o := 448) (k2 _ m448 _ h.w448),
      BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hrbx3' : reg st3.data .rbx = BitVec.ofNat 64 4 := hm3.regs .rbx _ hrbx3
  have hrbp3' : reg st3.data .rbp = cb := (hm3.regs .rbp _ hrbp3).trans hrbp2
  have he2 : [(cb, 16), (pw, 16 * n)].erase (pw, 16 * n) = [(cb, 16)] := by
    rw [List.erase_cons_tail (by simpa using hcw), List.erase_cons_head]
  refine PRun.free_leaf hfree h0 hR2 hwf2 hm3 hrsp3 hww3 (by decide) hfr0 (by decide) hpc3
    (b := (pw, 16 * n)) (by simp) hrdi3' fun st4 σ4 hpc4 hR4 hsv4 _ keep4 _ _ ↦ ?_
  rw [he2] at hR4
  have k4 : KeepsPut c st.data st4.data := k2.trans (kf keep4)
  -- 6551: the cells' block.
  set env4 := c.env st4.data [(gotAddr "free", 8)] [5] (Host.addrOf (k + 6557)).toBitVec
    with henv4
  have hwf4 : env4.WFRo := got_wf hR4.on hfS _
  obtain ⟨lv4, hw4, hok4⟩ := walkOk_spec (freeA_ok n hn4 hn2).2.2
  have hokL4 : ∀ lf ∈ lv4, freeCall 6557 (.reg .rbp) lf = true := fun lf hlf ↦
    List.all_eq_true.mp hok4 lf hlf
  refine walk_cases hpl hw4 hwf4 (fun lf hlf ↦ by rw [(freeCall_spec (hokL4 lf hlf)).1]; rfl)
    hpc4 (free_match hR4.on (k4 _ m424 _ h.w424) (k4 _ m744 _ h.w744)
      fun _ ↦ (hsv4 .rbx rfl).trans hrbx3')
    fun lf hlf st5 ⟨hm5, _, hpc5⟩ ↦ ?_
  obtain ⟨hs5, hww5, hrsp5, hrdi5⟩ := freeCall_spec (hokL4 lf hlf)
  rw [hs5] at hpc5
  have hrdi5' : reg st5.data .rdi = cb :=
    (hm5.regs .rdi _ hrdi5).trans ((hsv4 .rbp rfl).trans hrbp3')
  refine PRun.free_leaf hfree h0 hR4 hwf4 hm5 hrsp5 hww5 (by decide) hfr0 (by decide) hpc5
    (b := (cb, 16)) (by simp) hrdi5' fun st6 σ6 hpc6 hR6 _ _ keep6 _ _ ↦ ?_
  rw [List.erase_cons_head] at hR6
  have hfb : frameBytes = 2696 := rfl
  exact hgo st6 _ hpc6 hR6 ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ (k4.trans (kf keep6)) fun t ht v hv ↦
    keep6 (by omega) (by decide) (by simp) (keep4 (by omega) (by decide) (by simp)
      (keep2 (by omega) (by decide) (by simp) hv))

/-! ## The placed write -/

/-- **From the output's cells to the first counted write** (6085, over the call of `place_value` at 6395, to 6411): at the call the prior words' low limbs are at RSI, the loop's state is the one at the
entry of the write but for the runtime; then the put loop's head, `place_value`'s words at RBX. -/
theorem placed_open (C : KeccakCallees c.rt c.S) (hpl : Placed ExecuteMem.code k)
    {mo : Vector Nat 4} {tail b8 cap out : Nat} {xs : Vector Nat 2} {fl : KeccakFlags} {pb : Nat}
    {lanes : KeccakState} {s0 : LS} {m0 : MachineData} (h0 : On c s0 L m0) {x : Fin 8} (hx : fl.place = some x)
    (hpbP : E5.Pre.PlaceByte fl pb) {s : LS} {m md : MachineData}
    (hD : RoundsDone c s0 L m0 (keccakOffsets mo tail b8 cap out xs) fl pb out lanes s m md)
    {st1 : MachineState} {s1 : LS} {cb : BitVec 64} (hpc1 : st1.pc = Host.addrOf (k + 6085))
    (hC : CollectAt c s0 L m0 md s (s0.r.fp + out) (LeanVM.Semantics.placedCells x) s0.r.pc (LeanVM.Semantics.placedCells x) cb s1 st1.data)
    (hbn : s0.r.fp + out + LeanVM.Semantics.placedCells x ≤ maxCells) (hst1 : Step c s0 s1 [(cb, 16)] m0 st1.data)
    (w464 : WordAt st1.data.dmem (c.slot 464) 8 (2 ^ 64 - 1)) {R : MachineState → Prop} {F : Prop}
    (hgo : ∀ (st4 : MachineState) (s4 : LS) (pw pv : BitVec 64) (cp : Nat), st4.pc = Host.addrOf (k + 6411) →
      PutAt c s0 L m0 md s (s0.r.fp + out) (LeanVM.Semantics.placedCells x) (ProverAsm.Model.Execute.placeValue (priorWords s.mem (s0.r.fp + out) (LeanVM.Semantics.placedCells x)) (LeanVM.Semantics.keccakF1600 lanes) x) (placeFillsOf (priorWords s.mem (s0.r.fp + out) (LeanVM.Semantics.placedCells x)) (2 * x.val)) 0 cb pw pv cp s4 st4.data →
      Eventually (step1 Host.exe) R st4)
    (hstop : ∀ st', FailStop F st' → Eventually (step1 Host.exe) R st') :
    ProverX64V3Clmul.Runtime.Via (step1 Host.exe) (FailStop F) (fun b ↦ b.pc = Host.addrOf (k + 6395) ∧ (∃ s' d, b.data.dmem = d.dmem ∧ On c s' L d ∧ s'.ks = s.ks ∧ s'.es = s.es) ∧
      SegWalk.LimbsAt b.data.dmem (reg b.data .rsi) (priorWords s.mem (s0.r.fp + out) (LeanVM.Semantics.placedCells x))) R st1 := by
  set offs := keccakOffsets mo tail b8 cap out xs with hoffs
  have hP := hD.done
  have hn : 2 ≤ LeanVM.Semantics.placedCells x ∧ LeanVM.Semantics.placedCells x ≤ 3 := by
    have := x.isLt
    unfold LeanVM.Semantics.placedCells LeanVM.Semantics.placedCellsAt
      LeanVM.Semantics.keccakValueBytes
    omega
  -- The frame words at 5750.
  have kw : ∀ {o n v : Nat}, o + 8 + n ≤ frameBytes → 0 < n →
      Rounds.lim0.all (fun q ↦ decide (q.2.2 ≤ o + 8) || decide (o + 8 + n ≤ q.2.1)) = true →
      WordAt m.dmem (c.slot o) n v → WordAt md.dmem (c.slot o) n v := hD.keep
  have h20 := kw (o := 20) (n := 4) (by decide) (by decide) (by decide)
    (hP.words (20, 4, s0.r.pc) (by simp [kWords]))
  have h72 := kw (o := 72) (n := 8) (by decide) (by decide) (by decide)
    (hP.words (72, 8, c.ph.program.toNat) (by simp [kWords]))
  have h1232 := kw (o := 1232) (n := 8) (by decide) (by decide) (by decide)
    (hP.words (1232, 8, s0.r.steps) (by simp [kWords]))
  have h1264 := kw (o := 1264) (n := 8) (by decide) (by decide) (by decide)
    (hP.words (1264, 8, s0.r.bytecodeCount s0.r.pc - 1) (by simp [kWords]))
  have h1296 := kw (o := 1296) (n := 8) (by decide) (by decide) (by decide) hP.pb
  have hpbx : pb = 2 * x.val := hpbP.2 x hx
  -- The prior words' block (6085 to 6362), the words (to 6391).
  have hR1 := hC.prun hst1 h20 h72 h1232 h1264
  refine alloc_run hpl C.malloc h0 hpc1 hC hn.1 hbn hR1 w464 h1296 (fun st2 s2 pw hpc2 P0 ↦ ?_)
    fun st' h ↦ .done _ (.inl h)
  refine prior_run hpl (fun st3 s3 hpc3 hrdx3 P3 ↦ ?_) (LeanVM.Semantics.placedCells x - 1) 0
    (by omega) hpc2 P0
  -- `place_value` (6391 to 6411).
  refine (pv_run hpl C.placeValue h0 hpc3 P3 hrdx3 hD.at752 hpbx rfl hP.bound
    (fun t ht ↦ by
      have h := hD.cn (17 + t) (by omega)
      rwa [getD_of_length_le _ (by rw [E5.Pre.rcOf_length]; omega),
        show 2208 + 4 * (17 + t) = 2276 + 4 * t by omega] at h)
    (fun st4 s4 pv cp hpc4 Q0 ↦ hgo st4 s4 pw pv cp hpc4 Q0) hstop).mono fun b ⟨⟨hpcb, hd, hsi⟩, hR⟩ ↦ .inr ⟨⟨hpcb, ⟨s3, st3.data, hd, P3.run.on, P3.same.2.2.1, P3.same.2.2.2.1⟩, ?_⟩, hR⟩
  rw [hd, hsi]
  intro i hi
  have hi' : i < LeanVM.Semantics.placedCells x := by simpa [priorWords] using hi
  simpa [priorWords] using P3.prior i hi'

/-- **The placed write's puts and its row**, from the put loop's head with cell `0` next (6411) to the directive `iE` after the row's push; or the op's error exit, or a stop. -/
theorem placed_row {iE : Nat} (hE : Row.RowEnd iE) (C : KeccakCallees c.rt c.S) (hpl : Placed ExecuteMem.code k)
    {mo : Vector Nat 4} {tail b8 cap out : Nat} {xs : Vector Nat 2} {fl : KeccakFlags} {pb : Nat}
    {lanes : KeccakState} {s0 : LS} {m0 : MachineData}
    (hpre : OpPre c s0 L (.keccak mo tail b8 cap out xs fl) m0)
    (hW : ∀ a, s0.mem.used ≤ a → (s0.mem.cells a).word = 0) {x : Fin 8} (hx : fl.place = some x) {s : LS} {m md : MachineData}
    (hD : RoundsDone c s0 L m0 (keccakOffsets mo tail b8 cap out xs) fl pb out lanes s m md) (hlt : s0.r.fp + out < maxCells)
    (hbn : s0.r.fp + out + LeanVM.Semantics.placedCells x ≤ maxCells) {st4 : MachineState} {s4 : LS} {cb pw pv : BitVec 64} {cp : Nat} (hpc4 : st4.pc = Host.addrOf (k + 6411))
    (Q0 : PutAt c s0 L m0 md s (s0.r.fp + out) (LeanVM.Semantics.placedCells x) (ProverAsm.Model.Execute.placeValue (priorWords s.mem (s0.r.fp + out) (LeanVM.Semantics.placedCells x)) (LeanVM.Semantics.keccakF1600 lanes) x) (placeFillsOf (priorWords s.mem (s0.r.fp + out) (LeanVM.Semantics.placedCells x)) (2 * x.val)) 0 cb pw pv cp s4 st4.data) :
    Eventually (step1 Host.exe) (fun st ↦ (∃ s' : LS, E5.placedWrite (s0.r.fp + out) (ProverAsm.Model.Execute.placeValue (priorWords s.mem (s0.r.fp + out) (LeanVM.Semantics.placedCells x))
          (LeanVM.Semantics.keccakF1600 lanes) x) s.mem (LeanVM.Semantics.placedCells x) = .ok s'.mem ∧ (s'.mem.CountsLe ∧ s'.mem.counts ≤ 30 * s0.r.steps + 17 + LeanVM.Semantics.placedCells x) ∧
        s'.ks = s.ks ∧ Row.KPushAt iE c k s0 L m0 (emitOf c.prog s0.mem s0.r (.keccak mo tail b8 cap out xs fl)) s' st) ∨
      OpExit c k s0 L (.keccak mo tail b8 cap out xs fl) m0 st) st4 := by
  set offs := keccakOffsets mo tail b8 cap out xs with hoffs
  set ys := LeanVM.Semantics.keccakF1600 lanes with hys
  set base := s0.r.fp + out with hbase
  have h0 := hpre.on
  have hP := hD.done
  obtain ⟨hsr, hsks, hses, hsrh⟩ := hP.same
  have hpc32 : s0.r.pc < 2 ^ 32 := E1.wordAt_lt (hP.words (20, 4, s0.r.pc) (by simp [kWords]))
  have hfp32 : s0.r.fp < 2 ^ 32 := E1.wordAt_lt h0.held.fp
  obtain ⟨htab, hepc, hefp, heplaced, hefill⟩ :=
    emit_keccak_placed (prog := c.prog) hpre.ins hpc32 hfp32 hx hW
  have hwr : fl.written = LeanVM.Semantics.placedCells x := by
    simp [LeanVM.Semantics.KeccakFlagBits.written, hx]
  have hn : 2 ≤ LeanVM.Semantics.placedCells x ∧ LeanVM.Semantics.placedCells x ≤ 3 := by
    have := x.isLt
    unfold LeanVM.Semantics.placedCells LeanVM.Semantics.placedCellsAt
      LeanVM.Semantics.keccakValueBytes
    omega
  -- The model: the cells, the reads, the input; the write the placed one.
  have hok : ∀ i < 17, E5.keccakCellAt offs s0.r.fp i = .ok (cellOf offs s0.r.fp i) := fun i hi ↦
    keccakCellAt_ok (cellParts_eq offs i) (hP.inr i hi)
  have hrun := runOp_keccak_write c.plan s0.ks s0.mem s0.r mo tail b8 cap out xs fl
    (cellOf offs s0.r.fp) hok hP.reads hP.input hlt
  have hprior' : priorWords s.mem base (LeanVM.Semantics.placedCells x) =
      priorWords s0.mem base (LeanVM.Semantics.placedCells x) :=
    priorWords_reads hP.reads hW base _
  -- The frame words at 5750.
  have kw : ∀ {o n v : Nat}, o + 8 + n ≤ frameBytes → 0 < n →
      Rounds.lim0.all (fun q ↦ decide (q.2.2 ≤ o + 8) || decide (o + 8 + n ≤ q.2.1)) = true →
      WordAt m.dmem (c.slot o) n v → WordAt md.dmem (c.slot o) n v := hD.keep
  have h2072 := kw (o := 2072) (n := 8) (by decide) (by decide) (by decide) hP.fill
  -- The put loop (6411 to 6538).
  have hws : E5.placedWrite base (ProverAsm.Model.Execute.placeValue
      (priorWords s.mem base (LeanVM.Semantics.placedCells x)) ys x) s.mem
      (LeanVM.Semantics.placedCells x) =
      ProverAsm.Model.Execute.keccakWrite s.mem base fl ys := by
    rw [keccakWrite_place hx (by rw [hwr]; exact hbn), hwr]
  have hrunE : ∀ f, E5.placedWrite base (ProverAsm.Model.Execute.placeValue
      (priorWords s.mem base (LeanVM.Semantics.placedCells x)) ys x) s.mem (LeanVM.Semantics.placedCells x) = .error f →
      ProverAsm.Model.Execute.runOp c.plan s0.ks s0.mem s0.r (.keccak mo tail b8 cap out xs fl) = .error f := fun f hf ↦ by
    rw [hrun, ← hws, hf]
    rfl
  refine put_run hpl C.free C.memGrow C.memConflict C.memSpread h0
    (fun st5 s5 hpc5 Q ↦ ?_) (fun st5 f hf herr ↦ ?_) (fun f hf ↦ ⟨f, hrunE f hf⟩) (fun st' h ↦ .done _ (.inr (.inr h)))
    (LeanVM.Semantics.placedCells x - 1) 0 (by omega) hpc4 Q0
  swap
  · -- A failed put: the op's error.
    obtain ⟨hpc5, hks5, s5, eb, hon5, hst5, herr5, hfresh5⟩ := herr
    refine .done _ (.inr (.inl ⟨hks5, hpc5, s5, eb, f, hon5, hst5, herr5, hfresh5, hrunE f hf⟩))
  -- The frees (6538 to 6557).
  refine tail_run hpl C.free h0 hpc5 Q fun st6 s6 hpc6 hR6 hsame6 k6 kc6 ↦ ?_
  have hon6 := hR6.on
  obtain ⟨hm6, hr6, hks6, hes6, hrh6, hhk6⟩ := hsame6
  -- The row's staging and push (6557).
  set g : Nat → Nat := fun i ↦ if h : i < 4 then
      (placeFillsOf (priorWords s.mem base (LeanVM.Semantics.placedCells x)) (2 * x.val))[i].toNat
    else wordOf st6.data.dmem (c.slot (2176 + 8 * i)) 8 with hg
  have hK : KStageRun c s0 L m0 (emitOf c.prog s0.mem s0.r (.keccak mo tail b8 cap out xs fl)) g
      s6 st6.data := by
    refine ⟨hon6, hR6.step, hR6.keeps, hR6.pc, hR6.steps, ⟨?_, ?_, ?_⟩, fun i hi ↦ ?_,
      fun i hi ↦ ?_, ?_, htab, hepc, hefp, by rw [← hpre.bc_prev.1]; exact hR6.count,
      by rw [← hpre.bc_prev.1]; exact hpre.bc_prev.2, fun i hi ↦ ?_⟩
    · rw [hr6, Q.same.1, hsr]
    · rw [hes6, Q.same.2.2.1, hses]
    · rw [hrh6, Q.same.2.2.2.1, hsrh]
    · by_cases h4 : i < 4
      · simp only [hg, h4, ↓reduceDIte]
        exact k6 _ (List.mem_append_right _ (List.mem_map.2 ⟨i, List.mem_range.2 h4, rfl⟩)) _
          (Q.fills i h4)
      · simp only [hg, h4, ↓reduceDIte]
        exact E5.Row.wordAt_self (hon6.slot_mapped (by have : frameBytes = 2696 := rfl; omega))
    · simp only [hg, hi, ↓reduceDIte, heplaced, hwr]
      rw [hprior', getElem!_pos _ i hi]
    · rw [hefill]
      exact k6 (2072, 8) (keepOffs_put _ (by simp [keepOffsQ])) _
        (Q.keep (2072, 8) (by simp [keepOffsQ]) _ h2072)
    · -- The counts: the slots' `u32`s, the reads' then the written cells' (`keccak_rowCounts`).
      have h4 : ¬ (4 + i / 2 < 4) := by omega
      simp only [hg, h4, ↓reduceDIte]
      have hfb : frameBytes = 2696 := rfl
      have hslot : WordAt st6.data.dmem (c.slot (2208 + 4 * i)) 4
          ((E5.Pre.rcOf s0.mem offs s0.r.fp ++ readCountsN
            ((List.range fl.written).map (s0.r.fp + out + ·)) s.mem.cnt).getD i 0) := by
        rw [getD_append, E5.Pre.rcOf_length]
        split_ifs with h17
        · exact k6 _ (keepOffs_put _ (keepOffsQ_read h17)) _
            (Q.keep _ (keepOffsQ_read h17) _ (hD.cn i hi))
        · by_cases h20 : i - 17 < 3
          · have hw := kc6 (i - 17) h20 _ (Q.cw (i - 17) h20)
            rw [show 2276 + 4 * (i - 17) = 2208 + 4 * i by omega] at hw
            rw [hwr]
            exact hw
          · have hl : (readCountsN ((List.range fl.written).map (s0.r.fp + out + ·))
                s.mem.cnt).length ≤ i - 17 := by
              rw [readCountsN_length, List.length_map, List.length_range, hwr]; omega
            rw [getD_of_length_le _ hl]
            have hz := hD.cn i hi
            rw [getD_of_length_le _ (by rw [E5.Pre.rcOf_length]; omega),
              show 2208 + 4 * i = 2288 + 4 * (i - 20) by omega] at hz
            have hq := keepOffsQ_past (t := i - 20) (by omega)
            have := k6 _ (keepOffs_put _ hq) _ (Q.keep _ hq _ hz)
            rwa [show 2288 + 4 * (i - 20) = 2208 + 4 * i by omega] at this
      have hw8 := E5.Row.wordAt_self (d := st6.data.dmem) (a := c.slot (2176 + 8 * (4 + i / 2)))
        (n := 8) (hon6.slot_mapped (by omega))
      have hu := E5.Row.wordAt_u32 hw8 (o := i % 2) (Nat.mod_lt _ (by decide))
      rw [← c.slot_shift, show 2176 + 8 * (4 + i / 2) + 4 * (i % 2) = 2208 + 4 * i by omega] at hu
      rw [wordAt_unique hu hslot, ← hpre.rows.1,
        E5.Pre.keccak_rowCounts (E5.Row.countsOf_tab5 htab) hi, ← keccakReads_mem _ _ hP.reads]
  refine ev_at hpc6 ((kpush_ok hE C.malloc C.drowVecGrowOne hpl h0 hK).mono ?_)
  rintro st7 (h | hstop)
  · refine .inl ⟨s6, by rw [hm6]; exact Q.mem, by rw [hm6]; exact Q.cnt, hks6.trans Q.same.2.1, h⟩
  · exact .inr (.inr hstop)

/-- **The placed write to `OpPost`** (5750, `RoundsDone`, a placed write at `x`, the base
`fp + out` in range and in RCX), the op entered at `m0` in `s0` (`OpPre`), every cell at or past
`used` of word `0` there: the write, the row's staging and push, the back edge (`OpPost`); or the
op's error exit, or a stop. -/
theorem placed_ok (C : KeccakCallees c.rt c.S) (hpl : Placed ExecuteMem.code k)
    {mo : Vector Nat 4} {tail b8 cap out : Nat} {xs : Vector Nat 2} {fl : KeccakFlags} {pb : Nat}
    {lanes : KeccakState} {s0 : LS} {m0 : MachineData}
    (hpre : OpPre c s0 L (.keccak mo tail b8 cap out xs fl) m0)
    (hW : ∀ a, s0.mem.used ≤ a → (s0.mem.cells a).word = 0) {x : Fin 8} (hx : fl.place = some x)
    (hpbP : E5.Pre.PlaceByte fl pb) {s : LS} {m : MachineData} {st : MachineState}
    (hD : RoundsDone c s0 L m0 (keccakOffsets mo tail b8 cap out xs) fl pb out lanes s m st.data)
    (hpc : st.pc = Host.addrOf (k + 5750)) (hlt : s0.r.fp + out < maxCells)
    (hrcx : reg st.data .rcx = BitVec.ofNat 64 (s0.r.fp + out)) :
    Eventually (step1 Host.exe) (OpPost c k s0 L (.keccak mo tail b8 cap out xs fl) m0) st := by
  set offs := keccakOffsets mo tail b8 cap out xs with hoffs
  set ys := LeanVM.Semantics.keccakF1600 lanes with hys
  set base := s0.r.fp + out with hbase
  have h0 := hpre.on
  have hP := hD.done
  obtain ⟨hsr, hsks, hses, hsrh⟩ := hP.same
  have hpc32 : s0.r.pc < 2 ^ 32 := E1.wordAt_lt (hP.words (20, 4, s0.r.pc) (by simp [kWords]))
  have hfp32 : s0.r.fp < 2 ^ 32 := E1.wordAt_lt h0.held.fp
  obtain ⟨htab, hepc, hefp, heplaced, hefill⟩ :=
    emit_keccak_placed (prog := c.prog) hpre.ins hpc32 hfp32 hx hW
  have hwr : fl.written = LeanVM.Semantics.placedCells x := by
    simp [LeanVM.Semantics.KeccakFlagBits.written, hx]
  have hn : 2 ≤ LeanVM.Semantics.placedCells x ∧ LeanVM.Semantics.placedCells x ≤ 3 := by
    have := x.isLt
    unfold LeanVM.Semantics.placedCells LeanVM.Semantics.placedCellsAt
      LeanVM.Semantics.keccakValueBytes
    omega
  -- The model: the cells, the reads, the input; the write the placed one.
  have hok : ∀ i < 17, E5.keccakCellAt offs s0.r.fp i = .ok (cellOf offs s0.r.fp i) := fun i hi ↦
    keccakCellAt_ok (cellParts_eq offs i) (hP.inr i hi)
  have hrun := runOp_keccak_write c.plan s0.ks s0.mem s0.r mo tail b8 cap out xs fl
    (cellOf offs s0.r.fp) hok hP.reads hP.input hlt
  have h20 := hD.keep (o := 20) (n := 4) (by decide) (by decide) (by decide)
    (hP.words (20, 4, s0.r.pc) (by simp [kWords]))
  -- The output's cells (5750 to 6085).
  have hpast : maxCells < s0.r.fp + out + LeanVM.Semantics.placedCells x →
      ProverAsm.Model.Execute.runOp c.plan s0.ks s0.mem s0.r (.keccak mo tail b8 cap out xs fl) = .error .outOfMemory := fun h ↦ by
    rw [hrun, keccakWrite_place_error hx hlt (by rw [hwr]; omega)]
    rfl
  refine cells_run hpl C.shuntNext C.malloc babyBlocksPos h0 hD hpc hx hpbP hlt hrcx (fun h ↦ ⟨_, hpast h⟩)
    (fun st1 s1 cb j hpc1 hC ↦ ?_) fun st' h ↦ .done _ (.inr h)
  rcases hC.out with ⟨rfl, hbn, hst1, w464⟩ | ⟨hjn, hge, ee, f, hst1, hfresh, hcbn, hnew, htag⟩
  swap
  · -- A cell past `MAX_CELLS`: `OutOfMemory`.
    refine (collect_err hpl C.free h0 hpc1 hC hjn hst1 hfresh hcbn hnew htag
      (hD.on.pcIs_word h20)).mono ?_
    rintro st2 (⟨hpc2, hks2, s2, eb, hon2, hst2, herr2, hfresh2⟩ | hstop)
    · refine .inl ⟨hks2, .inr (.inr ⟨hpc2, s2, eb, .outOfMemory, hon2, hst2, herr2, hfresh2, hpast (by omega)⟩)⟩
    · exact .inr (hstop.with ⟨_, hpast (by omega)⟩)
  refine (placed_open C hpl h0 hx hpbP hD hpc1 hC hbn hst1 w464 (F := OpFails c s0 (.keccak mo tail b8 cap out xs fl) ∧ c.Wide) (fun st4 s4 pw pv cp hpc4 Q0 ↦ ?_)
    fun st' h ↦ .done _ (.inr h)).run fun st' h ↦ .inr h
  refine (placed_row Row.row_ok C hpl hpre hW hx hD hlt hbn hpc4 Q0).mono ?_
  rintro st7 (⟨s6, hw6, ⟨hcle, hcnt⟩, hks6, hpc7, hks7, s7, hon7, hst7, hmem7, hr7, hks7', hhk7, hes7, hrdi7, h12327⟩ | hpost)
  swap
  · exact hpost.post
  -- The back edge: `OpPost`'s first branch.
  obtain ⟨-, -, hbc, -⟩ := hpre.cnt
  refine .inl ⟨hks7, .inl ⟨s7, hon7, hst7, ?_, hes7, hpc7, hrdi7, by rw [hr7],
    (by rw [hr7]; exact hfp32), h12327, ?_, ?_, fun i ↦ ?_⟩⟩
  · rw [hrun, keccakWrite_place hx (by rw [hwr]; exact hbn), hwr, hw6, hmem7, hr7, hks7', hks6, hsks]
    rfl
  · rw [hmem7]; exact hcle
  · show s7.mem.counts ≤ 30 * (s0.r.steps + 1)
    rw [hmem7]
    have := hn.2
    omega
  · show s7.r.bytecodeCount i ≤ s0.r.steps + 1
    rw [hr7]; exact hbc i

/-- **`KECCAK`'s placed write**, from its callees' contracts. -/
theorem placedOk {K : MemWalkKit} {rt : Runtime} {S : Nat} : E5.PlacedOk K rt S := by
  intro C k hpl c s0 L m0 mo tail b8 cap out xs fl pb lanes s m st hK hrt hS hpre hW hplace hpbP
    hpc hD hlt hrcx
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp hplace
  subst hrt hS
  exact placed_ok C hpl hpre hW hx hpbP hD hpc hlt hrcx

end

#guard_axioms tail_run
#guard_axioms placed_ok
#guard_axioms placedOk

end ProverX64V3Clmul.Execute.WalkMem.E5.Place

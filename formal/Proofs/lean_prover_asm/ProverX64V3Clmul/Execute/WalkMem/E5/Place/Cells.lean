module

public import ProverX64V3Clmul.Execute.WalkMem.Fails
public import ProverX64V3Clmul.Execute.WalkMem.E3.Set.NewChunk
public import ProverX64V3Clmul.Execute.WalkMem.E5.Place.NextCall
public import ProverX64V3Clmul.Execute.WalkMem.E5.Place.CellWalks
public import ProverX64V3Clmul.Execute.WalkMem.E5.Out.Start
public import ProverAsm.Runtime.X64.CallRule
import ProverAsm.Heavy
import ProverAsm.Runtime.X64.CallRuleTac

/-!
# `walk::<Mem>`'s `KECCAK` handler (x86-64): the placed write's cells

From 5750 (`RoundsDone`, a placed write, the base in range and in RCX) the handler collects the
output's `n = (pb + 35) >> 4` cells `base + j` through `next` into a `Vec<u32>` (`malloc(16)`, its
capacity `4`): `cells_start` to `next`'s first return in the loop (5796, `CellLoop 1`),
`cells_step` one more cell, `cells_run` to `6085` (`CollectAt`): all `n` cells, or a cell past
`MAX_CELLS` with the residual its error.

The frame words the placed write keeps from 5750 on are `keepOffs` (`KeepsP`).
-/

namespace ProverX64V3Clmul.Execute.WalkMem.E5.Place

open ProverX64V3Clmul.Runtime (AllocAbort FailStop)
open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.ExecuteMem ProverX64V3Clmul.Execute.WalkMem
open ProverX64V3Clmul.Execute.WalkMem.E2 (hasC isStop ev_at)
open ProverX64V3Clmul.Execute.WalkMem.E3 (slot_load wordAt_low slot_above not_leafW_ret LeafW)
open ProverX64V3Clmul.Execute.WalkMem.E3.Xor (XRun spill4)
open ProverX64V3Clmul.Execute.WalkMem.E5.Out (leaf_word missAll walkOk_spec placedC_eval)
open ProverX64V3Clmul.Execute.WalkMem.E5.Pre (RoundsDone kWords trunc32_eval)
open ProverX64V3Clmul.Execute.SegWalk (u32Arg NewErrAt errBytes)
open ProverAsm.Model.Execute (maxCells keccakOffsets)
open LeanVM.Semantics (KeccakFlags KeccakState)

@[expose] public section

/-! ## The words kept -/

/-- The frame words the put loop keeps, `(offset, bytes)`: the pc (`20`, `80`), the program
(`72`), the steps (`1232`), the count (`1264`), the placed byte (`1296`), the fill (`2072`), the
lanes (`752 + 8 l`), the row's counts' slots but the first three written cells' (`2208 + 4 i`, the
reads'; `2288 + 4 t`). -/
def keepOffsQ : List (Nat × Nat) :=
  [(20, 4), (72, 8), (80, 4), (1232, 8), (1264, 8), (1296, 8), (2072, 8)] ++
    ((List.range 25).map fun l ↦ (752 + 8 * l, 8)) ++
    ((List.range 17).map fun i ↦ (2208 + 4 * i, 4)) ++ (List.range 10).map fun t ↦ (2288 + 4 * t, 4)

/-- The first three written cells' counts' slots (`2276 + 4 t`), which the put loop writes. -/
def cwOffs : List (Nat × Nat) := (List.range 3).map fun t ↦ (2276 + 4 * t, 4)

/-- The frame words the placed write keeps from 5750 to its put loop: `keepOffsQ` and `cwOffs`. -/
def keepOffs : List (Nat × Nat) := keepOffsQ ++ cwOffs

theorem keepOffs_frame : ∀ w ∈ keepOffs, w.1 + 8 + w.2 ≤ frameBytes ∧ 0 < w.2 := by decide

theorem keepOffs_lane {l : Nat} (hl : l < 25) : (752 + 8 * l, 8) ∈ keepOffs :=
  List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
    (List.mem_append_right _ (List.mem_map.2 ⟨l, List.mem_range.2 hl, rfl⟩))))

theorem keepOffsQ_read {i : Nat} (hi : i < 17) : (2208 + 4 * i, 4) ∈ keepOffsQ :=
  List.mem_append_left _ (List.mem_append_right _ (List.mem_map.2 ⟨i, List.mem_range.2 hi, rfl⟩))

theorem keepOffsQ_past {t : Nat} (ht : t < 10) : (2288 + 4 * t, 4) ∈ keepOffsQ :=
  List.mem_append_right _ (List.mem_map.2 ⟨t, List.mem_range.2 ht, rfl⟩)

theorem keepOffs_cw {t : Nat} (ht : t < 3) : (2276 + 4 * t, 4) ∈ keepOffs :=
  List.mem_append_right _ (List.mem_map.2 ⟨t, List.mem_range.2 ht, rfl⟩)

/-- **The words `keepOffs` kept** from `m` to `m'`. -/
def KeepsP (c : Ctx) (m m' : MachineData) : Prop :=
  ∀ w ∈ keepOffs, ∀ v, WordAt m.dmem (c.slot w.1) w.2 v → WordAt m'.dmem (c.slot w.1) w.2 v

theorem KeepsP.trans {c : Ctx} {m1 m2 m3 : MachineData} (h1 : KeepsP c m1 m2) (h2 : KeepsP c m2 m3) :
    KeepsP c m1 m3 := fun w hw v h ↦ h2 w hw v (h1 w hw v h)

/-- **The words `keepOffsQ` kept** from `m` to `m'`. -/
def KeepsQ (c : Ctx) (m m' : MachineData) : Prop :=
  ∀ w ∈ keepOffsQ, ∀ v, WordAt m.dmem (c.slot w.1) w.2 v → WordAt m'.dmem (c.slot w.1) w.2 v

theorem KeepsQ.trans {c : Ctx} {m1 m2 m3 : MachineData} (h1 : KeepsQ c m1 m2) (h2 : KeepsQ c m2 m3) :
    KeepsQ c m1 m3 := fun w hw v h ↦ h2 w hw v (h1 w hw v h)

theorem KeepsP.q {c : Ctx} {m m' : MachineData} (h : KeepsP c m m') : KeepsQ c m m' :=
  fun w hw ↦ h w (List.mem_append_left _ hw)

/-- A placed byte's cells: `(pb + 35) >> 4` in 32 bits. -/
theorem nP_eval [Host] {env : Env} {pb : Nat}
    (h : env.load 0 1304 8 = BitVec.ofNat 64 pb) (hpb : pb < 256) :
    nP.eval env = BitVec.ofNat 64 ((pb + 35) / 16) := by
  apply BitVec.eq_of_toNat_eq
  show (BinOp.apply .shr .W32 (BinOp.apply .add .W32 (BitVec.ofNat 64 35) (env.load 0 1304 8))
    (BitVec.ofNat 64 4)).toNat = _
  have hs : shiftCount .W32 (BitVec.ofNat 64 4) = 4 := rfl
  have hu : ∀ (x : BitVec 32) (n : Nat), (x.ushiftRight n).toNat = x.toNat / 2 ^ n :=
    fun x n ↦ by rw [← Nat.shiftRight_eq_div_pow]; rfl
  rw [h]
  simp only [BinOp.apply, hs, hu, low, ext, Width.bits, BitVec.toNat_setWidth, BitVec.toNat_add,
    BitVec.toNat_ofNat]
  omega

/-- `malloc`'s null test not taken: RAX not `0`. -/
theorem rax_ne_of_null [Host] {env : Env}
    (h : E4.Deref.Tail.nullC.eval env = false) : env.regs .rax ≠ 0 := by
  simp only [E4.Deref.Tail.nullC, SBool.eval, CmpOp.apply, Sym.eval, BinOp.apply, low_W64, ext_W64,
    BitVec.and_self, beq_eq_false_iff_ne] at h
  exact h

/-- `malloc`'s null test taken: RAX `0`. -/
theorem rax_eq_of_null [Host] {env : Env}
    (h : E4.Deref.Tail.nullC.eval env = true) : env.regs .rax = 0 := by
  simp only [E4.Deref.Tail.nullC, SBool.eval, CmpOp.apply, Sym.eval, BinOp.apply, low_W64, ext_W64,
    BitVec.and_self, beq_iff_eq] at h
  exact h

/-- `next`'s result's test, `EAX` against `1`. -/
theorem noneC_eval [Host] {env : Env} {x : Nat}
    (h : ((env.regs .rax).setWidth 32).toNat = x) : noneC.eval env = !decide (x = 1) := by
  show (!CmpOp.apply .eq .W32 (env.regs .rax) (BitVec.ofNat 64 1)) = _
  congr 1
  simp only [CmpOp.apply, low, Width.bits]
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff, ← h]
  constructor
  · intro he; rw [he]; rfl
  · intro he; apply BitVec.eq_of_toNat_eq; rw [he]; rfl

variable [Host] {k : Nat} {c : Ctx} {L : Nat}

/-- **A walk's leaf keeps `keepOffs`** where its writes `lim` miss them. -/
theorem KeepsP.leaf {s : LS} {m m' : MachineData} (hon : On c s L m) {ex : List Region}
    {ro : List Nat} {ret : BitVec 64} (hwf : (c.env m ex ro ret).WFRo) {S : SState}
    (hm : Match (c.env m ex ro ret) S m') {lim : List (Nat × Nat × Nat)}
    (hw : writesWithin S lim = true) (hro : 0 ∉ ro)
    (hmiss : keepOffs.all (fun w ↦ lim.all fun q ↦ if q.1 = 0 then
      decide (q.2.2 ≤ w.1 + 8) || decide (w.1 + 8 + w.2 ≤ q.2.1)
      else decide (q.2.2 ≤ ((fixedSizes ++ ex.map (·.2))[q.1]?).getD 0)) = true) :
    KeepsP c m m' := fun w hw' _ hv ↦
  hon.slot_kept hwf hm hw hro (keepOffs_frame w hw').1 (keepOffs_frame w hw').2
    (List.all_eq_true.1 hmiss w hw') hv

omit [Host] in
/-- `wP0`'s writes miss `keepOffs`. -/
theorem limP0_keep : keepOffs.all (fun w ↦ limP0.all fun q ↦
    decide (q.2.2 ≤ w.1 + 8) || decide (w.1 + 8 + w.2 ≤ q.2.1)) = true := by decide +kernel

omit [Host] in
/-- `next`'s writes at the iterator `1968(%rsp)` miss `keepOffs`. -/
theorem next1968_keep : keepOffs.all (fun w ↦ [(1984, 4), (464, 104)].all fun x ↦
    decide (w.1 + w.2 ≤ x.1) || decide (x.1 + x.2 ≤ w.1)) = true := by decide +kernel

omit [Host] in
/-- **A step that keeps the frame words its writes `lim` miss keeps `keepOffs`**, which they miss. -/
theorem KeepsP.of_lim {m m' : MachineData} {lim : List (Nat × Nat × Nat)}
    (keep : ∀ {o n v : Nat}, o + 8 + n ≤ frameBytes → 0 < n →
      lim.all (fun q ↦ decide (q.2.2 ≤ o + 8) || decide (o + 8 + n ≤ q.2.1)) = true →
      WordAt m.dmem (c.slot o) n v → WordAt m'.dmem (c.slot o) n v)
    (hmiss : keepOffs.all (fun w ↦ lim.all fun q ↦
      decide (q.2.2 ≤ w.1 + 8) || decide (w.1 + 8 + w.2 ≤ q.2.1)) = true) :
    KeepsP c m m' := fun w hw _ hv ↦
  keep (keepOffs_frame w hw).1 (keepOffs_frame w hw).2 (List.all_eq_true.1 hmiss w hw) hv

/-- **A call's return keeps `keepOffs`**: the frame above `R` kept but the slots `xs`, which miss
them. -/
theorem KeepsP.of_frame {s : LS} {m m' : MachineData} (hon : On c s L m)
    {xs : List (Nat × Nat)}
    (hfr : ∀ p, InRange (c.R - 8#64) frameBytes p → (∀ x ∈ xs, ¬ InRange (c.slot x.1) x.2 p) →
      m'.dmem.get? p = m.dmem.get? p)
    (hx : ∀ x ∈ xs, x.1 + 8 + x.2 ≤ frameBytes ∧ 0 < x.2)
    (hmiss : keepOffs.all (fun w ↦ xs.all fun x ↦
      decide (w.1 + w.2 ≤ x.1) || decide (x.1 + x.2 ≤ w.1)) = true) :
    KeepsP c m m' := fun w hw _ hv ↦ by
  have hnw := hon.frame_noWrap
  obtain ⟨hle, hn⟩ := keepOffs_frame w hw
  refine wordAt_keep hv fun p hp ↦ hfr p ?_ fun x hx' hpx ↦ ?_
  · have := slot_range hnw hle hn hp
    have hnw' := hnw
    unfold NoWrap at hnw'
    rw [ProverX64V3Clmul.Runtime.inRange_iff hnw']; omega
  · have h1 := slot_range hnw hle hn hp
    have h2 := slot_range hnw (hx x hx').1 (hx x hx').2 hpx
    have h3 := List.all_eq_true.1 (List.all_eq_true.1 hmiss w hw) x hx'
    simp only [Bool.or_eq_true, decide_eq_true_eq] at h3
    omega

omit [Host] in
/-- A copy of `n` bytes: a word at `a` in `d` is at `a'` in `d'`. -/
theorem wordAt_copy {d d' : DataMem} {a a' : BitVec 64} {n v : Nat} (h : WordAt d a n v)
    (hb : ∀ i < n, d'.get? (a' + BitVec.ofNat 64 i) = d.get? (a + BitVec.ofNat 64 i)) :
    WordAt d' a' n v := by
  obtain ⟨hm, hw⟩ := h
  refine ⟨fun i hi ↦ by rw [hb i hi]; exact hm i hi, ?_⟩
  rw [← hw]
  unfold wordOf
  congr 1
  exact List.map_congr_left fun i hi ↦ by rw [hb i (List.mem_range.1 hi)]

/-- A frame slot's value from a leaf's 8-byte write, the leaf's writes as `findWrite`s. -/
theorem leaf_word8 {ex : List Region} {ro : List Nat} {ret : BitVec 64} {S : SState}
    {m st : MachineData} (hm : Match (c.env m ex ro ret) S st) {o : Nat} (hle : o + 16 ≤ frameBytes)
    {v : Sym} (hw : ∀ t < 8, findWrite 0 (o + 8 + t) S.mem = some (v, t)) {w : Nat}
    (hv : v.eval (c.env m ex ro ret) = BitVec.ofNat 64 w) (hw64 : w < 2 ^ 64) :
    WordAt st.dmem (c.slot o) 8 w :=
  leaf_word hm hle (by
    simp only [E5.Out.wordW, List.all_eq_true, List.mem_range, beq_iff_eq]
    exact hw) hv hw64

/-- A frame pointer's value. -/
theorem ptr_slot {ex : List Region} {ro : List Nat} {ret : BitVec 64} {m : MachineData} (o : Nat) :
    (Sym.ptr 0 ((o + 8 : Nat) : Int)).eval (c.env m ex ro ret) = BitVec.ofNat 64 (c.slot o).toNat := by
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  exact (eval_ptr (show (c.env m ex ro ret).regions[0]? = some (c.R - 8#64, frameBytes) from rfl)
    (o + 8)).trans (WalkMem.slot_eq c o)

/-- **A frame word a call kept**: the frame kept but two slots `a`, `b`, a word apart from both. -/
theorem frame_word {s : LS} {m : MachineData} (hon : On c s L m) {d d' : DataMem} {a na b nb : Nat}
    (hfr : ∀ p, InRange (c.R - 8#64) frameBytes p → ¬ InRange (c.slot a) na p →
      ¬ InRange (c.slot b) nb p → d'.get? p = d.get? p)
    (ha : a + 8 + na ≤ frameBytes) (hna : 0 < na) (hb : b + 8 + nb ≤ frameBytes) (hnb : 0 < nb)
    {o n v : Nat} (hle : o + 8 + n ≤ frameBytes) (hn : 0 < n) (h1 : o + n ≤ a ∨ a + na ≤ o)
    (h2 : o + n ≤ b ∨ b + nb ≤ o) (hw : WordAt d (c.slot o) n v) : WordAt d' (c.slot o) n v := by
  have hnw := hon.frame_noWrap
  refine wordAt_keep hw fun p hp ↦ ?_
  have hr := slot_range hnw hle hn hp
  refine hfr p ?_ (fun h' ↦ ?_) fun h' ↦ ?_
  · have hnw' := hnw
    unfold NoWrap at hnw'
    rw [ProverX64V3Clmul.Runtime.inRange_iff hnw']; omega
  · have := slot_range hnw ha hna h'; omega
  · have := slot_range hnw hb hnb h'; omega

/-- **The placed write's start** (5750 to `next`'s first return, 5769): from `RoundsDone`, a placed
write, the base `fp + out` in range and in RCX: `next`'s return with the run (`PRun`, no block
held), the iterator at `1968(%rsp)` with `start` `1`, `n` cells to place, the first cell `base` in
EDX, the residual `Ok`; or a stop. -/
theorem start_call (hpl : Placed ExecuteMem.code k) (C : Callee.ShuntNextSpec c.rt c.S)
    (hbaby : BabyBlocksPos) {mo : Vector Nat 4} {tail b8 cap out : Nat}
    {xs : Vector Nat 2} {fl : KeccakFlags} {pb : Nat} {lanes : KeccakState} {s0 : LS}
    {m0 : MachineData} (h0 : On c s0 L m0) {s : LS} {m : MachineData} {st : MachineState}
    (hD : RoundsDone c s0 L m0 (keccakOffsets mo tail b8 cap out xs) fl pb out lanes s m st.data)
    (hpc : st.pc = Host.addrOf (k + 5750)) {x : Fin 8} (hx : fl.place = some x)
    (hpbP : E5.Pre.PlaceByte fl pb) (hlt : s0.r.fp + out < maxCells)
    (hrcx : reg st.data .rcx = BitVec.ofNat 64 (s0.r.fp + out)) {R : MachineState → Prop} {F : Prop}
    (hgo : ∀ (st' : MachineState) (s' : LS), st'.pc = Host.addrOf (k + 5769) →
      PRun c s0 L m0 [] s' st'.data →
      s'.mem = s.mem ∧ s'.r = s.r ∧ s'.ks = s.ks ∧ s'.es = s.es ∧ s'.rh = s.rh ∧ s'.hk = s.hk →
      KeepsP c st.data st'.data →
      WordAt st'.data.dmem (c.slot 1968) 8 (c.slot 72).toNat →
      WordAt st'.data.dmem (c.slot 1976) 8 (c.slot 1484).toNat →
      WordAt st'.data.dmem (c.slot 1984) 4 1 →
      WordAt st'.data.dmem (c.slot 1988) 4 (LeanVM.Semantics.placedCells x) →
      WordAt st'.data.dmem (c.slot 1992) 8 (c.slot 464).toNat →
      WordAt st'.data.dmem (c.slot 1484) 4 (s0.r.fp + out) →
      WordAt st'.data.dmem (c.slot 464) 8 (2 ^ 64 - 1) →
      u32Arg st'.data .rax = 1 → u32Arg st'.data .rdx = s0.r.fp + out →
      Eventually (step1 Host.exe) R st')
    (hstop : ∀ st', FailStop (F ∧ c.Wide) st' → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  set base := s0.r.fp + out with hbase
  have hP := hD.done
  have hon := hD.on
  have hb28 : base < 2 ^ 28 := hlt
  have kw : ∀ {o n v : Nat}, o + 8 + n ≤ frameBytes → 0 < n →
      Rounds.lim0.all (fun q ↦ decide (q.2.2 ≤ o + 8) || decide (o + 8 + n ≤ q.2.1)) = true →
      WordAt m.dmem (c.slot o) n v → WordAt st.data.dmem (c.slot o) n v := hD.keep
  have hx0 : XRun c s0 L m0 s st.data :=
    ⟨hon, hD.step, hD.keeps,
      kw (by decide) (by decide) (by decide) (hP.words (20, 4, s0.r.pc) (by simp [kWords])),
      kw (by decide) (by decide) (by decide)
        (hP.words (72, 8, c.ph.program.toNat) (by simp [kWords])),
      kw (by decide) (by decide) (by decide) (hP.words (1232, 8, s0.r.steps) (by simp [kWords])),
      kw (by decide) (by decide) (by decide)
        (hP.words (1264, 8, s0.r.bytecodeCount s0.r.pc - 1) (by simp [kWords]))⟩
  have h80 := kw (o := 80) (n := 4) (by decide) (by decide) (by decide)
    (hP.words (80, 4, s0.r.pc) (by simp [kWords]))
  have h1348 := kw (by decide) (by decide) (by decide) hP.ent.w1348
  have h1296 := kw (by decide) (by decide) (by decide) hP.pb
  have hpb256 : pb < 256 := hpbP.1
  have hpbx : pb = 2 * x.val := hpbP.2 x hx
  have hn : (pb + 35) / 16 = LeanVM.Semantics.placedCells x := by
    unfold LeanVM.Semantics.placedCells LeanVM.Semantics.placedCellsAt
      LeanVM.Semantics.keccakValueBytes
    omega
  -- The walk to `next`'s call.
  set ret0 := (Host.addrOf (k + 5769)).toBitVec with hret0
  set env := c.env st.data [] [] ret0 with henv
  have hb0 : env.regions[0]? = some (c.R - 8#64, frameBytes) := rfl
  have hwf : env.WFRo := hon.env_wf (fun _ h ↦ absurd h List.not_mem_nil)
    (fun _ h ↦ absurd h List.not_mem_nil) fun _ _ _ _ _ _ hj _ ↦ by simp at hj
  have hm : Match env E5.Pre.sNone st.data := hon.handler_match
    (fun _ h ↦ absurd h List.not_mem_nil) (fun _ h ↦ absurd h List.not_mem_nil)
    (fun _ h ↦ absurd h List.not_mem_nil) (fun _ h ↦ absurd h List.not_mem_nil)
    (fun _ h ↦ absurd h List.not_mem_nil)
  have hplc : E5.Out.placedC.eval env = false := by
    rw [placedC_eval (f := fl) (pb := pb)
      (slot_load (o := 1348) (wordAt_low (n := 1) (m := 3) h1348)), hx]
    rfl
  obtain ⟨hw0, hff0, hrsp0, hrdi0, hi0, hi8, hij, hin, hi24, hres0, hbase0⟩ := p0_leaf
  refine walk_then hpl p0_eq hwf ⟨trivial, rfl, trivial⟩ hpc hm
    ⟨fun st1 ⟨_, hc1, _⟩ ↦ ?_, fun st1 ⟨hm1, _, hpc1⟩ ↦ ?_, trivial⟩
  · have := (E2.cond_of hc1 (List.mem_singleton_self _)).symm.trans hplc
    exact absurd this (by decide)
  -- The machine before the call, RSP `R`.
  set xm : MachineData := { st1.data with regs := st.data.regs } with hxm
  obtain ⟨hr, keepL, -⟩ := (PRun.ofX hx0).slotLeaf h0 hwf hm1 (x := xm) rfl hon.rsp rfl hw0
    (by decide) (by decide) (by decide)
  obtain ⟨-, hce⟩ := hon.spillLeaf_of_match hwf hm1 hrsp0 hw0 hff0
    (fun q hq ↦ by simp only [limP0, List.mem_cons, List.not_mem_nil, or_false] at hq
                   rcases hq with rfl | rfl | rfl | rfl <;> decide) (hm1.df.trans hon.df)
  have hrdi : reg st1.data .rdi = c.slot 1968 :=
    (hm1.regs .rdi _ hrdi0).trans (by rw [show (1976 : Int) = ((1968 + 8 : Nat) : Int) from rfl,
      ptr_slot (c := c) (m := st.data) (ex := []) (ro := []) (ret := ret0) 1968,
      BitVec.ofNat_toNat, BitVec.setWidth_eq])
  have w1968 : WordAt st1.data.dmem (c.slot 1968) 8 (c.slot 72).toNat :=
    leaf_word8 hm1 (o := 1968) (by decide) hi0 (ptr_slot 72) (BitVec.isLt _)
  have w1976 : WordAt st1.data.dmem (c.slot 1976) 8 (c.slot 1484).toNat :=
    leaf_word8 hm1 (o := 1976) (by decide) hi8 (ptr_slot 1484) (BitVec.isLt _)
  have w1984 : WordAt st1.data.dmem (c.slot 1984) 4 0 :=
    spill4 hm1 (o := 1984) (by decide) hij rfl (by decide)
  have hnv : nP.eval env = BitVec.ofNat 64 (LeanVM.Semantics.placedCells x) :=
    hn ▸ nP_eval (slot_load (o := 1296) h1296) hpb256
  have hn32 : LeanVM.Semantics.placedCells x < 2 ^ 32 := by
    have := x.isLt
    unfold LeanVM.Semantics.placedCells LeanVM.Semantics.placedCellsAt
      LeanVM.Semantics.keccakValueBytes
    omega
  have w1988 : WordAt st1.data.dmem (c.slot 1988) 4 (LeanVM.Semantics.placedCells x) :=
    spill4 hm1 (o := 1988) (by decide) hin hnv hn32
  have w1992 : WordAt st1.data.dmem (c.slot 1992) 8 (c.slot 464).toNat :=
    leaf_word8 hm1 (o := 1992) (by decide) hi24 (ptr_slot 464) (BitVec.isLt _)
  have w464 : WordAt st1.data.dmem (c.slot 464) 8 (2 ^ 64 - 1) :=
    leaf_word8 hm1 (o := 464) (by decide) hres0 rfl (by decide)
  have w1484 : WordAt st1.data.dmem (c.slot 1484) 4 base :=
    spill4 hm1 (o := 1484) (by decide) hbase0 (trunc32_eval hrcx (by omega)) (by omega)
  have w72 : WordAt st1.data.dmem (c.slot 72) 8 c.ph.program.toNat := hr.program
  have w80 : WordAt st1.data.dmem (c.slot 80) 4 s0.r.pc :=
    keepL (by decide) (by decide) (by decide) h80
  refine next_call C hbaby h0 hr (st1 := st1) rfl hce hpc1 (it := 1968) (by decide) (by decide)
    (by decide) (by decide) hrdi w1968 w1976 w1984 w1988 w1992 w72 w80 w1484 w464
    (fun st' s' hpc' hr' hsame hfr hsv hblk hres ↦ ?_)
    (fun st' _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hge _ _ _ ↦ absurd hge (by omega))
    (fun h ↦ absurd h.2 (by have : maxCells = 2 ^ 28 := rfl; omega)) hstop
  have fw : ∀ {o n v : Nat}, o + 8 + n ≤ frameBytes → 0 < n → (o + n ≤ 1984 ∨ 1984 + 4 ≤ o) →
      (o + n ≤ 464 ∨ 464 + errBytes ≤ o) → WordAt st1.data.dmem (c.slot o) n v →
      WordAt st'.data.dmem (c.slot o) n v := fun hle hn h1 h2 hw ↦
    frame_word hr.on hfr (by decide) (by decide) (by decide) (by decide) hle hn h1 h2 hw
  have hkp : KeepsP c st.data st'.data :=
    (KeepsP.of_lim keepL limP0_keep).trans
    (KeepsP.of_frame hr.on (xs := [(1984, 4), (464, 104)])
      (fun p hp hx' ↦ hfr p hp (hx' (1984, 4) (by simp)) (hx' (464, 104) (by simp)))
      (by simp only [List.mem_cons, List.not_mem_nil, or_false]
          rintro x (rfl | rfl) <;> exact ⟨by decide, by decide⟩) next1968_keep)
  rcases hres with ⟨-, -, hax, hdx, hj1, hres'⟩ | ⟨hle, -⟩
  · exact hgo st' s' hpc' hr' hsame hkp
      (fw (by decide) (by decide) (by decide) (by decide) w1968)
      (fw (by decide) (by decide) (by decide) (by decide) w1976) hj1
      (fw (by decide) (by decide) (by decide) (by decide) w1988)
      (fw (by decide) (by decide) (by decide) (by decide) w1992)
      (fw (by decide) (by decide) (by decide) (by decide) w1484) hres' hax hdx
  · have := x.isLt
    unfold LeanVM.Semantics.placedCells LeanVM.Semantics.placedCellsAt
      LeanVM.Semantics.keccakValueBytes at hle
    omega

/-! ## The cells' loop -/

/-- A temporary block (not wrapping) is apart from the fixed regions. -/
theorem _root_.ProverX64V3Clmul.Execute.WalkMem.TempSafe.fixed_apart {s : LS} {m : MachineData} (hon : On c s L m) {b : Region}
    (hT : TempSafe c s m b) : ∀ r ∈ c.fixedRegs, Apart b.1 b.2 r.1 r.2 := fun r hr ↦
  (ProverX64V3Clmul.Hints.apart_of_notIn (c.fixedRegs_pos r hr) hT.1 (hon.fixed_noWrap hr)
    fun _ hi hin ↦ (hT.2 _ (Hints.inRange_off0 hi)).2.2.2.1
      ⟨r, List.mem_append_left _ hr, hin⟩).symm

/-- **A walk's environment with one temporary block** (region `5`) is well formed. -/
theorem _root_.ProverX64V3Clmul.Execute.WalkMem.TempSafe.env_wf {s : LS} {m : MachineData} (hon : On c s L m) {b : Region}
    (hT : TempSafe c s m b) (hnw : NoWrap b.1 b.2) {ret : BitVec 64} :
    (c.env m [b] [] ret).WFRo :=
  hon.env_wf (fun e he ↦ by
      rw [List.mem_singleton.1 he]
      exact ⟨fun i hi ↦ (hT.2 _ (Hints.inRange_off0 hi)).1, hnw⟩)
    (fun e he ↦ by rw [List.mem_singleton.1 he]; exact TempSafe.fixed_apart hon hT)
    fun j j' e e' hj _ he he' ↦ by
      rcases j with _ | j <;> rcases j' with _ | j' <;> simp at he he' hj

/-- **At `next`'s return in the cells' loop** (5796), `j` cells collected into the block `cb`
(capacity `4`, at `1320(%rsp)`, its pointer at `1328(%rsp)`), the iterator at `1680(%rsp)`, from
the base `base`, `n` cells: the run holding `cb`, the loop's state as at 5750 (`sP`) but the
runtime's, `keepOffs` kept from 5750 (`md`); RBX `cb`, R13 `j`; `next`'s result for `start = j`. -/
structure CellLoop (c : Ctx) (s0 : LS) (L : Nat) (m0 md : MachineData) (sP : LS)
    (base n j : Nat) (cb : BitVec 64) (s : LS) (m : MachineData) : Prop where
  run : PRun c s0 L m0 [(cb, 16)] s m
  same : s.mem = sP.mem ∧ s.r = sP.r ∧ s.ks = sP.ks ∧ s.es = sP.es ∧ s.rh = sP.rh ∧ s.hk = sP.hk
  keep : KeepsP c md m
  le : 1 ≤ j ∧ j ≤ n ∧ n ≤ 3
  hb : base + j ≤ maxCells
  cells : ∀ i < j, WordAt m.dmem (cb + BitVec.ofNat 64 (4 * i)) 4 (base + i)
  w1320 : WordAt m.dmem (c.slot 1320) 8 4
  w1328 : WordAt m.dmem (c.slot 1328) 8 cb.toNat
  it0 : WordAt m.dmem (c.slot 1680) 8 (c.slot 72).toNat
  it8 : WordAt m.dmem (c.slot 1688) 8 (c.slot 1484).toNat
  itn : WordAt m.dmem (c.slot 1700) 4 n
  it24 : WordAt m.dmem (c.slot 1704) 8 (c.slot 464).toNat
  wbase : WordAt m.dmem (c.slot 1484) 4 base
  w80 : WordAt m.dmem (c.slot 80) 4 s0.r.pc
  rbx : reg m .rbx = cb
  r13 : reg m .r13 = BitVec.ofNat 64 j
  res : (j < n ∧ base + j < 2 ^ 28 ∧ u32Arg m .rax = 1 ∧ u32Arg m .rdx = base + j ∧
      WordAt m.dmem (c.slot 1696) 4 (j + 1) ∧ WordAt m.dmem (c.slot 464) 8 (2 ^ 64 - 1)) ∨
    (n ≤ j ∧ u32Arg m .rax = 0 ∧ WordAt m.dmem (c.slot 1696) 4 j ∧
      WordAt m.dmem (c.slot 464) 8 (2 ^ 64 - 1))

/-- **At the cells' end** (6085), `j` cells collected into `cb`: the loop at `s`, the fixed slots
kept from the entry, `cb` a temporary block, `keepOffs` kept from 5750, R13 `j`; all `n` cells and
the residual `Ok`, the step handing out `cb`; or cell `j` past `MAX_CELLS` and the residual its
error (`NewErrAt`, `OutOfMemory`'s tag `6`) at `pc`, the step handing out `cb` and the error's
blocks `ee`. -/
structure CollectAt (c : Ctx) (s0 : LS) (L : Nat) (m0 md : MachineData) (sP : LS)
    (base n pc j : Nat) (cb : BitVec 64) (s : LS) (m : MachineData) : Prop where
  on : On c s L m
  keeps : KeepsSlots c m0 m
  temp : TempSafe c s m (cb, 16)
  nowrap : NoWrap cb 16
  same : s.mem = sP.mem ∧ s.r = sP.r ∧ s.ks = sP.ks ∧ s.es = sP.es ∧ s.rh = sP.rh ∧ s.hk = sP.hk
  keep : KeepsP c md m
  cells : ∀ i < j, WordAt m.dmem (cb + BitVec.ofNat 64 (4 * i)) 4 (base + i)
  w1320 : WordAt m.dmem (c.slot 1320) 8 4
  w1328 : WordAt m.dmem (c.slot 1328) 8 cb.toNat
  r13 : reg m .r13 = BitVec.ofNat 64 j
  le : 1 ≤ j ∧ n ≤ 3
  out : (j = n ∧ base + n ≤ maxCells ∧ Step c s0 s [(cb, 16)] m0 m ∧
      WordAt m.dmem (c.slot 464) 8 (2 ^ 64 - 1)) ∨
    (j < n ∧ maxCells ≤ base + j ∧ ∃ (ee : List Region) (f : Nat → Option UInt8),
      Step c s0 s ([(cb, 16)] ++ ee) m0 m ∧ (∀ b ∈ ee, b ∉ s.blocks) ∧ (cb, 16) ∉ ee ∧
      NewErrAt m.dmem (c.slot 464) f pc ee ∧ WordAt m.dmem (c.slot 464 + 24#64) 4 6)

/-- The machine at `next`'s return in the loop matches `sLoop j`. -/
theorem loop_match {s : LS} {m : MachineData} (hon : On c s L m) {cb : BitVec 64} {j : Nat}
    (hrbx : reg m .rbx = cb) (hr13 : reg m .r13 = BitVec.ofNat 64 j)
    (h1320 : WordAt m.dmem (c.slot 1320) 8 4) {ret : BitVec 64} :
    Match (c.env m [(cb, 16)] [] ret) (sLoop j) m := by
  refine hon.handler_match (by simp) (by simp) (fun p hp ↦ ?_) (fun w hw i hi ↦ ?_) (by simp)
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · show reg m .rbx = _
      rw [hrbx]
      show cb = (c.env m [(cb, 16)] [] ret).base 5 + BitVec.ofInt 64 0
      rw [E1.env_base5]; simp
    · exact hr13
  · simp only [List.mem_singleton] at hw
    subst hw
    show m.dmem.get? ((c.env m [(cb, 16)] [] ret).base 0 + BitVec.ofNat 64 (1328 + i)) = _
    rw [E1.env_base0]
    exact slot_byte h1320 (x := BitVec.ofNat 64 4) rfl hi

/-- **`next`'s `None` in the loop** (5796, `cellLoopOk`'s first leaf): with `j` cells collected
into `cb` (RBX, R13 `j`, the capacity `4` at `1320(%rsp)`), EAX not `1`, the machine reaches 6085
with nothing written. -/
theorem loop_none (hpl : Placed ExecuteMem.code k) {s : LS} {m : MachineData} (hon : On c s L m)
    {cb : BitVec 64} (hT : TempSafe c s m (cb, 16)) (hnw : NoWrap cb 16) {j : Nat} (hj : j < 4)
    (hrbx : reg m .rbx = cb) (hr13 : reg m .r13 = BitVec.ofNat 64 j)
    (h1320 : WordAt m.dmem (c.slot 1320) 8 4) (hax : u32Arg m .rax ≠ 1) {st : MachineState}
    (hst : st.data = m) (hpc : st.pc = Host.addrOf (k + 5796)) {R : MachineState → Prop}
    (hgo : ∀ st' : MachineState, st'.pc = Host.addrOf (k + 6085) → st'.data.dmem = m.dmem →
      rspOf st'.data = c.R → st'.data.df = m.df → reg st'.data .r13 = BitVec.ofNat 64 j →
      Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  subst hst
  set env := c.env st.data [(cb, 16)] [] (Host.addrOf (k + 5796)).toBitVec with henv
  have hwf : env.WFRo := TempSafe.env_wf hon hT hnw
  have hm : Match env (sLoop j) st.data := loop_match hon hrbx hr13 h1320
  obtain ⟨lv, hw, hok⟩ := walkOk_spec (cellLoop_ok j hj)
  have hokL : ∀ lf ∈ lv, cellLoopOk j lf = true := fun lf hlf ↦ List.all_eq_true.mp hok lf hlf
  have hax' : noneC.eval env = true := by
    rw [noneC_eval (x := u32Arg st.data .rax) rfl]
    simpa using hax
  refine walk_cases hpl hw hwf (fun lf hlf ↦ ?_) hpc hm fun lf hlf st1 ⟨hm1, hcs, hpc1⟩ ↦ ?_
  · have h := hokL lf hlf
    simp only [cellLoopOk, Bool.or_eq_true, Bool.and_eq_true, isStop, decide_eq_true_eq] at h
    rcases h with ⟨⟨⟨⟨h1, -⟩, -⟩, -⟩, -⟩ | ⟨⟨⟨⟨⟨⟨⟨⟨h1, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩
    · rw [h1]; trivial
    · rw [h1]; rfl
  have h := hokL lf hlf
  simp only [cellLoopOk, Bool.or_eq_true, Bool.and_eq_true, isStop, hasC, decide_eq_true_eq,
    beq_iff_eq] at h
  rcases h with ⟨⟨⟨⟨hs1, -⟩, hmem⟩, hrsp⟩, hr13'⟩ | ⟨⟨⟨⟨⟨⟨⟨⟨-, hc⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩
  · rw [hs1] at hpc1
    obtain ⟨hd, hr, hdf, -⟩ := hon.leaf_quiet hwf hm1 hmem hrsp
    exact hgo st1 hpc1 hd (hr.trans hon.rsp) hdf (hm1.regs .r13 _ hr13')
  · have := (E2.cond_of hcs hc).symm.trans hax'
    exact absurd this (by decide)

omit [Host] in
/-- The first cell's walk's frame writes miss `keepOffs`. -/
theorem c2Lim_keep : keepOffs.all (fun w ↦ [(0, 0, 8), (0, 1328, 1352), (0, 1688, 1720)].all
    fun q ↦ decide (q.2.2 ≤ w.1 + 8) || decide (w.1 + 8 + w.2 ≤ q.2.1)) = true := by
  decide +kernel

omit [Host] in
/-- `next`'s writes at the iterator `1680(%rsp)` miss `keepOffs`. -/
theorem next1680_keep : keepOffs.all (fun w ↦ [(1696, 4), (464, 104)].all fun x ↦
    decide (w.1 + w.2 ≤ x.1) || decide (x.1 + x.2 ≤ w.1)) = true := by decide +kernel

/-- **A temporary block at another machine of the same memory.** -/
theorem _root_.ProverX64V3Clmul.Execute.WalkMem.TempSafe.congr {s : LS} {m m' : MachineData}
    {b : Region} (h : TempSafe c s m b) (hd : m'.dmem = m.dmem) : TempSafe c s m' b := by
  unfold TempSafe at h ⊢
  rw [hd]; exact h

/-- **The run at another machine of the same memory**, RSP `R`. -/
theorem PRun.congr {s0 s : LS} {m0 m m' : MachineData} {eb : List Region}
    (h : PRun c s0 L m0 eb s m) (hd : m'.dmem = m.dmem) (hr : rspOf m' = c.R) (hdf : m'.df = m.df) :
    PRun c s0 L m0 eb s m' := by
  have hon' : On c s L m' := h.on.congr hd (hr.trans h.on.rsp.symm) hdf
  refine ⟨hon', Step.then_fixed h.step h.on (fun p hp ↦ by rw [hd]; exact hp)
    (W := fun _ ↦ False) (fun p _ ↦ by rw [hd]) (fun _ h ↦ h.elim),
    fun p hp ↦ by rw [hd]; exact h.keeps p hp, by rw [hd]; exact h.pc, by rw [hd]; exact h.program,
    by rw [hd]; exact h.steps, by rw [hd]; exact h.count,
    fun b hb ↦ TempSafe.congr (h.temp b hb) hd, h.nowrap, h.apart⟩

/-- **`next`'s call in the loop** (`1680(%rsp)`, back at 5796), `start = j`: from the run holding
`cb` at `x` (RSP `R`) and the call's entry `st1` of `x`'s memory, RBX `cb`, R13 `j`, the iterator
and the cells `i < j` in memory: `CellLoop j` at `next`'s return, or (`next`'s error) `CollectAt j`
at 6085, or a stop. -/
theorem next_loop (hpl : Placed ExecuteMem.code k) (C : Callee.ShuntNextSpec c.rt c.S)
    (hbaby : BabyBlocksPos) {s0 : LS} {m0 : MachineData} (h0 : On c s0 L m0) {md : MachineData}
    {sP : LS} {base n j : Nat} {cb : BitVec 64} {s : LS} {x : MachineData}
    (hr : PRun c s0 L m0 [(cb, 16)] s x)
    (hsame : s.mem = sP.mem ∧ s.r = sP.r ∧ s.ks = sP.ks ∧ s.es = sP.es ∧ s.rh = sP.rh ∧ s.hk = sP.hk)
    (hkeep : KeepsP c md x) (hle : 1 ≤ j ∧ j ≤ n ∧ n ≤ 3) (hb : base + j ≤ maxCells)
    (hcells : ∀ i < j, WordAt x.dmem (cb + BitVec.ofNat 64 (4 * i)) 4 (base + i))
    (w1320 : WordAt x.dmem (c.slot 1320) 8 4) (w1328 : WordAt x.dmem (c.slot 1328) 8 cb.toNat)
    (it0 : WordAt x.dmem (c.slot 1680) 8 (c.slot 72).toNat)
    (it8 : WordAt x.dmem (c.slot 1688) 8 (c.slot 1484).toNat)
    (it16 : WordAt x.dmem (c.slot 1696) 4 j) (itn : WordAt x.dmem (c.slot 1700) 4 n)
    (it24 : WordAt x.dmem (c.slot 1704) 8 (c.slot 464).toNat)
    (wbase : WordAt x.dmem (c.slot 1484) 4 base) (w80 : WordAt x.dmem (c.slot 80) 4 s0.r.pc)
    (w464 : WordAt x.dmem (c.slot 464) 8 (2 ^ 64 - 1)) {env : Env} {st1 : MachineState}
    (hd : st1.data.dmem = x.dmem) (hce : CallEntry c st1.data)
    (hcall : Stop.Ok env k st1 (.call Callee.shuntNextLabel 5796))
    (hrdi : reg st1.data .rdi = c.slot 1680) (hrbx : reg st1.data .rbx = cb)
    (hr13 : reg st1.data .r13 = BitVec.ofNat 64 j) {R : MachineState → Prop} {F : Prop} (hpast : maxCells < base + n → F)
    (hgo : ∀ (st' : MachineState) (s' : LS), st'.pc = Host.addrOf (k + 5796) →
      CellLoop c s0 L m0 md sP base n j cb s' st'.data → Eventually (step1 Host.exe) R st')
    (hcol : ∀ (st' : MachineState) (s' : LS), st'.pc = Host.addrOf (k + 6085) →
      CollectAt c s0 L m0 md sP base n s0.r.pc j cb s' st'.data → Eventually (step1 Host.exe) R st')
    (hstop : ∀ st', FailStop (F ∧ c.Wide) st' → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st1 := by
  have hb28 : base < 2 ^ 28 := by have : maxCells = 2 ^ 28 := rfl; omega
  refine next_call C hbaby h0 hr hd hce hcall (it := 1680) (by decide) (by decide) (by decide)
    (by decide) hrdi (by rw [hd]; exact it0) (by rw [hd]; exact it8) (by rw [hd]; exact it16)
    (by rw [hd]; exact itn) (by rw [hd]; exact it24) (by rw [hd]; exact hr.program)
    (by rw [hd]; exact w80) (by rw [hd]; exact wbase) (by rw [hd]; exact w464)
    (fun st' s' hpc' hr' hsame' hfr hsv hblk hres ↦ ?_)
    (fun st' s' ee f hpc' hon' hst' hks' hT' hfresh hne hsame' hfr hsv hblk hlt hge hax hnew htag ↦ ?_)
    (fun h ↦ hpast (by have : maxCells = 2 ^ 28 := rfl; omega)) hstop
  all_goals
    have fw : ∀ {o n v : Nat}, o + 8 + n ≤ frameBytes → 0 < n → (o + n ≤ 1696 ∨ 1696 + 4 ≤ o) →
        (o + n ≤ 464 ∨ 464 + errBytes ≤ o) → WordAt x.dmem (c.slot o) n v →
        WordAt st'.data.dmem (c.slot o) n v := fun hle hn h1 h2 hw ↦
      frame_word hr.on (d := x.dmem) (fun p hp h1 h2 ↦ by rw [← hd]; exact hfr p hp h1 h2)
        (by decide) (by decide) (by decide) (by decide) hle hn h1 h2 hw
    have hkp : KeepsP c md st'.data := hkeep.trans
      (KeepsP.of_frame hr.on (xs := [(1696, 4), (464, 104)])
        (fun p hp hx' ↦ by rw [← hd]; exact hfr p hp (hx' (1696, 4) (by simp)) (hx' (464, 104) (by simp)))
        (by simp only [List.mem_cons, List.not_mem_nil, or_false]
            rintro x (rfl | rfl) <;> exact ⟨by decide, by decide⟩) next1680_keep)
    have hcl' : ∀ i < j, WordAt st'.data.dmem (cb + BitVec.ofNat 64 (4 * i)) 4 (base + i) :=
      fun i hi ↦ Hints.WordAt.of_agreeIn (N := 16) (hcells i hi) (by omega) fun p hp ↦
        hblk _ List.mem_cons_self p hp
    have hrbx' : reg st'.data .rbx = cb := (hsv .rbx rfl).trans hrbx
    have hr13' : reg st'.data .r13 = BitVec.ofNat 64 j := (hsv .r13 rfl).trans hr13
  · refine hgo st' s' hpc' ⟨hr', ?_, hkp, hle, hb, hcl', fw (by decide) (by decide) (by decide)
      (by decide) w1320, fw (by decide) (by decide) (by decide) (by decide) w1328,
      fw (by decide) (by decide) (by decide) (by decide) it0,
      fw (by decide) (by decide) (by decide) (by decide) it8,
      fw (by decide) (by decide) (by decide) (by decide) itn,
      fw (by decide) (by decide) (by decide) (by decide) it24,
      fw (by decide) (by decide) (by decide) (by decide) wbase,
      fw (by decide) (by decide) (by decide) (by decide) w80, hrbx', hr13', ?_⟩
    · obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hsame'
      exact ⟨h1.trans hsame.1, h2.trans hsame.2.1, h3.trans hsame.2.2.1, h4.trans hsame.2.2.2.1,
        h5.trans hsame.2.2.2.2.1, h6.trans hsame.2.2.2.2.2⟩
    · rcases hres with ⟨hlt, hb28', hax, hdx, hj1, hres'⟩ | ⟨hle', hax, hj1, hres'⟩
      · exact .inl ⟨hlt, hb28', hax, hdx, hj1, hres'⟩
      · exact .inr ⟨hle', hax, hj1, hres'⟩
  · have hT := hT' _ List.mem_cons_self
    refine loop_none hpl hon' hT (hr.nowrap _ List.mem_cons_self) (j := j) (by omega) hrbx' hr13'
      (fw (by decide) (by decide) (by decide) (by decide) w1320) (by rw [hax]; decide) rfl hpc'
      fun st'' hpc'' hd'' hrsp'' hdf'' hr13'' ↦ hcol st'' s' hpc'' ⟨hon'.congr hd''
        (hrsp''.trans hon'.rsp.symm) hdf'', fun p hp ↦ by rw [hd'']; exact hks' p hp,
        TempSafe.congr hT hd'', hr.nowrap _ List.mem_cons_self, ?_, fun w hw v hv ↦ by
          rw [hd'']; exact hkp w hw v hv, fun i hi ↦ by rw [hd'']; exact hcl' i hi,
        by rw [hd'']; exact fw (by decide) (by decide) (by decide) (by decide) w1320,
        by rw [hd'']; exact fw (by decide) (by decide) (by decide) (by decide) w1328, hr13'',
        ⟨hle.1, hle.2.2⟩, .inr ⟨hlt, hge, ee, f, Step.then_fixed hst' hon'
          (fun p hp ↦ by rw [hd'']; exact hp) (W := fun _ ↦ False) (fun p _ ↦ by rw [hd''])
          (fun _ h ↦ h.elim), hfresh, hne _ List.mem_cons_self, by rw [hd'']; exact hnew,
          by rw [hd'']; exact htag⟩⟩
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hsame'
    exact ⟨h1.trans hsame.1, h2.trans hsame.2.1, h3.trans hsame.2.2.1, h4.trans hsame.2.2.2.1,
      h5.trans hsame.2.2.2.2.1, h6.trans hsame.2.2.2.2.2⟩

omit [Host] in
/-- A byte of a range inside a block. -/
theorem inRange_sub {a p : BitVec 64} {N o n : Nat} (hnw : NoWrap a N) (hle : o + n ≤ N) (hn : 0 < n)
    (h : InRange (a + BitVec.ofNat 64 o) n p) :
    InRange a N p ∧ a.toNat + o ≤ p.toNat ∧ p.toNat < a.toNat + o + n := by
  unfold NoWrap at hnw
  have ht : (a + BitVec.ofNat 64 o).toNat = a.toNat + o := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show o < 2 ^ 64 by omega),
      Nat.mod_eq_of_lt (by have := a.isLt; omega)]
  have hnw2 : (a + BitVec.ofNat 64 o).toNat + n ≤ 2 ^ 64 := by omega
  rw [ProverX64V3Clmul.Runtime.inRange_iff hnw2, ht] at h
  rw [ProverX64V3Clmul.Runtime.inRange_iff hnw]
  omega

/-- A 32-bit register's value, truncated. -/
theorem trunc_reg_toNat {m : MachineData} {ex : List Region} {ro : List Nat} {ret : BitVec 64}
    (r : Reg64) : ((Sym.un .trunc .W32 (.reg r)).eval (c.env m ex ro ret)).toNat = u32Arg m r := by
  show (ext .W32 (low .W32 (reg m r))).toNat = _
  simp only [ext, low, u32Arg, Width.bits, BitVec.toNat_setWidth]
  exact Nat.mod_eq_of_lt (by have := Nat.mod_lt (reg m r).toNat (show 0 < 2 ^ 32 by decide); omega)

omit [Host] in
/-- The cells' loop's walk's writes miss `keepOffs`. -/
theorem loopLim_keep : keepOffs.all (fun w ↦ [(0, 0, 8), (0, 1344, 1352)].all fun q ↦
    decide (q.2.2 ≤ w.1 + 8) || decide (w.1 + 8 + w.2 ≤ q.2.1)) = true := by decide +kernel

/-- **One step of the cells' loop** (5796): from `CellLoop j`, `CellLoop (j + 1)` at `next`'s
return, or `CollectAt` at 6085 (`next` done, or cell `j + 1` past `MAX_CELLS`), or a stop. -/
theorem loop_step (hpl : Placed ExecuteMem.code k) (C : Callee.ShuntNextSpec c.rt c.S)
    (hbaby : BabyBlocksPos) {s0 : LS} {m0 : MachineData} (h0 : On c s0 L m0) {md : MachineData}
    {sP : LS} {base n j : Nat} {cb : BitVec 64} {s : LS} {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + 5796))
    (cl : CellLoop c s0 L m0 md sP base n j cb s st.data) {R : MachineState → Prop} {F : Prop} (hpast : maxCells < base + n → F)
    (hgo : ∀ (st' : MachineState) (s' : LS), st'.pc = Host.addrOf (k + 5796) →
      CellLoop c s0 L m0 md sP base n (j + 1) cb s' st'.data → Eventually (step1 Host.exe) R st')
    (hcol : ∀ (st' : MachineState) (s' : LS) (j' : Nat), st'.pc = Host.addrOf (k + 6085) →
      CollectAt c s0 L m0 md sP base n s0.r.pc j' cb s' st'.data → Eventually (step1 Host.exe) R st')
    (hstop : ∀ st', FailStop (F ∧ c.Wide) st' → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  have hr := cl.run
  have hon := hr.on
  have hT := hr.temp _ List.mem_cons_self
  have hnwb := hr.nowrap _ List.mem_cons_self
  have hj4 : j < 4 := by have := cl.le; omega
  rcases cl.res with ⟨hlt, hb28, hax, hdx, hj1, hres⟩ | ⟨hle, hax, hj1, hres⟩
  swap
  · -- `next` done: all `n` cells.
    refine loop_none hpl hon hT hnwb hj4 cl.rbx cl.r13 cl.w1320 (by rw [hax]; decide) rfl hpc
      fun st'' hpc'' hd'' hrsp'' hdf'' hr13'' ↦ hcol st'' s j hpc''
        ⟨hon.congr hd'' (hrsp''.trans hon.rsp.symm) hdf'', fun p hp ↦ by rw [hd'']; exact hr.keeps p hp,
          TempSafe.congr hT hd'', hnwb, cl.same, fun w hw v hv ↦ by rw [hd'']; exact cl.keep w hw v hv,
          fun i hi ↦ by rw [hd'']; exact cl.cells i hi, by rw [hd'']; exact cl.w1320,
          by rw [hd'']; exact cl.w1328, hr13'', ⟨cl.le.1, cl.le.2.2⟩,
          .inl ⟨by have := cl.le; omega, by have := cl.le; have := cl.hb; rwa [show n = j by omega],
            Step.then_fixed hr.step hon (fun p hp ↦ by rw [hd'']; exact hp) (W := fun _ ↦ False)
              (fun p _ ↦ by rw [hd'']) (fun _ h ↦ h.elim), by rw [hd'']; exact hres⟩⟩
  -- `Some` cell `base + j`: stored, then `next` again.
  set ret := (Host.addrOf (k + 5796)).toBitVec with hret
  set env := c.env st.data [(cb, 16)] [] ret with henv
  have hwf : env.WFRo := TempSafe.env_wf hon hT hnwb
  have hb0 : env.regions[0]? = some (c.R - 8#64, frameBytes) := rfl
  have hb5 : env.regions[5]? = some (cb, 16) := rfl
  have hm : Match env (sLoop j) st.data := loop_match hon cl.rbx cl.r13 cl.w1320
  obtain ⟨lv, hw, hok⟩ := walkOk_spec (cellLoop_ok j hj4)
  have hokL : ∀ lf ∈ lv, cellLoopOk j lf = true := fun lf hlf ↦ List.all_eq_true.mp hok lf hlf
  have hax' : noneC.eval env = false := by
    rw [noneC_eval (x := u32Arg st.data .rax) rfl, hax]; rfl
  refine walk_cases hpl hw hwf (fun lf hlf ↦ ?_) hpc hm fun lf hlf st1 ⟨hm1, hcs, hpc1⟩ ↦ ?_
  · have h := hokL lf hlf
    simp only [cellLoopOk, Bool.or_eq_true, Bool.and_eq_true, isStop, decide_eq_true_eq] at h
    rcases h with ⟨⟨⟨⟨h1, -⟩, -⟩, -⟩, -⟩ | ⟨⟨⟨⟨⟨⟨⟨⟨h1, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩
    · rw [h1]; trivial
    · rw [h1]; rfl
  have h := hokL lf hlf
  simp only [cellLoopOk, Bool.or_eq_true, Bool.and_eq_true, isStop, hasC, decide_eq_true_eq,
    beq_iff_eq] at h
  rcases h with ⟨⟨⟨⟨-, hc⟩, -⟩, -⟩, -⟩ |
    ⟨⟨⟨⟨⟨⟨⟨⟨hs1, -⟩, hww⟩, hcw⟩, h1344⟩, hrsp⟩, hrdi⟩, hrbx⟩, hr13⟩
  · have := (E2.cond_of hcs hc).symm.trans hax'
    exact absurd this (by decide)
  rw [hs1] at hpc1
  set xm : MachineData := { st1.data with regs := st.data.regs } with hxm
  obtain ⟨hrx, keep, -, hself⟩ := hr.tempLeaf hwf hm1 (x := xm) rfl hon.rsp rfl
    (lim := [(0, 0, 8), (0, 1344, 1352)]) (i := 0) (a := 4 * j) (z := 4 * j + 4)
    List.mem_cons_self rfl (by dsimp only; omega) hww (by decide) (by decide) (by decide)
  have hce : CallEntry c st1.data := ⟨by
      show st1.data.regs.get64 .rsp = _
      rw [hm1.regs .rsp _ hrsp]
      simpa using eval_ptr hb0 0, hm1.df.trans hon.df⟩
  -- The new cell.
  have hcellj : WordAt xm.dmem (cb + BitVec.ofNat 64 (4 * j)) 4 (base + j) := by
    have := E3.wordAt_of_write hm1 hb5 (o := 4 * j) (n := 4) (by omega)
      (v := .un .trunc .W32 (.reg .rdx)) (by
        simp only [cellW, Row.word4AtR, List.all_eq_true, List.mem_range, beq_iff_eq] at hcw
        exact hcw) (by rw [trunc_reg_toNat]; exact BitVec.isLt _)
    rwa [trunc_reg_toNat, hdx] at this
  have kx : ∀ {o n v : Nat}, o + 8 + n ≤ frameBytes → 0 < n →
      [(0, 0, 8), (0, 1344, 1352)].all (fun q ↦ decide (q.2.2 ≤ o + 8) ||
        decide (o + 8 + n ≤ q.2.1)) = true →
      WordAt st.data.dmem (c.slot o) n v → WordAt xm.dmem (c.slot o) n v := keep
  have hcells : ∀ i < j + 1, WordAt xm.dmem (cb + BitVec.ofNat 64 (4 * i)) 4 (base + i) := by
    intro i hi
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
    · refine wordAt_keep (cl.cells i hi) fun p hp ↦ ?_
      obtain ⟨h1, h2, h3⟩ := inRange_sub hnwb (N := 16) (o := 4 * i) (n := 4) (by omega) (by decide) hp
      exact hself p h1 fun ⟨h4, h5⟩ ↦ by dsimp only at h4 h5; omega
    · exact hcellj
  have hrdi' : reg st1.data .rdi = c.slot 1680 := by
    refine (hm1.regs .rdi _ hrdi).trans ?_
    rw [show (1688 : Int) = ((1680 + 8 : Nat) : Int) from rfl, ptr_slot (c := c) 1680,
      BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hrbx' : reg st1.data .rbx = cb := by
    refine (hm1.regs .rbx _ hrbx).trans ?_
    show env.base 5 + BitVec.ofInt 64 0 = cb
    rw [E1.env_base5]; simp
  exact next_loop hpl C hbaby h0 hrx cl.same (cl.keep.trans (KeepsP.of_lim keep loopLim_keep))
    ⟨by omega, by omega, cl.le.2.2⟩ (by have : maxCells = 2 ^ 28 := rfl; omega) hcells
    (kx (by decide) (by decide) (by decide) cl.w1320) (kx (by decide) (by decide) (by decide) cl.w1328)
    (kx (by decide) (by decide) (by decide) cl.it0) (kx (by decide) (by decide) (by decide) cl.it8)
    (kx (by decide) (by decide) (by decide) hj1) (kx (by decide) (by decide) (by decide) cl.itn)
    (kx (by decide) (by decide) (by decide) cl.it24) (kx (by decide) (by decide) (by decide) cl.wbase)
    (kx (by decide) (by decide) (by decide) cl.w80)
    (kx (by decide) (by decide) (by decide) hres) (st1 := st1) rfl hce hpc1 hrdi' hrbx'
    (hm1.regs .r13 _ hr13) hpast hgo (fun st' s' hpc' hc ↦ hcol st' s' (j + 1) hpc' hc) hstop

/-- **A machine with the frame above `R` as before keeps `keepOffs`.** -/
theorem KeepsP.of_above {s : LS} {m m' : MachineData} (hon : On c s L m)
    (hfr : ∀ p, InRange c.R walkFrame p → m'.dmem.get? p = m.dmem.get? p) : KeepsP c m m' :=
  fun w hw _ hv ↦ wordAt_keep hv fun p hp ↦
    hfr p (slot_above hon.frame_noWrap (keepOffs_frame w hw).1 (keepOffs_frame w hw).2 hp)

/-- **The cells' loop to its end** (5796 to 6085). -/
theorem cells_loop (hpl : Placed ExecuteMem.code k) (C : Callee.ShuntNextSpec c.rt c.S)
    (hbaby : BabyBlocksPos) {s0 : LS} {m0 : MachineData} (h0 : On c s0 L m0) {md : MachineData}
    {sP : LS} {base n : Nat} {cb : BitVec 64} {R : MachineState → Prop} {F : Prop} (hpast : maxCells < base + n → F)
    (hcol : ∀ (st' : MachineState) (s' : LS) (j' : Nat), st'.pc = Host.addrOf (k + 6085) →
      CollectAt c s0 L m0 md sP base n s0.r.pc j' cb s' st'.data → Eventually (step1 Host.exe) R st')
    (hstop : ∀ st', FailStop (F ∧ c.Wide) st' → Eventually (step1 Host.exe) R st') :
    ∀ d j, n - j = d → ∀ {s : LS} {st : MachineState}, st.pc = Host.addrOf (k + 5796) →
      CellLoop c s0 L m0 md sP base n j cb s st.data → Eventually (step1 Host.exe) R st := by
  intro d
  induction d with
  | zero =>
    intro j hj s st hpc cl
    exact loop_step hpl C hbaby h0 hpc cl hpast (fun _ _ _ cl' ↦ absurd cl'.le.2.1 (by omega)) hcol hstop
  | succ d ih =>
    intro j hj s st hpc cl
    exact loop_step hpl C hbaby h0 hpc cl hpast (fun st' s' hpc' cl' ↦ ih (j + 1) (by omega) hpc' cl')
      hcol hstop

/-- **The first cell** (5769 to `next`'s return in the loop, 5796): from `next`'s first return
(`start_call`), `malloc(16)` (null: `handle_error`, a stop), the cell stored, the `Vec`'s header,
the iterator copied to `1680(%rsp)`, `next` again: `CellLoop 1`, or `CollectAt 1` (cell `1` past
`MAX_CELLS`), or a stop. -/
theorem first_cell (hpl : Placed ExecuteMem.code k) (C : Callee.ShuntNextSpec c.rt c.S)
    (hmal : MallocSpec c.rt c.S) (hbaby : BabyBlocksPos) {s0 : LS} {m0 : MachineData}
    (h0 : On c s0 L m0) {md : MachineData} {sP : LS} {base n : Nat} (hn : 2 ≤ n ∧ n ≤ 3)
    (hb28 : base < 2 ^ 28) {s : LS} {st : MachineState} (hpc : st.pc = Host.addrOf (k + 5769))
    (hr : PRun c s0 L m0 [] s st.data)
    (hsame : s.mem = sP.mem ∧ s.r = sP.r ∧ s.ks = sP.ks ∧ s.es = sP.es ∧ s.rh = sP.rh ∧ s.hk = sP.hk)
    (hkeep : KeepsP c md st.data)
    (w1968 : WordAt st.data.dmem (c.slot 1968) 8 (c.slot 72).toNat)
    (w1976 : WordAt st.data.dmem (c.slot 1976) 8 (c.slot 1484).toNat)
    (w1984 : WordAt st.data.dmem (c.slot 1984) 4 1) (w1988 : WordAt st.data.dmem (c.slot 1988) 4 n)
    (w1992 : WordAt st.data.dmem (c.slot 1992) 8 (c.slot 464).toNat)
    (w1484 : WordAt st.data.dmem (c.slot 1484) 4 base)
    (w464 : WordAt st.data.dmem (c.slot 464) 8 (2 ^ 64 - 1))
    (w80 : WordAt st.data.dmem (c.slot 80) 4 s0.r.pc)
    (hax : u32Arg st.data .rax = 1) (hdx : u32Arg st.data .rdx = base) {R : MachineState → Prop} {F : Prop} (hpast : maxCells < base + n → F)
    (hgo : ∀ (st' : MachineState) (s' : LS) (cb : BitVec 64), st'.pc = Host.addrOf (k + 5796) →
      CellLoop c s0 L m0 md sP base n 1 cb s' st'.data → Eventually (step1 Host.exe) R st')
    (hcol : ∀ (st' : MachineState) (s' : LS) (cb : BitVec 64), st'.pc = Host.addrOf (k + 6085) →
      CollectAt c s0 L m0 md sP base n s0.r.pc 1 cb s' st'.data → Eventually (step1 Host.exe) R st')
    (hstop : ∀ st', FailStop (F ∧ c.Wide) st' → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  have hon := hr.on
  have H := hon.held
  have hnw := hon.frame_noWrap
  -- 5769: `next`'s `Some`.
  set env1 := c.env st.data [] [] 0 with henv1
  have hwf1 : env1.WFRo := hon.env_wf (fun _ h ↦ absurd h List.not_mem_nil)
    (fun _ h ↦ absurd h List.not_mem_nil) fun _ _ _ _ _ _ hj _ ↦ by simp at hj
  have hm1 : Match env1 E5.Pre.sNone st.data := hon.handler_match
    (fun _ h ↦ absurd h List.not_mem_nil) (fun _ h ↦ absurd h List.not_mem_nil)
    (fun _ h ↦ absurd h List.not_mem_nil) (fun _ h ↦ absurd h List.not_mem_nil)
    (fun _ h ↦ absurd h List.not_mem_nil)
  have hnone : noneC.eval env1 = false := by
    rw [noneC_eval (x := u32Arg st.data .rax) rfl, hax]; rfl
  obtain ⟨hw1, hrsp1, hrdx1⟩ := p1_leaf
  refine walk_then hpl p1_eq hwf1 ⟨trivial, trivial, trivial⟩ hpc hm1
    ⟨fun st1 ⟨_, hc1, _⟩ ↦ ?_, fun st2 ⟨hm2, _, hpc2⟩ ↦ ?_, trivial⟩
  · have := (E2.cond_of hc1 (List.mem_singleton_self _)).symm.trans hnone
    exact absurd this (by decide)
  have hq2 : wP1.S0.mem = [] :=
    List.eq_nil_iff_forall_not_mem.mpr (by simpa [writesWithin] using hw1)
  obtain ⟨hd2, hr2, hdf2, hon2⟩ := hon.leaf_quiet hwf1 hm2 hq2 hrsp1
  have hrdx2 : reg st2.data .rdx = reg st.data .rdx := hm2.regs .rdx _ hrdx1
  -- 5771: `malloc(16)`.
  have hmS : "malloc" ∈ runtimeSyms := by simp [runtimeSyms]
  obtain ⟨hgw, hgnw, -⟩ := hon2.rt.2.2.2.2.1.1 "malloc" hmS
  set ret3 := (Host.addrOf (k + 5774)).toBitVec with hret3
  set env3 := c.env st2.data [(gotAddr "malloc", 8)] [5] ret3 with henv3
  have hwf3 : env3.WFRo := hon2.env_wf
    (fun e he ↦ by simp only [List.mem_singleton] at he; subst he; exact ⟨hgw.1, hgnw⟩)
    (fun e he r hr ↦ by
      simp only [List.mem_singleton] at he; subst he
      exact (Hints.apart_of_notIn (c.fixedRegs_pos r hr) (by decide) (hon2.fixed_noWrap hr)
        (hon2.held.got r (List.mem_append_left _ hr) "malloc" hmS)).symm)
    (fun j j' e e' hj _ he he' ↦ by
      rcases j with _ | j <;> rcases j' with _ | j' <;> simp at he he' hj)
  have hm3 : Match env3 E4.Deref.s5309 st2.data := hon2.handler_match
    (fun l hl ↦ by simp only [List.mem_singleton] at hl; subst hl; exact E1.env_base5)
    (by simp) (by simp)
    (fun w hw i hi ↦ by
      simp only [List.mem_singleton] at hw; subst hw
      show st2.data.dmem.get? (env3.base 5 + BitVec.ofNat 64 (0 + i)) =
        some (Sym.byteOf (Kraken.Labels.label! "malloc").toBitVec i)
      rw [E1.env_base5, Nat.zero_add]
      dsimp only
      rw [Hints.get?_of_wordAt hgw hi, Hints.byteOf_eq'])
    (by simp)
  obtain ⟨S3, hwalk3, hw3, hrsp3, hrdi3, hrbp3⟩ := c0_ok
  refine walk_then hpl hwalk3 hwf3 ⟨rfl, trivial⟩ hpc2 hm3 ⟨fun st3 ⟨hm3', _, hpc3⟩ ↦ ?_, trivial⟩
  obtain ⟨hsl3, hce3⟩ := hon2.spillLeaf_of_match hwf3 hm3' hrsp3 hw3 (by decide)
    (fun q hq ↦ by simp only [List.mem_singleton] at hq; subst hq; decide) (hm3'.df.trans hon2.df)
  have hsl3' := hsl3
  obtain ⟨hk3, W3, hs3, hW3⟩ := hsl3'
  have P3 := hon2.memCallPre hce3.1 hce3.2 hk3 hs3 fun p hp ↦ ⟨.inl (hW3 p hp).1, (hW3 p hp).2.1⟩
  have hrdi3' : (reg st3.data .rdi).toNat = 16 := by
    show (st3.data.regs.get64 .rdi).toNat = _
    rw [hm3'.regs .rdi _ hrdi3]; rfl
  have hrbp3' : reg st3.data .rbp = BitVec.ofNat 64 base := by
    show st3.data.regs.get64 .rbp = _
    rw [hm3'.regs .rbp _ hrbp3]
    have hu : u32Arg st2.data .rdx = base := by
      unfold u32Arg at hdx ⊢; rw [hrdx2]; exact hdx
    apply BitVec.eq_of_toNat_eq
    rw [trunc_reg_toNat, hu, E1.toNat_ofNat_lt (by omega)]
  refine call_leaf hpc3 (hmal s.σ) ⟨P3.rt, by rw [hrdi3']; decide, (by call_rule hce3.2)⟩ fun st4 hpc4 hrsp4 ⟨⟨σ1, hal⟩, hdf4⟩ ↦ ?_
  rw [hrdi3'] at hal
  have hrsp4' : rspOf st4.data = c.R := by rw [hrsp4, hce3.1]; exact BitVec.sub_add_cancel _ _
  obtain ⟨hon4, kl4, hhand4⟩ := hon2.of_alloc hsl3 hce3.1 hal hdf4 hrsp4'
  have hst4 := Step.of_alloc hon2 hsl3 hce3.1 hal
  obtain ⟨hk4, hfr4⟩ := hon2.malloc_frame hsl3 hce3 hal.1
  have hsv4 : ∀ r, calleeSaved r = true → reg st4.data r = reg st3.data r := fun r hr ↦
    hal.1.1.1 r hr
  -- The frame above `R` from 5769 to `malloc`'s return.
  have hfrA : ∀ p, InRange c.R walkFrame p → st4.data.dmem.get? p = st.data.dmem.get? p :=
    fun p hp ↦ (hfr4 p hp).trans (((show SameOutside st2.data.dmem st3.data.dmem
      (LeafW c st2.data [(gotAddr "malloc", 8)] [5] ret3 [(0, 0, 8)]) from
        hm3'.sameOutside_within hwf3 hw3) p (not_leafW_ret hnw hp)).trans (by rw [hd2]))
  have hab : ∀ {o n v : Nat}, o + 8 + n ≤ frameBytes → 0 < n → WordAt st.data.dmem (c.slot o) n v →
      WordAt st4.data.dmem (c.slot o) n v := fun hle hn hw ↦
    wordAt_keep hw fun p hp ↦ hfrA p (slot_above hnw hle hn hp)
  -- 5774: `malloc`'s result.
  set s4 : LS := { s with σ := σ1 } with hs4
  set env4 := c.env st4.data [] [] 0 with henv4
  have hwf4 : env4.WFRo := hon4.env_wf (fun _ h ↦ absurd h List.not_mem_nil)
    (fun _ h ↦ absurd h List.not_mem_nil) fun _ _ _ _ _ _ hj _ ↦ by simp at hj
  have hm4 : Match env4 E4.Deref.sNone st4.data := hon4.handler_match
    (fun _ h ↦ absurd h List.not_mem_nil) (fun _ h ↦ absurd h List.not_mem_nil)
    (fun _ h ↦ absurd h List.not_mem_nil) (fun _ h ↦ absurd h List.not_mem_nil)
    (fun _ h ↦ absurd h List.not_mem_nil)
  obtain ⟨S0, S1, hwalk4, hq0, hr0, hq1, hr1, hrax1, hrbp1⟩ := c1_ok
  refine walk_then hpl hwalk4 hwf4 ⟨trivial, trivial, trivial⟩ hpc4 hm4
    ⟨fun stN ⟨hmN, hcN, hpcN⟩ ↦ ?_, fun st5 ⟨hm5, hc5, hpc5⟩ ↦ ?_, trivial⟩
  · -- Null: `handle_error`, a stop.
    obtain ⟨-, -, -, honN⟩ := hon4.leaf_quiet hwf4 hmN hq0 hr0
    obtain ⟨i, SN, hwN, haN⟩ := cN_ok
    have hwfN : (c.env stN.data [] [] (Host.addrOf (k + i)).toBitVec).WFRo :=
      honN.env_wf (fun _ h ↦ absurd h List.not_mem_nil) (fun _ h ↦ absurd h List.not_mem_nil)
        fun _ _ _ _ _ _ hj _ ↦ by simp at hj
    have hmN' : Match (c.env stN.data [] [] (Host.addrOf (k + i)).toBitVec) E4.Deref.sNone stN.data :=
      honN.handler_match (fun _ h ↦ absurd h List.not_mem_nil) (fun _ h ↦ absurd h List.not_mem_nil)
        (fun _ h ↦ absurd h List.not_mem_nil) (fun _ h ↦ absurd h List.not_mem_nil)
        (fun _ h ↦ absurd h List.not_mem_nil)
    refine walk_then hpl hwN hwfN ⟨rfl, trivial⟩ hpcN hmN' ⟨fun st' ⟨hm', _, hpc'⟩ ↦ ?_, trivial⟩
    exact hstop st' (.inl (alignLit_abort hm' hpc'.1 haN
      (ProverAsm.Runtime.cause_of_null hal.2.1 (E3.Set.null_eval_true hcN.1))))
  obtain ⟨hd5, hr5, hdf5, hon5⟩ := hon4.leaf_quiet hwf4 hm5 hq1 hr1
  have hraxne : reg st4.data .rax ≠ 0 :=
    rax_ne_of_null ((E2.cond_of hc5 (List.mem_singleton_self _)))
  set cb := reg st4.data .rax with hcb
  have halloc : allocBlocks cb 16 = [(cb, 16)] := by
    simp only [allocBlocks, hraxne, ↓reduceIte]
  have hhand : Handed c.S s.σ σ1 (fun _ ↦ False) st3.data st4.data cb 16 :=
    hhand4 (cb, 16) (by rw [halloc]; exact List.mem_singleton_self _)
  have hT4 : TempSafe c s4 st4.data (cb, 16) := TempSafe.of_alloc hon2 hsl3 (show 0 < 16 by decide) hhand
  have hr2 : PRun c s0 L m0 [] s st2.data := hr.congr hd2 (hr2.trans hon.rsp) hdf2
  have hst5 : Step c s0 s4 [(cb, 16)] m0 st5.data := by
    have := Step.trans_eb h0 hon2 hr2.step hst4 fun b hb ↦ absurd hb List.not_mem_nil
    rw [List.nil_append, halloc] at this
    exact Step.then_fixed this hon4 (fun p hp ↦ by rw [hd5]; exact hp) (W := fun _ ↦ False)
      (fun p _ ↦ by rw [hd5]) (fun _ h ↦ h.elim)
  have hab5 : ∀ {o n v : Nat}, o + 8 + n ≤ frameBytes → 0 < n → WordAt st.data.dmem (c.slot o) n v →
      WordAt st5.data.dmem (c.slot o) n v := fun hle hn hw ↦ by rw [hd5]; exact hab hle hn hw
  have hR5 : PRun c s0 L m0 [(cb, 16)] s4 st5.data :=
    ⟨hon5, hst5, fun p hp ↦ by rw [hd5, kl4 p (.inl hp)]; exact hr2.keeps p hp,
      hab5 (by decide) (by decide) hr.pc, hab5 (by decide) (by decide) hr.program,
      hab5 (by decide) (by decide) hr.steps, hab5 (by decide) (by decide) hr.count,
      fun b hb ↦ by rw [List.mem_singleton.1 hb]; exact TempSafe.congr hT4 hd5,
      fun b hb ↦ by rw [List.mem_singleton.1 hb]; exact hhand.2.1, List.pairwise_singleton _ _⟩
  have hrax5 : reg st5.data .rax = cb := hm5.regs .rax _ hrax1
  have hrbp5 : reg st5.data .rbp = BitVec.ofNat 64 base :=
    (hm5.regs .rbp _ hrbp1).trans ((hsv4 .rbp rfl).trans hrbp3')
  -- 5776: the first cell, the header, the iterator's copy, `next`.
  have hT5 : TempSafe c s4 st5.data (cb, 16) := TempSafe.congr hT4 hd5
  set ret6 := (Host.addrOf (k + 5796)).toBitVec with hret6
  set env5 := c.env st5.data [(cb, 16)] [] ret6 with henv5
  have hwf5 : env5.WFRo := TempSafe.env_wf hon5 hT5 hhand.2.1
  have hb0 : env5.regions[0]? = some (c.R - 8#64, frameBytes) := rfl
  have hb5 : env5.regions[5]? = some (cb, 16) := rfl
  have hm5' : Match env5 sC2 st5.data := by
    refine hon5.handler_match (by simp) (by simp) (fun p hp ↦ ?_) (by simp) (by simp)
    simp only [List.mem_singleton] at hp
    subst hp
    show reg st5.data .rax = _
    rw [hrax5]
    show cb = env5.base 5 + BitVec.ofInt 64 0
    rw [E1.env_base5]; simp
  obtain ⟨S6, hwalk6, hww6, hcell6, h1328, h1336, h1344, hcopy6, hrsp6, hrdi6, hrbx6, hr136⟩ :=
    c2_ok
  refine walk_then hpl hwalk6 hwf5 ⟨rfl, trivial⟩ hpc5 hm5' ⟨fun st6 ⟨hm6, _, hpc6⟩ ↦ ?_, trivial⟩
  set x6 : MachineData := { st6.data with regs := st5.data.regs } with hx6
  obtain ⟨hr6, keep6, -, -⟩ := hR5.tempLeaf hwf5 hm6 (x := x6) rfl hon5.rsp rfl
    (lim := [(0, 0, 8), (0, 1328, 1352), (0, 1688, 1720)]) (i := 0) (a := 0) (z := 4)
    List.mem_cons_self rfl (show 4 ≤ 16 by decide) hww6 (by decide) (by decide) (by decide)
  have hce6 : CallEntry c st6.data := ⟨by
      show st6.data.regs.get64 .rsp = _
      rw [hm6.regs .rsp _ hrsp6]
      simpa using eval_ptr hb0 0, hm6.df.trans hon5.df⟩
  have hcell : WordAt x6.dmem (cb + BitVec.ofNat 64 0) 4 base := by
    have := E3.wordAt_of_write hm6 hb5 (o := 0) (n := 4) (by omega)
      (v := .un .trunc .W32 (.reg .rbp)) (by
        simp only [cellW, Row.word4AtR, List.all_eq_true, List.mem_range, beq_iff_eq] at hcell6
        exact hcell6) (by rw [trunc_reg_toNat]; exact BitVec.isLt _)
    rwa [trunc_reg_toNat, show u32Arg st5.data .rbp = base by
      unfold u32Arg; rw [hrbp5]; simp; omega] at this
  have kx : ∀ {o n v : Nat}, o + 8 + n ≤ frameBytes → 0 < n →
      [(0, 0, 8), (0, 1328, 1352), (0, 1688, 1720)].all (fun q ↦ decide (q.2.2 ≤ o + 8) ||
        decide (o + 8 + n ≤ q.2.1)) = true →
      WordAt st5.data.dmem (c.slot o) n v → WordAt x6.dmem (c.slot o) n v := keep6
  -- The iterator copied from `1968(%rsp)` to `1680(%rsp)`.
  have hF : frameBytes = 2696 := rfl
  have hcp := Match.copy_bytes hm6 hcopy6 hb0 (by decide) fun i hi ↦ by
    rw [Env.base_eq hb0]
    exact (hon5.held.frame_mapped (Hints.inRange_off0 (b := c.R - 8#64) (n := frameBytes)
      (by omega))).1
  have cp : ∀ {off n v : Nat}, off + n ≤ 32 → WordAt st5.data.dmem (c.slot (1968 + off)) n v →
      WordAt x6.dmem (c.slot (1680 + off)) n v := fun {off n v} hle hw ↦ wordAt_copy hw fun i hi ↦ by
    have := hcp (off + i) (by omega)
    rw [Env.base_eq hb0] at this
    rw [c.slot_add, c.slot_add, show 1680 + off + 8 + i = 1688 + (off + i) by omega,
      show 1968 + off + 8 + i = 1976 + (off + i) by omega]
    exact this
  have hrdi' : reg st6.data .rdi = c.slot 1680 := by
    refine (hm6.regs .rdi _ hrdi6).trans ?_
    rw [show (1688 : Int) = ((1680 + 8 : Nat) : Int) from rfl, ptr_slot (c := c) 1680,
      BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hrbx' : reg st6.data .rbx = cb := by
    refine (hm6.regs .rbx _ hrbx6).trans ?_
    show env5.base 5 + BitVec.ofInt 64 0 = cb
    rw [E1.env_base5]; simp
  have h1328' : WordAt x6.dmem (c.slot 1328) 8 cb.toNat :=
    leaf_word hm6 (o := 1328) (by decide) h1336 (by
      show env5.base 5 + BitVec.ofInt 64 0 = _
      rw [E1.env_base5, BitVec.ofNat_toNat, BitVec.setWidth_eq]; simp) cb.isLt
  have hkp : KeepsP c md x6 :=
    (hkeep.trans (KeepsP.of_above hon fun p hp ↦ by rw [hd5]; exact hfrA p hp)).trans
      (KeepsP.of_lim keep6 c2Lim_keep)
  exact next_loop hpl C hbaby h0 hr6 hsame hkp ⟨le_refl 1, by omega, hn.2⟩
    (by have : maxCells = 2 ^ 28 := rfl; omega)
    (fun i hi ↦ by obtain rfl : i = 0 := by omega
                   exact hcell)
    (leaf_word hm6 (o := 1320) (by decide) h1328 rfl (by decide)) h1328'
    (cp (off := 0) (by decide) (hab5 (by decide) (by decide) w1968))
    (cp (off := 8) (by decide) (hab5 (by decide) (by decide) w1976))
    (cp (off := 16) (by decide) (hab5 (by decide) (by decide) w1984))
    (cp (off := 20) (by decide) (hab5 (by decide) (by decide) w1988))
    (cp (off := 24) (by decide) (hab5 (by decide) (by decide) w1992))
    (kx (by decide) (by decide) (by decide) (hab5 (by decide) (by decide) w1484))
    (kx (by decide) (by decide) (by decide) (hab5 (by decide) (by decide) w80))
    (kx (by decide) (by decide) (by decide) (hab5 (by decide) (by decide) w464))
    (st1 := st6) rfl hce6 hpc6 hrdi' hrbx' (hm6.regs .r13 _ hr136) hpast
    (fun st' s' hpc' cl ↦ hgo st' s' cb hpc' cl) (fun st' s' hpc' cl ↦ hcol st' s' cb hpc' cl)
    hstop

/-- **The placed write's cells** (5750 to 6085): from `RoundsDone`, a placed write at `x`, the base
`fp + out` in range and in RCX: `CollectAt` at 6085 (`placedCells x` cells from the base, or one
past `MAX_CELLS` and the residual its error), or a stop. -/
theorem cells_run (hpl : Placed ExecuteMem.code k) (C : Callee.ShuntNextSpec c.rt c.S)
    (hmal : MallocSpec c.rt c.S) (hbaby : BabyBlocksPos) {mo : Vector Nat 4}
    {tail b8 cap out : Nat} {xs : Vector Nat 2} {fl : KeccakFlags} {pb : Nat}
    {lanes : KeccakState} {s0 : LS} {m0 : MachineData} (h0 : On c s0 L m0) {s : LS}
    {m : MachineData} {st : MachineState}
    (hD : RoundsDone c s0 L m0 (keccakOffsets mo tail b8 cap out xs) fl pb out lanes s m st.data)
    (hpc : st.pc = Host.addrOf (k + 5750)) {x : Fin 8} (hx : fl.place = some x)
    (hpbP : E5.Pre.PlaceByte fl pb) (hlt : s0.r.fp + out < maxCells)
    (hrcx : reg st.data .rcx = BitVec.ofNat 64 (s0.r.fp + out)) {R : MachineState → Prop} {F : Prop}
    (hpast : maxCells < s0.r.fp + out + LeanVM.Semantics.placedCells x → F)
    (hcol : ∀ (st' : MachineState) (s' : LS) (cb : BitVec 64) (j : Nat),
      st'.pc = Host.addrOf (k + 6085) →
      CollectAt c s0 L m0 st.data s (s0.r.fp + out) (LeanVM.Semantics.placedCells x) s0.r.pc j cb
        s' st'.data → Eventually (step1 Host.exe) R st')
    (hstop : ∀ st', FailStop (F ∧ c.Wide) st' → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  have h80 : WordAt st.data.dmem (c.slot 80) 4 s0.r.pc :=
    hD.keep (o := 80) (n := 4) (by decide) (by decide) (by decide)
      (hD.done.words (80, 4, s0.r.pc) (by simp [kWords]))
  have hn : 2 ≤ LeanVM.Semantics.placedCells x ∧ LeanVM.Semantics.placedCells x ≤ 3 := by
    have := x.isLt
    unfold LeanVM.Semantics.placedCells LeanVM.Semantics.placedCellsAt
      LeanVM.Semantics.keccakValueBytes
    omega
  refine start_call hpl C hbaby h0 hD hpc hx hpbP hlt hrcx
    (fun st' s' hpc' hr hsame hkp w1968 w1976 w1984 w1988 w1992 w1484 w464 hax hdx ↦ ?_) hstop
  exact first_cell hpl C hmal hbaby h0 hn hlt hpc' hr hsame hkp w1968 w1976 w1984 w1988 w1992
    w1484 w464 (hkp (80, 4) (by simp [keepOffs, keepOffsQ]) _ h80) hax hdx hpast
    (fun st2 s2 cb hpc2 cl ↦ cells_loop hpl C hbaby h0 hpast (fun st3 s3 j hpc3 ca ↦ hcol st3 s3 cb j hpc3 ca)
      hstop _ 1 rfl hpc2 cl)
    (fun st2 s2 cb hpc2 ca ↦ hcol st2 s2 cb 1 hpc2 ca) hstop

end

#guard_axioms cells_run
#guard_axioms first_cell
#guard_axioms cells_loop
#guard_axioms loop_step
#guard_axioms next_loop
#guard_axioms start_call

end ProverX64V3Clmul.Execute.WalkMem.E5.Place

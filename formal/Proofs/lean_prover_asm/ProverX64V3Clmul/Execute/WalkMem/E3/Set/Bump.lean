module

public import ProverX64V3Clmul.Execute.WalkMem.E3.Set.Grow
public import ProverX64V3Clmul.Execute.WalkMem.E3.Row

/-!
# `walk::<Mem>`'s `Set` handler (x86-64): the bump

At `.LBB484_620` (3709), the cell `a` covered (`a < used`), R12 its page and R13 its index in the
page (`BumpSt`): `Machine::bump` inlined (`wBump`), the cell's count one more and the `Mem`'s
largest count raised to it. `set_bump`: the bounds panic (8083) excluded; at 3955 (the `Srow`
table's last chunk full) or 3976, `SetSt` with the `Mem` bumped, R14 the old count.
-/

namespace ProverX64V3Clmul.Execute.WalkMem.E3.Set

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.ExecuteMem ProverX64V3Clmul.Execute.WalkMem
open ProverX64V3Clmul.Execute.SegRun (CellAt cellAddr pageCells cellBytes stateCode)
open ProverAsm.Model.Execute (Op maxCells Cell CellState)
open LeanVM.Parameters (E K)
open ProverAsm.Model.Hints (GPow)

@[expose] public section

/-! ## The bump's arithmetic -/

section
variable [Kraken.Labels] {env : Env} {u v : Nat}

/-- The count one more, in 32 bits. -/
theorem cntS_eval (h : env.load 6 24 4 = BitVec.ofNat 64 u) (hu : u + 1 < 2 ^ 32) :
    cntS.eval env = BitVec.ofNat 64 (u + 1) := by
  apply BitVec.eq_of_toNat_eq
  show (UnOp.apply .trunc .W32 (BinOp.apply .add .W64 (env.load 6 24 4) (BitVec.ofNat 64 1))).toNat = _
  rw [h]
  simp only [UnOp.apply, BinOp.apply, low, ext, Width.bits, BitVec.setWidth_eq, BitVec.toNat_setWidth,
    BitVec.toNat_add, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (a := u) (by omega), Nat.mod_eq_of_lt (a := u + 1 % 2 ^ 64) (by omega)]
  omega

/-- The largest count raised. -/
theorem maxS_eval (h : env.load 6 24 4 = BitVec.ofNat 64 u) (hu : u + 1 < 2 ^ 32)
    (hv : env.load 2 760 4 = BitVec.ofNat 64 v) (hv32 : v < 2 ^ 32) :
    maxS.eval env = BitVec.ofNat 64 (max v (u + 1)) := by
  have hc := cntS_eval h hu
  show UnOp.apply .trunc .W32 (if SBool.eval env _ then cntS.eval env else env.load 2 760 4) = _
  have hb : SBool.eval env (.and (.not (.cmp .ult .W32 cntS (.load 2 760 4)))
      (.not (.cmp .eq .W32 cntS (.load 2 760 4)))) = decide (v < u + 1) := by
    show (!(CmpOp.apply .ult .W32 (cntS.eval env) (env.load 2 760 4)) &&
      !(CmpOp.apply .eq .W32 (cntS.eval env) (env.load 2 760 4))) = _
    rw [hc, hv]
    have e1 : CmpOp.apply .ult .W32 (BitVec.ofNat 64 (u + 1)) (BitVec.ofNat 64 v) = decide (u + 1 < v) := by
      simp only [CmpOp.apply, low, Width.bits, BitVec.ult, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
      rw [Nat.mod_eq_of_lt (a := u + 1) (by omega), Nat.mod_eq_of_lt (a := u + 1) (by omega),
        Nat.mod_eq_of_lt (a := v) (by omega), Nat.mod_eq_of_lt (a := v) (by omega)]
    have e2 : CmpOp.apply .eq .W32 (BitVec.ofNat 64 (u + 1)) (BitVec.ofNat 64 v) = decide (u + 1 = v) := by
      simp only [CmpOp.apply, low, Width.bits]
      rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff]
      constructor
      · intro he
        have := congrArg BitVec.toNat he
        simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat] at this
        rw [Nat.mod_eq_of_lt (a := u + 1) (by omega), Nat.mod_eq_of_lt (a := u + 1) (by omega),
          Nat.mod_eq_of_lt (a := v) (by omega), Nat.mod_eq_of_lt (a := v) (by omega)] at this
        exact this
      · intro he; rw [he]
    rw [e1, e2]
    by_cases h1 : u + 1 < v
    · simp [h1, show ¬ v < u + 1 by omega]
    · by_cases h2 : u + 1 = v
      · simp [h2]
      · simp [h1, h2, show v < u + 1 by omega]
  rw [hb]
  apply BitVec.eq_of_toNat_eq
  by_cases h1 : v < u + 1
  · simp only [h1, decide_true, ite_true, hc]
    simp [UnOp.apply, low, ext, Width.bits, BitVec.toNat_setWidth, max_eq_right (Nat.le_of_lt h1)]
    omega
  · simp only [h1, decide_false, Bool.false_eq_true, ite_false, hv]
    simp [UnOp.apply, low, ext, Width.bits, BitVec.toNat_setWidth, max_eq_left (Nat.le_of_not_lt h1)]
    omega

/-- **The last chunk's test** (`testl $16383` of the row count's low 16 bits): the count `n` a
multiple of `CHUNK`. -/
theorem chunkTest_eval {n : Nat} (h : env.load 0 1584 2 = BitVec.ofNat 64 (n % 65536)) :
    (SBool.cmp .eq .W32 (.bin .and .W32 (.un (.zext .W16) .W32 (.load 0 1584 2)) (.lit 16383))
      (.lit 0)).eval env = decide (n % chunkRows = 0) := by
  show CmpOp.apply .eq .W32 (BinOp.apply .and .W32 (UnOp.apply (.zext .W16) .W32
    (env.load 0 1584 2)) (BitVec.ofNat 64 16383)) (BitVec.ofNat 64 0) = _
  rw [h]
  simp only [CmpOp.apply, BinOp.apply, UnOp.apply, low, ext, Width.bits]
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff, ← BitVec.toNat_inj]
  simp only [BitVec.toNat_setWidth, BitVec.toNat_and, BitVec.toNat_ofNat]
  have e : ∀ x : Nat, x &&& 16383 = x % 16384 := fun x ↦ by
    simpa using Nat.and_two_pow_sub_one_eq_mod x 14
  rw [e]
  unfold chunkRows
  omega

end

variable [Host] {k : Nat} {c : Ctx} {s : LS} {L : Nat} {kv : E}

/-- **At the bump** (3709): `SetSt`, the cell `a` covered, R12 its page, R13 its index in it. -/
structure BumpSt (c : Ctx) (s : LS) (L : Nat) (m0 : MachineData) (a : Nat) (kv : E) (s' : LS)
    (m : MachineData) : Prop where
  set : SetSt c s L m0 a kv s' m
  lt : a < s'.mem.used
  r12 : reg m .r12 = BitVec.ofNat 64 (a / pageCells)
  r13 : reg m .r13 = BitVec.ofNat 64 (a % pageCells)

/-- **Past the cell's accesses**: the loop at `s'` (`On`), a step from the entry `m0`, the locals
and the bytecode count's slot kept, `s'` but for the `Mem`, the runtime and `TABLE` the entry's. -/
structure PostSt (c : Ctx) (s : LS) (L : Nat) (m0 : MachineData) (s' : LS) (m : MachineData) :
    Prop where
  on0 : On c s L m0
  on : On c s' L m
  step : Step c s s' [] m0 m
  keeps : KeepsLocals c false m0 m
  count : WordAt m.dmem (c.slot 1264) 8 (s.r.bytecodeCount s.r.pc - 1)
  same : s'.r = s.r ∧ s'.ks = s.ks ∧ s'.es = s.es ∧ s'.rh = s.rh ∧ s'.hk = s.hk

/-- The `Mem`'s empty links group, as `MemFullAt`'s updates take it. -/
theorem _root_.ProverX64V3Clmul.Execute.WalkMem.Held.emptyGroup {d : DataMem} {s' : LS} (H : Held c s' d) :
    (s'.hm.t.mask = 0 → NoWrap s'.hm.ctrl 16 ∧ BytesAt d s'.hm.ctrl (List.replicate 16 0xFF)) ∧
    (s'.hm.t.mask = 0 → ∀ q ∈ (c.ma, memBytes) :: pageRegs s'.hm.pg s'.mem.pages,
      Apart s'.hm.ctrl 16 q.1 q.2) := by
  have e : c.ma + 696#64 + 8#64 = c.ma + 704#64 := by rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  refine ⟨fun hm0 ↦ ?_, fun hm0 q hq ↦ ?_⟩
  · have hmask := H.mem.mem.links.hdr.mask
    rw [e, hm0] at hmask
    obtain ⟨hnw, hbt, -⟩ := H.empty.1 s'.hm.ctrl H.mem.mem.links.hdr.ptr hmask
    exact ⟨hnw, hbt⟩
  · have hmask := H.mem.mem.links.hdr.mask
    rw [e, hm0] at hmask
    obtain ⟨-, -, -, -, hapE⟩ := H.empty.1 s'.hm.ctrl H.mem.mem.links.hdr.ptr hmask
    apply hapE
    rcases List.mem_cons.mp hq with rfl | hq
    · exact List.mem_append_left _ (by simp [Ctx.fixedRegs])
    · exact List.mem_append_right _ (LS.mem_blocks.1
        ((s'.hm.blocks_perm s'.mem).mem_iff.mpr (List.mem_append_left _ hq)))

/-- **The bump** (3709): the cell's count `u` one more and `counts` raised to it (both below
`2^32`); at 3955 or 3976, `SetSt` with the `Mem` bumped, R14 `u`; the bounds panic excluded. -/
theorem set_bump (hpl : Placed ExecuteMem.code k) {m0 m : MachineData} {a : Nat} {s' : LS}
    (h : BumpSt c s L m0 a kv s' m) (hcnt : (s'.mem.cells a).count + 1 < 2 ^ 32)
    {R : MachineState → Prop}
    (cont : ∀ st : MachineState,
      (st.pc = Host.addrOf (k + 3955) ∧
          (∀ n, WordAt st.data.dmem (c.slot 1576) 8 n → n % chunkRows = 0) ∨
        st.pc = Host.addrOf (k + 3976) ∧
          (∀ n, WordAt st.data.dmem (c.slot 1576) 8 n → n % chunkRows ≠ 0) ∧
          (∀ v, WordAt st.data.dmem (c.slot 1568) 8 v → reg st.data .rbx = BitVec.ofNat 64 v) ∧
          (∀ v, WordAt st.data.dmem (c.slot 1560) 8 v → reg st.data .r12 = BitVec.ofNat 64 v)) →
      PostSt c s L m0 { s' with mem := (s'.mem.bump a).2 } st.data →
      reg st.data .r14 = BitVec.ofNat 64 (s'.mem.cells a).count →
      Eventually (step1 Host.exe) R st) :
    Eventually (step1 Host.exe) R ⟨m, Host.addrOf (k + 3709)⟩ := by
  have hS := h.set
  have H := hS.on.held
  have hpg : a < pageCells * s'.mem.pages := Nat.lt_of_lt_of_le h.lt H.mem.mem.usedLe
  have hpgi : a / pageCells < s'.mem.pages := by
    rw [Nat.div_lt_iff_lt_mul (by decide), Nat.mul_comm]; exact hpg
  have hwf := On.cell_wf hS.on hpg 0
  have hb5 := cellEx_base5 (c := c) (s := s') m a [5] 0
  have hb6 := cellEx_base6 (c := c) (s := s') m a [5] 0
  have hptr : (c.env m (cellEx s'.hm a) [5] 0).load 2 8 8 = s'.hm.pt.ptr :=
    (mem_load (o := 8) H.mem.mem.pages.hdr.2).trans (by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq])
  have hpgp : (c.env m (cellEx s'.hm a) [5] 0).load 5 0 8 = s'.hm.pg (a / pageCells) := by
    refine (E1.load_of_wordAt ?_).trans (by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq])
    rw [hb5, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
    exact H.mem.mem.pages.ptr _ hpgi
  have hcell := H.mem.mem.pages.cell a hpg
  have hz : ∀ b : BitVec 64, b + BitVec.ofInt 64 0 = b := fun b ↦ BitVec.add_zero b
  have hm : Match (c.env m (cellEx s'.hm a) [5] 0) s3709 m :=
    hS.on.handler_match (by simp) (by simp) (by simp) (by simp) (fun p hp ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      · show entryB.eval _ = _ + _
        rw [hb5, hz]
        exact entry_eval hptr h.r12
      · show cellB.eval _ = _ + _
        rw [hb6, hz]
        exact cell_eval hpgp h.r13 (Nat.mod_lt _ (by decide)))
  have hcnt4 : (c.env m (cellEx s'.hm a) [5] 0).load 6 24 4 =
      BitVec.ofNat 64 (s'.mem.cells a).count := by
    apply E1.load_of_wordAt; rw [hb6]; exact hcell.count
  have hcs32 : s'.mem.counts < 2 ^ 32 := E1.wordAt_lt H.mem.mem.counts
  have hmax4 : (c.env m (cellEx s'.hm a) [5] 0).load 2 760 4 = BitVec.ofNat 64 s'.mem.counts :=
    mem_load (o := 760) H.mem.mem.counts
  have hlen : (c.env m (cellEx s'.hm a) [5] 0).load 2 16 8 = BitVec.ofNat 64 s'.mem.pages :=
    mem_load (o := 16) H.mem.mem.pages.len
  have hp64 : s'.mem.pages < 2 ^ 64 := by
    have := E1.wordAt_lt H.mem.mem.pages.len; simpa using this
  have hnw := hS.on.frame_noWrap
  have hnwPg := (H.live _ (page_block hpg)).2.2
  have hnwM : NoWrap c.ma memBytes := hS.on.fixed_noWrap (r := (c.ma, memBytes)) (by simp [Ctx.fixedRegs])
  have hb6r : (c.env m (cellEx s'.hm a) [5] 0).regions[6]? = some (cellAddr s'.hm.pg a, 32) := rfl
  have hb2r : (c.env m (cellEx s'.hm a) [5] 0).regions[2]? = some (c.ma, memBytes) := rfl
  have hb0r : (c.env m (cellEx s'.hm a) [5] 0).regions[0]? = some (c.R - 8#64, frameBytes) := rfl
  -- **The bumped leaves.**
  have bumped : ∀ st1 : MachineState, ∀ S ∈ [wBump.S1, wBump.S2],
      Match (c.env m (cellEx s'.hm a) [5] 0) S st1.data →
      PostSt c s L m0 { s' with mem := (s'.mem.bump a).2 } st1.data ∧
        reg st1.data .r14 = BitVec.ofNat 64 (s'.mem.cells a).count ∧
        ∀ {o n v : Nat}, o + 8 + n ≤ frameBytes → 0 < n → WordAt st1.data.dmem (c.slot o) n v →
          WordAt m.dmem (c.slot o) n v := by
    intro st1 S hSm hm1
    obtain ⟨hw, h6, h2, hrsp, h14⟩ := bump_leaves S hSm
    have hs := hm1.sameOutside_within hwf hw
    -- The two words written.
    have hwc : WordAt st1.data.dmem (cellAddr s'.hm.pg a + 24#64) 4 ((s'.mem.cells a).count + 1) := by
      have := wordAt_of_write hm1 hb6r (o := 24) (n := 4) (by decide) h6 (by
        rw [cntS_eval hcnt4 hcnt, E1.toNat_ofNat_lt (by omega)]; omega)
      rwa [cntS_eval hcnt4 hcnt, E1.toNat_ofNat_lt (by omega)] at this
    have hwm : WordAt st1.data.dmem (c.ma + 760#64) 4 (max s'.mem.counts ((s'.mem.cells a).count + 1)) := by
      have hlt : max s'.mem.counts ((s'.mem.cells a).count + 1) < 2 ^ 32 := by omega
      have := wordAt_of_write hm1 hb2r (o := 760) (n := 4) (by decide) h2 (by
        rw [maxS_eval hcnt4 hcnt hmax4 hcs32, E1.toNat_ofNat_lt (by omega)]; omega)
      rwa [maxS_eval hcnt4 hcnt hmax4 hcs32, E1.toNat_ofNat_lt (by omega)] at this
    -- A written byte is the count's or the largest count's.
    have hinW : ∀ p, LeafW c m (cellEx s'.hm a) [5] 0 [(2, 760, 764), (6, 24, 28)] p →
        InRange (c.ma + 760#64) 4 p ∨ InRange (cellAddr s'.hm.pg a + 24#64) 4 p := by
      rintro p ⟨q, hq, b, sz, hb, h1, h2'⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      · rw [hb2r, Option.some.injEq, Prod.mk.injEq] at hb
        obtain ⟨rfl, rfl⟩ := hb
        left
        have hnwM' := hnwM
        unfold NoWrap at hnwM'
        have hM : memBytes = 768 := rfl
        have ht : (c.ma + 760#64).toNat = c.ma.toNat + 760 :=
          KeccakGkr.toNat_add_of_lt (i := 760) (by omega)
        simp only at h1 h2'
        rw [Runtime.inRange_iff (by rw [ht]; omega), ht]; omega
      · rw [hb6r, Option.some.injEq, Prod.mk.injEq] at hb
        obtain ⟨rfl, rfl⟩ := hb
        right
        have hnwC : NoWrap (cellAddr s'.hm.pg a) 32 := hwf.noWrap 6 _ _ hb6r
        unfold NoWrap at hnwC
        have ht : (cellAddr s'.hm.pg a + 24#64).toNat = (cellAddr s'.hm.pg a).toNat + 24 :=
          KeccakGkr.toNat_add_of_lt (i := 24) (by omega)
        simp only at h1 h2'
        rw [Runtime.inRange_iff (by rw [ht]; omega), ht]; omega
    have hag : ∀ p, ¬ InRange (cellAddr s'.hm.pg a + 24#64) 4 p → ¬ InRange (c.ma + 760#64) 4 p →
        st1.data.dmem.get? p = m.dmem.get? p := fun p h1 h2' ↦ hs p fun hw' ↦
      (hinW p hw').elim h2' h1
    have hcellIn : ∀ p, InRange (cellAddr s'.hm.pg a + 24#64) 4 p → InRange (cellAddr s'.hm.pg a) 32 p :=
      fun p hp ↦ Hints.inRange_sub (o := 24) (by decide) hp
    have hmaxIn : ∀ p, InRange (c.ma + 760#64) 4 p → InRange c.ma memBytes p :=
      fun p hp ↦ Hints.inRange_sub (o := 760) (by decide) hp
    have hEG := H.emptyGroup
    have hM := H.mem.bump H.memHeld.disj hEG.1 hEG.2 h.lt (fun p _ ↦ hag p) hwc hwm
    have hblk : s'.hm.blocks (s'.mem.bump a).2 = s'.hm.blocks s'.mem := by
      rw [bump_of_lt h.lt]; rfl
    have hk1 : Kept m.dmem st1.data.dmem := hm1.kept_ro hwf
    have hrsp1 : rspOf st1.data = c.R := by
      show st1.data.regs.get64 .rsp = _
      rw [hm1.regs .rsp _ hrsp]
      exact (eval_ptr hb0r 8).trans (BitVec.sub_add_cancel _ _)
    have hdf1 : st1.data.df = false := hm1.df.trans hS.on.df
    have hInM : ∀ p, LeafW c m (cellEx s'.hm a) [5] 0 [(2, 760, 764), (6, 24, 28)] p →
        InRegions ((c.ma, memBytes) :: s'.hm.blocks s'.mem) p := fun p hw' ↦ by
      rcases hinW p hw' with h1 | h1
      · exact ⟨_, List.mem_cons_self, hmaxIn p h1⟩
      · exact ⟨_, List.mem_cons_of_mem _ (mem_blocks_page hpgi), cell_in_page hnwPg (hcellIn p h1)⟩
    have hon1 := On.of_mem hS.on hrsp1 hdf1 hk1 hs (fun p hw' ↦ .inr (hInM p hw')) hM hblk
      fun p hp ↦ hag p (fun hc ↦ page_not_mem H.memHeld.disj
        ⟨_, List.mem_map.mpr ⟨_, List.mem_range.mpr hpgi, rfl⟩, cell_in_page hnwPg (hcellIn p hc)⟩
        (Hints.inRange_sub (o := 728) (N := 8) (M := memBytes) (by decide) hp))
        (SegWalk.not_both_off hnwM (o := 728) (k := 8) (o' := 760) (k' := 4) (by decide) (by decide)
          (by decide) hp)
    have hstep1 := Step.of_mem hS.on hk1 hs (fun p hw' ↦ by
      obtain ⟨r, hr, hpr⟩ := hInM p hw'
      exact ⟨r, (regions_perm c s').mem_iff.mpr (List.mem_append_right _ hr), hpr⟩) hblk
    -- The frame is kept.
    have hsym : ∀ {a b : Region}, Apart a.1 a.2 b.1 b.2 → Apart b.1 b.2 a.1 a.2 := fun h ↦ h.symm
    obtain ⟨-, -, hcross⟩ :=
      List.pairwise_append.1 (((regions_perm c s').pairwise_iff hsym).1 H.disj.2)
    have hFo : c.frameReg ∈ others c s' := by simp [others]
    have hframe : ∀ p, InRange (c.R - 8#64) frameBytes p → st1.data.dmem.get? p = m.dmem.get? p :=
      fun p hp ↦ hs p fun hw' ↦ by
        obtain ⟨r, hr, hpr⟩ := hInM p hw'
        exact not_inRange_of_apart (hcross _ hFo _ hr) hnw
          (H.disj.1 r ((regions_perm c s').mem_iff.mpr (List.mem_append_right _ hr))) hp hpr
    have inFr : ∀ p, InRange c.R walkFrame p → InRange (c.R - 8#64) frameBytes p := fun p hp ↦ by
      obtain ⟨hS8, hR⟩ := hS.on.stackN
      have hR8 : (c.R - 8#64).toNat = c.R.toNat - 8 := KeccakGkr.toNat_sub_of_le (S := 8) (by omega)
      have hnw' := hnw
      unfold NoWrap at hnw'
      have hF : frameBytes = 2696 := rfl
      have hW : walkFrame = 2688 := rfl
      rw [Runtime.inRange_iff (by omega)] at hp
      rw [Runtime.inRange_iff hnw']; omega
    refine ⟨⟨hS.on0, hon1, Step.trans hS.on0 hS.on hS.step hstep1,
      fun p hp ↦ (hframe p (inFr p (local_above hnw hp))).trans (hS.keeps p hp),
      wordAt_keep hS.count fun p hp ↦ hframe p (inFr p (slot_above hnw (by decide) (by decide) hp)),
      hS.same⟩, ?_, fun hle hn hw ↦
        wordAt_keep hw fun p hp ↦ (hframe p (inFr p (slot_above hnw hle hn hp))).symm⟩
    rw [show reg st1.data .r14 = (Sym.load 6 24 4).eval (c.env m (cellEx s'.hm a) [5] 0) from
      hm1.regs .r14 _ h14]
    exact hcnt4
  -- The row count's test, from the frame as at the bump's entry.
  have htest : ∀ n, WordAt m.dmem (c.slot 1576) 8 n →
      (SBool.cmp .eq .W32 (.bin .and .W32 (.un (.zext .W16) .W32 (.load 0 1584 2)) (.lit 16383))
        (.lit 0)).eval (c.env m (cellEx s'.hm a) [5] 0) = decide (n % chunkRows = 0) :=
    fun n hn ↦ chunkTest_eval (slot_load (o := 1576) (wordAt_low (n := 2) (m := 6) hn))
  obtain hP := bump_panic
  refine walk_then hpl wBump hwf ⟨trivial, trivial, trivial, trivial⟩ rfl hm
    ⟨fun st1 ⟨_, hc, _⟩ ↦ ?_, fun st1 ⟨hm1, hc, hpc1⟩ ↦ ?_, fun st1 ⟨hm1, hc, hpc1⟩ ↦ ?_, trivial⟩
  · -- The page past the table: excluded.
    have h1 : (!(SBool.eval (c.env m (cellEx s'.hm a) [5] 0) (.cmp .ult .W64 (.reg .r12)
      (.load 2 16 8)))) = true := hc.1
    have e : SBool.eval (c.env m (cellEx s'.hm a) [5] 0) (.cmp .ult .W64 (.reg .r12) (.load 2 16 8)) =
        decide (a / pageCells < s'.mem.pages) := by
      show CmpOp.apply .ult .W64 (reg m .r12) ((c.env m (cellEx s'.hm a) [5] 0).load 2 16 8) = _
      rw [h.r12, hlen]
      have hp32 : a / pageCells < 2 ^ 64 := by have := hS.lt; unfold maxCells at this; unfold pageCells; omega
      simp only [CmpOp.apply, low, Width.bits, BitVec.setWidth_eq, BitVec.ult,
        E1.toNat_ofNat_lt hp32, E1.toNat_ofNat_lt hp64]
    rw [e] at h1
    simp at h1
    omega
  · obtain ⟨hp, hr, hback⟩ := bumped st1 _ (by simp) hm1
    refine cont st1 (.inl ⟨hpc1, fun n hn ↦ ?_⟩) hp hr
    have := (htest n (hback (by decide) (by decide) hn)).symm.trans hc.1
    simpa using this
  · obtain ⟨hp, hr, hback⟩ := bumped st1 _ (by simp) hm1
    obtain ⟨hbx, h12⟩ := bump_last
    refine cont st1 (.inr ⟨hpc1, fun n hn ↦ ?_, fun v hv ↦ ?_, fun v hv ↦ ?_⟩) hp hr
    · have := (htest n (hback (by decide) (by decide) hn)).symm.trans hc.1
      simpa using this
    · exact (hm1.regs .rbx _ hbx).trans (slot_load (o := 1568) (hback (by decide) (by decide) hv))
    · exact (hm1.regs .r12 _ h12).trans (slot_load (o := 1560) (hback (by decide) (by decide) hv))

end

end ProverX64V3Clmul.Execute.WalkMem.E3.Set

module

public import ProverX64V3Clmul.Execute.WalkMem.E2.Alloc.TailWalks
public import ProverX64V3Clmul.Execute.WalkMem.E2.Alloc.PutWalks
public import ProverX64V3Clmul.Execute.WalkMem.E2.Alloc.Entry
public import ProverX64V3Clmul.Execute.WalkMem.E2.PutProof
public import ProverX64V3Clmul.Execute.WalkMem.E4.Deref.Tail.Bumps
public import ProverX64V3Clmul.Execute.WalkMem.ReadEnsure
import ProverAsm.Heavy

/-!
# `walk::<Mem>`'s `Alloc*` hints (x86-64): the allocation's end

From the `Mem` noted (`.LBB484_422`, 2541) to the hint loop (242), the loop at `s` by a step from
the handler's entry (`PutSt`), EBX `next_free % 64`, R12 `next_free / 64`, R13 `e = next_free +
size`, R14 the pointer cell:

- `end_step` (2605): `e` to `next_free`'s slot, `HintPost` with the run's `next_free` `e`;
- `put_step` (2549): `g^next_free` again, `put_cell` (`allocPut`) of `ofK g^next_free` in the cell;
- `ens_step` (2541): `ensure(e - 1)` where `next_free < e` (`Mem::grow`, 3050), then `put_step`.

The model's rest is `tailRes` of the `Mem` at the step (`hrun`).
-/

namespace ProverX64V3Clmul.Execute.WalkMem.E2.Alloc

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.ExecuteMem ProverX64V3Clmul.Execute.WalkMem
open ProverX64V3Clmul.Execute.SegWalk (WordE)
open ProverX64V3Clmul.Execute.WalkMem.E4.Deref.Tail (rsp_R)
open ProverAsm.Model.Execute (RHint Fault runHint maxCells Mem)
open ProverAsm.Model.Hints (GPow)
open LeanVM.Parameters (E ofK)
open ProverX64V3Clmul.Execute.WalkMem.E4.Deref.Modes (powS)

@[expose] public section
variable [Kraken.Labels] {env : Env}

/-- `jae`'s condition on two values below `2^32`, in 32 bits. -/
theorem geC32_eval {a b : Sym} {x y : Nat} (ha : a.eval env = BitVec.ofNat 64 x)
    (hb : b.eval env = BitVec.ofNat 64 y) (hx : x < 2 ^ 32) (hy : y < 2 ^ 32) :
    (geC .W32 a b).eval env = !decide (x < y) := by
  show (!CmpOp.apply .ult .W32 (a.eval env) (b.eval env)) = _
  rw [ha, hb]
  simp only [CmpOp.apply, low, Width.bits, BitVec.ult, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (show x % 2 ^ 64 < 2 ^ 32 by omega),
    Nat.mod_eq_of_lt (show y % 2 ^ 64 < 2 ^ 32 by omega), Nat.mod_eq_of_lt (by omega : x < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : y < 2 ^ 64)]

/-- `x - 1` of a positive small value. -/
theorem sub1_eval {a : Sym} {x : Nat} (ha : a.eval env = BitVec.ofNat 64 x) (h1 : 1 ≤ x)
    (hx : x < 2 ^ 64) : (Sym.bin .sub .W64 a (.lit 1)).eval env = BitVec.ofNat 64 (x - 1) := by
  show BinOp.apply .sub .W64 (a.eval env) (BitVec.ofNat 64 1) = _
  rw [ha]
  apply BitVec.eq_of_toNat_eq
  simp only [BinOp.apply, low_W64, ext_W64, BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

end

@[expose] public section

variable [Host] {k : Nat} {c : Ctx} {s0 : LS} {L i n : Nat} {hp sp : BitVec 64} {h : RHint}
  {sid : Nat} {m0 : MachineData}

/-! ## The end -/

/-- **The end** (2605): `e` (R13) to `next_free`'s slot (`956`) and `1476`, then the hint loop
(242): `HintPost` with the loop's `Mem` and the run's `next_free` `e`. -/
theorem end_step (hpl : Placed ExecuteMem.code k) {s : LS} {rs : List Reg64} {m1 : MachineData}
    {st : MachineState} (P : PutSt c true s0 L m0 rs m1 s st.data)
    (hpc : st.pc = Host.addrOf (k + 2605)) {e : Nat} (he : e < 2 ^ 32)
    (h13 : reg st.data .r13 = BitVec.ofNat 64 e)
    (hrun : runHint s0.mem s0.r h sid = .ok (s.mem, { s0.r with nextFree := e })) :
    Eventually (step1 Host.exe) (HintPost c k s0 L h sid m0) st := by
  have hon := P.on
  obtain ⟨hwf, hm⟩ := hon.none_match 0
  obtain ⟨hrsp, hww, hw4⟩ := tEnd_leaf
  refine walk_then hpl tEnd hwf ⟨trivial, trivial⟩ hpc hm ⟨fun st1 ⟨hm1, _, hpc1⟩ ↦ .done _ ?_, trivial⟩
  set env := c.env st.data [] [] 0 with henv
  have hb0 : env.regions[0]? = some (c.R - 8#64, frameBytes) := rfl
  have hnw := hon.frame_noWrap
  have hF : frameBytes = 2696 := rfl
  -- `e` at `next_free`'s slot.
  have hv : (Sym.un .trunc .W32 (.reg .r13)).eval env = BitVec.ofNat 64 e :=
    trunc_eval (show (Sym.reg .r13).eval env = _ from h13) he
  have hnf := E3.wordAt_of_write hm1 hb0 (o := 964) (n := 4) (by rw [hF]; decide) hw4
    (by rw [hv, E1.toNat_ofNat_lt (by omega)]; omega)
  rw [hv, E1.toNat_ofNat_lt (by omega),
    show c.R - 8#64 + BitVec.ofNat 64 964 = c.slot 956 by simpa using (c.slot_add 956 0).symm]
    at hnf
  -- The written bytes: frame bytes `964` to `968` and `1484` to `1488`.
  have hk : Kept st.data.dmem st1.data.dmem := hm1.kept_ro hwf
  have hs := hm1.sameOutside_within hwf hww
  have hW : ∀ p, limW env [(0, 964, 968), (0, 1484, 1488)] p →
      ((c.R - 8#64).toNat + 964 ≤ p.toNat ∧ p.toNat < (c.R - 8#64).toNat + 968) ∨
      ((c.R - 8#64).toNat + 1484 ≤ p.toNat ∧ p.toNat < (c.R - 8#64).toNat + 1488) := by
    rintro p ⟨q, hq, b, sz, hb, h1, h2⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl <;> rw [hb0, Option.some.injEq, Prod.mk.injEq] at hb <;>
      obtain ⟨rfl, rfl⟩ := hb
    · exact .inl ⟨h1, h2⟩
    · exact .inr ⟨h1, h2⟩
  have hfr : ∀ p, limW env [(0, 964, 968), (0, 1484, 1488)] p →
      InRange (c.R - 8#64) frameBytes p := fun p hp ↦ by
    have h1 := hW p hp
    have hnw' := hnw
    unfold NoWrap at hnw'
    rw [ProverX64V3Clmul.Runtime.inRange_iff hnw']
    omega
  have hoff : ∀ {o n : Nat}, o + 8 + n ≤ frameBytes → 0 < n →
      (o + 8 + n ≤ 964 ∨ (968 ≤ o + 8 ∧ o + 8 + n ≤ 1484) ∨ 1488 ≤ o + 8) →
      ∀ p, InRange (c.slot o) n p → limW env [(0, 964, 968), (0, 1484, 1488)] p → False :=
    fun hle hn ho p hp hw' ↦ by
      have h1 := slot_range hnw hle hn hp
      have h2 := hW p hw'
      omega
  have hloc : ∀ p, (slotBytes c p ∨ iterBytes c p ∨ (true ∧ hintLoopBytes c p)) →
      limW env [(0, 964, 968), (0, 1484, 1488)] p → False := fun p hp hw' ↦ by
    obtain ⟨r, hr, h1, h2⟩ := local_range (hl := true) hnw hp
    have hsr : ∀ r ∈ localRanges true,
        r.1 + r.2 ≤ 964 ∨ (968 ≤ r.1 ∧ r.1 + r.2 ≤ 1484) ∨ 1488 ≤ r.1 := by decide
    have := hsr r hr
    have h3 := hW p hw'
    omega
  have hon' : On c { s with r := { s.r with fp := s.r.fp, nextFree := e } } L st1.data :=
    hon.of_fixedFpNf (rsp_R hm1 hrsp) (hm1.df.trans hon.df) hk hs
      (fun p hp ↦ ⟨⟨c.frameReg, by simp [Ctx.fixedRegs], hfr p hp⟩,
        hon.not_heldReadsON_of_fixed (i0 := 0) rfl (by decide) (hfr p hp)
          (fun h ↦ absurd h (by decide))
          (fun h ↦ hoff (o := 1488) (by rw [hF]; decide) (by decide) (by decide) p h hp),
        fun h ↦ hloc p (.inl h) hp⟩)
      (wordAt_of_agree0 hon.held.fp (le_refl _) fun p hp ↦ hs p
        (hoff (o := 92) (by rw [hF]; decide) (by decide) (by decide) p hp)) hnf
  have hst : Step c s { s with r := { s.r with fp := s.r.fp, nextFree := e } } [] st.data
      st1.data :=
    (Step.of_fixed hon hk hs fun p hp ↦ ⟨c.frameReg, by simp [Ctx.fixedRegs], hfr p hp⟩).withR _
  refine .inl ⟨fun p hp ↦ (hs p (hloc p hp)).trans (P.keeps p hp), .inl ⟨hpc1, _, hon',
    Step.trans P.on0 hon P.step hst, ?_, P.same.2.1, P.same.2.2.1, P.same.2.2.2.1,
    P.same.2.2.2.2⟩⟩
  rw [hrun, P.same.1]

#guard_axioms end_step

/-! ## The put -/

/-- **The put** (2549): `g^next_free` (`next_free`'s stride covered) at `112(%rsp)` and the word
`(g^next_free, 0, 0)` at `1024(%rsp)`, `put_cell` in the pointer cell (`allocPut`), then the
end. -/
theorem put_step (hpl : Placed ExecuteMem.code k) (hG : MemGrowSpec c.rt c.S)
    (hC : MemConflictSpec c.rt c.S) (hSp : MemSpreadSpec c.rt c.S)
    (H : HintPre c s0 L i n hp sp h sid m0) {s : LS} {m1 : MachineData} {st : MachineState}
    (P : PutSt c true s0 L m0 [] m1 s st.data) (hpc : st.pc = Host.addrOf (k + 2549))
    {nf e cell : Nat} (hcov : s.mem.g.covers nf = true) (he : e < 2 ^ 32) (hcell : cell < maxCells)
    (hbx : reg st.data .rbx = BitVec.ofNat 64 (nf % 64))
    (h12 : reg st.data .r12 = BitVec.ofNat 64 (nf / 64))
    (h13 : reg st.data .r13 = BitVec.ofNat 64 e) (h14 : reg st.data .r14 = BitVec.ofNat 64 cell)
    (hrun : runHint s0.mem s0.r h sid = tailRes s.mem s0.r cell nf e) :
    Eventually (step1 Host.exe) (HintPost c k s0 L h sid m0) st := by
  have hc' : nf / 64 < s.mem.g.strides.size := of_decide_eq_true hcov
  have hcell32 : cell < 2 ^ 32 := by unfold maxCells at hcell; omega
  -- To the product (2551): RCX the `Mem`.
  obtain ⟨hwf, hm⟩ := P.on.none_match 0
  obtain ⟨hq0, hrcx0⟩ := w2549_leaf
  refine walk_then hpl w2549 hwf ⟨trivial, trivial⟩ hpc hm ⟨fun st1 ⟨hm1, _, hpc1⟩ ↦ ?_, trivial⟩
  obtain ⟨P1, hk1⟩ := P.quiet hwf hm1 hq0 (fun _ hx ↦ absurd hx List.not_mem_nil)
  have hrcx : reg st1.data .rcx = c.ma := (hm1.regs _ _ hrcx0).trans FieldLimbs.ptr2_eval
  have hbx1 : reg st1.data .rbx = BitVec.ofNat 64 (nf % 64) := (hk1 .rbx (by simp)).trans hbx
  have h121 : reg st1.data .r12 = BitVec.ofNat 64 (nf / 64) := (hk1 .r12 (by simp)).trans h12
  have h131 : reg st1.data .r13 = BitVec.ofNat 64 e := (hk1 .r13 (by simp)).trans h13
  have h141 : reg st1.data .r14 = BitVec.ofNat 64 cell := (hk1 .r14 (by simp)).trans h14
  have hit := P1.iter H
  set ret := (Host.addrOf (k + 8090)).toBitVec with hret
  set env := c.env st1.data (E1.powEx s.hm.gh nf ++ []) (E1.powRo ([] : List Region).length) ret
    with henv
  have hiS : (Sym.reg .rbx).eval env = BitVec.ofNat 64 (nf % 64) := hbx1
  obtain ⟨hwfB, hmB⟩ := P1.on.powG_env hit hc' hrcx h121 (ex := []) (rsX := [])
    (bdX := [alignFactAt 0 120 16]) ret hiS (fun _ h ↦ absurd h List.not_mem_nil)
    (fun _ h ↦ absurd h List.not_mem_nil) (fun q hq ↦ by
      simp only [List.mem_singleton] at hq
      subst hq
      exact P1.on.alignAt (by decide) (by decide))
  have hy := P1.on.powG_at hc' hiS
  obtain ⟨hS, h120, hbxB, hkB⟩ := prodB_leaf
  have hb0 : env.regions[0]? = some (c.R - 8#64, frameBytes) := rfl
  -- The put from the lookup (2572) or `Mem::grow`'s block (3044).
  have go : ∀ st2 : MachineState, ∀ j : Nat, Match env wProdB.S1 st2.data →
      st2.pc = Host.addrOf (k + j) →
      ((j = allocPut.iL ∧ cell < s.mem.used) ∨
        (j = allocPut.iG ∧ s.mem.used ≤ cell ∧ PutWalks allocPut true)) →
      Eventually (step1 Host.exe) (HintPost c k s0 L h sid m0) st2 := by
    intro st2 j hm2 hpc2 hj
    obtain ⟨d2, pc2⟩ := st2
    simp only at hpc2 hm2 ⊢
    subst hpc2
    obtain ⟨hon2, kl2, hst2⟩ := P1.on.leaf hwfB hm2 hS.2.2.2.2.2 hS.1 hS.2.1
    have P2 : PutSt c true s0 L m0 allocPut.rs d2 s d2 := P1.restart hon2 kl2 hst2
    have hr14 : reg d2 .r14 = BitVec.ofNat 64 cell :=
      (hm2.regs _ _ (E1.keepsRegs_mem hkB (by simp))).trans h141
    have hr13 : reg d2 .r13 = BitVec.ofNat 64 e :=
      (hm2.regs _ _ (E1.keepsRegs_mem hkB (by simp))).trans h131
    have hrbx : reg d2 .rbx = BitVec.ofNat 64 cell :=
      (hm2.regs _ _ hbxB).trans (trunc_eval (show (Sym.reg .r14).eval env = _ from h141) hcell32)
    set v : E := ofK (s.mem.gPow nf) with hvd
    have hv0 : ((powS (.reg .rbx)).eval env).toNat = v.c0.lane.toNat := by rw [hy]; rfl
    have hv : WordE d2.dmem (c.slot 1024) v := FieldLimbs.start_word hm2 hb0 hS hv0 rfl rfl
    have h112 := FieldLimbs.Match.slotWord hm2 hb0 (o := 112) (by decide) (fun i hi ↦ h120 i hi)
    rw [hv0] at h112
    refine (put_cell k hpl c hG hC hSp allocPut true allocPut_walks.toPutLookWalks s0 s L m0 d2 P2
      cell v hcell hrbx hr14 (fun h ↦ absurd h (by decide)) hv hv (E3.slot_load (o := 112) h112) rfl
      rfl j hj).bind fun st3 hP ↦ ?_
    rcases hP with hstop | ⟨hpc3, kl3, s', eb, f, hon3, hst3, herr, hfresh, hput, hks, hes⟩ |
      ⟨hpc3, s', P3, hput, -, -, -⟩
    · exact .done _ (.inr (hstop.imp (And.imp_left fun ⟨f, he⟩ ↦ ⟨f, by rw [hrun, tailRes, he]; rfl⟩)))
    · refine .done _ (.inl ⟨kl3, .inr ⟨hpc3, s', eb, f, hon3, hst3, herr, hfresh, ?_, hks, hes⟩⟩)
      rw [hrun, tailRes, hput]
      rfl
    · refine end_step hpl P3 (hpc3.elim id id) he ((P3.regs .r13 (by simp [allocPut])).trans hr13) ?_
      rw [hrun, tailRes, hput]
      rfl
  have hused : env.load 2 736 8 = BitVec.ofNat 64 s.mem.used :=
    E3.mem_load (o := 736) P1.on.held.mem.mem.used
  have hu64 : s.mem.used < 2 ^ 64 := by
    have := E1.wordAt_lt P1.on.held.mem.mem.used; simpa using this
  have hle := E3.Set.grow_eval (t := .un .trunc .W32 (.reg .r14)) hused
    (trunc_eval (show (Sym.reg .r14).eval env = _ from h141) hcell32) hu64 (by omega)
  refine walk_then hpl wProdB hwfB ⟨rfl, trivial, trivial, trivial⟩ hpc1 hmB
    ⟨fun st2 ⟨_, ⟨hc, _⟩, _⟩ ↦ (E1.not_ult_dead hc (i := .reg .r12) h121 P1.on.l64 hc'
      (Nat.lt_of_le_of_lt P1.on.held.gp.1.2.2.2 s.hm.gh.cap.isLt)).elim,
     fun st2 ⟨hm2, ⟨hc2, _⟩, hpc2⟩ ↦ go st2 3044 hm2 hpc2 (.inr ⟨rfl, by
       have := hle.symm.trans hc2; simpa using this, allocPut_walks⟩),
     fun st2 ⟨hm2, ⟨hc2, _⟩, hpc2⟩ ↦ go st2 2572 hm2 hpc2 (.inl ⟨rfl, by
       have := hle.symm.trans hc2; simp at this; omega⟩), trivial⟩

#guard_axioms put_step

/-! ## `ensure` -/

/-- **`ensure(e - 1)`** (2541), where `next_free < e`: `Mem::grow(e - 1)` (3050) when `e - 1` is
at or past `used`; then the put. -/
theorem ens_step (hpl : Placed ExecuteMem.code k) (hG : MemGrowSpec c.rt c.S)
    (hC : MemConflictSpec c.rt c.S) (hSp : MemSpreadSpec c.rt c.S)
    (H : HintPre c s0 L i n hp sp h sid m0) {s : LS} {m1 : MachineData} {st : MachineState}
    (P : PutSt c true s0 L m0 [] m1 s st.data) (hpc : st.pc = Host.addrOf (k + 2541))
    {e cell : Nat} (hcov : s.mem.g.covers s0.r.nextFree = true) (hle : s0.r.nextFree ≤ e)
    (he : e < 2 ^ 32) (hcell : cell < maxCells)
    (hbx : reg st.data .rbx = BitVec.ofNat 64 (s0.r.nextFree % 64))
    (h12 : reg st.data .r12 = BitVec.ofNat 64 (s0.r.nextFree / 64))
    (h13 : reg st.data .r13 = BitVec.ofNat 64 e) (h14 : reg st.data .r14 = BitVec.ofNat 64 cell)
    (hrun : runHint s0.mem s0.r h sid =
      tailRes (ensMem s.mem s0.r.nextFree e) s0.r cell s0.r.nextFree e) :
    Eventually (step1 Host.exe) (HintPost c k s0 L h sid m0) st := by
  set nf := s0.r.nextFree with hnf
  obtain ⟨hwf, hm⟩ := P.on.none_match 0
  set env := c.env st.data [] [] 0 with henv
  have hnfW : WordAt st.data.dmem (c.slot 956) 4 nf := by
    have := P.on.held.nextFree; rwa [P.same.1] at this
  have hnfL : env.load 0 964 4 = BitVec.ofNat 64 nf := E3.slot_load (o := 956) hnfW
  have hc1 := geC32_eval (env := env) (a := nfS) (b := .reg .r13) hnfL h13 (by omega) he
  obtain ⟨hq0, hq1, hrsi1⟩ := t2541_leaves
  have hused : env.load 2 736 8 = BitVec.ofNat 64 s.mem.used :=
    E3.mem_load (o := 736) P.on.held.mem.mem.used
  have hu64 : s.mem.used < 2 ^ 64 := by
    have := E1.wordAt_lt P.on.held.mem.mem.used; simpa using this
  have hsub : 1 ≤ e → (Sym.bin .sub .W64 (.reg .r13) (.lit 1)).eval env = BitVec.ofNat 64 (e - 1) :=
    fun h1 ↦ sub1_eval (show (Sym.reg .r13).eval env = _ from h13) h1 (by omega)
  have hc2 : 1 ≤ e → (geC .W64 (.bin .sub .W64 (.reg .r13) (.lit 1)) (.load 2 736 8)).eval env =
      !decide (e - 1 < s.mem.used) := fun h1 ↦ geC_eval (hsub h1) hused (by omega) hu64
  -- On at 2549 with the `Mem` `x`.
  have toPut : ∀ (st2 : MachineState) (s2 : LS) {m' : MachineData}, st2.pc = Host.addrOf (k + 2549) →
      PutSt c true s0 L m0 [] m' s2 st2.data → s2.mem = ensMem s.mem nf e →
      (∀ r ∈ [Reg64.rbx, .r12, .r13, .r14], reg st2.data r = reg st.data r) →
      Eventually (step1 Host.exe) (HintPost c k s0 L h sid m0) st2 := by
    intro st2 s2 _ hpc2 P2 hx hk2
    refine put_step hpl hG hC hSp H P2 hpc2 (nf := nf) ?_ he hcell
      ((hk2 .rbx (by simp)).trans hbx) ((hk2 .r12 (by simp)).trans h12)
      ((hk2 .r13 (by simp)).trans h13) ((hk2 .r14 (by simp)).trans h14) (by rw [hrun, hx])
    rw [hx, ensMem]
    split
    · unfold Mem.ensure; split
      · rw [show (s.mem.grow (e - 1)).g = s.mem.g from rfl]; exact hcov
      · exact hcov
    · exact hcov
  refine walk_then hpl t2541 hwf ⟨trivial, trivial, trivial, trivial⟩ hpc hm
    ⟨fun st1 ⟨hm1, ⟨hc, _⟩, hpc1⟩ ↦ ?_, fun st1 ⟨hm1, ⟨hcg, hc, _⟩, hpc1⟩ ↦ ?_,
      fun st1 ⟨hm1, ⟨hcg, hc, _⟩, hpc1⟩ ↦ ?_, trivial⟩
  · -- `size = 0`: no `ensure`.
    have hge : ¬ nf < e := by
      have h' : (geC .W32 nfS (.reg .r13)).eval env = true := hc
      rw [hc1] at h'; simpa using h'
    obtain ⟨P1, hk1⟩ := P.quiet hwf hm1 hq0 (fun _ hx ↦ absurd hx List.not_mem_nil)
    exact toPut st1 s hpc1 P1.rebase (by simp only [ensMem, hge, ↓reduceIte]) hk1
  · -- `e - 1` at or past `used`: `Mem::grow(e - 1)`.
    have hlt : nf < e := by
      have h' : (geC .W32 nfS (.reg .r13)).eval env = false := hc
      rw [hc1] at h'; simpa using h'
    have hge : s.mem.used ≤ e - 1 := by
      have h' : (geC .W64 (.bin .sub .W64 (.reg .r13) (.lit 1)) (.load 2 736 8)).eval env = true :=
        hcg
      rw [hc2 (by omega)] at h'; simpa using h'
    obtain ⟨P1, hk1⟩ := P.quiet hwf hm1 hq1 (fun _ hx ↦ absurd hx List.not_mem_nil)
    have hrsi : reg st1.data .rsi = BitVec.ofNat 64 (e - 1) :=
      (hm1.regs _ _ hrsi1).trans (hsub (by omega))
    obtain ⟨hcw, hrdi, hrsiE⟩ := ens_leaf
    refine P1.memCall hpl (kr := [.rbx, .r12, .r13, .r14]) (by decide)
      (fun _ hx ↦ absurd hx List.not_mem_nil) hcw hpc1 (hG s.σ s.hm s.mem s.tb)
      (fun mm hr hpre ↦ ?_) (x' := s.mem.grow (e - 1)) (fun mm mm' hr hq ↦ ?_)
      (fun st hs ↦ .done _ (.inr hs)) fun st2 hpc2 s' P2 hx hk2 _ ↦ ?_
    · have hdi : reg mm .rdi = c.ma := (hr _ _ hrdi).trans FieldLimbs.ptr2_eval
      have hsi : reg mm .rsi = BitVec.ofNat 64 (e - 1) := (hr _ _ hrsiE).trans hrsi
      rw [hdi, hsi, E1.toNat_ofNat_lt (by omega)]
      exact ⟨hpre, by omega, hge⟩
    · have hdi : reg mm .rdi = c.ma := (hr _ _ hrdi).trans FieldLimbs.ptr2_eval
      have hsi : reg mm .rsi = BitVec.ofNat 64 (e - 1) := (hr _ _ hrsiE).trans hrsi
      rw [hdi, hsi, E1.toNat_ofNat_lt (by omega)] at hq
      exact hq
    · obtain ⟨hwf2, hm2⟩ := P2.on.none_match 0
      refine walk_then hpl tEnsR hwf2 ⟨trivial, trivial⟩ hpc2 hm2
        ⟨fun st3 ⟨hm3, _, hpc3⟩ ↦ ?_, trivial⟩
      obtain ⟨P3, hk3⟩ := P2.quiet hwf2 hm3 ensR_leaf (fun _ hx ↦ absurd hx List.not_mem_nil)
      refine toPut st3 s' hpc3 P3 ?_ fun r hr ↦ (hk3 r hr).trans ((hk2 r hr).trans (hk1 r hr))
      rw [hx]
      simp only [ensMem, hlt, ↓reduceIte, Mem.ensure, hge]
  · -- `e - 1` below `used`: nothing.
    have hlt : nf < e := by
      have h' : (geC .W32 nfS (.reg .r13)).eval env = false := hc
      rw [hc1] at h'; simpa using h'
    have hlt2 : ¬ s.mem.used ≤ e - 1 := by
      have h' : (geC .W64 (.bin .sub .W64 (.reg .r13) (.lit 1)) (.load 2 736 8)).eval env = false :=
        hcg
      rw [hc2 (by omega)] at h'; simpa using h'
    obtain ⟨P1, hk1⟩ := P.quiet hwf hm1 hq1 (fun _ hx ↦ absurd hx List.not_mem_nil)
    exact toPut st1 s hpc1 P1.rebase (by simp only [ensMem, hlt, ↓reduceIte, Mem.ensure, hlt2]) hk1

#guard_axioms ens_step

end

end ProverX64V3Clmul.Execute.WalkMem.E2.Alloc

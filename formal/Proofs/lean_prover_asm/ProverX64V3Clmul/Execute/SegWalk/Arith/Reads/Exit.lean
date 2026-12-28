module

public import ProverX64V3Clmul.Execute.SegWalk.Arith.Reads.Leaf
public import ProverX64V3Clmul.Execute.SegWalk.Arith.MidOf

/-!
# `walk::<Segment>`'s `Xor`/`Mul` handler (x86-64), `reads`: the exit to `put` (9167)

At `X` the machine is on its segment as `readsOut`'s (`qX`), a step from the piece's entry: `Mid`
after it (`Mid.of_step`), the frame's words outside the piece's ranges kept (`keep_frame`); the
value's lanes in XMM1 and R14 (`X`'s registers, the ghosts 50 to 52), RSI `ac`, two bumps and
`CountsFit 1` (`readsOut_nbump`, `readsOut_fit`): `PutPre`.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Arith.Reads

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegWalk.FrameAddress (toNat_ofNat_lt)
open ProverAsm.Model.Segments (SegMem)
open ProverAsm.Model.Hints (GPow)

public section

variable [Host] {ρ : RunCfg} {k : Nat} {r : RC}

namespace RC

/-- **A frame word off the piece's ranges is kept** at `X`. -/
theorem keepW_X (P : r.Pre) {g : Nat → BitVec 64} {st : MachineState} (hA : r.At k X r.qX g st)
    {o n v : Nat} (hn : 0 < n) (hon : o + n ≤ 2800)
    (hsep : o + n ≤ 24 ∨ (48 ≤ o ∧ o + n ≤ 64) ∨ (80 ≤ o ∧ o + n ≤ 144) ∨ 176 ≤ o)
    (hw : WordAt r.m.dmem (r.c.R + BitVec.ofNat 64 o) n v) :
    WordAt st.data.dmem (r.c.R + BitVec.ofNat 64 o) n v :=
  hw.of_agree fun i hi ↦ by
    have h := frame_nat P (o := o) (k := n) hn hon (inRange_off0 hi)
    exact keep_frame P (B := X) rfl rfl hA (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega)

/-- **The frame's bytes outside `fw` are kept** at `X`. -/
theorem keep_X (P : r.Pre) {g : Nat → BitVec 64} {st : MachineState} (hA : r.At k X r.qX g st)
    {p : BitVec 64} (hp : InRange (frameReg r.c.R).1 (frameReg r.c.R).2 p) (hfw : ¬ fw r.c p) :
    st.data.dmem.get? p = r.m.dmem.get? p := by
  obtain ⟨h8, e8, hnw⟩ := frame_bounds P
  have hpn := (ProverX64V3Clmul.Runtime.inRange_iff (show (r.c.R - 8#64).toNat + 2808 ≤ 2 ^ 64 by
    rw [e8]; omega)).1 hp
  rw [e8] at hpn
  -- A range `[R + o, R + o + n)` of `fw`.
  have inFw : ∀ o n, (o, n) ∈ [(24, 24), (48, 8), (64, 16), (96, 8), (112, 1), (144, 32),
      (192, errBytes), (472, 8), (528, 4), (rowsOff 0, 64), (2048, 32)] → o < 2800 →
      r.c.R.toNat + o ≤ p.toNat → p.toNat < r.c.R.toNat + o + n → fw r.c p := fun o n hm ho h1 h2 ↦
    .inr ⟨(o, n), hm, inRange_nat (by rw [R_add P ho]; omega) (by rw [R_add P ho]; omega)⟩
  refine keep_frame P (B := X) rfl rfl hA (by omega) (by omega) (fun h ↦ hfw (.inl ?_))
    (fun h ↦ hfw (inFw 24 24 (by decide) (by decide) h.1 h.2))
    (fun h ↦ hfw (inFw 64 16 (by decide) (by decide) h.1 h.2))
    (fun h ↦ hfw (inFw 144 32 (by decide) (by decide) h.1 h.2))
  exact inRange_nat (by rw [e8]; omega) (by rw [e8]; omega)

/-- **The exit to `put`** (9167): `PutPre` at `readsOut`'s machine, the value `arithVal`. -/
theorem from_X (H : r.Hyp ρ k) : r.From ρ k X r.qX := by
  intro g st hA
  have P := H.pre
  have M0 := P.pre.toMid
  obtain ⟨hg, hdf, ⟨hown, σc, hc, tbc, hs, -⟩, hL, h64, h65⟩ := hA.p
  -- The stages as the goal states them: a defeq check through `RC.sOut` would reduce `read`.
  unfold RC.sOut at hs hown
  unfold RC.va RC.vb RC.s2 at hL
  have hrsp : rspOf st.data = r.c.R := cut_rsp (B := X) rfl rfl hA
  have hR := hA.m.regs
  -- The value's lanes.
  have l0 : g 50 = (arithVal r.isXor (r.s.read r.aa).1 ((r.s.read r.aa).2.2.read r.ab).1).c0.lane.toBitVec :=
    congrArg ProverAsm.FieldE.F192.c0 hL
  have l1 : g 51 = (arithVal r.isXor (r.s.read r.aa).1 ((r.s.read r.aa).2.2.read r.ab).1).c1.lane.toBitVec :=
    congrArg ProverAsm.FieldE.F192.c1 hL
  have l2 : g 52 = (arithVal r.isXor (r.s.read r.aa).1 ((r.s.read r.aa).2.2.read r.ab).1).c2.lane.toBitVec :=
    congrArg ProverAsm.FieldE.F192.c2 hL
  have hv := hA.m.vregs .mm1 [.var 50, .var 51] rfl
  have hval : ValRegs st.data
      (arithVal r.isXor (r.s.read r.aa).1 ((r.s.read r.aa).2.2.read r.ab).1) := by
    refine ⟨(hv 0 (by decide)).trans l0, (hv 1 (by decide)).trans l1, fun j hj2 hj8 ↦ ?_,
      (hR .r14 (.var 52) rfl).trans l2⟩
    rw [hv j (by show 64 * j < 512; omega)]
    obtain ⟨i, rfl⟩ : ∃ i, j = i + 2 := ⟨j - 2, by omega⟩
    simp only [vlaneAt, List.getD, List.getElem?_cons_succ, List.getElem?_nil, Option.getD_none]
    rfl
  have hac : r.ac < 2 ^ 64 := lt_trans M0.acLt (by decide)
  have hrsi : (reg st.data .rsi).toNat = r.ac := by
    show (st.data.regs.get64 .rsi).toNat = _
    rw [hR .rsi (.var 58) rfl]
    show (g 58).toNat = _
    rw [hg.ac, toNat_ofNat_lt hac]
  -- The two counts, where the reads spilled them.
  have hword : ∀ (o v x : Nat), ⟨0, o + 8, 8, .var v⟩ ∈ X.words → g v = BitVec.ofNat 64 x →
      x < 2 ^ 32 → WordAt st.data.dmem (r.c.R + BitVec.ofNat 64 o) 8 x := fun o v x hw hv hx ↦ by
    refine ProverAsm.Runtime.wordAt_of_digits (lt_trans hx (by decide)) fun i hi ↦ ?_
    have h := hA.m.known _ (show _ ∈ X.S.known from hw) i hi
    rw [(base_fs (k := k) (B := X) (g := g) (d := st.data) rfl).1.trans hg.base,
      FrameAddress.sub8_add r.c.R (o + 8 + i) (by omega), show o + 8 + i - 8 = o + i by omega,
      BitVec.ofNat_add, ← BitVec.add_assoc,
      show (X.envAt k g st.data).mem0 = st.data.dmem from rfl] at h
    rw [h, Sym.byteOf, show (Sym.var v).eval (X.envAt k g st.data) = g v from rfl, hv,
      toNat_ofNat_lt (lt_trans hx (by decide)), Nat.pow_mul]
  have hka : ProverAsm.Model.Segments.segCnt r.s r.aa < 2 ^ 32 := by
    have := P.pre.fit r.aa
    unfold ProverAsm.Model.Segments.segCnt
    omega
  have hkb : ProverAsm.Model.Segments.segCnt r.s2 r.ab < 2 ^ 32 := by
    have := fit_read (j := 2) P.pre.fit r.aa r.ab
    unfold ProverAsm.Model.Segments.segCnt RC.s2
    omega
  have hcnts : CntsAt r.c (cnts2 r.s r.aa r.ab) st.data := by
    refine ⟨hword 144 64 _ (by simp [X, Reads.mk, eW4, eW3, kaW, kbW]) h64 hka,
      hword 24 65 _ (by simp [X, Reads.mk, eW4, eW3, kaW, kbW]) h65 hkb, hka, hkb⟩
  -- `Mid` after the piece's step.
  have hW : ∀ p, r.W p → scratchRet r.c.m0 (r.c.S + 8) p ∨
      (InRange (frameReg r.c.R).1 (frameReg r.c.R).2 p ∧ ¬ rowsArea r.c.R p) := fun p hp ↦
    hp.imp_left fun h ↦ by
      unfold scratchRet at h ⊢
      rw [P.pre.rsp] at h
      rw [M0.entry.1]
      exact h
  have e0 : r.c.R = r.c.R + BitVec.ofNat 64 0 := (BitVec.add_zero _).symm
  have hsegW : WordAt st.data.dmem r.c.R 8 r.c.sa.toNat := by
    have h := keepW_X P hA (o := 0) (n := 8) (by decide) (by decide) (by decide)
      (by rw [← e0]; exact M0.segW)
    rwa [← e0] at h
  have M1 : Mid r.c r.isXor r.ac (readsOut r.s r.aa r.ab).2.2 st.data :=
    Mid.of_step M0 P.step P.rows P.on P.fr P.lk P.off hs hW (fun p hp ↦ P.W_ro hp) hown
      (readsOut_rows r.s r.aa r.ab) hrsp hdf ((hR .r15 _ rfl).trans (hA.fixed.regs .r15))
      (fun p hp hfw ↦ keep_X P hA hp hfw)
      (keepW_X P hA (o := 96) (by decide) (by decide) (by decide) M0.acW)
      (keepW_X P hA (o := 48) (by decide) (by decide) (by decide) M0.acW48)
      (keepW_X P hA (o := 112) (by decide) (by decide) (by decide) M0.tag)
      hsegW
      (keepW_X P hA (o := 176) (by decide) (by decide) (by decide) M0.pendW)
      (keepW_X P hA (o := 488) (by decide) (by decide) (by decide) M0.fixW)
  refine .done _ ?_
  show (st.pc = _ ∧ PutPre r.c r.isXor r.ac (cnts2 r.s r.aa r.ab)
    (readsOut r.s r.aa r.ab).2.2
    (arithVal r.isXor (readsOut r.s r.aa r.ab).1 (readsOut r.s r.aa r.ab).2.1) st.data) ∨ _
  rw [readsOut_fst, readsOut_snd_fst]
  exact .inl ⟨hA.pc, { M1 with
    val := hval
    rsi := hrsi
    cnts := hcnts
    nbump := readsOut_nbump P.pre.nbump r.aa r.ab
    fit := readsOut_fit P.pre.fit r.aa r.ab }⟩

end RC

end

end ProverX64V3Clmul.Execute.SegWalk.Arith.Reads

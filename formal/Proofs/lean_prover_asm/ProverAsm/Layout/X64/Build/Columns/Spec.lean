module

public import ProverAsm.Layout.X64.Build.Columns.Loop
public import ProverAsm.Model.Witness.Columns.Facts
import ProverAsm.Heavy

/-!
# `Witness::columns` inlined into `cpu::prove_execution` meets its contract

**`columns_run`**: with `prove_execution`'s code placed at `k`, from the return of the result's allocation (4599) with a
block, the run reaches 4831. The result holds one slice for each of the 210 columns (`colOf`): `KECCAK`'s output and
input words are in the buffers of their own `Vec`s, each other column is in the stack. The code writes only the result
and 8 bytes of the frame. It calls nothing and does not stop.
-/

namespace ProverAsm.Layout.X64.Columns

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime (WordAt)
open ProverAsm.Statement.Commit.X64 (frameAt)
open ProverX64V3Clmul.Prove.CpuProveExecution (code)

@[expose] public section

/-- **Column `i`'s slice in the result**: `o1` and `o2` are the slices of `KECCAK`'s output and input words. -/
def colOf (a : LoopArgs) (o1 o2 : Nat → BitVec 64 × Nat) (i : Nat) : BitVec 64 × Nat :=
  if 116 ≤ i ∧ i < 152 then o1 (i - 116) else if 152 ≤ i ∧ i < 179 then o2 (i - 152) else sliceOf a i

/-- **The virtual columns that `colOf` gives are the specification's**, and the counts of the two copies are those of
`KECCAK`'s output and input words. -/
theorem virtual_counts : LeanVM.Protocol.Verifier.keccakOutputWords = 36 ∧
    LeanVM.Protocol.Verifier.keccakInputWords = 27 ∧
    ∀ c, c ∈ LeanVM.Protocol.Verifier.keccakVirtualColumns ↔ (116 ≤ c ∧ c < 152) ∨ (152 ≤ c ∧ c < 179) :=
  ⟨by decide, by decide, fun c => by
    rw [ProverAsm.Model.Witness.Columns.mem_keccakVirtualColumns]
    omega⟩

/-- The headers at `V` of `n` `Vec`s hold the slices `o`: the address at `8`, the length at `16`. -/
def HeadersAt (d : DataMem) (V : BitVec 64) (n : Nat) (o : Nat → BitVec 64 × Nat) : Prop :=
  ∀ j < n, WordAt d (V + BitVec.ofNat 64 (24 * j + 8)) 8 (o j).1.toNat ∧
    WordAt d (V + BitVec.ofNat 64 (24 * j + 16)) 8 (o j).2

/-- **The state at 4599**: the result's block at `B` in RAX, the placements at `P` in R14, the index of `q_keccak` in
R15, the logarithm of a slot in R12, and the words of the frame that the code reads. -/
structure ColsPre (a : LoopArgs) (P V1 V2 B x : BitVec 64) (o1 o2 : Nat → BitVec 64 × Nat) (m : MachineData) :
    Prop where
  loop : LoopMem a P B m
  out : CopyMem V1 B 36 m
  inp : CopyMem V2 B 27 m
  outAt : HeadersAt m.dmem V1 36 o1
  inpAt : HeadersAt m.dmem V2 27 o2
  rax : reg m .rax = B
  r12 : reg m .r12 = BitVec.ofNat 64 a.tau
  r14 : reg m .r14 = P
  r15 : reg m .r15 = BitVec.ofNat 64 a.ix
  some : B ≠ 0
  qPtr : WordAt m.dmem (frameAt m 1832) 8 a.q.toNat
  qLen : WordAt m.dmem (frameAt m 1840) 8 a.len
  keep : WordAt m.dmem (frameAt m 224) 8 x.toNat
  outPtr : WordAt m.dmem (frameAt m 1856) 8 V1.toNat
  outLen : WordAt m.dmem (frameAt m 1864) 8 36
  inPtr : WordAt m.dmem (frameAt m 1880) 8 V2.toNat
  inLen : WordAt m.dmem (frameAt m 1888) 8 27

/-- **The state at 4831.** -/
structure ColsEnd (a : LoopArgs) (B x : BitVec 64) (o1 o2 : Nat → BitVec 64 × Nat) (m d : MachineData) : Prop where
  df : d.df = m.df
  rsp : rspOf d = rspOf m
  r12 : reg d .r12 = B
  r14 : reg d .r14 = x
  r15 : reg d .r15 = frameAt m 1264
  kept : Kept m.dmem d.dmem
  same : SameOutside m.dmem d.dmem fun q => InRange (frameAt m 120) 8 q ∨ InRange B 3360 q
  cols : ∀ i < 210, WordAt d.dmem (B + BitVec.ofNat 64 (16 * i)) 8 (colOf a o1 o2 i).1.toNat ∧
    WordAt d.dmem (B + BitVec.ofNat 64 (16 * i + 8)) 8 (colOf a o1 o2 i).2

/-! ## Words -/

/-- The bytes of the result, by address. -/
def InB (B q : BitVec 64) : Prop := B.toNat ≤ q.toNat ∧ q.toNat < B.toNat + 3360

/-- A word in the same bytes at another address. -/
theorem word_move {d d' : DataMem} {A A' : BitVec 64} {v : Nat}
    (h : ∀ t < 8, d'.get? (A' + BitVec.ofNat 64 t) = d.get? (A + BitVec.ofNat 64 t)) (hw : WordAt d A 8 v) :
    WordAt d' A' 8 v := by
  refine ⟨fun t ht => by rw [h t ht]; exact hw.1 t ht, ?_⟩
  rw [← hw.2]
  unfold ProverAsm.Runtime.wordOf
  refine congrArg List.sum (List.map_congr_left fun t ht => ?_)
  rw [h t (List.mem_range.mp ht)]

/-- A word off the result, after a change of the result only. -/
theorem word_apart {d d' : DataMem} {A B : BitVec 64} {N o v : Nat} (hs : SameOutside d d' (InB B)) (hn : NoWrap A N)
    (ha : Apart B 3360 A N) (ho : o + 8 ≤ N) (hw : WordAt d (A + BitVec.ofNat 64 o) 8 v) :
    WordAt d' (A + BitVec.ofNat 64 o) 8 v := word_move (fun t ht => hs _ fun hq => by
  unfold InB at hq
  unfold Apart at ha
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, addr_toNat hn (by omega)] at hq
  omega) hw

section
variable {a : LoopArgs} {P V V1 V2 B x : BitVec 64} {m d d' : MachineData} {n lo : Nat} {o1 o2 : Nat → BitVec 64 × Nat}

theorem CopyMem.mono (h : CopyMem V B n d) (hr : rspOf d' = rspOf d) (hk : Kept d.dmem d'.dmem) : CopyMem V B n d' :=
  ⟨by rw [hr]; exact h.frameNoWrap, fun i hi => hk _ (by rw [hr]; exact h.frame i hi), h.srcNoWrap,
    fun i hi => hk _ (h.src i hi), h.outNoWrap, fun i hi => hk _ (h.out i hi), by rw [hr]; exact h.srcFrame,
    by rw [hr]; exact h.outFrame, h.outSrc⟩

theorem Copied.inB (h : Copied V B lo n x d d') (hl : lo + 16 * n ≤ 3360) : SameOutside d.dmem d'.dmem (InB B) :=
  h.same.mono fun q hq => ⟨by omega, by omega⟩

/-- A copied word. -/
theorem Copied.word (h : Copied V B lo n x d d') {j e v : Nat} (hj : j < n) (he : e + 8 ≤ 16) (h8 : e % 8 = 0)
    (hw : WordAt d.dmem (V + BitVec.ofNat 64 (24 * j + 8 + e)) 8 v) :
    WordAt d'.dmem (B + BitVec.ofNat 64 (lo + 16 * j + e)) 8 v := word_move (fun t ht => by
  have := h.bytes (16 * j + e + t) (by omega)
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, BitVec.add_assoc, ← BitVec.ofNat_add,
    show lo + 16 * j + e + t = lo + (16 * j + e + t) by omega, this,
    show 24 * ((16 * j + e + t) / 16) + 8 + (16 * j + e + t) % 16 = 24 * j + 8 + e + t by omega]) hw

/-- A word of the result that a copy does not write. -/
theorem Copied.off (h : Copied V B lo n x d d') (hB : NoWrap B 3360) {o v : Nat} (ho : o + 8 ≤ 3360)
    (hoff : o + 8 ≤ lo ∨ lo + 16 * n ≤ o) (hw : WordAt d.dmem (B + BitVec.ofNat 64 o) 8 v) :
    WordAt d'.dmem (B + BitVec.ofNat 64 o) 8 v := word_move (fun t ht => h.same _ fun hq => by
  dsimp only at hq
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, addr_toNat hB (by omega)] at hq
  omega) hw

end

section
variable [Host] {k : Nat} {a : LoopArgs} {P V1 V2 B x : BitVec 64} {m : MachineData} {o1 o2 : Nat → BitVec 64 × Nat}

omit [Host] in
/-- The slot at `120(%rsp)`, by address. -/
theorem slot_iff (hnw : NoWrap (rspOf m) 2888) (q : BitVec 64) :
    InRange (frameAt m 120) 8 q ↔ (rspOf m).toNat + 120 ≤ q.toNat ∧ q.toNat < (rspOf m).toNat + 128 := by
  have h1 : (frameAt m 120).toNat = (rspOf m).toNat + 120 := addr_toNat hnw (by decide)
  unfold NoWrap at hnw
  rw [NativeRustcX64.Sym.inRange_iff (by omega), h1]

omit [Host] in
theorem and63 : ∀ t < 64, BinOp.apply .and .W32 (BitVec.ofNat 64 t) (BitVec.ofNat 64 63) = BitVec.ofNat 64 t := by
  decide +kernel

/-- **From 4599 to the loop.** -/
theorem start_run (hp : Placed code k) (h : ColsPre a P V1 V2 B x o1 o2 m) :
    Eventually (step1 Host.exe) (fun st => st.pc = Host.addrOf (k + 4625) ∧ Kept m.dmem st.data.dmem ∧
      SameOutside m.dmem st.data.dmem (InRange (frameAt m 120) 8) ∧ WordAt st.data.dmem (frameAt m 120) 8 B.toNat ∧
      st.data.df = m.df ∧ rspOf st.data = rspOf m ∧ LoopAt a P B st.data 0 st.data) ⟨m, Host.addrOf (k + 4599)⟩ := by
  have hr : cS.rs = [(18, 2888), (19, 24 * 210), (20, 3360)] := rfl
  have hwf := copy_wf (k := k) (x := a.q) (y := BitVec.ofNat 64 a.len) (z := 0) h.loop.mem hr rfl
  obtain ⟨e1, e2, e0⟩ := base_word (k := k) (V := P) (B := B) (x := a.q) (y := BitVec.ofNat 64 a.len) (z := 0) (d := m)
    hr
  have hof : ∀ y : BitVec 64, BitVec.ofNat 64 y.toNat = y := fun y => by simp
  have hM : Match (cS.envAt k (gC m P B a.q (BitVec.ofNat 64 a.len) 0) m) cS.S m := by
    refine Cut2.match_of (fun q hq => ?_) (fun q hq => ?_) (fun _ hq => (by cases hq)) (fun _ hq => (by cases hq))
      (fun _ hq => (by cases hq)) (fun _ hq => (by cases hq))
    · simp only [cS, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      · exact e0.symm
      · exact h.rax.trans ((hof B).symm.trans e2.symm)
      · exact h.r14.trans ((hof P).symm.trans e1.symm)
      · exact (gC_reg (V := P) (B := B) (x := a.q) (y := BitVec.ofNat 64 a.len) (z := 0) .r12).symm
      · exact (gC_reg (V := P) (B := B) (x := a.q) (y := BitVec.ofNat 64 a.len) (z := 0) .r15).symm
    · simp only [cS, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      · exact frame_word hr h.qPtr (hof a.q).symm
      · exact frame_word hr h.qLen rfl
  refine walk_then hp wS hwf ⟨trivial, trivial, trivial⟩ rfl hM
    ⟨fun st ⟨_, hc, _⟩ => ?_, fun st ⟨hm, _, hpc⟩ => .done _ ?_, trivial⟩
  · have hc1 : CmpOp.apply .eq .W64 (BinOp.apply .and .W64 ((Sym.ptr 2 0).eval _) ((Sym.ptr 2 0).eval _))
        (BitVec.ofNat 64 0) = true := hc.1
    rw [e2, hof] at hc1
    refine absurd ?_ h.some
    simpa [CmpOp.apply, BinOp.apply] using hc1
  have hS := wS_start
  simp only [startOk, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, beq_iff_eq] at hS
  obtain ⟨⟨s0, s8, s9, s10, s11, s12, s14, s15, sbx, sbp⟩, hmem⟩ := hS
  have b0 : (cS.envAt k (gC m P B a.q (BitVec.ofNat 64 a.len) 0) m).base 0 = rspOf m := rfl
  have h12 : (Sym.bin .and .W32 (.var 12) (.lit 63)).eval (cS.envAt k (gC m P B a.q (BitVec.ofNat 64 a.len) 0) m) =
      BitVec.ofNat 64 a.tau := by
    show BinOp.apply .and .W32 (gC m P B a.q (BitVec.ofNat 64 a.len) 0 Reg64.r12.idx) (BitVec.ofNat 64 63) = _
    rw [gC_reg, h.r12, and63 _ h.loop.tau]
  have h15 : gC m P B a.q (BitVec.ofNat 64 a.len) 0 Reg64.r15.idx = BitVec.ofNat 64 a.ix := (gC_reg .r15).trans h.r15
  have hnw := h.loop.mem.frameNoWrap
  have hslot := slot_iff hnw
  have hrsp : rspOf st.data = rspOf m := (hm.regs _ _ s0).trans (BitVec.add_zero _)
  refine ⟨hpc, hm.kept_ro hwf, ?_, ?_, hm.df, hrsp, rfl, rfl, hm.regs _ _ s8, hm.regs _ _ s9,
    (hm.regs _ _ s10).trans ?_, hm.regs _ _ s11, (hm.regs _ _ s12).trans h12, (hm.regs _ _ s14).trans ?_,
    (hm.regs _ _ s15).trans h15, (hm.regs _ _ sbx).trans ?_, hm.regs _ _ sbp, Kept.refl _,
    SameOutside.refl _ _, fun _ hj => absurd hj (Nat.not_lt_zero _)⟩
  · refine (hm.sameOutside_within hwf (lim := [(0, 120, 128)]) (by rw [writesWithin, hmem]; rfl)).mono fun q hq => ?_
    obtain ⟨p, hp, b, sz, hb, h8, h9⟩ := hq
    obtain rfl := List.mem_singleton.mp hp
    have hb : some (rspOf m, 2888) = some (b, sz) := hb
    cases hb
    exact (hslot q).mpr ⟨h8, h9⟩
  · refine ProverAsm.Runtime.wordAt_of_digits (BitVec.isLt _) fun t ht => ?_
    have hx := hm.mem 0 (rspOf m) 2888 rfl (120 + t) (by omega)
    rw [show frameAt m 120 + BitVec.ofNat 64 t = rspOf m + BitVec.ofNat 64 (120 + t) by
      rw [BitVec.ofNat_add, ← BitVec.add_assoc]; rfl, hx, hmem]
    unfold memByte
    rw [show findWrite 0 (120 + t) [⟨0, 120, 8, .ptr 2 0⟩] = some (.ptr 2 0, t) by
      simp [findWrite, show 120 + t < 128 by omega]]
    show some (byteOf ((Sym.ptr 2 0).eval _) t) = _
    rw [e2, hof, byteOf, Nat.pow_mul]
  · show B + BitVec.ofNat 64 8 = _
    simp
  · show P + BitVec.ofNat 64 16 = _
    simp
  · show BinOp.apply .shl .W64 (BitVec.ofNat 64 1) ((Sym.bin .and .W32 (.var 12) (.lit 63)).eval _) = _
    rw [h12, shl_ofNat h.loop.tau, Nat.one_mul]

/-- **`Witness::columns`' code meets its contract**, from the allocation's return to 4831. -/
theorem columns_run (hp : Placed code k) (h : ColsPre a P V1 V2 B x o1 o2 m) :
    Eventually (step1 Host.exe) (fun st => st.pc = Host.addrOf (k + 4831) ∧ ColsEnd a B x o1 o2 m st.data)
      ⟨m, Host.addrOf (k + 4599)⟩ := by
  have hB := h.out.outNoWrap
  have hnw := h.out.frameNoWrap
  have hbf := h.out.outFrame
  have hslot := slot_iff hnw
  refine (start_run hp h).bind fun ⟨d1, pc1⟩ ⟨hpc1, hk1, hs1, hw120, hdf1, hr1, hL⟩ => ?_
  subst hpc1
  -- a word off the slot at 120, in the frame or in a region off the frame
  have off1 : ∀ {A : BitVec 64} {N o v : Nat}, NoWrap A N → Apart A N (rspOf m) 2888 → o + 8 ≤ N →
      WordAt m.dmem (A + BitVec.ofNat 64 o) 8 v → WordAt d1.dmem (A + BitVec.ofNat 64 o) 8 v := fun hn ha ho hw =>
    word_move (fun t ht => hs1 _ fun hq => by
      rw [hslot, BitVec.add_assoc, ← BitVec.ofNat_add, addr_toNat hn (by omega)] at hq
      unfold Apart at ha
      omega) hw
  have frm1 : ∀ {o v : Nat}, 128 ≤ o → o + 8 ≤ 2888 → WordAt m.dmem (frameAt m o) 8 v →
      WordAt d1.dmem (frameAt d1 o) 8 v := fun h1 ho hw => by
    rw [show frameAt d1 _ = frameAt m _ by unfold frameAt; rw [hr1]]
    refine word_move (fun t ht => hs1 _ fun hq => ?_) hw
    rw [hslot, show frameAt m _ = rspOf m + BitVec.ofNat 64 _ from rfl, BitVec.add_assoc, ← BitVec.ofNat_add,
      addr_toNat hnw (by omega)] at hq
    omega
  have hLM : LoopMem a P B d1 := by
    obtain ⟨q1, q2, q3, q4, q5, q6, q7⟩ := h.loop
    refine ⟨q1.mono hr1 hk1, frm1 (by decide) (by decide) q2,
      fun i hi => off1 q1.srcNoWrap q1.srcFrame (by omega) (q3 i hi), fun i hi v y hv => ?_, q5, q6, q7⟩
    obtain ⟨w1, w2, w3⟩ := q4 i hi v y hv
    exact ⟨off1 q1.srcNoWrap q1.srcFrame (by omega) w1, off1 q1.srcNoWrap q1.srcFrame (by omega) w2, w3⟩
  refine (loop_run hp hLM hL).bind fun ⟨d2, pc2⟩ ⟨hpc2, hL2⟩ => ?_
  subst hpc2
  have hr2 : rspOf d2 = rspOf m := hL2.rsp.trans hr1
  have hk2 : Kept m.dmem d2.dmem := fun q hq => hL2.kept q (hk1 q hq)
  have hin2 : SameOutside d1.dmem d2.dmem (InB B) := hL2.same.mono fun q hq => ⟨hq.1, by omega⟩
  -- a frame word through a change of the result only
  have frm : ∀ {e e' : MachineData} {o v : Nat}, rspOf e = rspOf m → rspOf e' = rspOf m →
      SameOutside e.dmem e'.dmem (InB B) → o + 8 ≤ 2888 → WordAt e.dmem (frameAt e o) 8 v →
      WordAt e'.dmem (frameAt e' o) 8 v := fun he he' hs ho hw => by
    rw [show frameAt _ _ = rspOf m + BitVec.ofNat 64 _ by unfold frameAt; rw [he']]
    exact word_apart hs hnw hbf ho (by rw [← he]; exact hw)
  have f2 : ∀ {o v : Nat}, 128 ≤ o → o + 8 ≤ 2888 → WordAt m.dmem (frameAt m o) 8 v →
      WordAt d2.dmem (frameAt d2 o) 8 v := fun h1 ho hw => frm hr1 hr2 hin2 ho (frm1 h1 ho hw)
  have hW : CopyWords V1 V2 B x d2 := ⟨frm hr1 hr2 hin2 (by decide) (by
      rw [show frameAt d1 120 = frameAt m 120 by unfold frameAt; rw [hr1]]; exact hw120),
    f2 (by decide) (by decide) h.loop.count, f2 (by decide) (by decide) h.keep, f2 (by decide) (by decide) h.outPtr,
    f2 (by decide) (by decide) h.outLen, f2 (by decide) (by decide) h.inPtr, f2 (by decide) (by decide) h.inLen⟩
  refine (copyO_run hp (h.out.mono hr2 hk2) hW).bind fun ⟨d3, pc3⟩ ⟨hpc3, hC⟩ => ?_
  subst hpc3
  have hr3 : rspOf d3 = rspOf m := hC.rsp.trans hr2
  have hk3 : Kept m.dmem d3.dmem := fun q hq => hC.kept q (hk2 q hq)
  have hin3 := hC.inB (by decide)
  refine (copyI_run hp (h.inp.mono hr3 hk3) hC.r12 hC.r14 (hC.r15.trans (by unfold frameAt; rw [hC.rsp])) hC.rbx
    (frm hr2 hr3 hin3 (by decide) hW.count) (frm hr2 hr3 hin3 (by decide) hW.inPtr)
    (frm hr2 hr3 hin3 (by decide) hW.inLen)).mono fun ⟨d4, pc4⟩ ⟨hpc4, hD⟩ => ⟨hpc4, ?_⟩
  have hin4 := hD.inB (by decide)
  have hr4 : rspOf d4 = rspOf m := hD.rsp.trans hr3
  refine ⟨((hD.df.trans hC.df).trans hL2.df).trans hdf1, hr4, hD.r12, hD.r14,
    hD.r15.trans (by unfold frameAt; rw [hr3]), fun q hq => hD.kept q (hk3 q hq), fun q hq => ?_, fun i hi => ?_⟩
  · have hb : ¬ InB B q := fun hb => hq (.inr (by
      unfold NoWrap at hB
      unfold InB at hb
      rw [NativeRustcX64.Sym.inRange_iff (by omega)]
      exact hb))
    exact (((hin4 q hb).trans (hin3 q hb)).trans (hin2 q hb)).trans (hs1 q fun hx => hq (.inl hx))
  · unfold colOf
    by_cases h1 : 116 ≤ i ∧ i < 152
    · rw [ite_eq_left h1]
      obtain ⟨w1, w2⟩ := h.outAt (i - 116) (by omega)
      have go : ∀ (e v : Nat), e + 8 ≤ 16 → e % 8 = 0 →
          WordAt m.dmem (V1 + BitVec.ofNat 64 (24 * (i - 116) + 8 + e)) 8 v →
          WordAt d4.dmem (B + BitVec.ofNat 64 (16 * i + e)) 8 v := fun e v he h8 hw => by
        have := hC.word (j := i - 116) (e := e) (by omega) he h8
          (word_apart (o := 24 * (i - 116) + 8 + e) hin2 h.out.srcNoWrap h.out.outSrc (by omega)
            (off1 h.out.srcNoWrap h.out.srcFrame (by omega) hw))
        rw [show 1856 + 16 * (i - 116) + e = 16 * i + e by omega] at this
        exact hD.off hB (by omega) (by omega) this
      exact ⟨go 0 _ (by decide) rfl w1, go 8 _ (by decide) rfl w2⟩
    rw [ite_eq_right_of_eq_false _ _ (eq_false h1)]
    by_cases h2 : 152 ≤ i ∧ i < 179
    · rw [ite_eq_left h2]
      obtain ⟨w1, w2⟩ := h.inpAt (i - 152) (by omega)
      have go : ∀ (e v : Nat), e + 8 ≤ 16 → e % 8 = 0 →
          WordAt m.dmem (V2 + BitVec.ofNat 64 (24 * (i - 152) + 8 + e)) 8 v →
          WordAt d4.dmem (B + BitVec.ofNat 64 (16 * i + e)) 8 v := fun e v he h8 hw => by
        have := hD.word (j := i - 152) (e := e) (by omega) he h8
          (word_apart (o := 24 * (i - 152) + 8 + e) hin3 h.inp.srcNoWrap h.inp.outSrc (by omega)
          (word_apart (o := 24 * (i - 152) + 8 + e) hin2 h.inp.srcNoWrap h.inp.outSrc (by omega)
            (off1 h.inp.srcNoWrap h.inp.srcFrame (by omega) hw)))
        rwa [show 2432 + 16 * (i - 152) + e = 16 * i + e by omega] at this
      exact ⟨go 0 _ (by decide) rfl w1, go 8 _ (by decide) rfl w2⟩
    rw [ite_eq_right_of_eq_false _ _ (eq_false h2)]
    obtain ⟨w1, w2⟩ := hL2.done i hi
    exact ⟨hD.off hB (by omega) (by omega) (hC.off hB (by omega) (by omega) w1),
      hD.off hB (by omega) (by omega) (hC.off hB (by omega) (by omega) w2)⟩

end

end

#guard_axioms columns_run

end ProverAsm.Layout.X64.Columns

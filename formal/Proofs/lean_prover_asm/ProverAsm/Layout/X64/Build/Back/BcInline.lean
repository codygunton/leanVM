module

public import ProverAsm.Layout.X64.Build.Fences
public import ProverAsm.Layout.X64.Build.Back.BcLoop
public import ProverAsm.Layout.X64.Build.Jobs.Counters.Common

/-!
# The bytecode counters (D5) (x86-64): the inline loop's steps

- `head_step` (2693 to 2743), `slot0_step` (to 2745), `slot_step` (to 2756), `next5_step`.
- `loop5_run`: the inline loop writes all slots.
-/

namespace ProverAsm.Layout.X64.Build.Back

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Layout
open ProverAsm.Statement.Build.X64
open ProverAsm.Model.Witness.Columns LeanVM.Protocol.Verifier LeanVM.Parameters
open ProverAsm.Layout.X64.Build.T ProverAsm.Layout.X64.Build.S3 ProverAsm.Layout.X64.Build.Jobs
    ProverAsm.Layout.X64.Build.Disp
open ProverX64V3Clmul.Prove.CpuProveExecution (code)

set_option Elab.async false

section
variable [Host] (rt : Runtime) (S : Nat) (σ0 : RtState) (T : Nat) (pool wp cell : BitVec 64) (sc : Scratches)
    (a : BuildArgs) (cd : Nat)
  (tb : BitVec 64) (m0 : MachineData) (g0 : Nat → BitVec 64) (dS : MachineData) (wins : Array Win) (b : Bufs) (l : Nat →
      BitVec 64 × Nat)
  (σ : RtState) (ba : BufAddrs) (w t j : Nat)

@[expose] public section

/-- **At slot `j` of task `t`** (2745). -/
def Slot5 (st : MachineState) : Prop :=
  ∃ g, AtT cd m0 c2745 (I5 rt S σ0 T pool wp cell sc a tb m0 g0 dS wins b l σ ba (w * t + j)) g st ∧ S5 a wins ba w t g
      ∧ j < cLen
    (lenOf wins 4) w t ∧
    g 285 = BitVec.ofNat 64 (w * t + j) ∧ g 286 = BitVec.ofNat 64 (8 * j) ∧
    g 289 = g0 22 + BitVec.ofNat 64 (8 * a.bytecodeCount.getD (w * t + j) 0) ∧ g 290 = colOf ba wins 4 + BitVec.ofNat 64
        (8 * (w * t + j))

/-- **Slot `j` of task `t` is written** (2756). -/
def Wrote5 (st : MachineState) : Prop :=
  ∃ g, AtT cd m0 c2756 (I5 rt S σ0 T pool wp cell sc a tb m0 g0 dS wins b l σ ba (w * t + j + 1)) g st ∧
      S5 a wins ba w t g ∧ j < cLen
    (lenOf wins 4) w t ∧
    g 285 = BitVec.ofNat 64 (w * t + j) ∧ g 286 = BitVec.ofNat 64 (8 * j)

/-- **Before task `t`'s first slot** (2743). -/
def Mid5 (st : MachineState) : Prop :=
  ∃ g, AtT cd m0 c2743 (I5 rt S σ0 T pool wp cell sc a tb m0 g0 dS wins b l σ ba (w * t)) g st ∧ S5 a wins ba w t g ∧
      g 285 = BitVec.ofNat 64 (w * t)

end

end

public section

theorem cLen_le {n w t j : Nat} (ht : w * t < n) (hj : j < cLen n w t) : w * t + j < n := by unfold cLen at hj; omega

theorem cLen_pos {n w t : Nat} (ht : w * t < n) (hw : 0 < w) : 0 < cLen n w t := by unfold cLen; omega

/-- After a task's last slot. -/
theorem cLen_end {n w t j : Nat} (hj : j + 1 = cLen n w t) : (n ≤ w * (t + 1) → w * t < n → w * t + j + 1 = n) ∧
    (w * (t + 1) < n → w * t + j + 1 = w * (t + 1)) := by
  unfold cLen at hj
  rw [Nat.mul_succ]
  exact ⟨fun h1 h2 ↦ by omega, fun h ↦ by omega⟩

/-- A digit of a word is the byte that a walk writes. -/
theorem digit_byte (v : BitVec 64) (i : Nat) : UInt8.ofNat (v.toNat / 256 ^ i) = Sym.byteOf v i := by
  unfold Sym.byteOf
  rw [Nat.pow_mul]

/-- The slots from the chunk's first on. -/
theorem rest_eval [Kraken.Labels] {E : Env} {n w t : Nat} (h1 : E.vars 275 = BitVec.ofNat 64 n)
    (h2 : E.vars 276 = BitVec.ofNat 64 w)
    (h3 : E.vars 281 = -BitVec.ofNat 64 t) (hn : n < 2 ^ 64) (ht : w * t < n) : restS.eval E = BitVec.ofNat 64
    (n - w * t) := by
  show BinOp.apply .add .W64 (BinOp.apply .mul .W64 (E.vars 276) (E.vars 281)) (E.vars 275) = _
  rw [h1, h2, h3]
  simp only [BinOp.apply, low_W64, ext_W64]
  rw [BitVec.mul_neg, ← BitVec.ofNat_mul, BitVec.add_comm, ← BitVec.sub_eq_add_neg]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub, mod64 hn, mod64 (show w * t < 2 ^ 64 by omega), mod64 (show n - w * t < 2 ^ 64 by omega)]
  omega

/-- The bytes of a task's chunk. -/
theorem bytes_eval [Kraken.Labels] {E : Env} {n w t : Nat} (h2 : E.vars 276 = BitVec.ofNat 64 w)
    (hr : restS.eval E = BitVec.ofNat 64 (n - w * t))
    (hw : w < 2 ^ 64) (hn : n - w * t < 2 ^ 64) :
    (Sym.bin .shl .W64 (.ite (.cmp .ult .W64 (.var 276) restS) (.var 276) restS) (.lit 3)).eval E = BitVec.ofNat 64
    (8 * cLen n w t) := by
  show BinOp.apply .shl .W64 (if (SBool.cmp .ult .W64 (.var 276) restS).eval E = true then E.vars 276 else restS.eval E)
      (BitVec.ofNat 64 3) = _
  rw [ult_eval (E := E) (x := .var 276) (y := restS) h2 hr hw hn, hr, h2, ← apply_ite (BitVec.ofNat 64),
      Counters.shl3_apply]
  unfold cLen
  congr 2
  by_cases hx : w < n - w * t
  · rw [decide_eq_true hx, ite_eq_left rfl, Nat.min_eq_left (Nat.le_of_lt hx)]
  · rw [decide_eq_false hx, ite_eq_right Bool.false_ne_true, Nat.min_eq_right (Nat.le_of_not_lt hx)]

section
variable [Host] {Q : BitVec 64 × BitVec 64} {rt₀ rt : Runtime} {S : Nat} {σ0 : RtState} {T : Nat} {pool wp cell tb
    : BitVec
    64} {sc : Scratches}
    {a : BuildArgs} {cd κ : Nat}
  {m0 dS : MachineData} {g0 g g' : Nat → BitVec 64} {wins : Array Win} {b : Bufs} {l : Nat → BitVec 64 × Nat}
      {σ : RtState} {ba : BufAddrs}
    {w t i j : Nat}
  {st : MachineState}

/-- The ghosts of a slot's three regions. -/
theorem set3 {A : Cut2} {m : Nat} {g : Nat → BitVec 64} (hA : AtT cd m0 A (I5 rt S σ0 T pool wp cell sc a tb m0 g0 dS
    wins b l σ ba m) g st)
    (h1 : ∀ p ∈ A.rs, p.1 ≠ 288 ∧ p.1 ≠ 289 ∧ p.1 ≠ 290)
    (h2 : stFree (some 288) A.S = true ∧ stFree (some 289) A.S = true ∧ stFree (some 290) A.S = true)
    (x y z : BitVec 64) :
    ∃ g1, AtT cd m0 A (I5 rt S σ0 T pool wp cell sc a tb m0 g0 dS wins b l σ ba m) g1 st ∧ g1 288 = x ∧ g1 289 = y ∧
        g1 290 = z ∧
      ∀ j, j ≠ 288 → j ≠ 289 → j ≠ 290 → g1 j = g j := by
  have I := hA.p
  refine ⟨setG (setG (setG g 288 x) 289 y) 290 z, At2.update (At2.update (At2.update hA (by decide) (fun p hp ↦
      (h1 p hp).1) h2.1 (fun _ ↦ Iff.rfl)
    (I.ghost fun j hj ↦ setG_ne (by omega))) (by decide) (fun p hp ↦ (h1 p hp).2.1) h2.2.1 (fun _ ↦ Iff.rfl)
    (I.ghost fun j hj ↦ by rw [setG_ne (by omega), setG_ne (by omega)])) (by decide) (fun p hp ↦ (h1 p hp).2.2) h2.2.2
    (fun _ ↦ Iff.rfl)
    (I.ghost fun j hj ↦ by rw [setG_ne (by omega), setG_ne (by omega), setG_ne (by omega)]), ?_, ?_, setG_eq,
    fun j h1 h2 h3 ↦ ?_⟩
  · rw [setG_ne (by decide), setG_ne (by decide), setG_eq]
  · rw [setG_ne (by decide), setG_eq]
  · rw [setG_ne h3, setG_ne h2, setG_ne h1]

omit [Host] in
/-- A ghost that an edge leaves. -/
theorem gOf_same [Kraken.Labels] {σ : List (Nat × Sym)} {j : Nat} {E : Env} (h : sameG σ j = true) :
    gOf σ E j = E.vars j := by
  unfold sameG at h
  rcases Bool.or_eq_true_iff.1 h with h | h
  · exact gOf_none (beq_iff_eq.1 h)
  · exact gOf_some h

/-- `bytecode_count`'s length, as the inline loop reads it. -/
theorem count_eval (h : BuildPreAt .none rt₀ S σ0 T pool wp cell tb sc proveBuildLoc a m0) (hS8 : 8 ≤ S)
    (C : C5 Q rt S σ0 T pool wp cell sc a cd tb m0 κ g0 dS wins b l σ ba) {m : Nat}
    (hA : AtT cd m0 c2693 (I5 rt S σ0 T pool wp cell sc a tb m0 g0 dS wins b l σ ba m) g st) :
    (Sym.load 1 264 8).eval (c2693.envAt cd g st.data) = BitVec.ofNat 64 a.bytecodeCount.size := by
  refine ProverX64V3Clmul.Mle.EqEval.load_of_wordAt' ?_
  obtain ⟨p, -, ⟨cap, -, -, b2, -⟩, -⟩ := bc_words h hS8 C.past.sub hA.p.past
  have e2 := ProverAsm.Bus.X64.wordAt_of_usizeAt b2
  rw [off_off, off_off, off] at e2
  show WordAt st.data.dmem (g 18 + BitVec.ofNat 64 264) 8 _
  rw [(hA.p.base C).base.2.1]
  exact e2

/-- **A task's chunk** (2693 to 2743). -/
theorem head_step (hp : PlacedBut 2656 code cd) (h : BuildPreAt .none rt₀ S σ0 T pool wp cell tb sc proveBuildLoc a m0)
    (hS8 : 8 ≤ S)
    (C : C5 Q rt S σ0 T pool wp cell sc a cd tb m0 κ g0 dS wins b l σ ba)
    (H : Head5 rt S σ0 T pool wp cell sc a cd tb m0 g0 dS wins b l σ ba w t g st) :
    Eventually (step1 Host.exe) (fun st' ↦ Mid5 rt S σ0 T pool wp cell sc a cd tb m0 g0 dS wins b l σ ba w
        t st') st := by
  obtain ⟨hA, G, hN, ht, h80, h81, h82⟩ := H
  have hn := C.small
  have h0 := G.pos
  have hw := G.le
  have hN1 : nTsk (lenOf wins 4) w ≤ lenOf wins 4 + w - 1 := Nat.div_le_self _ _
  have hlt := nTsk_lt h0 ht
  obtain ⟨g1, hA1, q1, q2, e1⟩ := set2 hA (by decide) (by decide +kernel) (BitVec.ofNat 64 (lenOf wins 4 / w))
      (BitVec.ofNat 64 (lenOf wins 4 % w))
  have G1 : G5 wins ba w g1 := G.keep (e1 _ (by decide) (by decide)) (e1 _ (by decide) (by decide))
      (e1 _ (by decide) (by decide))
  have k80 := (e1 280 (by decide) (by decide)).trans h80
  have k81 := (e1 281 (by decide) (by decide)).trans h81
  have k82 := (e1 282 (by decide) (by decide)).trans h82
  have hrest := rest_eval (E := c2693.envAt cd g1 st.data) G1.len G1.chunk k81 (by omega) hlt
  refine AtT.divWalkB hp hA1 c4_ok div2715 div2706 G1.len G1.chunk (by omega) (by omega) (fun c hc ↦ ?_) (by omega) q1 q2
    fun s _ lf hc hlf st' hl ↦ ?_
  · obtain rfl := Option.some.inj hc
    refine (eq_eval (E := c2693.envAt cd g1 st.data) (x := .bin .and .W64 (.var 276) (.var 276)) (y := .lit 0) (m := w)
      ?_ (n := 0) rfl (by omega) (by decide)).trans (decide_eq_false (by omega))
    show BinOp.apply .and .W64 (g1 276) (g1 276) = _
    simp only [BinOp.apply, low_W64, ext_W64, BitVec.and_self]
    exact G1.chunk
  have co := fun {c : SBool} {v : Bool} (hq : lf.conds.contains (c, v) = true) ↦
      mem_of_allOf hl.2.1 (List.contains_iff_mem.1 hq)
  simp only [chkH, Bool.or_eq_true, Bool.and_eq_true] at hc
  rcases hc with (hc | hc) | hc
  · have := co hc
    rw [show pastT.eval (c2693.envAt cd g1 st.data) = !decide (t < nTsk (lenOf wins 4) w) from
      congrArg (!·) (ult_eval (E := c2693.envAt cd g1 st.data) (x := .var 280) (y := ceilS) k80
        (ceil_eval (E := c2693.envAt cd g1 st.data) h0 (by omega) q1 q2) (by omega) (by omega)),
      decide_eq_true ht] at this
    cases this
  · have := co hc
    rw [show noneT.eval (c2693.envAt cd g1 st.data) = decide (lenOf wins 4 = w * t) from
      eq_eval (E := c2693.envAt cd g1 st.data) (x := .var 275) (y := .bin .mul .W64 (.var 276) (.var 280)) G1.len (by
        show g1 276 * g1 280 = _
        rw [G1.chunk, k80, ← BitVec.ofNat_mul]) (by omega) (by omega), decide_eq_true_eq] at this
    omega
  · obtain ⟨⟨⟨⟨⟨ho, hs⟩, c1⟩, c2⟩, c3⟩, c4⟩ := hc
    have hed := leaf5 hlf
    have hs := beq_iff_eq.1 hs
    obtain ⟨o1, o2⟩ := oldTo_spec (t := { e := { B := c2743 } }) ho (.inl hs) rfl
    have k : ∀ j < 283, gOf (σB { B := c2743 } lf.S) (c2693.envAt cd g1 st.data) j = g1 j := fun j hj ↦ gOf_low o2 _ hj
    have E := edge5 h hS8 C hA1 rfl rfl (by omega) (t := { e := { B := c2743 } }) rfl rfl hs (hed _ rfl hs) o1
      (fun q hq ↦ Nat.le_trans (by decide) (o2 q hq)) hl
    have hcp := cLen_pos hlt h0
    refine .done _ ⟨_, E, ⟨G1.keep (k _ (by decide)) (k _ (by decide)) (k _ (by decide)), (k _ (by decide)).trans
      ((e1 277 (by decide) (by decide)).trans hN), ht,
      (k _ (by decide)).trans k80, (k _ (by decide)).trans k81, (k _ (by decide)).trans k82, (gOf_some c1).trans ?_,
          (gOf_some c2).trans ?_,
      (gOf_some c4).trans ?_⟩, (gOf_some c3).trans ?_⟩
    · show g1 274 + g1 276 * g1 282 = _
      rw [G1.ptr (by omega), G1.chunk, k82, ← BitVec.ofNat_mul, Nat.mul_left_comm]
    · exact bytes_eval (E := c2693.envAt cd g1 st.data) G1.chunk hrest (by omega) (by omega)
    · exact count_eval h hS8 C hA1
    · show g1 276 * g1 280 = _
      rw [G1.chunk, k80, ← BitVec.ofNat_mul]

omit [Host] in
/-- `bytecode_count`'s pointer. -/
theorem bc_ptr [Kraken.Labels] (h : BuildPreAt .none rt₀ S σ0 T pool wp cell tb sc proveBuildLoc a m0) :
    ∃ p : BitVec 64, UsizeAt m0.dmem (off (off (proveBuildLoc.exec m0) 56) 200) p.toNat := by
  obtain ⟨-, -, -, -, -, ⟨-, -, -, -, -, -, ⟨p, ⟨cap, -, c1, -⟩, -⟩, -⟩, -⟩ := h.args.1
  rw [off_off] at c1
  exact ⟨p, c1⟩

/-- **To task `t`'s first slot** (2743 to 2745). -/
theorem slot0_step (hp : PlacedBut 2656 code cd) (h : BuildPreAt .none rt₀ S σ0 T pool wp cell tb sc proveBuildLoc a m0)
    (hS8 : 8 ≤ S)
    (C : C5 Q rt S σ0 T pool wp cell sc a cd tb m0 κ g0 dS wins b l σ ba) (H : Mid5 rt S σ0 T pool wp cell sc a cd tb m0
    g0 dS wins b l σ ba w t st) :
    Eventually (step1 Host.exe) (fun st' ↦ Slot5 rt S σ0 T pool wp cell sc a cd tb m0 g0 dS wins b l σ ba w
        t 0 st') st := by
  obtain ⟨g, hA, H5, h85⟩ := H
  obtain ⟨p, hp0⟩ := bc_ptr h
  have hlt := nTsk_lt H5.win.pos H5.lt
  obtain ⟨g1, hA1, q1, q2, q3, e1⟩ := set3 hA (by decide) (by decide +kernel) (p + BitVec.ofNat 64 (4 * (w * t)))
    (g0 22 + BitVec.ofNat 64 (8 * a.bytecodeCount.getD (w * t) 0)) (colOf ba wins 4 + BitVec.ofNat 64 (8 * (w * t)))
  have H1 := H5.keep (g' := g1) fun j _ hj ↦ e1 j (by omega) (by omega) (by omega)
  refine AtT.walkB hp hA1 c5_ok hA1.pc hA1.m fun lf hc hlf st' hl ↦ ?_
  simp only [chk0, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨⟨hs, hw⟩, hpB⟩, ho⟩, c1⟩, c2⟩ := hc
  have hs := beq_iff_eq.1 hs
  have hed := leaf5 hlf
  have k : ∀ j < 286, gOf (σB { B := c2745 } lf.S) (c2743.envAt cd g1 st.data) j = g1 j := fun j hj ↦ gOf_low ho _ hj
  have ks : ∀ j ∈ [287, 288, 289, 290], gOf (σB { B := c2745 } lf.S) (c2743.envAt cd g1 st.data) j = g1 j := fun j hj ↦
      gOf_same (c2 j hj)
  have v86 := gOf_some (E := c2743.envAt cd g1 st.data) c1
  have v83 : gOf (σB { B := c2745 } lf.S) (c2743.envAt cd g1 st.data) 283 = colOf ba wins 4 + BitVec.ofNat 64
      (8 * (w * t)) :=
    (k _ (by decide)).trans H1.addr
  have v85 := (k 285 (by decide)).trans ((e1 285 (by decide) (by decide) (by decide)).trans h85)
  have v89 := (ks 289 (by decide)).trans q2
  have v90 := (ks 290 (by decide)).trans q3
  have E := open5 h hS8 C hA1 rfl rfl hlt hp0 hs (hed { e := { B := c2745 }, na := al5 } rfl hs) hw (beq_iff_eq.1 hpB)
    (fun q hq ↦ Nat.le_trans (by decide) (ho q hq)) hl
    v85 ((ks 288 (by decide)).trans q1) v89 v90 (by rw [v83, v86]; exact BitVec.add_zero _)
  exact .done _ ⟨_, E, H1.keep fun j _ hj ↦ hj.elim (fun h ↦ k j (by omega)) fun h ↦ ks j (by rw [h]; decide),
      cLen_pos hlt H5.win.pos, v85,
    v86, v89, v90⟩

/-- The slot's count, as the loop reads it. -/
theorem slot_count (h : BuildPreAt .none rt₀ S σ0 T pool wp cell tb sc proveBuildLoc a m0) (hS8 : 8 ≤ S)
    (C : C5 Q rt S σ0 T pool wp cell sc a cd tb m0 κ g0 dS wins b l σ ba) {m : Nat}
    (hA : AtT cd m0 c2745 (I5 rt S σ0 T pool wp cell sc a tb m0 g0 dS wins b l σ ba m) g st)
    (h85 : g 285 = BitVec.ofNat 64 i) (hi : i < lenOf wins 4) :
    (Sym.load 24 0 4).eval (c2745.envAt cd g st.data) = BitVec.ofNat 64 (a.bytecodeCount.getD i 0) := by
  obtain ⟨hb, -, hgb⟩ := slot_bound h C hi
  obtain ⟨p, -, ⟨cap, -, e1, -⟩, b3, -⟩ := bc_words h hS8 C.past.sub hA.p.past
  have e2 := ProverAsm.Bus.X64.wordAt_of_usizeAt e1
  rw [off_off, off_off, off] at e2
  have hld : (Sym.load 1 256 8).eval (c2745.envAt cd g st.data) = p :=
    (ProverX64V3Clmul.Mle.EqEval.load_of_wordAt' (v := p.toNat) (by
      show WordAt st.data.dmem (g 18 + BitVec.ofNat 64 256) 8 _
      rw [(hA.p.base C).base.2.1]
      exact e2)).trans (self64 _).symm
  have ha := hA.aliasA (.bin .add .W64 (.load 1 256 8) (.bin .mul .W64 (.var 285) (.lit 4))) 24 0 (by decide +kernel)
  have hv : (Sym.bin .add .W64 (.load 1 256 8) (.bin .mul .W64 (.var 285) (.lit 4))).eval (c2745.envAt cd g st.data) =
      p + BitVec.ofNat 64 (4 * i) := by
    show (Sym.load 1 256 8).eval _ + g 285 * BitVec.ofNat 64 4 = _
    rw [hld, h85, ← BitVec.ofNat_mul, Nat.mul_comm]
  have h24 : (c2745.envAt cd g st.data).base 24 = p + BitVec.ofNat 64 (4 * i) :=
    (hv.symm.trans (ha.trans (BitVec.add_zero _))).symm
  rw [hgb]
  refine ProverX64V3Clmul.Mle.EqEval.load_of_wordAt' ?_
  show WordAt st.data.dmem ((c2745.envAt cd g st.data).base 24 + BitVec.ofNat 64 0) 4 _
  rw [h24, show ∀ y : BitVec 64, y + BitVec.ofNat 64 0 = y from fun y ↦ BitVec.add_zero y]
  exact b3 i hb

/-- **A slot is written** (2745 to 2756). -/
theorem slot_step (hp : PlacedBut 2656 code cd) (h : BuildPreAt .none rt₀ S σ0 T pool wp cell tb sc proveBuildLoc a m0)
    (hS8 : 8 ≤ S)
    (C : C5 Q rt S σ0 T pool wp cell sc a cd tb m0 κ g0 dS wins b l σ ba) (H : Slot5 rt S σ0 T pool wp cell sc a cd tb
    m0
    g0 dS wins b l σ ba w t j st)
      :
    Eventually (step1 Host.exe) (fun st' ↦ Wrote5 rt S σ0 T pool wp cell sc a cd tb m0 g0 dS wins b l σ ba
        w t j st') st := by
  obtain ⟨g, hA, H5, hj, h85, h86, h89, h90⟩ := H
  have hi := cLen_le (nTsk_lt H5.win.pos H5.lt) hj
  have hcol := (C.col.1 (by omega)).2.2.1
  refine AtT.walkB hp hA c6_ok hA.pc hA.m fun lf hc hlf st' hl ↦ ?_
  have co := fun {c : SBool} {v : Bool} (hq : lf.conds.contains (c, v) = true) ↦
      mem_of_allOf hl.2.1 (List.contains_iff_mem.1 hq)
  obtain ⟨hbi, hsp, hgb⟩ := slot_bound h C hi
  have hsz : a.bytecodeCount.size < 2 ^ 64 := by
    obtain ⟨-, -, ⟨-, -, -, c2, -⟩, -⟩ := bc_words h hS8 C.past.sub hA.p.past
    exact c2.1
  simp only [chkL, Bool.or_eq_true, Bool.and_eq_true] at hc
  rcases hc with (hc | hc) | ⟨⟨⟨ho, hs⟩, hw⟩, hmem⟩
  · have h1 := co hc
    rw [show pastC.eval (c2745.envAt cd g st.data) = !decide (w * t + j < a.bytecodeCount.size) from
      congrArg (!·) (ult_eval (E := c2745.envAt cd g st.data) (x := .var 285) (y := .var 287) h85 H5.count (by omega)
        hsz), decide_eq_true hbi] at h1
    cases h1
  · have h26 := span_eq h (hA.p.base C).base
    have hlt : a.run.span < 2 ^ 64 := h26 ▸ (g 26).isLt
    have e26 : (Sym.var 26).eval (c2745.envAt cd g st.data) = BitVec.ofNat 64 a.run.span :=
      (self64 (g 26)).trans (by rw [h26])
    have hc4 := slot_count h hS8 C hA h85 hi
    rw [hgb] at hc4
    have h1 := co hc
    rw [show overC.eval (c2745.envAt cd g st.data) = _ from congrArg₂ (· || ·) (ult_eval e26 hc4 hlt (by omega))
      (eq_eval e26 hc4 hlt (by omega))] at h1
    simp only [Bool.or_eq_true, decide_eq_true_eq] at h1
    omega
  have hed := leaf5 hlf
  have hs := beq_iff_eq.1 hs
  have hmem := beq_iff_eq.1 hmem
  obtain ⟨o1, o2⟩ := oldTo_spec (t := { e := { B := c2756 } }) ho (.inl hs) rfl
  have k : ∀ j < 288, gOf (σB { B := c2756 } lf.S) (c2745.envAt cd g st.data) j = g j := fun j hj ↦ gOf_low o2 _ hj
  have hB := hA.p.base C
  have hrg : ((c2745.envAt cd g st.data)).regions[26]? = some (g 290, 8) := rfl
  have I1 : I5 rt S σ0 T pool wp cell sc a tb m0 g0 dS wins b l σ ba (w * t + j) (gOf (σB { B := c2756 } lf.S)
      (c2745.envAt cd g st.data)) st'.data :=
    by
    refine hA.p.move h hS8 C (Nat.le_of_lt hi) (fun j hj ↦ k j (by omega)) hl.1.df (hl.1.kept_ro hA.wf)
        (hl.1.sameOutside_within hA.wf hw) fun q hq ↦
      ?_
    obtain ⟨x, hx, c, n, hb, h1, h2⟩ := hq
    rcases List.mem_append.1 hx with hx | hx
    · exact (inLimF h hA rfl rfl hB.base.2.2.2.1 ⟨x, hx, c, n, hb, h1, h2⟩).imp_right .inl
    · obtain rfl := List.mem_singleton.1 hx
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (hrg.symm.trans hb))
      refine .inr (.inr ?_)
      have e : (colOf ba wins 4 + BitVec.ofNat 64 (8 * (w * t + j))).toNat = (colOf ba wins 4).toNat + 8 *
          (w * t + j) :=
        NativeRustcX64.Sym.toNat_add_ofNat _ _ (by omega)
      rw [h90, e] at h1 h2
      rw [Sym.inRange_iff (by rw [e]; omega), e]
      dsimp only at h1 h2
      omega
  -- the word
  have hword : WordAt st'.data.dmem (colOf ba wins 4 + BitVec.ofNat 64 (8 * (w * t + j))) 8
      (valB a (w * t + j)).toNat := by
    have hspn := span_eq h hB.base
    have hgw := gpow_words h hB.toBaseE (i := a.bytecodeCount.getD (w * t + j) 0) (by rw [hgb]; exact hsp)
    rw [hA.p.old 22 (by decide), ← h89] at hgw
    have hv : (Sym.load 25 0 8).eval (c2745.envAt cd g st.data) = valB a (w * t + j) :=
      (ProverX64V3Clmul.Mle.EqEval.load_of_wordAt' (v := (valB a (w * t + j)).toNat) (by
        show WordAt st.data.dmem (g 289 + BitVec.ofNat 64 0) 8 _
        rw [show ∀ y : BitVec 64, y + BitVec.ofNat 64 0 = y from fun y ↦ BitVec.add_zero y]
        exact hgw)).trans (self64 _).symm
    refine wordAt_of_digits (BitVec.isLt _) fun i hi8 ↦ ?_
    have hm := hl.1.mem 26 _ 8 hrg i hi8
    rw [hmem] at hm
    unfold memByte at hm
    rw [show findWrite 26 i [⟨26, 0, 8, .load 25 0 8⟩] = some (.load 25 0 8, i) by
      show (if 26 = 26 ∧ 0 ≤ i ∧ i < 0 + 8 then _ else _) = _
      rw [ite_eq_left ⟨rfl, Nat.zero_le _, by omega⟩]
      rfl] at hm
    rw [← h90, hm, digit_byte]
    exact congrArg (fun v : BitVec 64 ↦ some (Sym.byteOf v i)) hv
  obtain ⟨hmt, -, hpc⟩ := hl
  rw [hs] at hpc
  have E := hA.edge (t := { e := { B := c2756 } }) hmt hpc (hed _ rfl hs) (fresh2_none o1) (fun _ hq ↦
      absurd hq List.not_mem_nil)
    (fun _ hq ↦ absurd hq List.not_mem_nil) (P' := I5 rt S σ0 T pool wp cell sc a tb m0 g0 dS wins b l σ ba
    (w * t + j + 1)) fun _ _ _ ↦
      ⟨I1.old, I1.df, I1.past, I1.same, fun i hi1 ↦ by
        rcases Nat.lt_succ_iff_lt_or_eq.1 hi1 with h1 | rfl
        · exact I1.done i h1
        · exact hword⟩
  exact .done _ ⟨_, E, H5.keep fun j _ hj ↦ k j (by omega), hj, (k _ (by decide)).trans h85,
      (k _ (by decide)).trans h86⟩

/-- **After a slot** (2756): the next slot, the next task, or the end. -/
theorem next5_step (hp : PlacedBut 2656 code cd) (h : BuildPreAt .none rt₀ S σ0 T pool wp cell tb sc proveBuildLoc a m0)
    (hS8 : 8 ≤ S)
    (C : C5 Q rt S σ0 T pool wp cell sc a cd tb m0 κ g0 dS wins b l σ ba) (H : Wrote5 rt S σ0 T pool wp cell sc a cd tb
    m0
    g0 dS wins b l σ ba w t j st)
      :
    Eventually (step1 Host.exe) (fun st' ↦ Slot5 rt S σ0 T pool wp cell sc a cd tb m0 g0 dS wins b l σ ba w
        t (j + 1) st' ∨
      (w * t + j + 1 = w * (t + 1) ∧ ∃ g', Head5 rt S σ0 T pool wp cell sc a cd tb m0 g0 dS wins b l σ ba w (t + 1) g'
          st') ∨
      End5 rt S σ0 T pool wp cell sc a cd tb m0 g0 dS wins b l σ ba st') st := by
  obtain ⟨g, hA, H5, hj, h85, h86⟩ := H
  obtain ⟨p, hp0⟩ := bc_ptr h
  have hn := C.small
  have h0 := H5.win.pos
  have hw0 := H5.win.le
  have hlt := nTsk_lt h0 H5.lt
  have hi := cLen_le hlt hj
  have hcl : cLen (lenOf wins 4) w t ≤ lenOf wins 4 := by unfold cLen; omega
  have hN1 : nTsk (lenOf wins 4) w ≤ lenOf wins 4 + w - 1 := Nat.div_le_self _ _
  obtain ⟨g1, hA1, q1, q2, q3, e1⟩ := set3 hA (by decide) (by decide +kernel)
      (p + BitVec.ofNat 64 (4 * (w * t + (j + 1))))
    (g0 22 + BitVec.ofNat 64 (8 * a.bytecodeCount.getD (w * t + (j + 1)) 0)) (colOf ba wins 4 + BitVec.ofNat 64
    (8 * (w * t + (j + 1))))
  have H1 := H5.keep (g' := g1) fun j _ hj ↦ e1 j (by omega) (by omega) (by omega)
  have k85 := (e1 285 (by decide) (by decide) (by decide)).trans h85
  have k86 := (e1 286 (by decide) (by decide) (by decide)).trans h86
  have a86 : g1 286 + BitVec.ofNat 64 8 = BitVec.ofNat 64 (8 * (j + 1)) := by rw [k86, ← BitVec.ofNat_add, Nat.mul_succ]
  have b86 : BitVec.ofNat 64 8 + g1 286 = BitVec.ofNat 64 (8 * (j + 1)) := by rw [BitVec.add_comm, a86]
  have hmore : moreS.eval (c2756.envAt cd g1 st.data) = !decide (8 * cLen (lenOf wins 4) w t = 8 * (j + 1)) :=
    congrArg (!·) (eq_eval (E := c2756.envAt cd g1 st.data) (x := .var 284) (y := .bin .add .W64 (.lit 8) (.var 286))
        H1.bytes (by
      show BinOp.apply .add .W64 (BitVec.ofNat 64 8) (g1 286) = _
      simp only [BinOp.apply, low_W64, ext_W64]
      exact b86) (by omega) (by omega))
  refine AtT.walkB hp hA1 c7_ok hA1.pc hA1.m fun lf hc hlf st' hl ↦ ?_
  have co := fun {c : SBool} {v : Bool} (hq : lf.conds.contains (c, v) = true) ↦
      mem_of_allOf hl.2.1 (List.contains_iff_mem.1 hq)
  have hed := leaf5 hlf
  simp only [chkN5, Bool.or_eq_true, Bool.and_eq_true] at hc
  rcases hc with hc | ⟨⟨ho, c0⟩, hc⟩
  · obtain ⟨⟨⟨⟨⟨⟨⟨hs, c0⟩, hw⟩, hpB⟩, ho⟩, c1⟩, c2⟩, c3⟩ := hc
    have ho : ∀ q ∈ σB { B := c2745 } lf.S, 285 ≤ q.1 := fun q hq ↦ of_decide_eq_true (List.all_eq_true.1 ho q hq)
    have hs := beq_iff_eq.1 hs
    have h1 := co c0
    rw [hmore, Bool.not_eq_true', decide_eq_false_iff_not] at h1
    have hj1 : j + 1 < cLen (lenOf wins 4) w t := by omega
    have k : ∀ j < 285, gOf (σB { B := c2745 } lf.S) (c2756.envAt cd g1 st.data) j = g1 j := fun j hj ↦ gOf_low ho _ hj
    have ks : ∀ j ∈ [287, 288, 289, 290], gOf (σB { B := c2745 } lf.S) (c2756.envAt cd g1 st.data) j = g1 j :=
        fun j hj ↦ gOf_same
      (List.all_eq_true.1 c3 j hj)
    have v83 : gOf (σB { B := c2745 } lf.S) (c2756.envAt cd g1 st.data) 283 = colOf ba wins 4 + BitVec.ofNat 64
        (8 * (w * t)) :=
      (k _ (by decide)).trans H1.addr
    have v85 : gOf (σB { B := c2745 } lf.S) (c2756.envAt cd g1 st.data) 285 = BitVec.ofNat 64 (w * t + (j + 1)) :=
        (gOf_some c1).trans (by
      show g1 285 + BitVec.ofNat 64 1 = _
      rw [k85, ← BitVec.ofNat_add, Nat.add_assoc])
    have v86 : gOf (σB { B := c2745 } lf.S) (c2756.envAt cd g1 st.data) 286 = BitVec.ofNat 64 (8 * (j + 1)) :=
        (gOf_some c2).trans b86
    have v89 := (ks 289 (by decide)).trans q2
    have v90 := (ks 290 (by decide)).trans q3
    have E := open5 h hS8 C hA1 rfl rfl (cLen_le hlt hj1) hp0 hs (hed { e := { B := c2745 }, na := al5 } rfl hs) hw
        (beq_iff_eq.1 hpB)
      (fun q hq ↦ Nat.le_trans (by decide) (ho q hq)) hl v85 ((ks 288 (by decide)).trans q1) v89 v90
      (by rw [v83, v86, add_ofNat_add, ← Nat.mul_add]; rfl)
    exact .done _ (.inl ⟨_, E, H1.keep fun j _ hj ↦ hj.elim (fun h ↦ k j (by omega)) fun h ↦
        ks j (by rw [h]; decide), hj1, v85, v86, v89,
      v90⟩)
  · have h1 := co c0
    rw [hmore, Bool.not_eq_false', decide_eq_true_eq] at h1
    obtain ⟨e2, e3⟩ := cLen_end (n := lenOf wins 4) (w := w) (t := t) (j := j) (by omega)
    have a80 : (Sym.bin .add .W64 (.var 280) (.lit 1)).eval (c2756.envAt cd g1 st.data) = BitVec.ofNat 64 (t + 1) := by
      show g1 280 + BitVec.ofNat 64 1 = _
      rw [H1.task, ← BitVec.ofNat_add]
    have hlast : lastT.eval (c2756.envAt cd g1 st.data) = decide (t + 1 = nTsk (lenOf wins 4) w) :=
      eq_eval (E := c2756.envAt cd g1 st.data) (x := .bin .add .W64 (.var 280) (.lit 1)) (y := .var 277) a80 H1.tasks
          (by have := H5.lt; omega)
        (by omega)
    rcases hc with ⟨hs, c2⟩ | ⟨⟨hs, c2⟩, c3⟩ <;> have hs := beq_iff_eq.1 hs <;> have h2 := co c2 <;> rw [hlast] at h2
    · obtain ⟨o1, o2⟩ := oldTo_spec (t := { e := { B := c2581J } }) ho (.inl hs) rfl
      have E := edge5 h hS8 C hA1 rfl rfl (by omega) (t := { e := { B := c2581J } }) rfl rfl hs (hed _ rfl hs) o1
        (fun q hq ↦ Nat.le_trans (by decide) (o2 q hq)) hl
      rw [e2 (nTsk_last h0 (of_decide_eq_true h2)) hlt] at E
      exact .done _ (.inr (.inr ⟨_, E⟩))
    · obtain ⟨o1, o2⟩ := oldTo_spec (t := { e := { B := c2693 } }) ho (.inl hs) rfl
      have k : ∀ j < 280, gOf (σB { B := c2693 } lf.S) (c2756.envAt cd g1 st.data) j = g1 j := fun j hj ↦
          gOf_low o2 _ hj
      have ht1 : t + 1 < nTsk (lenOf wins 4) w := by have := of_decide_eq_false h2; have := H5.lt; omega
      have e3 := e3 (nTsk_next h0 ht1)
      have E := edge5 h hS8 C hA1 rfl rfl (by omega) (t := { e := { B := c2693 } }) rfl rfl hs (hed _ rfl hs) o1
        (fun q hq ↦ Nat.le_trans (by decide) (o2 q hq)) hl
      rw [e3] at E
      simp only [nextT, Bool.and_eq_true] at c3
      refine .done _ (.inr (.inl ⟨e3, _, E, H1.win.keep (k _ (by decide)) (k _ (by decide)) (k _ (by decide)),
          (k _ (by decide)).trans H1.tasks,
        ht1,
        (gOf_some c3.1.1).trans a80, (gOf_some c3.1.2).trans ?_, (gOf_some c3.2).trans ?_⟩))
      · show g1 281 - BitVec.ofNat 64 1 = _
        rw [H1.neg, BitVec.ofNat_add, BitVec.neg_add]
      · show BitVec.ofNat 64 8 + g1 282 = _
        rw [H1.off8, ← BitVec.ofNat_add, Nat.mul_succ, Nat.add_comm]

/-- **The inline loop from a slot on.** -/
theorem slots_run (hp : PlacedBut 2656 code cd) (h : BuildPreAt .none rt₀ S σ0 T pool wp cell tb sc proveBuildLoc a m0)
    (hS8 : 8 ≤ S)
    (C : C5 Q rt S σ0 T pool wp cell sc a cd tb m0 κ g0 dS wins b l σ ba) : ∀ (k t j : Nat) {st : MachineState},
    lenOf wins 4 ≤ w * t + j + k →
      Slot5 rt S σ0 T pool wp cell sc a cd tb m0 g0 dS wins b l σ ba w t j st →
      Eventually (step1 Host.exe) (fun st' ↦ End5 rt S σ0 T pool wp cell sc a cd tb m0 g0 dS wins b l σ ba
          st') st := by
  intro k
  induction k with
  | zero =>
    rintro t j st hk ⟨g, -, H5, hj, -⟩
    have := cLen_le (nTsk_lt H5.win.pos H5.lt) hj
    omega
  | succ k ih =>
    intro t j st hk H
    refine (slot_step hp h hS8 C H).bind fun s1 h1 ↦ ?_
    refine (next5_step hp h hS8 C h1).bind fun s2 h2 ↦ ?_
    rcases h2 with h2 | ⟨e, g2, h2⟩ | h2
    · exact ih t (j + 1) (by omega) h2
    · refine (head_step hp h hS8 C h2).bind fun s3 h3 ↦ ?_
      exact (slot0_step hp h hS8 C h3).bind fun s4 h4 ↦ ih (t + 1) 0 (by omega) h4
    · exact .done _ h2

/-- **The inline loop writes all slots.** -/
theorem loop5_run (hp : PlacedBut 2656 code cd) (h : BuildPreAt .none rt₀ S σ0 T pool wp cell tb sc proveBuildLoc a m0)
    (hS8 : 8 ≤ S)
    (C : C5 Q rt S σ0 T pool wp cell sc a cd tb m0 κ g0 dS wins b l σ ba) {g : Nat → BitVec 64}
    (H : Head5 rt S σ0 T pool wp cell sc a cd tb m0 g0 dS wins b l σ ba w 0 g st) :
    Eventually (step1 Host.exe) (fun st' ↦ End5 rt S σ0 T pool wp cell sc a cd tb m0 g0 dS wins b l σ ba
        st') st := by
  refine (head_step hp h hS8 C H).bind fun s3 h3 ↦ ?_
  exact (slot0_step hp h hS8 C h3).bind fun s4 h4 ↦ slots_run hp h hS8 C _ 0 0 (Nat.le_add_left _ _) h4

/-- **S5 with the inline path of D5** (2382): to the end with all slots written, or to the publication. -/
theorem s5_run (hp : PlacedBut 2656 code cd) (h : BuildPreAt .none rt₀ S σ0 T pool wp cell tb sc proveBuildLoc a m0)
    (hS8 : 8 ≤ S)
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} (hA : AtT cd m0 c2382 P g st)
    (C : C5 Q rt S σ0 T pool wp cell sc a cd tb m0 κ g st.data wins b l σ ba) :
    Eventually (step1 Host.exe) (fun st' ↦ (∃ w, Pub5 rt S σ0 T pool wp cell sc a cd tb m0 g st.data wins b
        l σ ba w st') ∨
      End5 rt S σ0 T pool wp cell sc a cd tb m0 g st.data wins b l σ ba st') st := by
  refine (choose_step hp h hS8 hA C).bind fun s1 ⟨w, g1, h1, G1⟩ ↦ ?_
  refine (count_step hp h hS8 C h1 G1).bind fun s2 ⟨g2, h2, G2, n2⟩ ↦ ?_
  refine (part_step hp h hS8 C h2 G2 n2).bind fun s3 h3 ↦ ?_
  rcases h3 with h3 | ⟨g3, h3⟩ | h3
  · exact .done _ (.inl ⟨w, h3⟩)
  · exact (loop5_run hp h hS8 C h3).mono fun _ hx ↦ .inr hx
  · exact .done _ (.inr h3)

end

end

#guard_axioms s5_run

end ProverAsm.Layout.X64.Build.Back

module

public import ProverX64V3Clmul.Runtime.AllocAbort
public import ProverX64V3Clmul.Execute.WalkMem.Callee.Spread.StoreOkLook

/-!
# `Mem::spread` (x86-64): a linked cell pushed, and the next cell

- `Elem.rebuild`: a cell of a pass's facts at a later state, its stack and its frame's words given;
- `push_step`: at the push (`137`, `AtPush`), room in the stack, `wPush` writes the cell at the
  stack's end, RBP one up: at `140` (`AtNext`) with the cell pushed;
- `next_step`: from `140`, `wNext` steps R13 to the next cell: at `144`, or at `215` past the moved
  `Vec`'s end (`ElemAt`).
-/

namespace ProverX64V3Clmul.Execute.WalkMem.Spread

open ProverX64V3Clmul.Runtime (AllocAbort)
open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Hints ProverX64V3Clmul.Execute.MemSpread
open ProverX64V3Clmul.KeccakGkr (not_inRange_of_apart' toNat_add_of_lt)
open ProverX64V3Clmul.Execute.SegWalk (inRange_of_lt errBytes)
open ProverAsm.Statement.RawVec (RawVecAt)
open ProverAsm.Model.Execute (Mem)
open ProverAsm.Model.Hints (GPow)

@[expose] public section

variable [Host]

/-- **At the push** (`137`): a cell of a pass, `p` the `i`th of the moved `Vec` with `ps0` after
it, R14 `p`, RAX the stack's pointer, room in the stack. -/
def AtPush (c : SCtx) (k : Nat) (x : Mem GPow) (todo : List Nat) (p : Nat) (ps0 : List Nat)
    (st : MachineState) : Prop :=
  st.pc = Host.addrOf (k + 137) ∧ ∃ s th mh ps i, s.x = x ∧ ps.drop i = p :: ps0 ∧
    Elem c s th todo mh ps i st.data ∧ reg st.data .r14 = BitVec.ofNat 64 p ∧
    reg st.data .rax = th.ptr ∧ todo.length < th.cap.toNat

/-- **At the next cell** (`140`): a cell of a pass, `p` the `i`th of the moved `Vec` with `ps0`
after it. -/
def AtNext (c : SCtx) (k : Nat) (x : Mem GPow) (todo : List Nat) (p : Nat) (ps0 : List Nat)
    (st : MachineState) : Prop :=
  st.pc = Host.addrOf (k + 140) ∧ ∃ s th mh ps i, s.x = x ∧ ps.drop i = p :: ps0 ∧
    Elem c s th todo mh ps i st.data

end

public section

/-- **A word moved**: bytes at `a'` that are those at `a`. -/
theorem WordAt.moved {d d' : DataMem} {a a' : BitVec 64} {n v : Nat} (h : WordAt d a n v)
    (hag : ∀ i < n, d'.get? (a' + BitVec.ofNat 64 i) = d.get? (a + BitVec.ofNat 64 i)) :
    WordAt d' a' n v := by
  refine ⟨fun i hi ↦ by rw [hag i hi]; exact h.1 i hi, ?_⟩
  rw [← h.2]
  unfold wordOf
  congr 1
  exact List.map_congr_left fun i hi ↦ by rw [hag i (List.mem_range.mp hi)]

section
variable [Kraken.Labels] {c : SCtx} {s s' : St} {th th' mh : VecHdr} {todo todo' ps : List Nat}
  {i : Nat} {m m' : MachineData}

/-- **A cell of a pass's facts at a later state**: its invariant, the body's registers, RBP the
new stack's length, the frame's words (`out`, `v`, the pushes, the moved `Vec`'s capacity and
pointer), the stack, the moved `Vec`'s block, RBX and R13 given. -/
theorem Elem.rebuild (E : Elem c s th todo mh ps i m) (I : SInv c s' (th'.block 4 ++ mh.block 4) m')
    (hregs : BodyRegs c m') (hrbp : reg m' .rbp = BitVec.ofNat 64 todo'.length)
    (hout : WordAt m'.dmem (c.F + 56#64) 8 c.out.toNat) (hv : VFrame c m'.dmem)
    (hsaved : Saved0 c m'.dmem) (hcap : WordAt m'.dmem (c.F + 8#64) 8 mh.cap.toNat)
    (hptr : WordAt m'.dmem (c.F + 24#64) 8 mh.ptr.toNat) (hstack : TodoAt c th' todo' m'.dmem)
    (hcells : ∀ q ∈ todo', q < 2 ^ 32)
    (hmh : ∀ q, InRegions (mh.block 4) q → m'.dmem.get? q = m.dmem.get? q)
    (hrbx : reg m' .rbx = reg m .rbx) (hr13 : reg m' .r13 = reg m .r13) :
    Elem c s' th' todo' mh ps i m' where
  inv := I
  regs := hregs
  rbp := hrbp
  out := hout
  v := hv
  stack := hstack
  saved := hsaved
  cells := hcells
  cap := hcap
  ptr := hptr
  len := E.len
  words := fun j hj ↦ vec_word hj E.len.1 hmh (E.words j hj)
  rbx := fun h ↦ hrbx.trans (E.rbx h)
  r13 := fun h ↦ hr13.trans (E.r13 h)
  le := E.le

end

variable [Host] {c : SCtx} {k : Nat}

/-- **The push**: at `137` with room in the stack, at `140` with the cell pushed. -/
theorem push_step (hP : c.Pre) (hp : Placed code k) (x : Mem GPow) (todo : List Nat) (p : Nat)
    (ps0 : List Nat) (st : MachineState) (h : AtPush c k x todo p ps0 st) :
    Eventually (step1 Host.exe) (fun st' ↦ AtNext c k x (p :: todo) p ps0 st' ∨ AllocAbort st') st := by
  obtain ⟨hpc, s, th, mh, ps, i, rfl, hrest, E, h14, hrax, hroom⟩ := h
  have hp32 : p < 2 ^ 32 := by
    obtain ⟨hi, hpi, -⟩ := drop_cons hrest
    have hw := E.words i hi
    rw [hpi] at hw
    have := ProverX64V3Clmul.Execute.WalkMem.E1.wordAt_lt hw
    simpa using this
  have hcap : th.cap ≠ 0 := fun h0 ↦ by
    have h2 : th.cap.toNat = 0 := by rw [h0]; rfl
    omega
  have hcap63 := E.stack.1.2.2.1
  set len := todo.length with hlen
  have hbT : (th.ptr, 4 * th.cap.toNat) ∈ th.block 4 := by
    rw [VecHdr.block_of_ne hcap]; exact List.mem_singleton_self _
  have hbB : (th.ptr, 4 * th.cap.toNat) ∈ s.hm.blocks s.x ++ (th.block 4 ++ mh.block 4) :=
    List.mem_append_right _ (List.mem_append_left _ hbT)
  have hoffB : Off c.F c.ma st.data.dmem th.ptr (4 * th.cap.toNat) := E.inv.off_held hP hbB
  have hfb : frameBytes = 360 := rfl
  set ea := th.ptr + BitVec.ofNat 64 (4 * len) with hea
  have hoffE : Off c.F c.ma st.data.dmem ea 4 := hoffB.sub (by omega) (by decide)
  have hvE : Apart c.vp 24 ea 4 :=
    apart_sub_right (E.inv.apart hP hbB (by dsimp only; omega) (by decide) hP.v_ext) hoffB.2.1
      (by omega) (by decide)
  let env := senv c.F c.ma c.vp st.data [(ea, 4)] []
  have hwf : env.WFRo := senv_wf (E.inv.base hP) (fun e he ↦ by
      rw [List.mem_singleton.mp he]; exact hoffE) fun j hj _ ↦ by
    rcases j with _ | j
    · exact ⟨hvE, fun j' hj' hne ↦ absurd (by simp only [List.length_singleton] at hj'; omega) hne⟩
    · simp at hj
  have hb3 : env.base 3 = ea := senv_base (r := 0) rfl
  have hb3r : env.regions[3]? = some (ea, 4) := rfl
  have hm : Match env pushS st.data := match_body (sizes := [4]) ⟨rfl, trivial⟩ trivial
    E.regs.1 E.regs.2.1 E.regs.2.2 trivial ⟨by
      show (mkAdd64 (.reg .rax) (mkBin .mul .W64 (.reg .rbp) (.lit 4))).eval env =
        env.base 3 + BitVec.ofInt 64 0
      rw [eval_mkAdd64, eval_mkBin, hb3, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
      change reg st.data .rax + BinOp.apply .mul .W64 (reg st.data .rbp) (BitVec.ofNat 64 4) = _
      rw [hrax, E.rbp]
      simp only [BinOp.apply, low, ext, Width.bits, BitVec.setWidth_eq]
      rw [← BitVec.ofNat_mul, Nat.mul_comm], trivial⟩
  obtain ⟨hb1, hrbp1, hk1, hmem1⟩ := wPush_S0
  refine walk_then hp wPush_eq hwf ⟨trivial, trivial⟩ hpc hm
    ⟨fun st1 ⟨hm1, _, hpc1⟩ ↦ .done _ (.inl ⟨hpc1, s, th, mh, ps, i, rfl, hrest, ?_⟩), trivial⟩
  have hw0 : ∀ w ∈ wPush.S0.mem, w.r = 0 → w.off + w.n ≤ 56 ∧ 48 ≤ w.off := fun w hw hr ↦ by
    rw [hmem1] at hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · exact ⟨le_rfl, le_rfl⟩
    · exact absurd hr (by decide)
  have I1 : SInv c s (th.block 4 ++ mh.block 4) st1.data := E.inv.leaf hP hwf rfl rfl hm1
    (fun w hw ↦ by
      rw [hmem1] at hw
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl
      · exact .inl ⟨rfl, by decide⟩
      · exact .inr ⟨ea, 4, rfl, le_rfl, fun q hq ↦ .inl ⟨_, List.mem_append_left _ hbT,
          inRange_sub (o := 4 * len) (by omega) hq⟩⟩)
    (hm1.df.trans E.inv.df)
  -- The frame's words but the stack's length's, kept.
  have fw : ∀ {o n v : Nat}, o + n ≤ frameBytes → (o + n ≤ 48 ∨ 56 ≤ o) →
      WordAt st.data.dmem (c.F + BitVec.ofNat 64 o) n v →
      WordAt st1.data.dmem (c.F + BitVec.ofNat 64 o) n v := fun hon ho hw ↦
    word_kept hm1 rfl hon (fun w hw' hr ↦ by
      have := hw0 w hw' hr; omega) hw
  -- The stack's old words, kept: the write is past them.
  have hnwB : NoWrap th.ptr (4 * th.cap.toNat) := hoffB.2.1
  have hkeepB : ∀ j < len, ∀ t < 4,
      st1.data.dmem.get? (th.ptr + BitVec.ofNat 64 (4 * j) + BitVec.ofNat 64 t) =
        st.data.dmem.get? (th.ptr + BitVec.ofNat 64 (4 * j) + BitVec.ofNat 64 t) := by
    intro j hj t ht
    refine hm1.get?_mem0_ro hwf fun ⟨w, hw, b, sz, hb, h1, h2⟩ ↦ ?_
    rw [hmem1] at hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    have hq : (th.ptr + BitVec.ofNat 64 (4 * j) + BitVec.ofNat 64 t).toNat =
        th.ptr.toNat + (4 * j + t) := by
      rw [addr_add]; unfold NoWrap at hnwB; exact toNat_add_of_lt (by omega)
    rcases hw with rfl | rfl
    · -- The frame's write: the block is apart from the frame.
      have hb' : env.regions[0]? = some (c.F, frameBytes) := rfl
      rw [hb', Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      have hap : Apart c.F frameBytes th.ptr (4 * th.cap.toNat) := hoffB.2.2.1
      have hF := hP.base.frameNw
      unfold Apart at hap
      unfold NoWrap at hF hnwB
      dsimp only at h1 h2
      omega
    · rw [hb3r, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      have hea' : ea.toNat = th.ptr.toNat + 4 * len := by
        rw [hea]; unfold NoWrap at hnwB; exact toNat_add_of_lt (by omega)
      unfold NoWrap at hnwB
      dsimp only at h1 h2
      omega
  -- The new word, `p`.
  have hnew : WordAt st1.data.dmem (th.ptr + BitVec.ofNat 64 (4 * len)) 4 p := by
    have := word_written4 hm1 hb3r (o := 0) le_rfl (v := .un .trunc .W32 (.reg .r14))
      (fun j hj ↦ by rw [hmem1]; interval_cases j <;> rfl)
      (by rw [show (Sym.un .trunc .W32 (.reg .r14)).eval env =
          UnOp.apply .trunc .W32 (reg st.data .r14) from rfl, trunc32_toNat]
          exact Nat.mod_lt _ (by decide))
    rw [show (Sym.un .trunc .W32 (.reg .r14)).eval env = UnOp.apply .trunc .W32 (reg st.data .r14)
      from rfl, trunc32_toNat, h14, toNat_ofNat_of_lt (by omega), Nat.mod_eq_of_lt hp32,
      show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at this
    exact this
  have hstk : TodoAt c th (p :: todo) st1.data.dmem := by
    have h32 := E.stack.1.1.1
    have h40 := E.stack.1.1.2
    have e40 : c.F + 32#64 + 8#64 = c.F + BitVec.ofNat 64 40 := by rw [BitVec.add_assoc]; rfl
    rw [e40] at h40
    refine ⟨⟨⟨fw (o := 32) (by decide) (by decide) h32, by rw [e40]; exact fw (by decide) (by decide) h40⟩,
      by simp only [List.length_cons]; omega, hcap63, fun j hj ↦ ?_⟩,
      fw (o := 16) (by decide) (by decide) E.stack.2⟩
    simp only [List.length_cons] at hj
    simp only [List.reverse_cons]
    rcases Nat.lt_or_ge j len with hjl | hjl
    · rw [List.getElem_append_left (by simpa using hjl)]
      exact WordAt.of_agree (E.stack.1.2.2.2 j hjl) fun t ht ↦ hkeepB j hjl t ht
    · have hje : j = len := by omega
      subst hje
      rw [List.getElem_append_right (by simp [hlen])]
      simpa [hlen] using hnew
  have hmh : ∀ q, InRegions (mh.block 4) q → st1.data.dmem.get? q = st.data.dmem.get? q := by
    rintro q ⟨b, hb, hq⟩
    have hbB' : b ∈ s.hm.blocks s.x ++ (th.block 4 ++ mh.block 4) :=
      List.mem_append_right _ (List.mem_append_right _ hb)
    have hoffb := E.inv.off_held hP hbB'
    refine hm1.get?_mem0_ro hwf fun ⟨w, hw, b', sz, hb', h1, h2⟩ ↦ ?_
    rw [hmem1] at hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · have hb0 : env.regions[0]? = some (c.F, frameBytes) := rfl
      rw [hb0, Option.some.injEq, Prod.mk.injEq] at hb'
      obtain ⟨rfl, rfl⟩ := hb'
      have hin : InRange c.F frameBytes q := (Sym.inRange_iff hP.base.frameNw).mpr
        ⟨by dsimp only at h1; omega, by dsimp only at h2; unfold frameBytes; omega⟩
      exact not_inRange_of_apart' hP.base.frameNw hoffb.2.1 hoffb.2.2.1 hin hq
    · rw [hb3r, Option.some.injEq, Prod.mk.injEq] at hb'
      obtain ⟨rfl, rfl⟩ := hb'
      have hin : InRange ea 4 q := (Sym.inRange_iff hoffE.2.1).mpr ⟨by dsimp only at h1; omega,
        by dsimp only at h2; omega⟩
      have hap : Apart b.1 b.2 (th.ptr, 4 * th.cap.toNat).1 (th.ptr, 4 * th.cap.toNat).2 :=
        apart_symm ((List.pairwise_append.mp E.inv.tmpApart).2.2 _ hbT b hb)
      exact not_inRange_of_apart' hoffb.2.1 hnwB hap hq (inRange_sub (o := 4 * len) (by omega) hin)
  refine E.rebuild I1 (body_leaf hm1 hb1) ?_ (fw (by decide) (by decide) E.out)
    (VFrame.kept hm1 rfl (fun w hw hr ↦ .inl ((hw0 w hw hr).1.trans (by decide))) E.v)
    (Saved0.kept hm1 rfl (fun w hw hr ↦ (hw0 w hw hr).1.trans (by decide)) E.saved)
    (fw (by decide) (by decide) E.cap) (fw (by decide) (by decide) E.ptr) hstk
    (fun q hq ↦ by
      rcases List.mem_cons.mp hq with rfl | hq
      · exact hp32
      · exact E.cells q hq) hmh (leaf_keep hm1 hk1 (by simp)) (leaf_keep hm1 hk1 (by simp))
  rw [show reg st1.data .rbp = _ from hm1.regs .rbp _ hrbp1]
  show BinOp.apply .add .W64 (reg st.data .rbp) (BitVec.ofNat 64 1) = _
  rw [E.rbp]
  simp only [BinOp.apply, low, ext, Width.bits, BitVec.setWidth_eq, List.length_cons]
  rw [← BitVec.ofNat_add]

/-- **The next cell**: from `140`, at `144`, or at `215` past the moved `Vec`'s end. -/
theorem next_step (hP : c.Pre) (hp : Placed code k) (x : Mem GPow) (todo : List Nat) (p : Nat)
    (ps0 : List Nat) (st : MachineState) (h : AtNext c k x todo p ps0 st) :
    Eventually (step1 Host.exe) (fun st' ↦ ElemAt c k x todo ps0 st' ∨ AllocAbort st') st := by
  obtain ⟨hpc, s, th, mh, ps, i, rfl, hrest, E⟩ := h
  obtain ⟨hi, -, hdrop⟩ := drop_cons hrest
  have hlen64 : 4 * ps.length < 2 ^ 63 := by have := E.len; omega
  let env := senv c.F c.ma c.vp st.data [] []
  have hwf : env.WFRo := E.inv.wf0 hP
  have hm : Match env plainS st.data :=
    match_body trivial trivial E.regs.1 E.regs.2.1 E.regs.2.2 trivial trivial
  obtain ⟨hb1, hr131, hk1, hmem1⟩ := wNext_S0
  have hrbx : env.regs .rbx = BitVec.ofNat 64 (4 * ps.length) := E.rbx hi
  have hr13 : env.regs .r13 = BitVec.ofNat 64 (4 * i) := E.r13 hi
  have hnext : (Sym.bin .add .W64 (.lit 4) (.reg .r13)).eval env = BitVec.ofNat 64 (4 * (i + 1)) := by
    show BinOp.apply .add .W64 (BitVec.ofNat 64 4) (env.regs .r13) = _
    rw [hr13]
    simp only [BinOp.apply, low, ext, Width.bits, BitVec.setWidth_eq]
    rw [← BitVec.ofNat_add]
    congr 1
    omega
  have hcond : atEnd.eval env = decide (i + 1 = ps.length) := by
    show CmpOp.apply .eq .W64 (env.regs .rbx) ((Sym.bin .add .W64 (.lit 4) (.reg .r13)).eval env) = _
    rw [hrbx, hnext]
    simp only [CmpOp.apply, low, Width.bits, BitVec.setWidth_eq]
    rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff]
    constructor
    · intro he
      have := congrArg BitVec.toNat he
      rw [toNat_ofNat_of_lt (by omega), toNat_ofNat_of_lt (by omega)] at this
      omega
    · intro he
      rw [← he]
  have leaf : ∀ st1 : MachineState, Match env wNext.S0 st1.data →
      Elem c s th todo mh ps (i + 1) st1.data := fun st1 hm1 ↦ by
    have hd : st1.data.dmem = st.data.dmem := hm1.dmem_eq_ro hwf hmem1
    exact {
      inv := E.inv.of_same hP hd hm1.df
      regs := body_leaf hm1 hb1
      rbp := (leaf_keep hm1 hk1 (by simp)).trans E.rbp
      out := hd ▸ E.out
      v := hd ▸ E.v
      stack := hd ▸ E.stack
      saved := hd ▸ E.saved
      cells := E.cells
      cap := hd ▸ E.cap
      ptr := hd ▸ E.ptr
      len := E.len
      words := fun j hj ↦ hd ▸ E.words j hj
      rbx := fun _ ↦ (leaf_keep hm1 hk1 (by simp)).trans hrbx
      r13 := fun _ ↦ (hm1.regs .r13 _ hr131).trans hnext
      le := hi }
  refine walk_then hp wNext_eq hwf (by simp [AllOf, Stop.RetOk]) hpc hm
    ⟨fun st1 ⟨hm1, hc, hpc1⟩ ↦ ?_, fun st1 ⟨hm1, hc, hpc1⟩ ↦ ?_, trivial⟩
  · have h1 : atEnd.eval env = true := hc.1
    rw [hcond] at h1
    have he : i + 1 = ps.length := by simpa using h1
    have hps0 : ps0 = [] := by rw [← hdrop, he, List.drop_length]
    refine .done _ (.inl ⟨by rw [hpc1]; simp [hps0], s, th, mh, ps, i + 1, rfl, hdrop.symm,
      leaf st1 hm1⟩)
  · have h1 : atEnd.eval env = false := hc.1
    rw [hcond] at h1
    have he : i + 1 ≠ ps.length := by simpa using h1
    have hps0 : ps0 ≠ [] := by
      rw [← hdrop]
      intro h0
      have := List.drop_eq_nil_iff.mp h0
      omega
    refine .done _ (.inl ⟨by rw [hpc1]; simp [hps0], s, th, mh, ps, i + 1, rfl, hdrop.symm,
      leaf st1 hm1⟩)

end

end ProverX64V3Clmul.Execute.WalkMem.Spread

module

public import ProverX64V3Clmul.Execute.SegWalk.Callee.Spread.Pop
public import ProverX64V3Clmul.Execute.WalkMem.Callee.Spread.Pure
public import ProverX64V3Clmul.Execute.WalkMem.Callee.Spread.EraseBits

/-!
# `Segment::spread` (x86-64): a cell's links moved out

`hit_step`: from the hit (`83`) at the bucket `I` of the popped cell `p`, the bucket's control byte and
its mirror written `DELETED` or `EMPTY` (`83`, `100`, `102`), `growth_left` and `items` adjusted, and the
bucket's `Vec` moved to the frame: the machine without `p`'s links, a pass over them at `140` (a full
bucket's `Vec` is not empty). `Mem::spread`'s (`WalkMem.Callee.Spread.PopErase`), on the segment.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Spread

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegmentSpread (code)
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.KeccakGkr (not_inRange_of_apart')
open ProverX64V3Clmul.Execute.Links (OkAt)
open ProverX64V3Clmul.Execute.SegWalk.Callee (OIn)
open ProverX64V3Clmul.Execute.SegWalk.ReadK (walk_exp)
open ProverX64V3Clmul.Execute.WalkMem.Spread (LinkT genOf eraseT eraseDel eraseByte eraseT_ctrl
  eraseByte_of before_apply CtrlIn zDel_eval merge8_byte byteOf_trunc8 befPos delByte empByte capNone
  lenI capI ptrI bucketA bucket_alias eval_load8 eval_eq_lit eval_shl2 apart_offs apart_sub
  add_one_toNat sub_one_toNat self_inRange)
open ProverX64V3Clmul.Pool.Fixups (load_eval)
open ProverAsm.Model.Segments (SegMem)
open ProverAsm.Model.Hints (GPow)

public section

/-- **The table at the hit**, the bucket `I`, the group before it at `bef`. -/
structure At [Kraken.Labels] (c : SCtx) (x : St) (I bef : Nat) (d : DataMem) : Prop where
  hI : I ≤ x.h.x.links.mask
  befLe : bef ≤ x.h.x.links.mask
  mir : HashTable.RawTable.mirrorPos x.h.x.links.mask I = bef + 16
  base : Base c.F c.sa c.vp d
  nwC : NoWrap x.h.x.linkCtrl (x.h.x.links.mask + 17)
  tab : Off c.F c.sa d (tableBlk x.h).1 (tableBlk x.h).2
  tabV : Apart c.vp 24 (tableBlk x.h).1 (tableBlk x.h).2
  ctrlB : ∀ j < x.h.x.links.mask + 16,
    d.get? (x.h.x.linkCtrl + BitVec.ofNat 64 j) = some (x.h.x.links.ctrl j)
  envE : EnvE c.E c.F c.sa c.vp
  /-- The table is the run's, also while the run writes it and the segment. -/
  tabE : ∀ d', Kept d d' → SameOutside d d' (fun q ↦ InRange c.sa segBytes q ∨ InRange (tableBlk x.h).1 (tableBlk x.h).2 q) →
    ∀ q, InRange (tableBlk x.h).1 (tableBlk x.h).2 q → c.E.Rd d' q ∧ c.E.Wr d' q

namespace At

variable [Kraken.Labels] {c : SCtx} {x : St} {I bef : Nat} {d : DataMem} (E : At c x I bef d)
  {q : BitVec 64}
include E

/-- A control byte's range is a further region. -/
theorem offC {o k : Nat} (hok : o + k ≤ x.h.x.links.mask + 17) (hk : 0 < k) :
    Off c.F c.sa d (x.h.x.linkCtrl + BitVec.ofNat 64 o) k := by
  rw [ctrl_eq_base]
  exact E.tab.sub (by simp only [tableBlk]; omega) hk

theorem offB : Off c.F c.sa d (bucketA x.h.x.linkCtrl I) 32 := by
  have := E.hI
  rw [bucket_eq_base x.h E.hI]
  exact E.tab.sub (by simp only [tableBlk]; omega) (by decide)

/-- A control byte's range is apart from `v`. -/
theorem vC {o k : Nat} (hok : o + k ≤ x.h.x.links.mask + 17) (hk : 0 < k) :
    Apart c.vp 24 (x.h.x.linkCtrl + BitVec.ofNat 64 o) k := by
  rw [ctrl_eq_base]
  exact apart_sub E.tabV E.tab.2.1 (by simp only [tableBlk]; omega) hk

theorem inT {o k : Nat} (hok : o + k ≤ x.h.x.links.mask + 17)
    (hq : InRange (x.h.x.linkCtrl + BitVec.ofNat 64 o) k q) :
    InRange (tableBlk x.h).1 (tableBlk x.h).2 q := by
  rw [ctrl_eq_base] at hq
  exact inRange_of_off E.tab.2.1 (by simp only [tableBlk]; omega) hq

theorem inC {o k : Nat} (hok : o + k ≤ x.h.x.links.mask + 17)
    (hq : InRange (x.h.x.linkCtrl + BitVec.ofNat 64 o) k q) :
    InRange x.h.x.linkCtrl (x.h.x.links.mask + 17) q :=
  inRange_of_off E.nwC hok hq

theorem inTb (hq : InRange (bucketA x.h.x.linkCtrl I) 32 q) :
    InRange (tableBlk x.h).1 (tableBlk x.h).2 q := by
  have hI := E.hI
  rw [bucket_eq_base x.h hI] at hq
  exact inRange_of_off E.tab.2.1 (by simp only [tableBlk]; omega) hq

theorem tnotF (hq : InRange (tableBlk x.h).1 (tableBlk x.h).2 q) : ¬ InRange c.F frameBytes q :=
  not_inRange_of_apart' E.tab.2.1 E.base.frameNw (Hints.apart_symm E.tab.2.2.1) hq

theorem tnotS (hq : InRange (tableBlk x.h).1 (tableBlk x.h).2 q) : ¬ InRange c.sa segBytes q :=
  not_inRange_of_apart' E.tab.2.1 E.base.segNw (Hints.apart_symm E.tab.2.2.2) hq

theorem inS {o k : Nat} (hok : o + k ≤ segBytes) (hq : InRange (c.sa + BitVec.ofNat 64 o) k q) :
    InRange c.sa segBytes q := inRange_of_off E.base.segNw hok hq

theorem inF {o k : Nat} (hok : o + k ≤ frameBytes) (hq : InRange (c.F + BitVec.ofNat 64 o) k q) :
    InRange c.F frameBytes q := inRange_of_off E.base.frameNw hok hq

theorem snotF (hq : InRange c.sa segBytes q) : ¬ InRange c.F frameBytes q :=
  not_inRange_of_apart' E.base.segNw E.base.frameNw (Hints.apart_symm E.base.fs) hq

/-- Two control bytes apart. -/
theorem cc {o o' : Nat} (h1 : o < x.h.x.links.mask + 17) (h2 : o' < x.h.x.links.mask + 17)
    (hne : o ≠ o') (hq : InRange (x.h.x.linkCtrl + BitVec.ofNat 64 o) 1 q) :
    ¬ InRange (x.h.x.linkCtrl + BitVec.ofNat 64 o') 1 q := by
  rw [ctrl_eq_base] at hq ⊢
  exact not_both_off E.tab.2.1 (by simp only [tableBlk]; omega) (by simp only [tableBlk]; omega)
    (by omega) hq

/-- The bucket apart from a control byte. -/
theorem bc {o : Nat} (h1 : o < x.h.x.links.mask + 17) (hq : InRange (bucketA x.h.x.linkCtrl I) 32 q) :
    ¬ InRange (x.h.x.linkCtrl + BitVec.ofNat 64 o) 1 q := by
  have hI := E.hI
  rw [bucket_eq_base x.h hI] at hq
  rw [ctrl_eq_base]
  exact not_both_off E.tab.2.1 (by simp only [tableBlk]; omega) (by simp only [tableBlk]; omega)
    (.inl (by omega)) hq

end At

/-- What the erase's walks keep in the registers. -/
structure ErReg [Kraken.Labels] (c : SCtx) (x : St) (I bef : Nat) (m0 m : MachineData) : Prop where
  rsp : rspOf m = c.F + 8#64
  r14 : reg m .r14 = c.sa
  rax : reg m .rax = x.h.x.linkCtrl
  r9 : reg m .r9 = x.h.x.linkCtrl - BitVec.ofNat 64 (32 * I)
  rcx : reg m .rcx = BitVec.ofNat 64 bef
  rdx : UInt8.ofNat ((reg m .rdx).toNat % 256) = eraseByte x.h.x.links I
  kept : Kept m0.dmem m.dmem
  growth : ∀ w, w + 1 < 2 ^ 64 → WordAt m0.dmem (c.sa + BitVec.ofNat 64 168) 8 w →
    WordAt m.dmem (c.sa + BitVec.ofNat 64 168) 8 (if eraseDel x.h.x.links I then w else w + 1)
  df : m.df = m0.df

/-- **The bucket taken out**, at the pass's start. -/
structure ErOut [Kraken.Labels] (c : SCtx) (x : St) (I len : Nat) (vh : VecHdr) (m0 m : MachineData) :
    Prop where
  rsp : rspOf m = c.F + 8#64
  r14 : reg m .r14 = c.sa
  r12 : reg m .r12 = BitVec.ofNat 64 (4 * len)
  r15 : reg m .r15 = 0#64
  kept : Kept m0.dmem m.dmem
  frame : ∀ i < frameBytes, ¬ ((32 ≤ i ∧ i < 40) ∨ (64 ≤ i ∧ i < 88)) →
    m.dmem.get? (c.F + BitVec.ofNat 64 i) = m0.dmem.get? (c.F + BitVec.ofNat 64 i)
  other : ∀ p, ¬ InRange c.F 160 p → ¬ InRange (c.sa + 168#64) 16 p →
    ¬ InRange x.h.x.linkCtrl (x.h.x.links.mask + 17) p → m.dmem.get? p = m0.dmem.get? p
  ctrlB : ∀ j < x.h.x.links.mask + 16,
    m.dmem.get? (x.h.x.linkCtrl + BitVec.ofNat 64 j) = some ((eraseT x.h.x.links I).ctrl j)
  growth : ∀ w, w + 1 < 2 ^ 64 → WordAt m0.dmem (c.sa + BitVec.ofNat 64 168) 8 w →
    WordAt m.dmem (c.sa + BitVec.ofNat 64 168) 8 (if eraseDel x.h.x.links I then w else w + 1)
  items : ∀ n, 0 < n → WordAt m0.dmem (c.sa + BitVec.ofNat 64 176) 8 n →
    WordAt m.dmem (c.sa + BitVec.ofNat 64 176) 8 (n - 1)
  ptr : fw c m.dmem 32 vh.ptr.toNat
  cap : fw c m.dmem 80 vh.cap.toNat
  df : m.df = m0.df

variable [Host] {c : SCtx} {k : Nat} {x : St} {I : Nat} {st : MachineState}

/-- **`83` to `100`**: the two `EMPTY` runs, the erase's byte in DL, `growth_left`. -/
theorem unlink1 (hE : c.E.Ok) (hp : Placed code k) {th : VecHdr} {todo : List Nat} {p : Nat}
    (hpc : st.pc = Host.addrOf (k + 83)) (H : Popped c x th todo p st.data)
    (E : At c x I (HashTable.RawTable.beforeOf x.h.x.links.mask I) st.data.dmem)
    (hr8 : reg st.data .r8 = BitVec.ofNat 64 I)
    (hr9 : reg st.data .r9 = x.h.x.linkCtrl - BitVec.ofNat 64 (32 * I)) :
    Eventually c.E.tr (fun st1 ↦ st1.pc = Host.addrOf (k + 100) ∧
      ErReg c x I (HashTable.RawTable.beforeOf x.h.x.links.mask I) st.data st1.data ∧
      reg st1.data .r8 = BitVec.ofNat 64 I ∧
      ∀ q, ¬ InRange (c.sa + BitVec.ofNat 64 168) 8 q → st1.data.dmem.get? q = st.data.dmem.get? q)
      st := by
  obtain ⟨n, hn, hn64⟩ : ∃ n, x.h.x.links.mask + 1 = 2 ^ n ∧ n ≤ 64 := by
    obtain ⟨g, -, hgm, -, -, -, -, mp, hgr, -⟩ := H.inv.held.full.linksGen
    obtain ⟨n, hn⟩ := hgr.pow2
    refine ⟨n, hgm ▸ hn, ?_⟩
    by_contra hgt
    have h1 : 2 ^ 65 ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) (by omega)
    have h2 := H.probe.maskLt
    omega
  have hbA0 : BinOp.apply .and .W64 (BinOp.apply .add .W64 (BitVec.ofNat 64 I)
      (BitVec.ofNat 64 18446744073709551600)) (BitVec.ofNat 64 x.h.x.links.mask) =
      BitVec.ofNat 64 (HashTable.RawTable.beforeOf x.h.x.links.mask I) := before_apply hn hn64
  have hbA := hbA0
  simp only [BinOp.apply, low_W64, ext_W64] at hbA
  have hI := E.hI
  have hbef := E.befLe
  let env := senv c.F c.sa c.vp st.data
    [(x.h.x.linkCtrl + BitVec.ofNat 64 (HashTable.RawTable.beforeOf x.h.x.links.mask I), 16),
      (x.h.x.linkCtrl + BitVec.ofNat 64 I, 16)] [3, 4]
  have hwf : env.WFRo := senv_wf E.base (fun e he ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl
      · exact E.offC (k := 16) (by omega) (by decide)
      · exact E.offC (k := 16) (by omega) (by decide)) fun i hi hro ↦ by
    rcases i with _ | _ | i
    · exact absurd (by simp) hro
    · exact absurd (by simp) hro
    · simp at hi
  have hE0 : ∀ q, InRange (tableBlk x.h).1 (tableBlk x.h).2 q → c.E.Rd st.data.dmem q :=
    fun q hq ↦ (E.tabE _ (fun _ h ↦ h) (fun _ _ ↦ rfl) q hq).1
  have hin : OIn c.E env := senv_in E.envE (.two
    (fun i hi ↦ ⟨hE0 _ (E.inT (k := 16) (by omega) (Hints.inRange_off0 hi)), fun h ↦ absurd (by simp) h⟩)
    fun i hi ↦ ⟨hE0 _ (E.inT (k := 16) (by omega) (Hints.inRange_off0 hi)), fun h ↦ absurd (by simp) h⟩)
  have hb3 : env.base 3 = x.h.x.linkCtrl +
      BitVec.ofNat 64 (HashTable.RawTable.beforeOf x.h.x.links.mask I) := senv_base (r := 0) rfl
  have hb4 : env.base 4 = x.h.x.linkCtrl + BitVec.ofNat 64 I := senv_base (r := 1) rfl
  have hm : Match env eraseS st.data := match_body ⟨rfl, rfl, trivial⟩ H.rsp H.r14 trivial
    ⟨by
      show befA.eval env = env.base 3 + BitVec.ofInt 64 0
      rw [befA, eval_mkAdd64, eval_mkBin, eval_mkAdd64, ofInt0, hb3]
      simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
      change reg st.data .rax + ((reg st.data .r8 + BitVec.ofNat 64 18446744073709551600) &&&
        reg st.data .rsi) = _
      rw [H.probe.rax, hr8, H.probe.rsi, hbA], by
      show setA.eval env = env.base 4 + BitVec.ofInt 64 0
      rw [setA, eval_mkAdd64, ofInt0, hb4]
      change reg st.data .rax + reg st.data .r8 = _
      rw [H.probe.rax, hr8], trivial⟩ trivial
  have hCb : CtrlIn env 3 (genOf x.h.x.links).ctrl
      (HashTable.RawTable.beforeOf (genOf x.h.x.links).mask I) := fun j hj ↦ by
    show st.data.dmem.get? (env.base 3 + BitVec.ofNat 64 j) =
      some (x.h.x.links.ctrl (HashTable.RawTable.beforeOf x.h.x.links.mask I + j))
    rw [hb3, add_ofNat_ofNat _ rfl]
    exact E.ctrlB _ (by omega)
  have hCa : CtrlIn env 4 (genOf x.h.x.links).ctrl I := fun j hj ↦ by
    show st.data.dmem.get? (env.base 4 + BitVec.ofNat 64 j) = some (x.h.x.links.ctrl (I + j))
    rw [hb4, add_ofNat_ofNat _ rfl]
    exact E.ctrlB _ (by omega)
  have hrcx : befPos.eval env =
      BitVec.ofNat 64 (HashTable.RawTable.beforeOf x.h.x.links.mask I) := by
    show BinOp.apply .and .W64 (BinOp.apply .add .W64 (reg st.data .r8)
      (BitVec.ofNat 64 18446744073709551600)) (reg st.data .rsi) = _
    rw [hr8, H.probe.rsi, hbA0]
  refine walk_exp hE hp erase_walk hwf hin (by simp [eraseE, AllOf, Stop.RetOk]) hpc hm
    ⟨fun S hS st1 hm1 hc hpc1 ↦ ?_, fun S hS st1 hm1 hc hpc1 ↦ ?_, trivial⟩
  · have O := OkAt.of hm1 hS
    have hdel : eraseDel x.h.x.links I = true := by
      have h := hc.1
      dsimp only at h
      rwa [zDel_eval hCb hCa] at h
    have hd : st1.data.dmem = st.data.dmem := leaf_same hwf O
    refine .done _ ⟨hpc1, ⟨by rw [O.rsp, senv_base0]; rfl, by rw [O.r14 rfl]; exact senv_base1,
      (O.ks .rax (by simp)).trans H.probe.rax, (O.ks .r9 (by simp)).trans hr9,
      (O.rv (.rcx, befPos) (by simp)).trans hrcx, ?_, fun q hq ↦ by rw [hd]; exact hq,
      fun w _ hw ↦ by simp only [hdel, ↓reduceIte]; rw [hd]; exact hw, O.hm.df⟩,
      (O.ks .r8 (by simp)).trans hr8, fun q _ ↦ by rw [hd]⟩
    rw [O.rv (.rdx, delByte) (by simp)]
    exact eraseByte_of (fun _ ↦ merge8_byte _ (by decide)) fun h ↦ absurd (hdel ▸ h) (by decide)
  · have O := OkAt.of hm1 hS
    have hdel : eraseDel x.h.x.links I = false := by
      have h := hc.1
      dsimp only at h
      rw [zDel_eval hCb hCa] at h
      exact h
    obtain ⟨hk, hs⟩ := leaf_mem hwf O
    refine .done _ ⟨hpc1, ⟨by rw [O.rsp, senv_base0]; rfl, by rw [O.r14 rfl]; exact senv_base1,
      (O.ks .rax (by simp)).trans H.probe.rax, (O.ks .r9 (by simp)).trans hr9,
      (O.rv (.rcx, befPos) (by simp)).trans hrcx, ?_, hk, fun w hw1 hw ↦ ?_, O.hm.df⟩,
      (O.ks .r8 (by simp)).trans hr8, fun q hq ↦ hs q fun h ↦ hq ?_⟩
    · rw [O.rv (.rdx, empByte) (by simp)]
      exact eraseByte_of (fun h ↦ absurd (hdel ▸ h) (by decide)) fun _ ↦ merge8_byte _ (by decide)
    · simp only [hdel, Bool.false_eq_true, ↓reduceIte]
      have := leaf_put O (r := 1) rfl (o := 168) (by decide)
        (v := .bin .add .W64 (.load 1 168 8) (.lit 1)) rfl
      rwa [show (Sym.bin .add .W64 (.load 1 168 8) (.lit 1)).eval env =
          BinOp.apply .add .W64 (BitVec.ofNat 64 w) (BitVec.ofNat 64 1) by
        show BinOp.apply .add .W64 (env.load 1 168 8) (BitVec.ofNat 64 1) = _
        rw [ProverAsm.Runtime.X64.Reserve.load_wordAt (by rw [senv_base1]; exact hw)],
        add_one_toNat hw1] at this
    · rw [wb_one] at h
      dsimp only at h
      rwa [senv_base1] at h

/-- **`100` to `102`**: the control byte at `I`. -/
theorem unlink2 (hE : c.E.Ok) (hp : Placed code k) {bef : Nat} {m0 : MachineData} (E : At c x I bef m0.dmem)
    {st1 : MachineState} (hpc1 : st1.pc = Host.addrOf (k + 100)) (A : ErReg c x I bef m0 st1.data)
    (hr8 : reg st1.data .r8 = BitVec.ofNat 64 I)
    (hs1 : ∀ q, ¬ InRange (c.sa + BitVec.ofNat 64 168) 8 q →
      st1.data.dmem.get? q = m0.dmem.get? q) :
    Eventually c.E.tr (fun st2 ↦ st2.pc = Host.addrOf (k + 102) ∧
      ErReg c x I bef m0 st2.data ∧
      st2.data.dmem.get? (x.h.x.linkCtrl + BitVec.ofNat 64 I) = some (eraseByte x.h.x.links I) ∧
      ∀ q, ¬ InRange (c.sa + BitVec.ofNat 64 168) 8 q →
        ¬ InRange (x.h.x.linkCtrl + BitVec.ofNat 64 I) 1 q →
        st2.data.dmem.get? q = m0.dmem.get? q) st1 := by
  have hI := E.hI
  let env := senv c.F c.sa c.vp st1.data [(x.h.x.linkCtrl + BitVec.ofNat 64 I, 1)] []
  have hwf : env.WFRo := senv_wf (E.base.kept A.kept)
    (fun e he ↦ by rw [List.mem_singleton.1 he]; exact (E.offC (k := 1) (by omega) (by decide)).kept A.kept)
    fun i hi _ ↦ by
      obtain rfl : i = 0 := by simp only [List.length_singleton] at hi; omega
      exact ⟨E.vC (o := I) (k := 1) (by omega) (by decide), fun j hj hne ↦ by
        simp only [List.length_singleton] at hj; omega⟩
  have hin : OIn c.E env := senv_in E.envE (.own fun i hi ↦ E.tabE _ A.kept
    (fun q hq ↦ hs1 q fun h ↦ hq (.inl (E.inS (o := 168) (k := 8) (by decide) h))) _
    (E.inT (o := I) (k := 1) (by omega) (Hints.inRange_off0 hi)))
  have hb3 : env.base 3 = x.h.x.linkCtrl + BitVec.ofNat 64 I := senv_base (r := 0) rfl
  have hm : Match env setS st1.data := match_body ⟨rfl, trivial⟩ A.rsp A.r14 trivial ⟨by
      show setA.eval env = env.base 3 + BitVec.ofInt 64 0
      rw [setA, eval_mkAdd64, ofInt0, hb3]
      change reg st1.data .rax + reg st1.data .r8 = _
      rw [A.rax, hr8], trivial⟩ trivial
  refine walk_exp hE hp set_walk hwf hin (by simp [setE, AllOf, Stop.RetOk]) hpc1 hm
    ⟨fun S hS st2 hm2 _ hpc2 ↦ ?_, trivial⟩
  have O := OkAt.of hm2 hS
  obtain ⟨hk, hs⟩ := leaf_mem hwf O
  have hsame : ∀ q, ¬ InRange (x.h.x.linkCtrl + BitVec.ofNat 64 I) 1 q →
      st2.data.dmem.get? q = st1.data.dmem.get? q := fun q hq ↦ hs q fun h ↦ hq (by
    rw [wb_one] at h
    dsimp only at h
    rwa [hb3, add0] at h)
  refine .done _ ⟨hpc2, ⟨by rw [O.rsp, senv_base0]; rfl, by rw [O.r14 rfl]; exact senv_base1,
    (O.ks .rax (by simp)).trans A.rax, (O.ks .r9 (by simp)).trans A.r9,
    (O.ks .rcx (by simp)).trans A.rcx, by rw [O.ks .rdx (by simp)]; exact A.rdx,
    fun q hq ↦ hk q (A.kept q hq), fun w h1 h2 ↦ WordAt.of_agree (A.growth w h1 h2) fun i hi ↦
      hsame _ fun h ↦ E.tnotS (E.inT (by omega) h) (E.inS (o := 168) (k := 8) (by decide)
        (Hints.inRange_off0 hi)), O.hm.df.trans A.df⟩, ?_,
    fun q h1 h2 ↦ (hsame q h2).trans (hs1 q h1)⟩
  have := hm2.mem 3 _ 1 rfl 0 (by decide)
  rw [O.mem, add0] at this
  rw [this]
  show some (Sym.byteOf (UnOp.apply .trunc .W8 (reg st1.data .rdx)) 0) = _
  rw [byteOf_trunc8, A.rdx]

/-- **`102` to `140`**: the mirror's byte, `items`, the `Vec` moved to the frame. -/
theorem unlink3 (hE : c.E.Ok) (hp : Placed code k) {bef : Nat} {m0 : MachineData} (E : At c x I bef m0.dmem)
    {st2 : MachineState} (hpc2 : st2.pc = Host.addrOf (k + 102)) (A : ErReg c x I bef m0 st2.data)
    (hbyte : st2.data.dmem.get? (x.h.x.linkCtrl + BitVec.ofNat 64 I) =
      some (eraseByte x.h.x.links I))
    (hs2 : ∀ q, ¬ InRange (c.sa + BitVec.ofNat 64 168) 8 q →
      ¬ InRange (x.h.x.linkCtrl + BitVec.ofNat 64 I) 1 q → st2.data.dmem.get? q = m0.dmem.get? q)
    {vh : VecHdr} {len : Nat} (hvh : VecHdrAt m0.dmem (linkBucket x.h.x.linkCtrl I + 8#64) vh len)
    (hcap : 4 * vh.cap.toNat < 2 ^ 63) (hlen0 : len ≠ 0) :
    Eventually c.E.tr (fun st3 ↦ st3.pc = Host.addrOf (k + 140) ∧
      ErOut c x I len vh m0 st3.data) st2 := by
  have hI := E.hI
  have hbf := E.befLe
  have hlenle : len ≤ vh.cap.toNat := hvh.2.2.2
  have hlenlt : len < 2 ^ 64 := by omega
  let env := senv c.F c.sa c.vp st2.data
    [(x.h.x.linkCtrl + BitVec.ofNat 64 (bef + 16), 1), (bucketA x.h.x.linkCtrl I, 32)] [4]
  have hwf : env.WFRo := senv_wf (E.base.kept A.kept) (fun e he ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl
      · exact (E.offC (k := 1) (by omega) (by decide)).kept A.kept
      · exact E.offB.kept A.kept) fun i hi hro ↦ by
    rcases i with _ | _ | i
    · refine ⟨E.vC (o := bef + 16) (k := 1) (by omega) (by decide), fun j hj hne ↦ ?_⟩
      rcases j with _ | _ | j
      · exact absurd rfl hne
      · show Apart (x.h.x.linkCtrl + BitVec.ofNat 64 (bef + 16)) 1 (bucketA x.h.x.linkCtrl I) 32
        rw [ctrl_eq_base, bucket_eq_base x.h hI]
        exact apart_offs E.tab.2.1 (by simp only [tableBlk]; omega) (by simp only [tableBlk]; omega)
          (by decide) (by decide) (.inr (by omega))
      · simp at hj
    · exact absurd (by simp) hro
    · simp at hi
  have hE2 : ∀ q, InRange (tableBlk x.h).1 (tableBlk x.h).2 q → c.E.Rd st2.data.dmem q ∧ c.E.Wr st2.data.dmem q :=
    E.tabE _ A.kept fun q hq ↦ hs2 q (fun h ↦ hq (.inl (E.inS (o := 168) (k := 8) (by decide) h)))
      fun h ↦ hq (.inr (E.inT (o := I) (k := 1) (by omega) h))
  have hin : OIn c.E env := senv_in E.envE (.two
    (fun i hi ↦ (hE2 _ (E.inT (o := bef + 16) (k := 1) (by omega) (Hints.inRange_off0 hi))).imp_right fun h _ ↦ h)
    fun i hi ↦ ⟨(hE2 _ (E.inTb (Hints.inRange_off0 hi))).1, fun h ↦ absurd (by simp) h⟩)
  have h0 : env.regions[0]? = some (c.F, frameBytes) := rfl
  have hb3 : env.base 3 = x.h.x.linkCtrl + BitVec.ofNat 64 (bef + 16) := senv_base (r := 0) rfl
  have hb4 : env.base 4 = bucketA x.h.x.linkCtrl I := senv_base (r := 1) rfl
  have hm : Match env mirrorS st2.data := match_body ⟨rfl, rfl, trivial⟩ A.rsp A.r14 ⟨by
      show reg st2.data .r9 = env.base 4 + BitVec.ofInt 64 32
      rw [hb4, A.r9]
      exact bucket_alias x.h.x.linkCtrl I, trivial⟩ ⟨by
      show mirA.eval env = env.base 3 + BitVec.ofInt 64 0
      rw [mirA, eval_mkAdd64, eval_mkAdd64, ofInt0, hb3]
      change reg st2.data .rax + reg st2.data .rcx + BitVec.ofNat 64 16 = _
      rw [A.rax, A.rcx, add_ofNat_ofNat _ rfl], trivial⟩ trivial
  -- The bucket, as it was.
  have bword : ∀ o v, o + 8 ≤ 32 → WordAt m0.dmem (bucketA x.h.x.linkCtrl I + BitVec.ofNat 64 o) 8 v →
      WordAt env.mem0 (env.base 4 + BitVec.ofNat 64 o) 8 v := fun o v ho hv ↦ by
    rw [hb4]
    refine WordAt.of_agree hv fun i hi ↦ ?_
    rw [addr_add]
    have hq : InRange (bucketA x.h.x.linkCtrl I) 32
        (bucketA x.h.x.linkCtrl I + BitVec.ofNat 64 (o + i)) := Hints.inRange_off0 (by omega)
    exact hs2 _ (fun h ↦ E.tnotS (E.inTb hq) (E.inS (by decide) h)) (E.bc (by omega) hq)
  have hcapW : (Sym.load 4 8 8).eval env = vh.cap := eval_load8 (bword 8 _ (by decide) hvh.1)
  have hptrW : (Sym.load 4 16 8).eval env = vh.ptr :=
    eval_load8 (bword 16 _ (by decide) (by
      have := hvh.2.1
      rwa [show linkBucket x.h.x.linkCtrl I + 8#64 + 8#64 =
        bucketA x.h.x.linkCtrl I + BitVec.ofNat 64 16 by rw [BitVec.add_assoc]; rfl] at this))
  have hlenW : (Sym.load 4 24 8).eval env = BitVec.ofNat 64 len :=
    load_eval (bword 24 _ (by decide) (by
      have := hvh.2.2.1
      rwa [show linkBucket x.h.x.linkCtrl I + 8#64 + 16#64 =
        bucketA x.h.x.linkCtrl I + BitVec.ofNat 64 24 by rw [BitVec.add_assoc]; rfl] at this))
  have hcn : capNone.eval env = false := by
    rw [show capNone = SBool.cmp .eq .W64 (.load 4 8 8) (.lit 18446744073709551615) from rfl,
      eval_eq_lit, hcapW, beq_eq_false_iff_ne]
    intro he
    have := congrArg BitVec.toNat he
    rw [BitVec.toNat_ofNat] at this
    omega
  have hlen : lenI.eval env = BitVec.ofNat 64 len := by
    simp only [lenI, Sym.eval, hcn, Bool.false_eq_true, ↓reduceIte]
    exact hlenW
  have hcapI : capI.eval env = vh.cap := by
    simp only [capI, Sym.eval, hcn, Bool.false_eq_true, ↓reduceIte]
    exact hcapW
  have hptrI : ptrI.eval env = vh.ptr := by
    simp only [ptrI, Sym.eval, hcn, Bool.false_eq_true, ↓reduceIte]
    exact hptrW
  refine walk_exp hE hp mirror_walk hwf hin (by simp [mirrorE, AllOf, Stop.RetOk]) hpc2 hm
    ⟨fun S hS st3 _ hc _ ↦ ?_, fun S hS st3 _ hc _ ↦ ?_, fun S hS st3 hm3 _ hpc3 ↦ ?_, trivial⟩
  · have h := hc.1
    dsimp only at h
    rw [hcn] at h
    exact absurd h (by decide)
  · have h := hc.1
    dsimp only at h
    rw [eval_zTest hlen hlenlt] at h
    exact absurd (of_decide_eq_true h) hlen0
  have O := OkAt.of hm3 hS
  obtain ⟨hk, hs⟩ := leaf_mem hwf O
  -- What the walk keeps.
  have hs3 : ∀ q, ¬ InRange c.F 160 q → ¬ InRange (c.sa + BitVec.ofNat 64 176) 8 q →
      ¬ InRange (x.h.x.linkCtrl + BitVec.ofNat 64 (bef + 16)) 1 q →
      st3.data.dmem.get? q = st2.data.dmem.get? q := fun q hF hS' hC ↦ hs q fun ⟨w, hw, h⟩ ↦ by
    have inF : ∀ {o k}, o + k ≤ 160 → InRange (c.F + BitVec.ofNat 64 o) k q → False := fun ho h ↦
      hF (inRange_of_off (n := 160) (by
        have h160 : 160 ≤ frameBytes := by decide
        have := E.base.frameNw; unfold NoWrap at this ⊢; omega) ho h)
    simp only [mirW, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only at h
    · rw [senv_base0] at h; exact inF (by decide) h
    · rw [senv_base0] at h; exact inF (by decide) h
    · rw [senv_base0] at h; exact inF (by decide) h
    · rw [senv_base0] at h; exact inF (by decide) h
    · rw [senv_base1] at h; exact hS' h
    · rw [hb3, add0] at h; exact hC h
  have f160 : ∀ {q}, InRange c.F 160 q → InRange c.F frameBytes q := fun hq ↦ by
    unfold InRange at hq ⊢; unfold frameBytes; omega
  have hnw168 : NoWrap (c.sa + 168#64) 16 := by
    have := E.base.segNw
    unfold NoWrap segBytes at this
    unfold NoWrap
    rw [KeccakGkr.toNat_add_of_lt (i := 168) (by omega)]
    omega
  have s176 : ∀ {q}, InRange (c.sa + BitVec.ofNat 64 176) 8 q → InRange (c.sa + 168#64) 16 q :=
    fun hq ↦ inRange_of_off (o := 8) (k := 8) hnw168 (by decide) (by
      rwa [show c.sa + 168#64 + BitVec.ofNat 64 8 = c.sa + BitVec.ofNat 64 176 by
        rw [BitVec.add_assoc]; rfl])
  have s168 : ∀ {q}, InRange (c.sa + BitVec.ofNat 64 168) 8 q → InRange (c.sa + 168#64) 16 q :=
    fun hq ↦ by unfold InRange at hq ⊢; omega
  refine .done _ ⟨hpc3, by rw [O.rsp, senv_base0]; rfl, by rw [O.r14 rfl]; exact senv_base1, ?_,
    (O.rv (.r15, .lit 0) (by simp)).trans rfl, fun q hq ↦ hk q (A.kept q hq), fun i hi hsl ↦ ?_,
    fun q hF hS' hC ↦ ?_, fun j hj ↦ ?_, fun w hw1 hw ↦ ?_, fun nI hpos hw ↦ ?_, ?_, ?_,
    O.hm.df.trans A.df⟩
  · refine (O.rv (.r12, .bin .shl .W64 lenI (.lit 2)) (by simp)).trans ?_
    show BinOp.apply .shl .W64 (lenI.eval env) (BitVec.ofNat 64 2) = _
    rw [hlen, eval_shl2]
  · have hq : InRange c.F frameBytes (c.F + BitVec.ofNat 64 i) := Hints.inRange_off0 hi
    refine Eq.trans ?_ (hs2 _ (fun h ↦ E.snotF (E.inS (by decide) h) hq)
      (fun h ↦ E.tnotF (E.inT (by omega) h) hq))
    rw [hm3.mem 0 c.F frameBytes rfl i hi, O.mem, memByte,
      ProverX64V3Clmul.Execute.WalkMem.Spread.findWrite_none fun w hw hr ↦ ?_]
    · rfl
    simp only [mirW, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | (dsimp only; omega) | exact absurd hr (by decide)
  · rw [hs3 q hF (fun h ↦ hS' (s176 h)) (fun h ↦ hC (E.inC (by omega) h)),
      hs2 q (fun h ↦ hS' (s168 h)) (fun h ↦ hC (E.inC (by omega) h))]
  · rw [eraseT_ctrl, E.mir]
    have hq := self_inRange (x.h.x.linkCtrl + BitVec.ofNat 64 j)
    by_cases hjm : j = bef + 16
    · subst hjm
      simp only [or_true, ↓reduceIte]
      have := hm3.mem 3 _ 1 rfl 0 (by decide)
      rw [O.mem, add0] at this
      rw [this]
      show some (Sym.byteOf (UnOp.apply .trunc .W8 (reg st2.data .rdx)) 0) = _
      rw [byteOf_trunc8, A.rdx]
    · rw [hs3 _ (fun h ↦ E.tnotF (E.inT (by omega) hq) (f160 h))
        (fun h ↦ E.tnotS (E.inT (by omega) hq) (E.inS (by decide) h)) (E.cc (by omega) (by omega) hjm hq)]
      by_cases hjI : j = I
      · subst hjI
        simp only [true_or, ↓reduceIte]
        exact hbyte
      · simp only [hjI, hjm, or_self, ↓reduceIte]
        rw [hs2 _ (fun h ↦ E.tnotS (E.inT (by omega) hq) (E.inS (by decide) h))
          (E.cc (by omega) (by omega) hjI hq)]
        exact E.ctrlB j hj
  · refine WordAt.of_agree (A.growth w hw1 hw) fun i hi ↦ ?_
    have hq : InRange (c.sa + BitVec.ofNat 64 168) 8 (c.sa + BitVec.ofNat 64 168 + BitVec.ofNat 64 i) :=
      Hints.inRange_off0 hi
    have hqS := E.inS (by decide) hq
    exact hs3 _ (fun h ↦ E.snotF hqS (f160 h))
      (not_both_off (o := 168) (k := 8) (o' := 176) (k' := 8) E.base.segNw (by decide) (by decide)
        (.inl le_rfl) hq) fun h ↦ E.tnotS (E.inT (by omega) h) hqS
  · have hw2 : WordAt st2.data.dmem (c.sa + BitVec.ofNat 64 176) 8 nI := WordAt.of_agree hw fun i hi ↦ by
      have hq : InRange (c.sa + BitVec.ofNat 64 176) 8
          (c.sa + BitVec.ofNat 64 176 + BitVec.ofNat 64 i) := Hints.inRange_off0 hi
      exact hs2 _ (not_both_off (o := 176) (k := 8) (o' := 168) (k' := 8) E.base.segNw
        (by decide) (by decide) (.inr le_rfl) hq) fun h ↦ E.tnotS (E.inT (by omega) h)
          (E.inS (by decide) hq)
    have hlt : nI < 2 ^ 64 :=
      lt_of_lt_of_eq (ProverX64V3Clmul.Pool.Fixups.wordAt_lt hw) (by norm_num)
    have := leaf_put O (r := 1) rfl (o := 176) (by decide)
      (v := .bin .sub .W64 (.load 1 176 8) (.lit 1)) rfl
    rwa [show (Sym.bin .sub .W64 (.load 1 176 8) (.lit 1)).eval env =
        BinOp.apply .sub .W64 (BitVec.ofNat 64 nI) (BitVec.ofNat 64 1) by
      show BinOp.apply .sub .W64 (env.load 1 176 8) (BitVec.ofNat 64 1) = _
      rw [ProverAsm.Runtime.X64.Reserve.load_wordAt (by rw [senv_base1]; exact hw2)],
      sub_one_toNat hpos hlt] at this
  · have := fw_put (o := 32) O h0 (by decide) (v := ptrI) rfl
    rwa [hptrI] at this
  · have := fw_put (o := 80) O h0 (by decide) (v := capI) rfl
    rwa [hcapI] at this

/-- **The hit**: the cell's links taken out of the machine, a pass over them. -/
theorem hit_step (P : c.Pre) (hE : c.E.Ok) (hp : Placed code k) {s : SegMem GPow} {p : Nat} {todo : List Nat}
    (h : PopHit c k s p todo st) :
    Eventually c.E.tr (AtElem c k (s.clearLinks p) todo (s.seg.links p)) st := by
  obtain ⟨hpc, x, th, I, rfl, H, hf, hr8, hr9⟩ := h
  have HF := H.inv.held.full
  obtain ⟨hI, hfull⟩ : I ≤ x.h.x.links.mask ∧ (x.h.x.links.ctrl I).toNat < 0x80 := by
    obtain ⟨q, hq, j, hj, hh, rfl⟩ :=
      ProverAsm.Model.Segments.RawTable.probe_some x.h.x.links p _ _ _ _ Nat.and_le_right hf
    simp only [ProverAsm.Model.Segments.RawTable.hit, Bool.and_eq_true, beq_iff_eq] at hh
    exact ⟨Nat.and_le_right, H.probe.fullOf q hq j hj (by
      rw [hh.1]; exact ProverAsm.Model.Segments.RawTable.h2_lt p)⟩
  have hm0 := mask_ne_of_full HF.linksGen hI hfull
  have hTb := tableBlk_mem (h := x.h) hm0
  have hOT := H.inv.offBlk P hTb
  -- The bucket's key and value.
  obtain ⟨mpL, hrep, hget⟩ := HF.seg.links.rep
  obtain ⟨hkey, hmp⟩ := ProverAsm.Model.Segments.RawTable.find_some hrep hf
  have hval : x.s.seg.links p = x.h.x.links.val I := by rw [← hget p, hmp]; rfl
  have hne := HF.seg.links.nonempty I hI hfull
  obtain ⟨lvh, hlv, hlvh⟩ := HF.linkVecs
  have hvh := hlvh I hI hfull
  -- A live block has fewer than `2 ^ 63` bytes.
  have hcap : 4 * (lvh I).cap.toNat < 2 ^ 63 := by
    by_cases hc : (lvh I).cap = 0
    · rw [hc]; decide
    · have hb : ((lvh I).ptr, 4 * (lvh I).cap.toNat) ∈ x.h.blocks := by
        have hl : ((lvh I).ptr, 4 * (lvh I).cap.toNat) ∈ x.h.lv := by
          rw [hlv]
          simp only [linkBlocks, List.mem_flatMap, List.mem_filter, List.mem_range,
            decide_eq_true_eq]
          exact ⟨I, ⟨by omega, hfull⟩, by
            rw [VecHdr.block, ite_eq_right hc]; exact List.mem_singleton_self _⟩
        unfold SegHdrs.blocks
        exact List.mem_append_right _ hl
      exact Nat.lt_trans (H.inv.la.2.2 _ (H.inv.live (List.mem_append_left _ hb))).2.2.2.1 (by decide)
  have E : At c x I (HashTable.RawTable.beforeOf x.h.x.links.mask I) st.data.dmem := by
    refine ⟨hI, Nat.le_of_lt_succ (Nat.mod_lt _ (by omega)), rfl, H.inv.base P, ?_, hOT,
      H.inv.v_blk P (List.mem_append_left _ hTb), H.probe.ctrlB, P.envE,
      fun d' hk hw q hq ↦ H.inv.blkE' P hk hw (fun q hq ↦ hq.imp_right fun hq ↦ ⟨_, hTb, hq⟩) hTb hq⟩
    have := (H.inv.table_off P hm0 (o := 32 * (x.h.x.links.mask + 1) + 0)
      (k := x.h.x.links.mask + 17) (by omega) (by omega)).2.1
    rwa [← ctrl_eq_base, add0] at this
  refine (unlink1 hE hp hpc H E hr8 hr9).bindR fun st1 ⟨hpc1, A1, hr81, hs1⟩ ↦ ?_
  refine (unlink2 hE hp E hpc1 A1 hr81 hs1).bindR fun st2 ⟨hpc2, A2, hb2, hs2⟩ ↦ ?_
  refine (unlink3 hE hp E hpc2 A2 hb2 hs2 hvh hcap fun h0 ↦
    hne (List.length_eq_zero_iff.1 h0)).bindR fun st3 ⟨hpc3, B⟩ ↦ .done _ ?_
  have offF : ∀ q, Foot c.sa x.h x.s c.pg c.pgt c.ga c.n c.gh x.tb q ∨ InRegions (th.block 4) q →
      ¬ InRange c.F 160 q := fun q hq hF ↦ by
    have hs := scratchRet_of_scratch' (P.frame_scratch hF)
    rcases hq with hq | hq
    · exact (H.inv.off P (.inl hs)).2.2 hq
    · exact H.inv.tmp_stack P hq hs
  -- The items: the full bucket counts.
  have hitems : 0 < x.h.x.links.items := by
    refine Nat.pos_of_ne_zero fun h0 ↦ ?_
    have := hrep.items h0 p
    rw [hmp] at this
    cases this
  have hiw : WordAt st.data.dmem (c.sa + BitVec.ofNat 64 176) 8 x.h.x.links.items := by
    have := HF.seg.links.hdr.items
    rwa [show c.sa + 152#64 + 24#64 = c.sa + BitVec.ofNat 64 176 by
      rw [BitVec.add_assoc]; rfl] at this
  obtain ⟨lvh', -, hlvh', hperm, Hs⟩ := SegHeld.eraseLinks H.inv.held (d' := st3.data.dmem) B.kept hI
    hfull
    (fun q hq h1 h2 ↦ B.other q (offF q (.inl hq)) h1 h2) B.ctrlB B.growth (B.items _ hitems hiw)
  rw [hkey] at Hs
  have hvh' := hlvh' I hI hfull
  have hle : (x.h.x.links.val I).length ≤ (lvh' I).cap.toNat := hvh'.2.2.2
  have hvv : lvh I = lvh' I := vecHdr_unique hvh hvh'
  have hcap' : 4 * (lvh' I).cap.toNat < 2 ^ 63 := hvv ▸ hcap
  -- The moved `Vec`'s block: one of the segment's, not the table's.
  have hmB : ∀ b ∈ (lvh' I).block 4, b ∈ x.h.blocks := fun b hb ↦
    hperm.mem_iff.2 (List.mem_append_right _ hb)
  have hTb' : tableBlk x.h ∈ (eraseH x.h I lvh').blocks := tableBlk_mem (h := eraseH x.h I lvh') hm0
  have hbl : x.h.blocks.Pairwise Ap := (List.pairwise_append.1 H.inv.nodup).1
  have hbl' := (hperm.pairwise_iff fun hab ↦ Hints.apart_symm hab).1 hbl
  have hmApT : ∀ b ∈ (lvh' I).block 4, Ap (tableBlk x.h) b := fun b hb ↦
    (List.pairwise_append.1 hbl').2.2 _ hTb' b hb
  have hcT : ∀ {q}, InRange x.h.x.linkCtrl (x.h.x.links.mask + 17) q →
      InRange (tableBlk x.h).1 (tableBlk x.h).2 q := fun {q} hq ↦
    E.inT (o := 0) (k := x.h.x.links.mask + 17) (by omega) (by rwa [add0])
  have h168 : ∀ {q}, InRange (c.sa + 168#64) 16 q → InRange c.sa segBytes q := fun hq ↦
    inRange_of_off (o := 168) (k := 16) E.base.segNw (by decide) hq
  have hagM : ∀ q, InRegions ((lvh' I).block 4) q → st3.data.dmem.get? q = st.data.dmem.get? q := by
    rintro q ⟨b, hb, hqb⟩
    have hOb := H.inv.offBlk P (hmB b hb)
    refine B.other q (offF q (.inl (H.inv.segW_foot (segW_of_blocks ⟨b, hmB b hb, hqb⟩))))
      (fun h ↦ not_inRange_of_apart' E.base.segNw hOb.2.1 hOb.2.2.2 (h168 h) hqb) fun h ↦ ?_
    exact not_inRange_of_apart' hOT.2.1 hOb.2.1 (hmApT b hb) (hcT h) hqb
  have hagT : ∀ q, InRegions (th.block 4) q → st3.data.dmem.get? q = st.data.dmem.get? q := fun q hq ↦ by
    have hnf := (H.inv.off P (.inr hq)).2.2
    exact B.other q (offF q (.inr hq))
      (fun h ↦ hnf (.inl ⟨_, List.mem_cons_self, h168 h⟩))
      (fun h ↦ hnf (H.inv.segW_foot (segW_of_blocks ⟨_, hTb, hcT h⟩)))
  -- The invariant.
  have I3 : SInv c ⟨x.σ, eraseH x.h I lvh', x.s.clearLinks p, x.tb⟩ (th.block 4 ++ (lvh' I).block 4)
      st3.data := by
    refine H.inv.update P (X := fun q ↦ InRange c.F 160 q ∨ InRange (c.sa + 168#64) 16 q ∨
      InRange x.h.x.linkCtrl (x.h.x.links.mask + 17) q) B.kept (fun q hq ↦ ?_) (fun q hq ↦ ?_) Hs rfl
      ⟨rfl, rfl, rfl⟩ (fun e he ↦ he) (List.perm_iff_count.2 fun a ↦ ?_) (B.df.trans H.inv.df)
    · simp only [not_or] at hq
      exact B.other q hq.1 hq.2.1 hq.2.2
    · rcases hq with hq | hq | hq
      · exact .inl (P.frame_scratch hq)
      · exact .inr (.inr (.inl (h168 hq)))
      · exact .inr (.inr (.inr (.inl ⟨_, hTb, hcT hq⟩)))
    · have := hperm.count_eq a
      simp only [List.count_append] at this ⊢
      omega
  have fk : ∀ o n, o + 8 ≤ 32 ∨ (40 ≤ o ∧ o + 8 ≤ 64) → fw c st.data.dmem o n →
      fw c st3.data.dmem o n := fun o n ho h ↦
    fw_agree (fun i h1 h2 ↦ B.frame i (by unfold frameBytes; omega) (by omega)) h
  have hlen : 0 < (x.s.seg.links p).length := by
    rw [hval]; exact List.length_pos_iff.2 hne
  have hrne : x.s.seg.links p ≠ [] := List.length_pos_iff.1 hlen
  refine ⟨by simp only [hrne, ↓reduceIte]; exact hpc3, _, th, lvh' I, x.s.seg.links p, 0, rfl,
    List.drop_zero.symm, I3, B.rsp, B.r14, H.fix.agree fun i hi h ↦ B.frame i hi (by omega),
    H.stack.keep (fun o n ho h ↦ fk o n (by omega) h) hagT,
    ⟨fk 8 _ (by omega) H.lp.1, fk 16 _ (by omega) H.lp.2⟩, hvv ▸ B.ptr, hvv ▸ B.cap,
    by rw [hval]; exact hle, hcap', ?_, fun _ ↦ by rw [hval]; exact B.r12, fun _ ↦ B.r15,
    Nat.zero_le _⟩
  refine VecW.keep (d := st.data.dmem) (fun i hi ↦ ?_) (by rw [hval]; exact hle) hagM
  obtain ⟨-, v, hv, hw⟩ := HF.seg.links.full I hI hfull
  have hv' : v = lvh' I := vecHdr_unique hv hvh'
  subst hv'
  have hi' : i < (x.h.x.links.val I).length := by rwa [← hval]
  have := hw i hi'
  simpa only [hval] using this

end

end ProverX64V3Clmul.Execute.SegWalk.Spread

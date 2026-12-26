module

public import ProverAsm.Runtime.X64.Worker.Body
import all Kraken.X64.Semantics

/-!
# The frame of a function of the start

- `cutS`, `body_match`: the state of a walk at a cut, and that the machine meets it;
- `Words`: words at offsets of a range, carried across a walk (`Moved.words`) and a call (`Back.words`);
- `Frm`: at a cut in the body, RSP, the pushed registers and the return address in the frame, and the bytes that the
  function may not touch; `Frm.entry`, `Frm.walk`, `Frm.back` and `Frm.atRet` take it from the entry to the return, by
  one Boolean on the leaf each; `ws_back`: the function's ranges across a call;
- `Done`: what the caller of the function has back; `Ok.leafFn`: a function that is one walk to its `ret`.
-/

namespace ProverAsm.Runtime.Worker

open NativeRustcX64 ProverAsm.Runtime ProverX64V3Clmul.Runtime ProverAsm.Runtime.Hrk
open NativeRustcX64.Sym hiding toNat_sub_of_le
open ProverX64V3Clmul.KeccakGkr (toNat_sub_of_le toNat_add_of_lt scratchRet_iff scratch_iff)

@[expose] public section

/-- A walk's state at a cut. -/
def cutS (sizes : List Nat) (regs : List (Reg64 × Sym)) (labels : List (Label × Nat)) (aliases : List (Sym × Nat × Int))
    (ro : List Nat) (kn : List Write) (bounds : List (Sym × Nat) := []) : SState :=
  { init sizes regs labels bounds aliases with roRegions := ro, known := kn }

/-- The words at the offsets and sizes `os` of the range at `b`: `f` of the offset. -/
def Words (d : DataMem) (b : BitVec 64) (os : List (Nat × Nat)) (f : Nat → Nat) : Prop :=
  ∀ o ∈ os, WordAt d (b + BitVec.ofNat 64 o.1) o.2 (f o.1)

/-- The offsets of the pushed registers `l` and of the return address in a frame of `F` bytes. -/
def saves (l : List (Nat × Reg64)) (F : Nat) : List (Nat × Nat) := l.map (fun p ↦ (p.1, 8)) ++ [(F, 8)]

/-- What is there: the caller's register, or the return address. -/
def savedAt (m0 : MachineData) (l : List (Nat × Reg64)) (o : Nat) : Nat :=
  match l.lookup o with
  | some r => (reg m0 r).toNat
  | none => (retOf m0).toBitVec.toNat

/-- **A cut in the body** of a function entered at `m0`, RSP at offset `o` of the frame. -/
structure Frm (M : BitVec 64 → Prop) (F B : Nat) (ws : List (BitVec 64 × Nat)) (l : List (Nat × Reg64))
    (m0 : MachineData) (o : Nat) (m : MachineData) : Prop where
  rsp : rspOf m = frameOf m0 F + BitVec.ofNat 64 o
  saved : Words m.dmem (frameOf m0 F) (saves l F) (savedAt m0 l)
  same : ∀ q, M q → ¬ scratch m0 (F + B) q → ¬ InWords ws q → m.dmem.get? q = m0.dmem.get? q

/-- **What the caller has back** at `st`, from a function entered at `m0` that uses `n` bytes of stack and writes `ws`.
-/
structure Done (M : BitVec 64 → Prop) (n : Nat) (ws : List (BitVec 64 × Nat)) (m0 : MachineData) (st : MachineState) :
    Prop where
  pc : st.pc = retOf m0
  rsp : rspOf st.data = rspOf m0 + 8#64
  saved : ∀ r, calleeSaved r = true → reg st.data r = reg m0 r
  same : ∀ q, M q → ¬ scratch m0 n q → ¬ InWords ws q → st.data.dmem.get? q = m0.dmem.get? q

/-- Every word is `0`. -/
def zeros (_ : Nat) : Nat := 0

/-- The leaf's writes to the frame are below the return address. -/
def inFrame (S : SState) (F : Nat) : Bool := S.mem.all fun w ↦ w.r != 0 || decide (w.off + w.n ≤ F)

/-- The entry's leaf: the registers `l` pushed, RSP at `o`. -/
def entryOk (S : SState) (l : List (Nat × Reg64)) (F o : Nat) : Bool :=
  S.reg .rsp == some (.ptr 0 o) && inFrame S F && (l.lookup F).isNone && l.all fun p ↦
    decide (p.1 + 8 ≤ F) && decide (l.lookup p.1 = some p.2) &&
      (List.range 8).all fun i ↦ findWrite 0 (p.1 + i) S.mem == some (.reg p.2, i)

/-- A leaf in the body: the pushed registers not written, RSP at `o`. -/
def bodyOk (S : SState) (l : List (Nat × Reg64)) (F o : Nat) : Bool :=
  S.reg .rsp == some (.ptr 0 o) && inFrame S F && (saves l F).all fun p ↦
    decide (p.1 + p.2 ≤ F + 8) && misses S 0 p.1 p.2

/-- The callee-saved registers. -/
def callee : List Reg64 := [.rbx, .rbp, .r12, .r13, .r14, .r15]

/-- The leaf at the `ret`: the frame popped, the registers `l` reloaded. -/
def retOk (S : SState) (stop : Stop) (l : List (Nat × Reg64)) (F : Nat) : Bool :=
  S.reg .rsp == some (.ptr 0 (F + 8)) && inFrame S F && stop == .ret (.load 0 F 8) && callee.all fun r ↦
    l.any fun p ↦ decide (l.lookup p.1 = some r) && S.reg r == some (.load 0 p.1 8)

/-- The one leaf of a function that keeps its registers without a cut. -/
def leafFnOk (lf : Leaf) (F : Nat) : Bool :=
  lf.S.reg .rsp == some (.ptr 0 (F + 8)) && inFrame lf.S F && lf.stop == .ret (.load 0 F 8) && callee.all fun r ↦
    lf.S.reg r == some (.reg r)

end

public section

/-- A smaller part of the thread's stack. -/
theorem Stk.mono {M : BitVec 64 → Prop} {m : MachineData} {n n' : Nat} (h : Stk M m n)
    (hn : n' ≤ n) : Stk M m n' := by
  have h1 := h.le
  have h2 := h.top
  refine ⟨by omega, h2, h.align, fun q hq ↦ h.own q ?_⟩
  rw [scratchRet_iff (by omega) h2] at hq
  rw [scratchRet_iff h1 h2]
  omega

/-- A 64-bit sum's value. -/
theorem add64 [Kraken.Labels] {env : Env} {a b : Sym} : (Sym.bin .add .W64 a b).eval env = a.eval env + b.eval env := by
  simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]

/-- An address that is a multiple of 16. -/
theorem align_fact [Kraken.Labels] {env : Env} {r o : Nat}
    (h : (env.base r + BitVec.ofInt 64 (o : Int)).toNat % 16 = 0) :
    ((alignFactAt r o 16).1.eval env).toNat < (alignFactAt r o 16).2 := by
  have hv : (alignFactAt r o 16).1.eval env = (env.base r + BitVec.ofInt 64 (o : Int)) &&& 15#64 := by
    show BinOp.apply .and .W64 (env.base r + BitVec.ofInt 64 (o : Int)) (BitVec.ofNat 64 15) = _
    simp only [BinOp.apply, low_W64, ext_W64]
  rw [hv, BitVec.toNat_and, show (15#64).toNat = 2 ^ 4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  show _ < 1
  omega

/-- A 64-bit difference's value. -/
theorem sub64 [Kraken.Labels] {env : Env} {a b : Sym} : (Sym.bin .sub .W64 a b).eval env = a.eval env - b.eval env := by
  simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]

/-- A test of a word against zero: its operand. -/
theorem and64 [Kraken.Labels] {env : Env} {a : Sym} : (Sym.bin .and .W64 a a).eval env = a.eval env := by
  simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
  exact BitVec.and_self

/-- A word at offset `0`. -/
theorem at0 {d : DataMem} {a : BitVec 64} {n v : Nat} (h : WordAt d a n v) : WordAt d (a + BitVec.ofNat 64 0) n v := by
  rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
  exact h

theorem mem_callee {r : Reg64} (h : calleeSaved r = true) : r ∈ callee := by
  cases r <;> first | (cases h; done) | simp [callee]

/-- A library call's return, as a function's. -/
theorem Back.done {M : BitVec 64 → Prop} {S : Nat} {m : MachineData} {st : MachineState} (h : Back M S m st) :
    Done M S [] m st := ⟨h.pc, h.rsp, h.saved, fun q h1 h2 _ ↦ h.same q h1 h2⟩

section
variable {X : Type} [Kraken.Labels] {rt : Runtime} {Pk : PthreadKeys} {H : Hand X}
  {I : OneThread X → OneThread X → Prop}
  {J : X → DataMem → Prop}
  {M0 M : BitVec 64 → Prop} {σ1 : RtState} {d1 : DataMem} {K : X → DataMem → Prop} {c c' : OneThread X}
  {F B : Nat} {m0 m : MachineData} {ws rs : List (BitVec 64 × Nat)} {vars : Nat → BitVec 64} {ret : BitVec 64}
  {l : List (Nat × Reg64)}

/-- **The machine meets a cut's state.** -/
theorem body_match {sizes : List Nat} {regs : List (Reg64 × Sym)} {labels : List (Label × Nat)}
    {aliases : List (Sym × Nat × Int)} {ro : List Nat} {kn : List Write} {bounds : List (Sym × Nat)}
    (hro : ro = List.range' (ws.length + 1) rs.length)
    (hz : RegionsOk sizes ((frameOf m0 F, F + 8) :: (ws ++ rs)))
    (hr : AllOf (fun p ↦ m.regs.get64 p.1 = p.2.eval (bodyEnv m0 F ws rs vars ret m)) regs)
    (hl : AllOf (fun p ↦ (bodyEnv m0 F ws rs vars ret m).base p.2 = (Kraken.Labels.label! p.1).toBitVec) labels)
    (ha : AllOf (fun p ↦ p.1.eval (bodyEnv m0 F ws rs vars ret m) =
      (bodyEnv m0 F ws rs vars ret m).base p.2.1 + BitVec.ofInt 64 p.2.2) aliases)
    (hk : AllOf (fun w ↦ WordAt m.dmem ((bodyEnv m0 F ws rs vars ret m).base w.r + BitVec.ofNat 64 w.off) w.n
      (w.v.eval (bodyEnv m0 F ws rs vars ret m)).toNat) kn)
    (hb : AllOf (fun p ↦ (p.1.eval (bodyEnv m0 F ws rs vars ret m)).toNat < p.2) bounds) :
    Match (bodyEnv m0 F ws rs vars ret m) (cutS sizes regs labels aliases ro kn bounds) m := by
  subst hro
  exact { match_ofMachine_ro (m := m) (ro := List.range' (ws.length + 1) rs.length) hz hr hl hb ha with
    known := fun w hw i hi ↦ (mem_of_allOf hk hw).bytes i hi }

/-- **Words that the leaf's writes miss.** -/
theorem Moved.words {env : Env} {S : SState} (h : Moved M env S c c') (hm : Match env S m) (hwf : env.WFRo) {r : Nat}
    {b : BitVec 64} {sz : Nat} (hb : env.regions[r]? = some (b, sz)) {os : List (Nat × Nat)} {f : Nat → Nat}
    (hS : (os.all fun p ↦ decide (p.1 + p.2 ≤ sz) && misses S r p.1 p.2) = true) (hO : writesOk S = true)
    (hM : ∀ i < sz, M (b + BitVec.ofNat 64 i)) (hw : Words c.st.data.dmem b os f) : Words c'.st.data.dmem b os f := by
  intro o ho
  have h1 := List.all_eq_true.mp hS o ho
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
  exact h.word hm hwf hb h1.1 h1.2 hO (fun i hi ↦ hM _ (by omega)) (hw o ho)

omit [Kraken.Labels] in
/-- **Words above a callee's stack.** -/
theorem words_back {d d' : DataMem} {b : BitVec 64} {sz lo : Nat} {os : List (Nat × Nat)} {f : Nat → Nat}
    (hd : ∀ i < sz, lo ≤ i → d'.get? (b + BitVec.ofNat 64 i) = d.get? (b + BitVec.ofNat 64 i))
    (hS : (os.all fun p ↦ decide (lo ≤ p.1) && decide (p.1 + p.2 ≤ sz)) = true) (hw : Words d b os f) :
    Words d' b os f := by
  intro o ho
  have h1 := List.all_eq_true.mp hS o ho
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
  refine (hw o ho).of_agree fun i hi ↦ ?_
  rw [addr_add]
  exact hd _ (by omega) (by omega)

/-- A byte that a leaf wrote is in the frame or in `ws`. -/
theorem written_in {S : SState} {m' : MachineData} (hm : Match (bodyEnv m0 F ws rs vars ret m) S m')
    (hwf : (bodyEnv m0 F ws rs vars ret m).WFRo) (hS : inFrame S F = true) (hO : writesOk S = true) {q : BitVec 64}
    (hq : Written (bodyEnv m0 F ws rs vars ret m) S q) :
    ((frameOf m0 F).toNat ≤ q.toNat ∧ q.toNat < (frameOf m0 F).toNat + F) ∨ InWords ws q := by
  obtain ⟨w, hw, b, sz, hb, h1, h2⟩ := hq
  have h3 := List.all_eq_true.mp hS w hw
  have h4 := List.all_eq_true.mp hO w hw
  simp only [Bool.or_eq_true, bne_iff_ne, decide_eq_true_eq] at h3
  simp only [Bool.and_eq_true, Bool.not_eq_true', Option.any_eq_true, decide_eq_true_eq] at h4
  obtain ⟨h4, n', hn', h5⟩ := h4
  obtain ⟨b2, hb2⟩ := hm.regions _ _ hn'
  rw [hb] at hb2
  cases hb2
  have hb' : ((frameOf m0 F, F + 8) :: (ws ++ rs))[w.r]? = some (b, sz) := hb
  have hnw : NoWrap b sz := hwf.noWrap _ _ _ hb
  cases hr : w.r with
  | zero =>
    rw [hr] at hb'
    cases hb'
    rcases h3 with h3 | h3
    · exact absurd hr h3
    · exact .inl ⟨by omega, by omega⟩
  | succ r =>
    rw [hr, List.getElem?_cons_succ] at hb'
    have hlt : r < ws.length := by
      refine Classical.byContradiction fun hc ↦ ?_
      have h6 := (List.getElem?_eq_some_iff.mp hb').1
      rw [List.length_append] at h6
      have h7 : w.r ∈ S.roRegions := by
        rw [hm.roRegions]
        show w.r ∈ List.range' (ws.length + 1) rs.length
        rw [List.mem_range'_1]
        omega
      simp [h7] at h4
    rw [List.getElem?_append_left hlt] at hb'
    exact .inr ⟨_, List.mem_of_getElem? hb', (Sym.inRange_iff hnw).mpr ⟨by omega, by omega⟩⟩

/-- The bytes a leaf leaves: off the function's stack and `ws`. -/
theorem same_walk {S : SState} {m' : MachineData} (hk : Stk M m0 (F + B))
    (hm : Match (bodyEnv m0 F ws rs vars ret c.st.data) S m') (hwf : (bodyEnv m0 F ws rs vars ret c.st.data).WFRo)
    (hS : inFrame S F = true) (hO : writesOk S = true) (h : Moved M (bodyEnv m0 F ws rs vars ret c.st.data) S c c')
    {q : BitVec 64} (hq : M q) (h1 : ¬ scratch m0 (F + B) q) (h2 : ¬ InWords ws q) :
    c'.st.data.dmem.get? q = c.st.data.dmem.get? q := h q hq fun hw ↦ by
  have h3 := hk.le
  have hf := frame_toNat hk
  rcases written_in hm hwf hS hO hw with h' | h'
  · rw [scratch_iff h3] at h1
    omega
  · exact h2 h'

/-- **At the entry's leaf.** -/
theorem Frm.entry (hk : Stk M c.st.data (F + B)) {S : SState} {s : MachineState}
    (h : Ok rt Pk H I M0 σ1 d1 M K c) (hs : Setting rt Pk H I M0) (hR : Ranges H M c.st.data (F + B) ws rs)
    (hm : Match (bodyEnv c.st.data F ws rs vars ret c.st.data) S s.data) (ha : After M s c')
    (hv : Moved M (bodyEnv c.st.data F ws rs vars ret c.st.data) S c c') {o : Nat} (hO : writesOk S = true)
    (hS : entryOk S l F o = true) : Frm M F B ws l c.st.data o c'.st.data := by
  have hwf := body_wf (vars := vars) (ret := ret) hs h hk hR
  have hf := frame_toNat hk
  have h1 := hk.le
  simp only [entryOk, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq, Option.isNone_iff_eq_none]
    at hS
  obtain ⟨⟨⟨h3, h4⟩, h5⟩, h6⟩ := hS
  have hb : (bodyEnv c.st.data F ws rs vars ret c.st.data).regions[0]? = some (frameOf c.st.data F, F + 8) := rfl
  refine ⟨(ha.reg hm h3).trans ?_, fun p hp ↦ ?_, fun q hq h7 h8 ↦ same_walk hk hm hwf h4 hO hv hq h7 h8⟩
  · show frameOf c.st.data F + BitVec.ofInt 64 (o : Int) = _
    rw [BitVec.ofInt_natCast]
  · rcases List.mem_append.mp hp with hp | hp
    · obtain ⟨p, hp', rfl⟩ := List.mem_map.mp hp
      obtain ⟨⟨h7, h8⟩, h9⟩ := h6 p hp'
      have := written hm ha hb (o := p.1) (n := 8) (by omega) (v := .reg p.2)
        (fun i hi ↦ h9 i (List.mem_range.mpr hi)) (Nat.lt_of_lt_of_eq (BitVec.isLt _) (by decide))
        fun i hi ↦ frame_own hk (by omega)
      show WordAt _ _ 8 (savedAt c.st.data l p.1)
      rw [savedAt, h8]
      exact this
    · rw [List.mem_singleton] at hp
      subst hp
      show WordAt _ (frameOf c.st.data F + BitVec.ofNat 64 F) 8 (savedAt c.st.data l F)
      rw [savedAt, h5]
      have h0 : frameOf c.st.data F + BitVec.ofNat 64 F = rspOf c.st.data := BitVec.sub_add_cancel _ _
      refine hv.word hm hwf hb (Nat.le_refl _) ?_ hO (fun i hi ↦ frame_own hk (by omega)) ?_
      · refine List.all_eq_true.mpr fun w hw ↦ ?_
        have := List.all_eq_true.mp h4 w hw
        simp only [Bool.or_eq_true, decide_eq_true_eq] at this ⊢
        exact .inl this
      · rw [h0]
        refine wordAt_ret fun i hi ↦ (h.mem _ (.inl ?_)).1
        rw [← h0, addr_add]
        exact frame_own hk (by omega)

/-- **At a leaf in the body.** -/
theorem Frm.walk (hk : Stk M m0 (F + B)) {S : SState} {s : MachineState} {o o' : Nat}
    (hF : Frm M F B ws l m0 o c.st.data)
    (h : Ok rt Pk H I M0 σ1 d1 M K c) (hs : Setting rt Pk H I M0) (hR : Ranges H M m0 (F + B) ws rs)
    (hm : Match (bodyEnv m0 F ws rs vars ret c.st.data) S s.data) (ha : After M s c')
    (hv : Moved M (bodyEnv m0 F ws rs vars ret c.st.data) S c c') (hO : writesOk S = true)
    (hS : bodyOk S l F o' = true) : Frm M F B ws l m0 o' c'.st.data := by
  have hwf := body_wf (vars := vars) (ret := ret) hs h hk hR
  simp only [bodyOk, Bool.and_eq_true, beq_iff_eq] at hS
  obtain ⟨⟨h3, h4⟩, h5⟩ := hS
  refine ⟨(ha.reg hm h3).trans ?_, hv.words hm hwf (r := 0) rfl h5 hO (fun i hi ↦ frame_own hk hi) hF.saved,
    fun q hq h7 h8 ↦ (same_walk hk hm hwf h4 hO hv hq h7 h8).trans (hF.same q hq h7 h8)⟩
  show frameOf m0 F + BitVec.ofInt 64 (o' : Int) = _
  rw [BitVec.ofInt_natCast]

omit [Kraken.Labels] in
/-- The frame is on the function's stack. -/
theorem frame_scr (hk : Stk M m0 (F + B)) {i : Nat} (hi : i < F + 8) :
    scratchRet m0 (F + B) (frameOf m0 F + BitVec.ofNat 64 i) := by
  have h1 := hk.le
  have h2 := hk.top
  have hf := frame_toNat hk
  rw [scratchRet_iff h1 h2, toNat_add_of_lt (by omega)]
  omega

omit [Kraken.Labels] in
/-- The frame is off the function's ranges. -/
theorem frame_ws (hk : Stk M m0 (F + B)) (hR : Ranges H M m0 (F + B) ws rs) {i : Nat} (hi : i < F + 8) :
    ¬ InWords ws (frameOf m0 F + BitVec.ofNat 64 i) := fun ⟨r, hr, hq⟩ ↦ by
  obtain ⟨j, hj, he⟩ := inRange_off hq
  exact hR.off r hr j hj (he ▸ frame_scr hk hi)

omit [Kraken.Labels] in
/-- **The function's ranges across a call** from the body that wrote at most the frame's bytes below `lo`. -/
theorem ws_back (hk : Stk M m0 (F + B)) (hR : Ranges H M m0 (F + B) ws rs)
    (hr : rspOf m = frameOf m0 F + BitVec.ofNat 64 0) {S lo : Nat} {vs : List (BitVec 64 × Nat)} {st : MachineState}
    (hS : S ≤ B) (hd : Done M S vs m st) (hlF : lo ≤ F)
    (hvs : ∀ q, InWords vs q → (frameOf m0 F).toNat ≤ q.toNat ∧ q.toNat < (frameOf m0 F).toNat + lo)
    {r : BitVec 64 × Nat} (hw : r ∈ ws) {i : Nat} (hi : i < r.2) :
    st.data.dmem.get? (r.1 + BitVec.ofNat 64 i) = m.dmem.get? (r.1 + BitVec.ofNat 64 i) := by
  have h1 := hk.le
  have h2 := hk.top
  have hf := frame_toNat hk
  have hr' : (rspOf m).toNat = (frameOf m0 F).toNat := by
    rw [hr, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
  have ho := hR.off r hw i hi
  rw [scratchRet_iff h1 h2] at ho
  refine hd.same _ (hR.own r hw i hi) (fun h3 ↦ ?_) fun h3 ↦ ?_
  · rw [scratch_iff (by omega)] at h3
    omega
  · have := hvs _ h3
    omega

/-- At a call from the body: the callee's entry, and the return address, the others having run. -/
theorem Frm.callPc (hk : Stk M m0 (F + B)) (hF : Frm M F B ws l m0 0 c'.st.data) (h : Ok rt Pk H I M0 σ1 d1 M K c')
    {s : MachineState} (ha : After M s c') {e a : Int64} (hpc : s.pc = e ∧ retOf s.data = a) :
    c'.st.pc = e ∧ retOf c'.st.data = a := by
  refine ⟨ha.pc.trans hpc.1, (ret_keep h ha fun i hi ↦ ?_).trans hpc.2⟩
  have hr : rspOf s.data = frameOf m0 F + BitVec.ofNat 64 0 := by
    rw [← hF.rsp]
    show _ = c'.st.data.regs.get64 .rsp
    rw [ha.regs]
    rfl
  rw [hr, addr_add]
  exact frame_own hk (by omega)

omit [Kraken.Labels] in
/-- **Across a call** from the body, its return address at the frame's lowest word, which wrote at most `ws` and the
frame's bytes `[8, lo)`. -/
theorem Frm.back (hk : Stk M m0 (F + B)) (hF : Frm M F B ws l m0 0 c.st.data) {S lo : Nat}
    {vs : List (BitVec 64 × Nat)} (hS : S ≤ B) (hd : Done M S vs c.st.data c'.st)
    (hlo : ((saves l F).all fun p ↦ decide (lo ≤ p.1) && decide (p.1 + p.2 ≤ F + 8)) = true) (hlF : lo ≤ F)
    (hvs : ∀ q, InWords vs q → InWords ws q ∨ ((frameOf m0 F).toNat ≤ q.toNat ∧ q.toNat < (frameOf m0 F).toNat + lo))
    (hoff : ∀ i < F + 8, ¬ InWords ws (frameOf m0 F + BitVec.ofNat 64 i)) : Frm M F B ws l m0 8 c'.st.data := by
  have h1 := hk.le
  have h2 := hk.top
  have hf := frame_toNat hk
  have hr : (rspOf c.st.data).toNat = (frameOf m0 F).toNat := by
    rw [hF.rsp, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
  refine ⟨?_, words_back (fun i hi hi' ↦ hd.same _ (frame_own hk hi) (frame_off hk hF.rsp (Nat.zero_le _) hi (by omega))
    fun hq ↦ ?_) hlo hF.saved, fun q hq h3 h4 ↦ (hd.same q hq (fun h5 ↦ h3 ?_) fun hq' ↦ ?_).trans (hF.same q hq h3 h4)⟩
  · rw [hd.rsp, hF.rsp, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
  · rcases hvs _ hq with h' | h'
    · exact hoff i hi h'
    · rw [toNat_add_of_lt (by omega)] at h'
      omega
  · rw [scratch_iff (by omega)] at h5
    rw [scratch_iff h1]
    omega
  · rcases hvs q hq' with h' | h'
    · exact h4 h'
    · refine h3 ?_
      rw [scratch_iff h1]
      omega

end

section
variable {X : Type} [Host] {rt : Runtime} {Pk : PthreadKeys} {H : Hand X} {I : OneThread X → OneThread X → Prop}
  {J : X → DataMem → Prop}
  {M0 M : BitVec 64 → Prop} {σ1 : RtState} {d1 : DataMem} {K : X → DataMem → Prop} {c c' : OneThread X}
  {F B k : Nat} {m0 : MachineData} {ws rs : List (BitVec 64 × Nat)} {vars : Nat → BitVec 64} {ret : BitVec 64}
  {l : List (Nat × Reg64)} {tb : BitVec 64} {Post : OneThread X → Prop}

omit [Host] in
/-- The frame's top is the entry's RSP. -/
theorem frame_top : frameOf m0 F + BitVec.ofNat 64 F = rspOf m0 := BitVec.sub_add_cancel _ _

/-- **At the `ret`**: the registers and the return address come from the frame. -/
theorem Frm.atRet (hk : Stk M m0 (F + B)) {lf : Leaf} {s : MachineState} {o : Nat} (hF : Frm M F B ws l m0 o c.st.data)
    (h : Ok rt Pk H I M0 σ1 d1 M K c) (hs : Setting rt Pk H I M0) (hR : Ranges H M m0 (F + B) ws rs)
    (hh : lf.Holds (bodyEnv m0 F ws rs vars ret c.st.data) k s) (ha : After M s c')
    (hv : Moved M (bodyEnv m0 F ws rs vars ret c.st.data) lf.S c c') (hO : writesOk lf.S = true)
    (hS : retOk lf.S lf.stop l F = true) (hl : l.lookup F = none) : Done M (F + B) ws m0 c'.st := by
  have hwf := body_wf (vars := vars) (ret := ret) hs h hk hR
  obtain ⟨cs, S, stop⟩ := lf
  simp only [retOk, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.any_eq_true, decide_eq_true_eq] at hS
  obtain ⟨⟨⟨h3, h4⟩, h5⟩, h6⟩ := hS
  subst h5
  obtain ⟨hm, -, hpc⟩ := hh
  refine ⟨?_, (ha.reg hm h3).trans ?_, fun r hr ↦ ?_, fun q hq h7 h8 ↦
    (same_walk hk hm hwf h4 hO hv hq h7 h8).trans (hF.same q hq h7 h8)⟩
  · have hw := hF.saved (F, 8) (List.mem_append_right _ (List.mem_singleton_self _))
    simp only [savedAt, hl] at hw
    rw [ha.pc, show s.pc = Int64.ofBitVec _ from hpc, load_reg rfl hw]
    exact Int64.ofBitVec_toBitVec _
  · show frameOf m0 F + BitVec.ofInt 64 ((F + 8 : Nat) : Int) = _
    rw [BitVec.ofInt_natCast, ← addr_add, frame_top]
  · obtain ⟨p, hp, h8, h9⟩ := h6 r (mem_callee hr)
    have hw := hF.saved (p.1, 8) (List.mem_append_left _ (List.mem_map.mpr ⟨p, hp, rfl⟩))
    simp only [savedAt, h8] at hw
    exact (ha.reg hm h9).trans (load_reg rfl hw)

/-- **At the `ret` of a function that pushes no register**: they are as at its entry. -/
theorem Frm.atRetKeep (hk : Stk M m0 (F + B)) {lf : Leaf} {s : MachineState} {o : Nat}
    (hF : Frm M F B ws [] m0 o c.st.data) (h : Ok rt Pk H I M0 σ1 d1 M K c) (hs : Setting rt Pk H I M0)
    (hR : Ranges H M m0 (F + B) ws rs) (hh : lf.Holds (bodyEnv m0 F ws rs vars ret c.st.data) k s) (ha : After M s c')
    (hv : Moved M (bodyEnv m0 F ws rs vars ret c.st.data) lf.S c c') (hO : writesOk lf.S = true)
    (hS : leafFnOk lf F = true) (hr : ∀ r, calleeSaved r = true → reg c.st.data r = reg m0 r) :
    Done M (F + B) ws m0 c'.st := by
  have hwf := body_wf (vars := vars) (ret := ret) hs h hk hR
  obtain ⟨cs, S, stop⟩ := lf
  simp only [leafFnOk, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hS
  obtain ⟨⟨⟨h3, h4⟩, h5⟩, h6⟩ := hS
  subst h5
  obtain ⟨hm, -, hpc⟩ := hh
  refine ⟨?_, (ha.reg hm h3).trans ?_, fun r hr' ↦ (ha.reg hm (h6 r (mem_callee hr'))).trans (hr r hr'),
    fun q hq h7 h8 ↦ (same_walk hk hm hwf h4 hO hv hq h7 h8).trans (hF.same q hq h7 h8)⟩
  · have hw : WordAt c.st.data.dmem (frameOf m0 F + BitVec.ofNat 64 F) 8 (retOf m0).toBitVec.toNat :=
      hF.saved (F, 8) (List.mem_singleton_self _)
    rw [ha.pc, show s.pc = Int64.ofBitVec _ from hpc, load_reg rfl hw]
    exact Int64.ofBitVec_toBitVec _
  · show frameOf m0 F + BitVec.ofInt 64 ((F + 8 : Nat) : Int) = _
    rw [BitVec.ofInt_natCast, ← addr_add, frame_top]

/-- **A function that is one walk to its `ret`**, its registers never changed or put back by the walk itself. -/
theorem Ok.leafFn (hs : Setting rt Pk H I M0) (hK : Stable H J K) (h : Ok rt Pk H I M0 σ1 d1 M K c)
    (hk : Stk M c.st.data (F + B)) (hR : Ranges H M c.st.data (F + B) ws rs) {code : List Directive}
    (hp : NativeRustcX64.Placed code k) {jt : List (Nat × Nat)} {cs : List Nat} {S : SState} {lf : Leaf}
    (hw : Sym.run code jt cs 0 S = some [lf])
    (hO : writesOk lf.S = true) (hS : leafFnOk lf F = true) (hpc : c.st.pc = Host.addrOf (k + 0))
    (hm : ∀ ret, Match (bodyEnv c.st.data F ws rs vars ret c.st.data) S c.st.data)
    (cont : ∀ s c' ret, Match (bodyEnv c.st.data F ws rs vars ret c.st.data) lf.S s.data →
      Ok rt Pk H I M0 σ1 d1 M K c' → After M s c' → Done M (F + B) ws c.st.data c'.st →
        Runs rt Pk tb H I J Post c') :
    Runs rt Pk tb H I J Post c := by
  obtain ⟨cs', S', stop⟩ := lf
  simp only [leafFnOk, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hS
  obtain ⟨⟨⟨h3, h4⟩, h5⟩, h6⟩ := hS
  subst h5
  refine h.body hs hK hk hR hp (j := 0) hw ?_ hpc (hm _) fun lf hlf s hh c' hc' ha hv ↦ ?_
  · simp only [stopsAt, List.all_cons, List.all_nil, Bool.and_true]
    exact hO
  rw [List.mem_singleton] at hlf
  subst hlf
  obtain ⟨hm', -, hpc'⟩ := hh
  have hwf := body_wf (vars := vars) (ret := (Host.addrOf (k + 0)).toBitVec) hs h hk hR
  refine cont s c' _ hm' hc' ha ⟨?_, (ha.reg hm' h3).trans ?_, fun r hr ↦ ha.reg hm' (h6 r (mem_callee hr)),
    fun q hq h7 h8 ↦ same_walk hk hm' hwf h4 hO hv hq h7 h8⟩
  · have hmap : Mapped c.st.data.dmem (rspOf c.st.data) 8 := fun i hi ↦ (h.mem _ (.inl (by
      rw [← frame_top (F := F), addr_add]
      exact frame_own hk (by omega)))).1
    have hb0 : (bodyEnv c.st.data F ws rs vars (Host.addrOf (k + 0)).toBitVec c.st.data).base 0 + BitVec.ofNat 64 F =
        rspOf c.st.data := frame_top
    rw [ha.pc, show s.pc = Int64.ofBitVec _ from hpc', load_reg hb0 (wordAt_ret hmap)]
    exact Int64.ofBitVec_toBitVec _
  · show frameOf c.st.data F + BitVec.ofInt 64 ((F + 8 : Nat) : Int) = _
    rw [BitVec.ofInt_natCast, ← addr_add, frame_top]

end

end

end ProverAsm.Runtime.Worker

module

public import ProverAsm.Bus.X64.Table.Prove.Step
public import ProverAsm.Bus.X64.Table.Prove.EqEntry
public import ProverAsm.Bus.X64.BodyKit.InTask
import ProverAsm.Bus.X64.BodyKit.Arith
import ProverAsm.Runtime.X64.Reach
import ProverAsm.Heavy

/-!
# The body of the table sumcheck while `IN_TASK` is set

- `Entry.siteHome`: what the entry says of `IN_TASK` and of a job's vtable, for a dispatch of the body.
- `busy_walk`: `table_walk` there: what the cut keeps and what stays are of the states with the byte cleared (`clr`). `busy_zero`: a leaf that cleared the byte.
-/

namespace ProverAsm.Bus.X64.Table.Prove

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64
open ProverAsm.Contract.Bus ProverAsm.Contract.Prove.Cut ProverAsm.Bus.X64.BodyKit ProverAsm.Model.Table
open ProverAsm.Contract.Bus.Rows (tableCode)
open ProverAsm.Statement.TranscriptTier (VecHdr)
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.KeccakHash LeanVM.Prover

set_option Elab.async false

@[expose] public section

/-- The address of `IN_TASK`. -/
abbrev itOf [Kraken.Labels] (c : TCall) : BitVec 64 := c.tb + addrOf inTaskDtpoffLabel

end

public section

section
variable [Kraken.Labels] {c : TCall}

/-- **The entry gives what a dispatch of the body asks** of `IN_TASK` and of the job's vtable. -/
theorem Entry.siteHome (he : Entry c) {v : Label × Label} (hv : v ∈ tableVtables) : SiteHome c.S c.σ c.T c.pool c.wp c.tb c.cell c.sc c.a.ps.proofBlock (ownWrites c) c.m0 v.1 := by
  have E := he.eqEntry
  have hm : ∀ r ∈ [(addrOf v.1, vtableCall + 8)], r ∈ consts := fun r hr ↦ by
    rw [List.mem_singleton.mp hr]
    exact List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨(v.1, vtableCall + 8), List.mem_map.mpr ⟨v, List.mem_append_left _ hv, rfl⟩, rfl⟩))
  exact ⟨E.task.1, E.task.2.2, E.task.2.1, E.panic, he.ro.sub fun r hr ↦ List.mem_append_right _ (hm r hr), he.off_shared fun r hr ↦ List.mem_append_right _ (hm r hr)⟩

omit [Kraken.Labels] in
/-- The one byte of `IN_TASK`. -/
theorem task_byte {a q : BitVec 64} (h : InRange a 1 q) : q = a := by
  have := (eq_add_off (a := a) (q := q)).symm
  have h0 : (q - a).toNat = 0 := by have : (q - a).toNat < 1 := h; omega
  rwa [h0, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at this

end

section
variable [Host] {c : TCall} {σ' : RtState} {lines : Nat → BitVec 64 × Nat} {own : List (BitVec 64 × Nat)} {k : Nat} {A : Cut2} {s0 st : MachineState} {R : MachineState → Prop} {rs : List (BitVec 64 × Nat)}
  {m m' : MachineData} {L : List (Nat × Nat)}

/-- `IN_TASK` as a region of a template. -/
theorem task_seen (H : HomeC c) {d : DataMem} (hi : (d.get? (itOf c)).isSome) : Seen c.S c.m0 d (itOf c, 1) :=
  ⟨Nat.one_pos, by unfold NoWrap; have := (itOf c).isLt; simp only; omega, fun j hj ↦ by
    obtain rfl : j = 0 := by simp only at hj; omega
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]; exact hi, fun q hq hx ↦ H.taskOff.1 (by rw [task_byte hq] at hx; exact hx)⟩

omit [Host] in
/-- **The same memory and RBP.** -/
theorem stay_eq {bs : List (BitVec 64 × Nat)} (hb : reg m' .rbp = reg m .rbp) (hm : ∀ q, m'.dmem.get? q = m.dmem.get? q) : Stay c [] bs m m' := ⟨hb, fun _ _ _ ↦ hm _, fun _ _ q _ ↦ hm q, fun q _ ↦ hm q⟩

/-- A step of a stretch while `IN_TASK` is set, which writes the frame alone. -/
theorem Stay.task (H : HomeC c) {f : Nat} {own : List (BitVec 64 × Nat)} (hk : KeptC c f σ' lines own (clr (itOf c) m)) (hb : reg m' .rbp = reg m .rbp)
    (hf : FrSame c.m0 L (clr (itOf c) m).dmem (clr (itOf c) m').dmem) (hs : ∀ q, ¬ scratchRet c.m0 c.S q → (clr (itOf c) m').dmem.get? q = (clr (itOf c) m).dmem.get? q) :
    Stay c L own (clr (itOf c) m) (clr (itOf c) m') := Stay.quiet H hk hb hf hs

/-- A word of the frame is not at `IN_TASK`. -/
theorem frame_busy (H : HomeC c) {o v : Nat} (ho : o < 3833) : FW c (clr (itOf c) m) o v ↔ FW c m o v :=
  clr_word fun j hj e ↦ H.taskOff.1 (show scratchRet c.m0 c.S (itOf c) by rw [← e]; show scratchRet _ _ (gf c.m0 o + _); rw [← gf_add]; exact H.slot_stk (Nat.lt_of_lt_of_le (show o + j < 3840 by omega) (Nat.le_add_right 3840 48)))

/-- **A walk while `IN_TASK` may be set**, from a template whose first registers are RSP and RBP. Region `j` is `IN_TASK`, or there is none. The leaves may write the first `w.2` bytes of region `w.1`, `V`, which is in the
held blocks, none of `bs`. -/
theorem busy_walk_own (j : Nat) (w : Nat × Nat) {V : BitVec 64 → Prop} {bs : List (BitVec 64 × Nat)} (hbs : ∀ b ∈ bs, b ∈ own ∧ ∀ q, InRange b.1 b.2 q → ¬ V q) (H : HomeC c) (h : KeptC c (depth c.m0) σ' lines own (clr (itOf c) st.data)) (hi : (st.data.dmem.get? (itOf c)).isSome) (hbp : reg st.data .rbp = rspOf c.m0 - 8#64) (hpl : Placed tableCode k)
    {vs : List (BitVec 64)} {jt : List (Nat × Nat)} {cuts : List Nat} {lv : List Leaf} (hw : run tableCode jt cuts A.i A.S = some lv) (hrs : A.regions (gh c vs) = frameReg c.m0 :: rs)
    (hr : AllOf (Seen c.S c.m0 st.data.dmem) rs) (hp : SepRo A.ro 1 rs) (hj : ∀ r, (A.regions (gh c vs))[j]? = some r → r = (itOf c, 1))
    (hw2 : ∀ r, (A.regions (gh c vs))[w.1]? = some r → w.2 ≤ r.2 ∧ ∀ q, InRange r.1 w.2 q → V q) (hV : ∀ q, V q → InRegions own q) (hpc : st.pc = Host.addrOf (k + A.i)) {rg : List (Reg64 × Sym)}
    (hA : A.regs = (.rsp, .ptr 0 8) :: (.rbp, .var 18) :: rg) (hregs : AllOf (fun p : Reg64 × Sym ↦ reg st.data p.1 = p.2.eval (A.envAt k (gh c vs) st.data)) rg)
    (hwords : AllOf (fun w : Write ↦ ByteWord st.data.dmem ((A.envAt k (gh c vs) st.data).base w.r + BitVec.ofNat 64 w.off) w.n (w.v.eval (A.envAt k (gh c vs) st.data))) A.words)
    (hlab : AllOf (fun p : Label × Nat ↦ (A.envAt k (gh c vs) st.data).base p.2 = (Kraken.Labels.label! p.1).toBitVec) A.labels)
    (hal : AllOf (fun p : Sym × Nat × Int ↦ p.1.eval (A.envAt k (gh c vs) st.data) = (A.envAt k (gh c vs) st.data).base p.2.1 + BitVec.ofInt 64 p.2.2) A.aliases)
    (hv : ∀ p ∈ A.vregs, VecOk (A.envAt k (gh c vs) st.data) p.2 (st.data.zmms.get512 p.1)) (hb : ∀ p ∈ A.bounds, (p.1.eval (A.envAt k (gh c vs) st.data)).toNat < p.2)
    (hret : AllOf (fun lf ↦ lf.stop.RetOk (A.envAt k (gh c vs) st.data) k) lv) (hs : Reaches s0 st)
    (cont : AllOf (fun lf ↦ ∃ o lim f', (TaskLeaf lf.S j w o lim && decide (lf.S.reg .rbp = some (.var 18))) = true ∧ o + f' = depth c.m0 + 8 ∧ ∀ st1, lf.Holds (A.envAt k (gh c vs) st.data) k st1 → Reaches s0 st1 →
      KeptC c f' σ' lines own (clr (itOf c) st1.data) → (st1.data.dmem.get? (itOf c)).isSome → Stay c lim bs (clr (itOf c) st.data) (clr (itOf c) st1.data) →
      (∀ q, ¬ scratchRet c.m0 c.S q → ¬ V q → (clr (itOf c) st1.data).dmem.get? q = (clr (itOf c) st.data).dmem.get? q) → Eventually (step1 Host.exe) R st1) lv) :
    Eventually (step1 Host.exe) R st := by
  refine task_walk H h hi hpl hw hrs (fun r hm ↦ mem_of_allOf hr hm) hp hj hw2 hV hpc (fun p hm ↦ ?_) (fun w hm ↦ mem_of_allOf hwords hm) (fun p hm ↦ mem_of_allOf hlab hm) (fun p hm ↦ mem_of_allOf hal hm) hv hb hret hs
    (allOf_imp (fun lf hc ↦ ?_) lv cont)
  · rw [hA] at hm
    rcases List.mem_cons.mp hm with rfl | hm
    · exact (h.rsp.trans H.gf0.symm).trans (frame_ptr H hrs 0).symm
    rcases List.mem_cons.mp hm with rfl | hm
    · exact hbp
    · exact mem_of_allOf hregs hm
  · obtain ⟨o, lim, f', hq, ho, hc⟩ := hc
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hq
    exact ⟨o, lim, f', hq.1, ho, fun st1 hl hr1 hk hx hf hs1 ↦ hc st1 hl hr1 hk hx ⟨(tmpl_reg hl hq.2).trans hbp.symm, hf, fun b hb q hx ↦ hs1 q (h.own_stk H (hbs b hb).1 hx) ((hbs b hb).2 q hx),
      fun q hx ↦ hs1 q (fun hy ↦ H.stk_blocks hy (inl_reg hx)) fun hy ↦ let ⟨_, hb, hin⟩ := hV q hy; h.own_rw H hb hin hx⟩ hs1⟩

/-- **A walk while `IN_TASK` may be set**, from a template whose first registers are RSP and RBP. Region `j` is `IN_TASK`, or there is none. -/
theorem busy_walk (j : Nat) (H : HomeC c) (h : KeptC c (depth c.m0) σ' lines own (clr (itOf c) st.data)) (hi : (st.data.dmem.get? (itOf c)).isSome) (hbp : reg st.data .rbp = rspOf c.m0 - 8#64) (hpl : Placed tableCode k)
    {vs : List (BitVec 64)} {jt : List (Nat × Nat)} {cuts : List Nat} {lv : List Leaf} (hw : run tableCode jt cuts A.i A.S = some lv) (hrs : A.regions (gh c vs) = frameReg c.m0 :: rs)
    (hr : AllOf (Seen c.S c.m0 st.data.dmem) rs) (hp : SepRo A.ro 1 rs) (hj : ∀ r, (A.regions (gh c vs))[j]? = some r → r = (itOf c, 1)) (hpc : st.pc = Host.addrOf (k + A.i)) {rg : List (Reg64 × Sym)}
    (hA : A.regs = (.rsp, .ptr 0 8) :: (.rbp, .var 18) :: rg) (hregs : AllOf (fun p : Reg64 × Sym ↦ reg st.data p.1 = p.2.eval (A.envAt k (gh c vs) st.data)) rg)
    (hwords : AllOf (fun w : Write ↦ ByteWord st.data.dmem ((A.envAt k (gh c vs) st.data).base w.r + BitVec.ofNat 64 w.off) w.n (w.v.eval (A.envAt k (gh c vs) st.data))) A.words)
    (hlab : AllOf (fun p : Label × Nat ↦ (A.envAt k (gh c vs) st.data).base p.2 = (Kraken.Labels.label! p.1).toBitVec) A.labels)
    (hal : AllOf (fun p : Sym × Nat × Int ↦ p.1.eval (A.envAt k (gh c vs) st.data) = (A.envAt k (gh c vs) st.data).base p.2.1 + BitVec.ofInt 64 p.2.2) A.aliases)
    (hv : ∀ p ∈ A.vregs, VecOk (A.envAt k (gh c vs) st.data) p.2 (st.data.zmms.get512 p.1)) (hb : ∀ p ∈ A.bounds, (p.1.eval (A.envAt k (gh c vs) st.data)).toNat < p.2)
    (hret : AllOf (fun lf ↦ lf.stop.RetOk (A.envAt k (gh c vs) st.data) k) lv) (hs : Reaches s0 st)
    (cont : AllOf (fun lf ↦ ∃ o lim f', (TaskLeaf lf.S j (0, 0) o lim && decide (lf.S.reg .rbp = some (.var 18))) = true ∧ o + f' = depth c.m0 + 8 ∧ ∀ st1, lf.Holds (A.envAt k (gh c vs) st.data) k st1 → Reaches s0 st1 →
      KeptC c f' σ' lines own (clr (itOf c) st1.data) → (st1.data.dmem.get? (itOf c)).isSome → Stay c lim own (clr (itOf c) st.data) (clr (itOf c) st1.data) → Eventually (step1 Host.exe) R st1) lv) :
    Eventually (step1 Host.exe) R st := by
  exact busy_walk_own j (0, 0) (V := fun _ ↦ False) (fun _ hb ↦ ⟨hb, fun _ _ h ↦ h⟩) H h hi hbp hpl hw hrs hr hp hj (fun _ _ ↦ ⟨Nat.zero_le _, fun _ h ↦ absurd h (Nat.not_lt_zero _)⟩) (fun _ h ↦ h.elim) hpc hA hregs hwords hlab hal hv hb
    hret hs (allOf_imp (fun _ ⟨o, lim, f', h1, h2, h3⟩ ↦ ⟨o, lim, f', h1, h2, fun st1 a1 a2 a3 a4 a5 _ ↦ h3 st1 a1 a2 a3 a4 a5⟩) lv cont)

/-- **A leaf that cleared `IN_TASK`**, region `j`. -/
theorem busy_zero {g : Nat → BitVec 64} {lf : Leaf} {st1 : MachineState} (hl : lf.Holds (A.envAt k g st.data) k st1) {j : Nat} (hj : (A.regions g)[j]? = some (itOf c, 1)) (hw : ProverX64V3Clmul.Runtime.wroteAt j 0 1 (.lit 0) lf.S.mem = true) :
    st1.data.dmem.get? (itOf c) = some 0 := by
  have h := hl.1.bytesAt_write hj (Nat.le_refl 1) (ProverX64V3Clmul.Runtime.wroteAt_get hw) 0 (by rw [List.length_map, List.length_range]; exact Nat.one_pos)
  rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, BitVec.add_zero] at h
  rw [h, List.getElem_map, List.getElem_range]
  exact congrArg some (show Sym.byteOf 0#64 0 = (0 : UInt8) by decide)

end

end

#guard_axioms Entry.siteHome
#guard_axioms busy_walk
#guard_axioms busy_zero

end ProverAsm.Bus.X64.Table.Prove

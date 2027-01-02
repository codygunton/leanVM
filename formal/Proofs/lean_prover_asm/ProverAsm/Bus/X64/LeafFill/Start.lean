module

public import ProverAsm.Bus.X64.LeafFill.Pow
public import ProverAsm.Bus.X64.LeafFill.Data

/-!
# `LeafBlock::fill`: the entry, the ones and the four powers

`start`: from the entry to the four powers (`pw`), the slots past the block's rows holding the scalar one (`x1`).
-/

namespace ProverAsm.Bus.X64.LeafFill

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters ProverAsm.Field.Lanes
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Contract.Bus.Callees
open ProverAsm.Model.Bus.Leaves (fillOnes)
open ProverX64V3Clmul.Bus.LeafBlockFill (code)
open ProverX64V3Clmul.Pool.GPowers (powAcc gWord gWord_eq_powAcc)
open ProverAsm.Bus.X64.LayoutTables (GotSlots.byte bytes_of_usizeAt E_toBytes_length)

set_option Elab.async false

@[expose] public section

/-- The output after the ones: those from slot `n` to `j`. -/
abbrev Ctx.ones (x : Ctx) (j : Nat) : Array (Option E) := fillOnes x.out x.n j

/-- The facts of the ones' loop, slot `j` next. -/
def OnesQ (x : Ctx) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ j, x.n ≤ j ∧ j < x.N ∧ g 4 = reg x.m0 .rsi ∧ g 30 = BitVec.ofNat 64 x.n ∧ g 31 = BitVec.ofNat 64 (24 * j) ∧ g 32 = BitVec.ofNat 64 (24 * x.N) ∧
    g 33 = x.op + BitVec.ofNat 64 (24 * j) ∧ SlotsAt d.dmem x.op (x.ones j)

/-- The ones are done. -/
def F1 (x : Ctx) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  g 4 = reg x.m0 .rsi ∧ g 30 = BitVec.ofNat 64 x.n ∧ SlotsAt d.dmem x.op (x.ones x.N)

def F2 (x : Ctx) (g : Nat → BitVec 64) (d : MachineData) : Prop := F1 x g d ∧ g 54 = gWord x.z0
def F3 (x : Ctx) (g : Nat → BitVec 64) (d : MachineData) : Prop := F2 x g d ∧ g 55 = gWord (x.z0 + 1)
def F4 (x : Ctx) (g : Nat → BitVec 64) (d : MachineData) : Prop := F3 x g d ∧ g 56 = gWord (x.z0 + 2)
def PwQ (x : Ctx) (g : Nat → BitVec 64) (d : MachineData) : Prop := F4 x g d ∧ g 57 = gWord (x.z0 + 3)

end

public section

theorem nib64_0 : ∀ i (h : i < 8), (Statement.Bus.reduceNibbles64[i]'(by simp [Statement.Bus.reduceNibbles64]; omega)) =
    byteOf (BitVec.ofNat 64 tabG0) i := by decide +kernel
theorem nib64_1 : ∀ i (h : i < 8), (Statement.Bus.reduceNibbles64[8 + i]'(by simp [Statement.Bus.reduceNibbles64]; omega)) =
    byteOf (BitVec.ofNat 64 tabG1) i := by decide +kernel

/-- A word of a constant's bytes. -/
def wordOk (bs : List UInt8) (o v : Nat) : Bool := (List.range 8).all fun i ↦ bs[o + i]? == some (byteOf (BitVec.ofNat 64 v) i)

theorem wordOk_at {d : DataMem} {a : BitVec 64} {bs : List UInt8} (h : BytesAt d a bs) {o v : Nat} (hw : wordOk bs o v = true)
    {i : Nat} (hi : i < 8) : d.get? (a + BitVec.ofNat 64 (o + i)) = some (byteOf (BitVec.ofNat 64 v) i) := by
  have := List.all_eq_true.mp hw i (List.mem_range.mpr hi)
  rw [beq_iff_eq, List.getElem?_eq_some_iff] at this
  obtain ⟨hl, he⟩ := this
  rw [h _ hl, he]

section
variable [Host] {k : Nat} {x : Ctx} {g : Nat → BitVec 64} {st : MachineState}

/-- **The entry.** -/
theorem entry_at (hx : Ok x) : At k x none entry (fun _ _ ↦ True) (entryG x.m0 320 labs) ⟨x.m0, Host.addrOf k⟩ := by
  have hlab : ∀ j, 18 ≤ j → j < 24 → entryG x.m0 320 labs j = Ctx.lab j := fun j h1 h2 ↦ by
    have : j = 18 ∨ j = 19 ∨ j = 20 ∨ j = 21 ∨ j = 22 ∨ j = 23 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  have h17 : entryG x.m0 320 labs 17 = x.fb := entryG_low (by decide)
  have h5 : entryG x.m0 320 labs 5 = reg x.m0 .rdi := (entryG_low (by decide)).trans (fixedG_reg x.m0 320 .rdi)
  have hrs : entry.rs = rs0 := by decide
  have h8 : ∀ {r b len}, (entry.regions (entryG x.m0 320 labs))[r]? = some (b, len) →
      r < 8 ∧ InK x (kindOf [] r) b len ∧ 0 < len := fun {r b len} h ↦ by
    have h' := h
    rw [Cut.regions_get, hrs, ← List.getElem?_map] at h
    have hr : r < 8 := by
      have := (List.getElem?_eq_some_iff.mp h).1
      simpa [rs0] using this
    exact ⟨hr, base_inK hx hlab h17 h5 hr h⟩
  have hwf : (entry.envAt k (entryG x.m0 320 labs) x.m0).WFRo := by
    refine ⟨fun r b n hr ↦ (h8 hr).2.1.1, fun r b n hr i hi ↦ ?_, fun r r' b b' n n' hro hne hr hr' ↦ ?_⟩
    · obtain ⟨h1, h2, -⟩ := h8 hr
      have := h2.2 i hi
      unfold kindOf at this
      split at this
      · exact stack_mapped hx.pre.1 (hx.frm_stack this)
      · exact (hx.rd this).1
    · obtain ⟨h1, h2, h3⟩ := h8 hr
      obtain ⟨h4, h5, h6⟩ := h8 hr'
      have hro' : r ∉ [1, 2, 3, 4, 5, 6, 7] := hro
      have h0 : r = 0 := by simp at hro'; omega
      subst h0
      refine inK_apart hx ?_ h3 h6 h2 h5
      have : r' ≠ 0 := fun e ↦ hne e.symm
      simp [kindOf, this, h4]
  have hbase : ∀ r < 8, (entry.envAt k (entryG x.m0 320 labs) x.m0).base r =
      (((rs0.map fun p ↦ (entryG x.m0 320 labs p.1, p.2))[r]?).map (·.1)).getD 0 := fun r hr ↦ by
    unfold Env.base
    rw [base_region (by rw [hrs]; rfl) hr]
  have hro : ∀ t ∈ leafFillRodata, BytesAt x.m0.dmem (addrOf t.1) t.2 := fun t ht ↦ (hx.ro t ht).1
  have e0 := hro _ (List.mem_cons_self ..)
  have e1 := hro _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  have e2 := hro _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
  have e3 := hro _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))))
  have got : ∀ l ∈ runtimeSyms, ∀ i < 8, x.m0.dmem.get? (gotAddr l + BitVec.ofNat 64 i) =
      some (byteOf (Kraken.label! l).toBitVec i) := fun l hl i hi ↦ GotSlots.byte hx.pre.2.2.2.2.1 hl hi
  refine ⟨At2.toRel (At2.entry2b (bd := labB) hwf (fun w hw i hi ↦ ?_) (fun r b n hr i hi ho ↦ ?_)
    (labB_ok (k := k) (A := entry) hx (by rw [hrs]; rfl) hlab h17) ?_), fun r b n hr i hi ↦ ?_⟩
  · have b2 : (entry.envAt k (entryG x.m0 320 labs) x.m0).base 2 = addrOf ".LCPI382_0" := hbase 2 (by decide)
    have b3 : (entry.envAt k (entryG x.m0 320 labs) x.m0).base 3 = addrOf ".LCPI382_1" := hbase 3 (by decide)
    have b4 : (entry.envAt k (entryG x.m0 320 labs) x.m0).base 4 = addrOf ".LCPI382_2" := hbase 4 (by decide)
    have b5 : (entry.envAt k (entryG x.m0 320 labs) x.m0).base 5 = addrOf oneL := hbase 5 (by decide)
    have b6 : (entry.envAt k (entryG x.m0 320 labs) x.m0).base 6 = gotAddr "posix_memalign" := hbase 6 (by decide)
    have b7 : (entry.envAt k (entryG x.m0 320 labs) x.m0).base 7 = gotAddr "free" := hbase 7 (by decide)
    simp only [labW, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only at hi ⊢
    · exact (congrArg (fun b ↦ x.m0.dmem.get? (b + _)) b2).trans (wordOk_at e0 (by decide +kernel) hi)
    · exact (congrArg (fun b ↦ x.m0.dmem.get? (b + _)) b2).trans (wordOk_at e0 (by decide +kernel) hi)
    · exact (congrArg (fun b ↦ x.m0.dmem.get? (b + _)) b3).trans (wordOk_at e1 (by decide +kernel) hi)
    · exact (congrArg (fun b ↦ x.m0.dmem.get? (b + _)) b3).trans (wordOk_at e1 (by decide +kernel) hi)
    · exact (congrArg (fun b ↦ x.m0.dmem.get? (b + _)) b3).trans (wordOk_at e1 (by decide +kernel) hi)
    · exact (congrArg (fun b ↦ x.m0.dmem.get? (b + _)) b3).trans (wordOk_at e1 (by decide +kernel) hi)
    · exact (congrArg (fun b ↦ x.m0.dmem.get? (b + _)) b4).trans (wordOk_at e2 (by decide +kernel) hi)
    · exact (congrArg (fun b ↦ x.m0.dmem.get? (b + _)) b4).trans (wordOk_at e2 (by decide +kernel) hi)
    · exact (congrArg (fun b ↦ x.m0.dmem.get? (b + _)) b5).trans (wordOk_at e3 (by decide +kernel) hi)
    · exact (congrArg (fun b ↦ x.m0.dmem.get? (b + _)) b5).trans (wordOk_at e3 (by decide +kernel) hi)
    · rw [Nat.zero_add]
      exact (congrArg (fun b ↦ x.m0.dmem.get? (b + _)) b6).trans (got _ (by simp [runtimeSyms]) i hi)
    · rw [Nat.zero_add]
      exact (congrArg (fun b ↦ x.m0.dmem.get? (b + _)) b7).trans (got _ (by simp [runtimeSyms]) i hi)
  · obtain ⟨h1, h2, -⟩ := h8 hr
    have h := h2.2 i hi
    unfold kindOf at h
    split at h
    · rcases ho with ho | ho
      · exact hx.pre.2.2.2.1 _ (hx.frm_stack h) ho
      · have := (lowStack_nat hx.pre.1 hx.frame).mp ho
        have hfb := hx.fb_nat.1
        simp only [KB] at h
        omega
    · rcases ho with ho | ho
      · exact (hx.rd h).2.1 ho
      · exact (hx.rd h).2.2.1 (lowStack_ret hx.pre.1 hx.frame ho)
  · exact ⟨⟨hlab, x.σ0, ⟨hx.df, hx.pre.2.1, hx.pre.2.2.1, .refl hx.pre.2.2.2.2.1, fun _ h ↦ .inl h, fun _ _ h ↦ h⟩, rfl⟩, trivial⟩
  · obtain ⟨h1, h2, -⟩ := h8 hr
    have h := h2.2 i hi
    unfold kindOf at h
    split at h
    · exact .inl h
    · refine .inr (.inl ⟨?_, h⟩)
      show r ∈ [1, 2, 3, 4, 5, 6, 7]
      simp; omega

/-! ## The block -/

variable {bf : Option (BitVec 64)} {A : Cut2} {Q : (Nat → BitVec 64) → MachineData → Prop}

/-- A region that is the block. -/
theorem blk_region (hA : At k x bf A Q g st) (h : A.rs.take 8 = rs0) {d : MachineData} :
    (A.envAt k g d).regions[1]? = some (reg x.m0 .rdi, 88) := by
  rw [base_region h (by decide), ← hA.g5]; rfl

theorem rd_bytes (hx : Ok x) (hA : At k x bf A Q g st) (h : A.rs.take 8 = rs0) (hd : ∀ q ∈ A.dirty, q = (0, 0, 320)) {a : BitVec 64}
    {n : Nat} (hin : ∀ i < n, x.inputs (a + BitVec.ofNat 64 i)) {o : Nat} {l : List UInt8} (hl : o + l.length ≤ n)
    (hb : BytesAt x.m0.dmem (off a o) l) : BytesAt st.data.dmem (off a o) l := fun i hi ↦ by
  rw [hA.rd_kept hx h hd (.inl ?_)]
  · exact hb i hi
  · unfold off
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact hin _ (by omega)

theorem rd_usize (hx : Ok x) (hA : At k x bf A Q g st) (h : A.rs.take 8 = rs0) (hd : ∀ q ∈ A.dirty, q = (0, 0, 320)) {a : BitVec 64}
    {n : Nat} (hin : ∀ i < n, x.inputs (a + BitVec.ofNat 64 i)) {o v : Nat} (hl : o + 8 ≤ n)
    (hb : UsizeAt x.m0.dmem (off a o) v) : UsizeAt st.data.dmem (off a o) v :=
  ⟨hb.1, rd_bytes hx hA h hd hin (by simpa [LeanVM.Protocol.KeccakHash.wordBytes] using hl) hb.2⟩

/-- **A `usize` of the block**, loaded at a cut. -/
theorem load_blk (hx : Ok x) (hA : At k x bf A Q g st) (h : A.rs.take 8 = rs0) (hd : ∀ q ∈ A.dirty, q = (0, 0, 320)) {o v : Nat}
    (ho : o + 8 ≤ 88) (hb : UsizeAt x.m0.dmem (off (reg x.m0 .rdi) o) v) :
    (Sym.load 1 o 8).eval (A.envAt k g st.data) = BitVec.ofNat 64 v :=
  load_nat (blk_region hA h) (rd_usize hx hA h hd hx.blkIn ho hb)

/-! ## The ones -/

theorem g2_eq (hA : At k x bf A Q g st) : g 2 = reg x.m0 .rcx := hA.fixed.regs .rcx
theorem g3_eq (hA : At k x bf A Q g st) : g 3 = x.op := hA.fixed.regs .rdx
theorem g4_eq (hA : At k x bf A Q g st) : g 4 = reg x.m0 .rsi := hA.fixed.regs .rsi

/-- The output's bytes are fewer than `2^64`. -/
theorem Ok.N_lt (hx : Ok x) : 24 * x.N < 2 ^ 64 := by
  have h : NoWrap x.op (24 * x.N) := hx.slots.1
  unfold NoWrap at h
  omega

/-- The rows that the code computes. -/
theorem nS_eval (hx : Ok x) (hA : At k x bf entry Q g st) :
    nS.eval (entry.envAt k g st.data) = BitVec.ofNat 64 x.n ∧
      (SBool.or (.cmp .ult .W64 (.var 2) realS) (.cmp .eq .W64 (.var 2) realS)).eval (entry.envAt k g st.data) = decide (x.n = x.N) := by
  have hr : (Sym.load 1 48 8).eval (entry.envAt k g st.data) = BitVec.ofNat 64 x.lb.rows :=
    load_blk hx hA (by decide) (by decide) (by decide) hx.blk.2.2.2.2.1
  have hrl := hx.blk.2.2.2.2.1.1
  have h2 : (g 2).toNat = x.N := by rw [g2_eq hA]; exact hx.len
  have h4 : (g 4).toNat = x.z0 := by rw [g4_eq hA]; exact hx.z0
  have hr' : realS.eval (entry.envAt k g st.data) = BitVec.ofNat 64 (x.lb.rows - x.z0) := by
    show (if (!(CmpOp.apply .ult .W64 ((Sym.load 1 48 8).eval (entry.envAt k g st.data)) (g 4))) = true then
      BinOp.apply .sub .W64 ((Sym.load 1 48 8).eval (entry.envAt k g st.data)) (g 4) else BitVec.ofNat 64 0) = _
    rw [hr, ult64, sub64, nat64 hrl, h4]
    by_cases hlt : x.lb.rows < x.z0
    · rw [decide_eq_true hlt, show x.lb.rows - x.z0 = 0 by omega]; rfl
    · rw [decide_eq_false hlt]
      simp only [Bool.not_false, ite_true]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_sub, nat64 hrl, nat64 (by omega), h4]
      omega
  have hN : x.N < 2 ^ 64 := by have := hx.N_lt; omega
  constructor
  · show (if CmpOp.apply .ult .W64 (g 2) (realS.eval (entry.envAt k g st.data)) = true then g 2 else
      realS.eval (entry.envAt k g st.data)) = _
    rw [hr', ult64, nat64 (by omega), h2]
    by_cases hlt : x.N < x.lb.rows - x.z0
    · rw [decide_eq_true hlt, ite_eq_left rfl, show x.n = x.N by show min _ _ = _; omega]
      exact BitVec.eq_of_toNat_eq (by rw [h2, nat64 hN])
    · rw [decide_eq_false hlt, ite_eq_right (by decide), show x.n = x.lb.rows - x.z0 by show min _ _ = _; omega]
  · show (CmpOp.apply .ult .W64 (g 2) (realS.eval (entry.envAt k g st.data)) ||
      CmpOp.apply .eq .W64 (g 2) (realS.eval (entry.envAt k g st.data))) = _
    rw [hr', ult64, eq64, nat64 (by omega), h2, ← Bool.decide_or]
    congr 1
    apply propext
    show _ ↔ min _ _ = _
    omega

omit [Host] in
theorem ones_self (n : Nat) (X : Array (Option E)) : fillOnes X n n = X := by
  refine Array.ext (by simp [fillOnes]) fun i h1 h2 ↦ ?_
  simp only [fillOnes, Array.getElem_ofFn]
  rw [ite_eq_right (by omega)]
  rfl

omit [Host] in
theorem ones_succ {n j : Nat} (h : n ≤ j) {X : Array (Option E)} :
    fillOnes X n (j + 1) = (fillOnes X n j).set! j (some 1) := by
  refine Array.ext (by simp [fillOnes]) fun i h1 h2 ↦ ?_
  have hi : i < X.size := by simpa [fillOnes] using h1
  have hi' : ∀ b, i < (fillOnes X n b).size := fun b ↦ by simpa [fillOnes] using hi
  have e : ∀ b, (fillOnes X n b)[i]'(hi' b) = if n ≤ i ∧ i < b then some 1 else X[i] := fun b ↦ by
    unfold fillOnes; exact Array.getElem_ofFn _
  have e2 : ((fillOnes X n j).set! j (some 1))[i] = if j = i then some 1 else (fillOnes X n j)[i]'(hi' j) :=
    Array.getElem_setIfInBounds (hi' j)
  rw [e, e2, e]
  by_cases hij : j = i
  · rw [ite_eq_left (by omega), ite_eq_left hij]
  · rw [ite_eq_right hij]
    by_cases hc : n ≤ i ∧ i < j
    · rw [ite_eq_left (by omega), ite_eq_left hc]
    · rw [ite_eq_right (by omega), ite_eq_right hc]

omit [Host] in
theorem ones_size (x : Ctx) (j : Nat) : (x.ones j).size = x.N := by simp [Ctx.ones, fillOnes]

theorem inK_slot {B : Cut2} {j len o : Nat} (hx : Ok x) (hB : B.rs.drop 8 = [(j, len)]) {g' : Nat → BitVec 64}
    (hg : g' j = x.op + BitVec.ofNat 64 o) (h : o + len ≤ 24 * x.N) (hl : 0 < len) :
    ∀ r, 8 ≤ r → ∀ b n, (B.regions g')[r]? = some (b, n) → InK x (kindOf [.out] r) b n := fun r hr b n hb ↦ by
  obtain ⟨q, hq, rfl, rfl⟩ := reg_ge hr hb
  rw [hB] at hq
  have h8 : r = 8 := by
    have := (List.getElem?_eq_some_iff.mp hq).1
    simp at this; omega
  subst h8
  cases hq
  rw [hg]
  exact inK_out hx h hl

/-- A cut with the common regions alone. -/
theorem flat_reg {B : Cut2} (hB : B.rs.drop 8 = []) {g' : Nat → BitVec 64} {ks : List Kd} :
    ∀ r, 8 ≤ r → ∀ b n, (B.regions g')[r]? = some (b, n) → InK x (kindOf ks r) b n := fun r hr b n hb ↦ by
  obtain ⟨q, hq, -⟩ := reg_ge hr hb
  rw [hB] at hq
  cases hq

omit [Host] in
theorem flat_reg₂ {bf : Option (BitVec 64)} {B : Cut2} (hB : B.rs.drop 8 = []) {g' : Nat → BitVec 64} {d : DataMem} :
    ∀ r, 8 ≤ r → ∀ b n, (B.regions g')[r]? = some (b, n) → HeapIn x bf d b n := fun r hr b n hb ↦ by
  obtain ⟨q, hq, -⟩ := reg_ge hr hb
  rw [hB] at hq
  cases hq

omit [Host] in
/-- A cut with the output's region alone has no heap region. -/
theorem out_kind {r : Nat} (h1 : 8 ≤ r) (h2 : kindOf [.out] r = .heap) : False := by
  have : r = 8 ∨ 9 ≤ r := by omega
  rcases this with rfl | h
  · cases h2
  · simp [kindOf, show r ≠ 0 by omega, show ¬ r < 8 by omega,
      List.getElem?_eq_none (show [Kd.out].length ≤ r - 8 by simp; omega)] at h2

theorem ones_loop {ρ : RunCfg} {Sr : Nat} (hr : InRun ρ x Sr) (hp : Placed code k) (hx : Ok x) {n : Nat} : ∀ {g : Nat → BitVec 64} {st : MachineState},
    At k x none ones (fun g d ↦ OnesQ x g d ∧ (g 32 - g 31).toNat = n) g st →
    Eventually ρ.tr (fun st' ↦ ∃ g', At k x none od (F1 x) g' st') st := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
  intro g st hA
  obtain ⟨-, ⟨j, hj1, hj2, h4, h30, h31, h32, h33, hX⟩, hn⟩ := hA.p
  have hN := hx.N_lt
  have hb : (ones.envAt k g st.data).regions[8]? = some (g 33, 24) := rfl
  have hin : InK x .out (g 33) 24 := by rw [h33]; exact inK_out hx (by omega) (by decide)
  have hlim : ∀ a, InLim (ones.envAt k g st.data) [(8, 0, 24)] a → WB x none a := fun a ha ↦
    .inl (out_of_range hin (lim_in hb hin.1 ha))
  have hnext : (add (.lit 24) (.var 31)).eval (ones.envAt k g st.data) = BitVec.ofNat 64 (24 * (j + 1)) := by
    show BinOp.apply .add .W64 (BitVec.ofNat 64 24) (g 31) = _
    rw [add64, h31, ← BitVec.ofNat_add]; congr 1; omega
  have hcond : (SBool.not (.cmp .eq .W64 (.var 32) (add (.lit 24) (.var 31)))).eval (ones.envAt k g st.data) =
      decide (j + 1 ≠ x.N) := by
    show (!(CmpOp.apply .eq .W64 (g 32) ((add (.lit 24) (.var 31)).eval _))) = _
    rw [hnext, h32, eq64, nat64 (by omega), nat64 (by omega), ← decide_not]
    congr 1
    apply propext
    omega
  have store : ∀ st' : MachineState, Match (ones.envAt k g st.data) wOnes.S0 st'.data →
      SlotsAt st'.data.dmem x.op (x.ones (j + 1)) := fun st' hm ↦ by
    have hw := (eOk_parts eOnes1).1
    rw [show x.ones (j + 1) = (x.ones j).set! j (some 1) from ones_succ hj1]
    refine slots_set hX (hm.kept_ro hA.wf) (by rw [ones_size]; exact hj2) (leaf_same hA hm hw (by decide)) (fun q hq hr ↦ ?_) ?_
    · rcases hq with hq | hq
      · rw [ones_size] at hr
        exact (kb_disj hx (k1 := .frm) (k2 := .out) (by decide) hq hr).elim
      · have := lim_in hb hin.1 hq
        rwa [h33] at this
    · have := slot_leaf (v := 1) hm hb (o := 0) (by decide) hin.1 fun c hc ↦ ?_
      · rw [h33] at this
        simpa using this
      · rw [lm_one]
        match c, hc with
        | 0, _ => exact ⟨.lit 1, vOnes.1, rfl⟩
        | 1, _ => exact ⟨.lit 0, vOnes.2.1, rfl⟩
        | 2, _ => exact ⟨.lit 0, vOnes.2.2, rfl⟩
  refine hA.walk hr hp hx wOnes ⟨trivial, trivial, trivial⟩ ⟨fun st' ⟨hm, hc, hpc⟩ ↦ ?_, fun st' ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  · have hne := hcond.symm.trans hc.1
    rw [decide_eq_true_eq] at hne
    have h33' : (add (.var 33) (.lit 24)).eval (ones.envAt k g st.data) = x.op + BitVec.ofNat 64 (24 * (j + 1)) := by
      show BinOp.apply .add .W64 (g 33) (BitVec.ofNat 64 24) = _
      rw [add64, h33, BitVec.add_assoc, ← BitVec.ofNat_add]; congr 2
    have hd : (g 32 - g 31).toNat = 24 * (x.N - j) := by
      rw [h31, h32, BitVec.toNat_sub, nat64 (by omega), nat64 (by omega)]; omega
    have g4 : gOf sOnes (ones.envAt k g st.data) 4 = reg x.m0 .rsi := h4
    have g30 : gOf sOnes (ones.envAt k g st.data) 30 = BitVec.ofNat 64 x.n := h30
    have g31 : gOf sOnes (ones.envAt k g st.data) 31 = BitVec.ofNat 64 (24 * (j + 1)) := hnext
    have g32 : gOf sOnes (ones.envAt k g st.data) 32 = BitVec.ofNat 64 (24 * x.N) := h32
    have g33 : gOf sOnes (ones.envAt k g st.data) 33 = x.op + BitVec.ofNat 64 (24 * (j + 1)) := h33'
    have g3 : gOf sOnes (ones.envAt k g st.data) 3 = x.op := (rfl : _ = g 3).trans (g3_eq hA)
    generalize hG : gOf sOnes (ones.envAt k g st.data) = G at g4 g30 g31 g32 g33 g3
    refine ih (24 * (x.N - (j + 1))) (by omega) (g := G) ?_
    rw [← hG]
    refine edge (B := ones) hx hA hm hpc eOnes1 hlim ?_ (fun r h1 h2 ↦ ?_) ?_ (fun q hq ↦ by cases hq) ?_
    · rw [hG]; exact inK_slot (B := ones) hx rfl g33 (by omega) (by decide)
    · exact (out_kind h1 h2).elim
    · rw [hG]
      intro q hq
      have hq' : q = (add (.var 3) (.var 31), 8, 0) := List.mem_singleton.mp hq
      subst hq'
      show BinOp.apply .add .W64 (G 3) (G 31) = G 33 + BitVec.ofInt 64 0
      rw [g3, g31, g33, add64, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
    · rw [hG]
      refine ⟨⟨j + 1, by omega, by omega, g4, g30, g31, g32, g33, store st' hm⟩, ?_⟩
      rw [g31, g32, BitVec.toNat_sub, nat64 (by omega), nat64 (by omega)]
      omega
  · have hne := hcond.symm.trans hc.1
    rw [decide_eq_false_iff_not, ne_eq, not_not] at hne
    have hX' := store st' hm
    rw [hne] at hX'
    refine .done _ ⟨_, edge (B := od) hx hA hm hpc eOnes0 hlim (flat_reg rfl) (fun r hr _ ↦ flat_reg₂ rfl r hr)
      (fun q hq ↦ by cases hq) (fun q hq ↦ by cases hq) ?_⟩
    exact ⟨h4, h30, hX'⟩

/-! ## The powers -/

theorem keep_F1 (hx : Ok x) : Keeps x (F1 x) := fun g g' d d' hg hS ⟨h0, h1, h2⟩ ↦
  ⟨(hg 4 (by decide)).trans h0, (hg 30 (by decide)).trans h1, hS.slots hx (ones_size x x.N) h2⟩
theorem keep_F2 (hx : Ok x) : Keeps x (F2 x) := fun g g' d d' hg hS ⟨h1, h2⟩ ↦ ⟨keep_F1 hx g g' d d' hg hS h1, (hg 54 (by decide)).trans h2⟩
theorem keep_F3 (hx : Ok x) : Keeps x (F3 x) := fun g g' d d' hg hS ⟨h1, h2⟩ ↦ ⟨keep_F2 hx g g' d d' hg hS h1, (hg 55 (by decide)).trans h2⟩
theorem keep_F4 (hx : Ok x) : Keeps x (F4 x) := fun g g' d d' hg hS ⟨h1, h2⟩ ↦ ⟨keep_F3 hx g g' d d' hg hS h1, (hg 56 (by decide)).trans h2⟩

theorem F1.move (hx : Ok x) {g g' : Nat → BitVec 64} {d d' : MachineData} (h : F1 x g d) (h4 : g' 4 = g 4) (h30 : g' 30 = g 30)
    (hS : Same x d d') : F1 x g' d' := ⟨h4.trans h.1, h30.trans h.2.1, hS.slots hx (ones_size x x.N) h.2.2⟩

/-- `z0 + c` in a register, and that it is not `0`. -/
theorem zPlus_eval (hx : Ok x) {env : Env} (h4 : env.vars 4 = reg x.m0 .rsi) {c : Nat} (h1 : 1 ≤ c) (hc : c ≤ 3) :
    (zPlus c).eval env = BitVec.ofNat 64 (x.z0 + c) ∧ (SBool.cmp .eq .W64 (zPlus c) (.lit 0)).eval env = false := by
  have hz := hx.z0lt
  have h : (zPlus c).eval env = BitVec.ofNat 64 (x.z0 + c) := by
    have e : env.vars 4 = BitVec.ofNat 64 x.z0 := h4.trans (BitVec.eq_of_toNat_eq (by rw [hx.z0, nat64 (by omega)]))
    unfold zPlus
    split
    · rename_i h; subst h
      show BinOp.apply .add .W64 (env.vars 4) (BitVec.ofNat 64 1) = _
      rw [add64, e, ← BitVec.ofNat_add]
    · show BinOp.apply .add .W64 (BitVec.ofNat 64 c) (env.vars 4) = _
      rw [add64, e, ← BitVec.ofNat_add, Nat.add_comm]
  refine ⟨h, ?_⟩
  show CmpOp.apply .eq .W64 ((zPlus c).eval env) (BitVec.ofNat 64 0) = _
  rw [h, eq64, nat64 (by omega), nat64 (by decide), decide_eq_false_iff_not]
  omega

theorem z0_word (hx : Ok x) (h4 : g 4 = reg x.m0 .rsi) : g 4 = BitVec.ofNat 64 x.z0 :=
  h4.trans (BitVec.eq_of_toNat_eq (by rw [hx.z0, nat64 (by have := hx.z0lt; omega)]))

/-- **The first power**, then the second's start. -/
theorem g1_loop {ρ : RunCfg} {Sr : Nat} (hr : InRun ρ x Sr) (hp : Placed code k) (hx : Ok x) {e : Nat} (hA : At k x none gp1.h (PowQ (F1 x) x.z0 e) g st) :
    Eventually ρ.tr (fun st' ↦ ∃ g', At k x none gp2.h (PowQ (F2 x) (x.z0 + 1) (x.z0 + 1)) g' st') st := by
  refine pow_loop hr hp hx (N := gp2.h) (sN := fun v ↦ sPow (zPlus 1) ++ [(54, v)]) (Z := .cmp .eq .W64 (zPlus 1) (.lit 0)) wG1 (fun lf hl ↦ ?_) (fun lf hl env ↦ ?_)
    rfl rfl (keep_F1 hx) (fun g d hF ↦ (zPlus_eval hx hF.1 (by decide) (by decide)).2) (fun g d d' v hF hS hv ↦ ?_) hA
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl | rfl | rfl | rfl | rfl
    · exact .inl (by decide +kernel)
    · exact .inr ⟨.var 50, false, .inl ⟨rfl, rfl⟩, by decide +kernel, .inr ⟨rfl, by decide +kernel, eG1Ne⟩⟩
    · exact .inr ⟨.var 50, false, .inl ⟨rfl, rfl⟩, by decide +kernel, .inl ⟨rfl, by decide +kernel, eG1Te⟩⟩
    · exact .inl (by decide +kernel)
    · exact .inr ⟨accP, true, .inr ⟨rfl, rfl⟩, by decide +kernel, .inr ⟨rfl, by decide +kernel, eG1No⟩⟩
    · exact .inr ⟨accP, true, .inr ⟨rfl, rfl⟩, by decide +kernel, .inl ⟨rfl, by decide +kernel, eG1To⟩⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl | rfl | rfl | rfl | rfl <;> exact trivial
  · exact ⟨by omega, by have := hx.z0lt; omega, (zPlus_eval (c := 1) hx hF.1 (by decide) (by decide)).1, rfl, (gWord_eq_powAcc _).symm,
      hF.move hx rfl rfl hS, hv⟩

/-- **The second power**, then the third's start. -/
theorem g2_loop {ρ : RunCfg} {Sr : Nat} (hr : InRun ρ x Sr) (hp : Placed code k) (hx : Ok x) {e : Nat} (hA : At k x none gp2.h (PowQ (F2 x) (x.z0 + 1) e) g st) :
    Eventually ρ.tr (fun st' ↦ ∃ g', At k x none gp3.h (PowQ (F3 x) (x.z0 + 2) (x.z0 + 2)) g' st') st := by
  refine pow_loop hr hp hx (N := gp3.h) (sN := fun v ↦ sPow (zPlus 2) ++ [(55, v)]) (Z := .cmp .eq .W64 (zPlus 2) (.lit 0)) wG2 (fun lf hl ↦ ?_) (fun lf hl env ↦ ?_)
    rfl rfl (keep_F2 hx) (fun g d hF ↦ (zPlus_eval hx hF.1.1 (by decide) (by decide)).2) (fun g d d' v hF hS hv ↦ ?_) hA
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl | rfl | rfl | rfl | rfl
    · exact .inl (by decide +kernel)
    · exact .inr ⟨.var 50, false, .inl ⟨rfl, rfl⟩, by decide +kernel, .inr ⟨rfl, by decide +kernel, eG2Ne⟩⟩
    · exact .inr ⟨.var 50, false, .inl ⟨rfl, rfl⟩, by decide +kernel, .inl ⟨rfl, by decide +kernel, eG2Te⟩⟩
    · exact .inl (by decide +kernel)
    · exact .inr ⟨accP, true, .inr ⟨rfl, rfl⟩, by decide +kernel, .inr ⟨rfl, by decide +kernel, eG2No⟩⟩
    · exact .inr ⟨accP, true, .inr ⟨rfl, rfl⟩, by decide +kernel, .inl ⟨rfl, by decide +kernel, eG2To⟩⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl | rfl | rfl | rfl | rfl <;> exact trivial
  · exact ⟨by omega, by have := hx.z0lt; omega, (zPlus_eval (c := 2) hx hF.1.1 (by decide) (by decide)).1, rfl, (gWord_eq_powAcc _).symm,
      ⟨hF.1.move hx rfl rfl hS, hF.2⟩, hv⟩

/-- **The third power**, then the fourth's start. -/
theorem g3_loop {ρ : RunCfg} {Sr : Nat} (hr : InRun ρ x Sr) (hp : Placed code k) (hx : Ok x) {e : Nat} (hA : At k x none gp3.h (PowQ (F3 x) (x.z0 + 2) e) g st) :
    Eventually ρ.tr (fun st' ↦ ∃ g', At k x none gp4.h (PowQ (F4 x) (x.z0 + 3) (x.z0 + 3)) g' st') st := by
  refine pow_loop hr hp hx (N := gp4.h) (sN := fun v ↦ sPow (zPlus 3) ++ [(56, v)]) (Z := .cmp .eq .W64 (zPlus 3) (.lit 0)) wG3 (fun lf hl ↦ ?_) (fun lf hl env ↦ ?_)
    rfl rfl (keep_F3 hx) (fun g d hF ↦ (zPlus_eval hx hF.1.1.1 (by decide) (by decide)).2) (fun g d d' v hF hS hv ↦ ?_) hA
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl | rfl | rfl | rfl | rfl
    · exact .inl (by decide +kernel)
    · exact .inr ⟨.var 50, false, .inl ⟨rfl, rfl⟩, by decide +kernel, .inr ⟨rfl, by decide +kernel, eG3Ne⟩⟩
    · exact .inr ⟨.var 50, false, .inl ⟨rfl, rfl⟩, by decide +kernel, .inl ⟨rfl, by decide +kernel, eG3Te⟩⟩
    · exact .inl (by decide +kernel)
    · exact .inr ⟨accP, true, .inr ⟨rfl, rfl⟩, by decide +kernel, .inr ⟨rfl, by decide +kernel, eG3No⟩⟩
    · exact .inr ⟨accP, true, .inr ⟨rfl, rfl⟩, by decide +kernel, .inl ⟨rfl, by decide +kernel, eG3To⟩⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl | rfl | rfl | rfl | rfl <;> exact trivial
  · exact ⟨by omega, by have := hx.z0lt; omega, (zPlus_eval (c := 3) hx hF.1.1.1 (by decide) (by decide)).1, rfl, (gWord_eq_powAcc _).symm,
      ⟨⟨hF.1.1.move hx rfl rfl hS, hF.1.2⟩, hF.2⟩, hv⟩

/-- **The fourth power.** -/
theorem g4_loop {ρ : RunCfg} {Sr : Nat} (hr : InRun ρ x Sr) (hp : Placed code k) (hx : Ok x) {e : Nat} (hA : At k x none gp4.h (PowQ (F4 x) (x.z0 + 3) e) g st) :
    Eventually ρ.tr (fun st' ↦ ∃ g', At k x none pw (PwQ x) g' st') st := by
  refine pow_loop hr hp hx (N := pw) (sN := fun v ↦ [(57, v)]) (Z := .lit false) wG4 (fun lf hl ↦ ?_) (fun lf hl env ↦ ?_)
    rfl rfl (keep_F4 hx) (fun g d hF ↦ rfl) (fun g d d' v hF hS hv ↦ ?_) hA
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl | rfl | rfl
    · exact .inr ⟨.var 50, false, .inl ⟨rfl, rfl⟩, by decide +kernel, .inr ⟨rfl, by decide +kernel, eG4Ne⟩⟩
    · exact .inr ⟨.var 50, false, .inl ⟨rfl, rfl⟩, by decide +kernel, .inl ⟨rfl, by decide +kernel, eG4Te⟩⟩
    · exact .inr ⟨accP, true, .inr ⟨rfl, rfl⟩, by decide +kernel, .inr ⟨rfl, by decide +kernel, eG4No⟩⟩
    · exact .inr ⟨accP, true, .inr ⟨rfl, rfl⟩, by decide +kernel, .inl ⟨rfl, by decide +kernel, eG4To⟩⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl | rfl | rfl <;> exact trivial
  · exact ⟨⟨⟨⟨hF.1.1.1.move hx rfl rfl hS, hF.1.1.2⟩, hF.1.2⟩, hF.2⟩, hv⟩

/-- **After the ones**: the first power's start, or with `z0 = 0` the second's. -/
theorem od_step {ρ : RunCfg} {Sr : Nat} (hr : InRun ρ x Sr) (hp : Placed code k) (hx : Ok x) (hA : At k x none od (F1 x) g st) :
    Eventually ρ.tr (fun st' ↦ ∃ g', At k x none gp2.h (PowQ (F2 x) (x.z0 + 1) (x.z0 + 1)) g' st') st := by
  obtain ⟨-, hF⟩ := hA.p
  have hz := hx.z0lt
  have h4 : (g 4).toNat = x.z0 := by rw [hF.1]; exact hx.z0
  have hcond : (SBool.cmp .eq .W64 (.var 4) (.lit 0)).eval (od.envAt k g st.data) = decide (x.z0 = 0) := by
    show CmpOp.apply .eq .W64 (g 4) (BitVec.ofNat 64 0) = _
    rw [eq64, h4]; rfl
  refine hA.walk hr hp hx wOd ⟨trivial, trivial, trivial⟩ ⟨fun st' ⟨hm, hc, hpc⟩ ↦ ?_, fun st' ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  · have h0 := hcond.symm.trans hc.1
    rw [decide_eq_true_eq] at h0
    refine .done _ ⟨_, edge0 (B := gp2.h) hx hA hm hpc eOd2 rfl rfl fun hS ↦ ?_⟩
    rw [h0]
    exact ⟨by decide, by decide, rfl, rfl, (gWord_eq_powAcc _).symm, hF.move hx rfl rfl hS, by rw [h0]; rfl⟩
  · have h0 := hcond.symm.trans hc.1
    rw [decide_eq_false_iff_not] at h0
    refine g1_loop hr hp hx (e := x.z0) (edge0 (B := gp1.h) hx hA hm hpc eOd1 rfl rfl fun hS ↦ ?_)
    exact ⟨by omega, by omega, z0_word hx hF.1, rfl, (gWord_eq_powAcc _).symm, hF.move hx rfl rfl hS⟩

/-- **From the entry to the four powers.** -/
theorem start {ρ : RunCfg} {Sr : Nat} (hr : InRun ρ x Sr) (hp : Placed code k) (hx : Ok x) :
    Eventually ρ.tr (fun st' ↦ ∃ g', At k x none pw (PwQ x) g' st') ⟨x.m0, Host.addrOf k⟩ := by
  have hA := entry_at (k := k) hx
  obtain ⟨hn, hc0⟩ := nS_eval hx hA
  have hN := hx.N_lt
  have h3 := g3_eq hA
  have h4 : entryG x.m0 320 labs 4 = reg x.m0 .rsi := g4_eq hA
  have h2 : (Sym.var 2).eval (entry.envAt k (entryG x.m0 320 labs) x.m0) = BitVec.ofNat 64 x.N :=
    (g2_eq hA).trans (BitVec.eq_of_toNat_eq (by rw [hx.len, nat64 (by omega)]))
  have go : ∀ st', (∃ g', At k x none od (F1 x) g' st') →
      Eventually ρ.tr (fun st' ↦ ∃ g', At k x none pw (PwQ x) g' st') st' := fun st' ⟨g', h⟩ ↦
    (od_step hr hp hx h).bindR fun _ ⟨_, h⟩ ↦ (g2_loop hr hp hx h).bindR fun _ ⟨_, h⟩ ↦ (g3_loop hr hp hx h).bindR fun _ ⟨_, h⟩ ↦ g4_loop hr hp hx h
  refine hA.walk hr hp hx wEntry ⟨trivial, trivial, trivial⟩ ⟨fun st' ⟨hm, hc, hpc⟩ ↦ ?_, fun st' ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  · have h0 := hc0.symm.trans hc.1
    rw [decide_eq_true_eq] at h0
    refine go _ ⟨_, edge0 (B := od) hx hA hm hpc eEnt0 rfl rfl fun hS ↦ ?_⟩
    refine ⟨h4, hn, hS.slots hx (ones_size x x.N) ?_⟩
    have : x.ones x.N = x.out := by
      show fillOnes x.out x.n x.N = _
      rw [h0]; exact ones_self _ _
    rw [this]
    exact hx.slots
  · have h0 := hc0.symm.trans hc.1
    rw [decide_eq_false_iff_not] at h0
    have hlt : x.n < x.N := by show min _ _ < _; have : ¬ min _ _ = _ := h0; omega
    have g33 : gOf sEnt1 (entry.envAt k (entryG x.m0 320 labs) x.m0) 33 = x.op + BitVec.ofNat 64 (24 * x.n) := by
      show BinOp.apply .add .W64 (entryG x.m0 320 labs 3) ((x24 nS).eval _) = _
      rw [add64, x24_eval hn, h3]
    refine (ones_loop hr hp hx (edge (B := ones) (Q' := fun g d ↦ OnesQ x g d ∧ (g 32 - g 31).toNat = (BitVec.ofNat 64 (24 * x.N) - BitVec.ofNat 64 (24 * x.n)).toNat)
      hx hA hm hpc eEnt1 (fun a h ↦ absurd h not_inLim_nil) (inK_slot hx rfl g33 (by omega) (by decide))
      (fun r h1 h2 ↦ (out_kind h1 h2).elim) (fun q hq ↦ ?_) (fun q hq ↦ by cases hq) ?_)).bindR go
    · have hq' : q = (add (.var 3) (.var 31), 8, 0) := List.mem_singleton.mp hq
      subst hq'
      show BinOp.apply .add .W64 (entryG x.m0 320 labs 3) ((x24 nS).eval (entry.envAt k (entryG x.m0 320 labs) x.m0)) =
        gOf sEnt1 (entry.envAt k (entryG x.m0 320 labs) x.m0) 33 + BitVec.ofInt 64 0
      rw [g33, add64, x24_eval hn, h3, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
    · have g31 : gOf sEnt1 (entry.envAt k (entryG x.m0 320 labs) x.m0) 31 = BitVec.ofNat 64 (24 * x.n) := x24_eval hn
      have g32 : gOf sEnt1 (entry.envAt k (entryG x.m0 320 labs) x.m0) 32 = BitVec.ofNat 64 (24 * x.N) := x24_eval h2
      refine ⟨⟨x.n, Nat.le_refl _, hlt, h4, hn, g31, g32, g33, ?_⟩, by rw [g31, g32]⟩
      rw [show x.ones x.n = x.out from ones_self _ _]
      exact (same_of hA hm (eOk_parts eEnt1).1 (by decide)).slots hx rfl hx.slots

end

end

end ProverAsm.Bus.X64.LeafFill

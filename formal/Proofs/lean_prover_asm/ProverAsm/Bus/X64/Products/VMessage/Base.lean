module

public import ProverAsm.Bus.X64.Products.VMessage.Head
public import ProverAsm.Bus.X64.Products.Closure.KitKinds
public import ProverAsm.Bus.X64.FoldWindow.Step
public import NativeRustcProverX64.Transcript.Proof.Common

/-!
# `vertical::message`'s task: what every cut from the realignment on carries

`Bs`: the direction flag clear, memory as at the entry outside the stack and the result (`Wr`), the
local area's base `locTop - 5696` (ghost 21), the return slot 8 below it (22), the label regions'
bases (18 to 20). The base regions (`baseRs`) are of the kinds `ksB` (`base_inK`). `fstep`: a walk's
leaf at the next cut, `Bs` carried; what is left is the target's new regions' kinds, its own
aliases and bounds, and its own facts.
-/

namespace ProverAsm.Bus.X64.Products.VMessage

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64 ProverAsm.Bus.X64.Products
open ProverAsm.Bus.X64.Products.Closure ProverAsm.Model.Gkr ProverAsm.Contract.Bus.Callees
open ProverAsm.Bus.X64.FoldWindow (gOf_keep gOf_low edgeOk2_low)

set_option Elab.async false

@[expose] public section

/-- The region the task writes: the result's 96 bytes at RDI. -/
abbrev outs (m0 : MachineData) : List (BitVec 64 × Nat) := [(reg m0 .rdi, 96)]

/-- The constants: the reduction table and `F192::ONE`, whose first 16 bytes the padding copies. -/
def consts : List (Label × List UInt8) :=
  [(".LCPI396_0", reduceNibbles ++ reduceNibbles), (oneLabel, wordsLE [1, 0, 0])]

/-- The label regions: `memcpy`'s GOT slot and the constants. -/
abbrev labRs [Kraken.Labels] : List (BitVec 64 × Nat) :=
  ["memcpy"].map (fun l => (gotAddr l, 8)) ++ consts.map fun t => ((Kraken.label! t.1).toBitVec, t.2.length)

/-- The memory the task may change: the stack below the entry's RSP and the result. -/
def Wr (S : Nat) (m0 : MachineData) (a : BitVec 64) : Prop := scratch m0 S a ∨ InRegions (outs m0) a

/-- What every cut from the realignment on carries. -/
structure Bs [Kraken.Labels] (S : Nat) (m0 : MachineData) (g : Nat → BitVec 64) (d : MachineData) : Prop where
  df : d.df = false
  mem : SameOutside m0.dmem d.dmem (Wr S m0)
  loc : (g 21).toNat = locTop m0 - 5696
  ret : g 22 = g 21 - 8#64
  got : g 18 = gotAddr "memcpy"
  tab : g 19 = (Kraken.label! ".LCPI396_0").toBitVec
  one : g 20 = (Kraken.label! oneLabel).toBitVec

/-- The kinds of the regions `baseRs`: the frame, the result, the environment, the label regions,
the local area and the return slot (two bands below `locTop`). -/
def ksB : List Kd := [.frm, .out 0, .rd, .rd, .rd, .rd, .loc 0 5696, .loc 5696 5704]

/-- A leaf's write ranges: in the frame's 48 bytes, the local area, the return slot or the result. -/
def limOk (lim : List (Nat × Nat × Nat)) : Bool :=
  lim.all fun q => (q.1 == 0 && decide (q.2.2 ≤ 48)) || (q.1 == 6 && decide (q.2.2 ≤ 5696)) ||
    (q.1 == 7 && decide (q.2.2 ≤ 8)) || (q.1 == 1 && decide (q.2.2 ≤ 96))

end

public section

theorem consts_ok : ∀ t ∈ consts, t ∈ productsRodata ∧ 0 < t.2.length := by
  intro t ht
  simp only [consts, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl <;> exact ⟨by simp [productsRodata, gkrRodata, oneLabel], by decide⟩

/-- A cut's region `j` among the first regions `rs`: its ghost's value and size. -/
theorem base_get {c : Cut2} {rs : List (Nat × Nat)} (hc : c.rs.take rs.length = rs) {g : Nat → BitVec 64}
    {j : Nat} (hj : j < rs.length) {b : BitVec 64} {len : Nat} (h : (c.regions g)[j]? = some (b, len)) :
    b = g (rs.getD j (0, 0)).1 ∧ len = (rs.getD j (0, 0)).2 := by
  have e : c.rs[j]? = rs[j]? := by
    rw [← hc, List.getElem?_take, ite_eq_left_iff.mpr (fun h => absurd hj h)]
  rw [Cut.regions_get, e, List.getElem?_eq_getElem hj, Option.map_some, Option.some.injEq,
    Prod.mk.injEq] at h
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
  exact ⟨h.1.symm, h.2.symm⟩

section
variable [Host] {rt : Runtime} {S : Nat} {values : Array E} {ones : List (Nat × Nat)} {eq : SplitEq}
  {task : Nat} {inp : BitVec 64 → Prop} {m0 : MachineData} {k : Nat}

theorem labs_ok (hpre : VMessagePre rt S values ones eq task inp m0) : LabsOk S (outs m0) m0 labRs :=
  TaskPre.labsOk hpre.1 (by simp) (by simp) consts_ok

/-- The environment at the entry. -/
theorem env_m0 (hpre : VMessagePre rt S values ones eq task inp m0) :
    VMessageEnvAt inp m0.dmem (reg m0 .rsi) values ones eq :=
  TaskPre.env hpre.1

/-- The environment's block: not wrapping, data memory, within the bytes the task reads. -/
theorem envblk (hpre : VMessagePre rt S values ones eq task inp m0) :
    NoWrap (reg m0 .rsi) 48 ∧ Mapped m0.dmem (reg m0 .rsi) 48 ∧ Within inp (reg m0 .rsi) 48 := by
  obtain ⟨g, e, op, vp, hg, he, hop, hnw, -, hl, hvp, hvs, -, -, -, -, hw, -, -, -⟩ := env_m0 hpre
  refine ⟨hnw, ?_, hw⟩
  have h0 : off (reg m0 .rsi) 0 = reg m0 .rsi := by
    rw [off, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
  exact mapped_words (k := 6) fun w hw => match w, hw with
    | 0, _ => ⟨_, by rw [h0]; exact hg⟩
    | 1, _ => ⟨_, he⟩
    | 2, _ => ⟨_, hop⟩
    | 3, _ => ⟨_, hl⟩
    | 4, _ => ⟨_, hvp⟩
    | 5, _ => ⟨_, hvs⟩

theorem scratch_iff (hpre : VMessagePre rt S values ones eq task inp m0) {a : BitVec 64} :
    scratch m0 S a ↔ (rspOf m0).toNat - S ≤ a.toNat ∧ a.toNat < (rspOf m0).toNat := by
  have := TaskPre.stack hpre.1
  unfold scratch
  rw [inRange_iff (by rw [TaskPre.rsp_sub_toNat hpre.1 le_rfl]; omega), TaskPre.rsp_sub_toNat hpre.1 le_rfl]
  omega

/-- An input byte is in no range the task may change. -/
theorem inp_not_wr (hpre : VMessagePre rt S values ones eq task inp m0) (hS : 48 ≤ S) {a : BitVec 64}
    (h : inp a) : ¬Wr S m0 a := by
  obtain ⟨h1, -, h3⟩ := TaskPre.inp_off hpre.1 hS h
  rintro (h' | h')
  · rw [scratch_iff hpre] at h'
    rw [TaskPre.scratchRet_iff hpre.1] at h1
    omega
  · exact h3 h'

theorem g17_toNat (hpre : VMessagePre rt S values ones eq task inp m0) (hS : 48 ≤ S)
    {g : Nat → BitVec 64} (hf : Fixed m0 48 g) : (g 17).toNat = (rspOf m0).toNat - 48 := by
  rw [show g 17 = rspOf m0 - BitVec.ofNat 64 48 by rw [← hf.base, BitVec.add_sub_cancel]]
  exact TaskPre.rsp_sub_toNat hpre.1 hS

/-- `locTop` against the stack. -/
theorem locTop_le (hpre : VMessagePre rt S values ones eq task inp m0) (hS : 5816 ≤ S) :
    (rspOf m0).toNat - 48 - 63 ≤ locTop m0 ∧ locTop m0 ≤ (rspOf m0).toNat - 48 ∧ locTop m0 % 64 = 0 ∧
      (rspOf m0).toNat - S + 5704 ≤ locTop m0 := by
  have := (TaskPre.stack hpre.1).1
  unfold locTop
  omega

theorem g22_toNat (hpre : VMessagePre rt S values ones eq task inp m0) (hS : 5816 ≤ S) {g : Nat → BitVec 64}
    {d : MachineData} (hB : Bs S m0 g d) : (g 22).toNat = locTop m0 - 5704 := by
  have := locTop_le hpre hS
  rw [hB.ret, ProverAsm.Commit.X64.toNat_sub_ofNat (by rw [hB.loc]; omega), hB.loc]
  omega

/-- **The base regions are of their kinds** (`ksB`). -/
theorem base_inK (hpre : VMessagePre rt S values ones eq task inp m0) (hS : 5816 ≤ S)
    {g : Nat → BitVec 64} {d : MachineData} (hB : Bs S m0 g d) (hf : Fixed m0 48 g) {c : Cut2}
    (hc : c.rs.take 8 = baseRs) :
    ∀ j < 8, ∀ b len, (c.regions g)[j]? = some (b, len) →
      InK S inp (outs m0) labRs m0 (ksB.getD j .frm) b len ∧ 0 < len := by
  intro j hj b len h
  have hL := labs_ok hpre
  have hst := TaskPre.stack hpre.1
  have hlt := locTop_le hpre hS
  have t17 := g17_toNat hpre (by omega) hf
  have t22 := g22_toNat hpre hS hB
  have lab : ∀ x ∈ labRs, ∀ {b : BitVec 64} {len : Nat}, b = x.1 → len ≤ x.2 →
      InK S inp (outs m0) labRs m0 .rd b len := fun x hx b len hb hl => by
    subst hb; exact inK_lab hL hx le_rfl (by omega)
  have e := base_get (rs := baseRs) hc (by simp [baseRs]; omega) h
  match j, hj, e with
  | j + 8, h, _ => exact absurd h (by omega)
  | 0, _, e =>
    obtain ⟨rfl, rfl⟩ : b = g 17 ∧ len = 56 := e
    exact ⟨inK_frm hpre.1 (by omega) (by rw [t17]) (by rw [t17]; omega), by decide⟩
  | 1, _, e =>
    obtain ⟨rfl, rfl⟩ : b = g Reg64.rdi.idx ∧ len = 96 := e
    rw [hf.regs]
    exact ⟨inK_out hpre.1 (j := 0) (q := (reg m0 .rdi, 96)) rfl le_rfl le_rfl, by decide⟩
  | 2, _, e =>
    obtain ⟨rfl, rfl⟩ : b = g Reg64.rsi.idx ∧ len = 48 := e
    obtain ⟨hnw, hm, hw⟩ := envblk hpre
    rw [hf.regs]
    exact ⟨inK_inp hnw hm hw, by decide⟩
  | 3, _, e =>
    obtain ⟨rfl, rfl⟩ : b = g 18 ∧ len = 8 := e
    exact ⟨lab (gotAddr "memcpy", 8) (by simp [labRs]) hB.got le_rfl, by decide⟩
  | 4, _, e =>
    obtain ⟨rfl, rfl⟩ : b = g 19 ∧ len = 32 := e
    exact ⟨lab ((Kraken.label! ".LCPI396_0").toBitVec, (reduceNibbles ++ reduceNibbles).length)
      (List.mem_append_right _ (List.mem_map.mpr ⟨(".LCPI396_0", reduceNibbles ++ reduceNibbles), by simp [consts], rfl⟩))
      hB.tab (show 32 ≤ (reduceNibbles ++ reduceNibbles).length by decide), by decide⟩
  | 5, _, e =>
    obtain ⟨rfl, rfl⟩ : b = g 20 ∧ len = 16 := e
    exact ⟨lab ((Kraken.label! oneLabel).toBitVec, (wordsLE [1, 0, 0]).length)
      (List.mem_append_right _ (List.mem_map.mpr ⟨(oneLabel, wordsLE [1, 0, 0]), by simp [consts], rfl⟩)) hB.one
      (show 16 ≤ (wordsLE [1, 0, 0]).length by decide), by decide⟩
  | 6, _, e =>
    obtain ⟨rfl, rfl⟩ : b = g 21 ∧ len = 5696 := e
    exact ⟨inK_loc hpre.1 (by omega) (by rw [hB.loc]; omega) (by rw [hB.loc]) (by rw [hB.loc]; omega),
      by decide⟩
  | 7, _, e =>
    obtain ⟨rfl, rfl⟩ : b = g 22 ∧ len = 8 := e
    exact ⟨inK_loc hpre.1 (by omega) (by rw [t22]; omega) (by rw [t22]) (by rw [t22]; omega), by decide⟩

/-- A leaf's writes, in the ranges `lim` (`limOk`), are in `Wr`. -/
theorem lim_wr (hpre : VMessagePre rt S values ones eq task inp m0) (hS : 5816 ≤ S)
    {A : Cut2} (hA : A.rs.take 8 = baseRs) {g : Nat → BitVec 64} {d : MachineData}
    (hB : Bs S m0 g d) (hf : Fixed m0 48 g) {lim : List (Nat × Nat × Nat)} (hlim : limOk lim = true)
    {a : BitVec 64} (h : InLim (A.envAt k g d) lim a) : Wr S m0 a := by
  obtain ⟨q, hq, b, sz, hb, h1, h2⟩ := h
  have hq' := List.all_eq_true.mp hlim q hq
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hq'
  have hst := TaskPre.stack hpre.1
  have hlt := locTop_le hpre hS
  have scr : (rspOf m0).toNat - S ≤ a.toNat → a.toNat < (rspOf m0).toNat → Wr S m0 a :=
    fun h1 h2 => .inl ((scratch_iff hpre).mpr ⟨h1, h2⟩)
  have get : ∀ j < 8, q.1 = j → b = g (baseRs.getD j (0, 0)).1 := fun j hj e => by
    rw [e] at hb; exact (base_get (rs := baseRs) hA (by simp [baseRs]; omega) hb).1
  rcases hq' with ((⟨e, hh⟩ | ⟨e, hh⟩) | ⟨e, hh⟩) | ⟨e, hh⟩
  · have eb : b = g 17 := get 0 (by decide) e
    have := g17_toNat hpre (by omega) hf
    rw [eb] at h1 h2
    exact scr (by omega) (by omega)
  · have eb : b = g 21 := get 6 (by decide) e
    have := hB.loc
    rw [eb] at h1 h2
    exact scr (by omega) (by omega)
  · have eb : b = g 22 := get 7 (by decide) e
    have := g22_toNat hpre hS hB
    rw [eb] at h1 h2
    exact scr (by omega) (by omega)
  · have eb : b = g Reg64.rdi.idx := get 1 (by decide) e
    rw [eb, hf.regs] at h1 h2
    have hnw : (m0.regs.get64 Reg64.rdi).toNat + 96 ≤ 2 ^ 64 :=
      (hpre.1.2.2.2.2.2.2.1 _ (List.mem_singleton_self _)).2.1
    exact .inr ⟨_, List.mem_singleton_self _, (inRange_iff hnw).mpr ⟨by omega, by omega⟩⟩

omit [Host] in
/-- Bytes kept carry `BytesAt`. -/
theorem bytesAt_keep {d d' : DataMem} {a : BitVec 64} {bs : List UInt8} (h : BytesAt d a bs)
    (hk : ∀ i < bs.length, d'.get? (a + BitVec.ofNat 64 i) = d.get? (a + BitVec.ofNat 64 i)) :
    BytesAt d' a bs := fun i hi => by rw [hk i hi]; exact h i hi

omit [Host] in
/-- A `usize` of a walk's start memory, loaded. -/
theorem load_usize {env : Env} {rr o n : Nat} (hu : UsizeAt env.mem0 (env.base rr + BitVec.ofNat 64 o) n) :
    env.load rr o 8 = BitVec.ofNat 64 n := by
  rw [NativeRustcProverX64.Transcript.load_word hu.2]
  rfl

/-- **A word of an input, loaded at a cut**: the entry's, while `Bs` holds. -/
theorem load_inp (hpre : VMessagePre rt S values ones eq task inp m0) (hS : 48 ≤ S)
    {g : Nat → BitVec 64} {d : MachineData} (hB : Bs S m0 g d) {env : Env} (h0 : env.mem0 = d.dmem)
    {rr o : Nat} {a : BitVec 64} (ha : env.base rr + BitVec.ofNat 64 o = a) (hw : Within inp a 8) {n : Nat}
    (hu : UsizeAt m0.dmem a n) : env.load rr o 8 = BitVec.ofNat 64 n := by
  have hk : UsizeAt env.mem0 (env.base rr + BitVec.ofNat 64 o) n := by
    rw [ha, h0]
    refine ⟨hu.1, bytesAt_keep hu.2 fun i hi => hB.mem _ (inp_not_wr hpre hS (hw i ?_))⟩
    have hl : (LeanVM.Protocol.KeccakHash.wordBytes n.toUInt64).length = 8 := by
      simp [LeanVM.Protocol.KeccakHash.wordBytes]
    omega
  exact load_usize hk

/-- **The return slot's alias** at a cut with the base regions, `Bs` holding. -/
theorem base_alias {g : Nat → BitVec 64} {d : MachineData} (hB : Bs S m0 g d) {B : Cut2}
    (hBr : B.rs.take 8 = baseRs) :
    (Sym.ptr 6 (-8)).eval (B.envAt k g d) = (B.envAt k g d).base 7 + BitVec.ofInt 64 0 := by
  show (B.envAt k g d).base 6 + BitVec.ofInt 64 (-8) = _
  rw [ProverAsm.Bus.X64.FoldWindow.base_rs (rs := baseRs) hBr (by decide : 6 < 8),
    ProverAsm.Bus.X64.FoldWindow.base_rs (rs := baseRs) hBr (by decide : 7 < 8)]
  show g 21 + _ = g 22 + _
  rw [hB.ret, show BitVec.ofInt 64 (-8) = -8#64 by decide, BitVec.sub_eq_add_neg,
    show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]

/-- **The local area's and the table's alignment** at a cut with the base regions, `Bs` holding. -/
theorem base_bounds (hpre : VMessagePre rt S values ones eq task inp m0) (hS : 5816 ≤ S)
    {g : Nat → BitVec 64} {d : MachineData} (hB : Bs S m0 g d) {B : Cut2} (hBr : B.rs.take 8 = baseRs) :
    ∀ q ∈ alignB, (q.1.eval (B.envAt k g d)).toNat < q.2 := by
  intro q hq
  have hlt := locTop_le hpre hS
  obtain ⟨htab, -⟩ := hpre.1.2.2.2.1
  have htal := (htab (".LCPI396_0", reduceNibbles ++ reduceNibbles)
    (consts_ok _ (by simp [consts])).1).1.2
  have htal' : (Kraken.label! ".LCPI396_0").toBitVec.toNat % 32 = 0 := by
    simpa [tableAlign] using htal
  have hal' : ∀ (r : Nat) (b : BitVec 64) (n : Nat), (B.envAt k g d).base r = b → b.toNat % 2 ^ n = 0 → n ≤ 6 →
      ((Sym.bin .and .W64 (.ptr r 0) (.lit (2 ^ n - 1))).eval (B.envAt k g d)).toNat < 1 :=
    fun r b n hb hbn hn => by
      show (BinOp.apply .and .W64 ((B.envAt k g d).base r + BitVec.ofInt 64 0)
        (BitVec.ofNat 64 (2 ^ n - 1))).toNat < 1
      rw [hb]
      simp only [BinOp.apply, NativeRustcX64.Sym.low, ext, BitVec.ofInt_ofNat, BitVec.add_zero,
        BitVec.setWidth_eq]
      rw [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by
        have : 2 ^ n ≤ 2 ^ 64 := Nat.pow_le_pow_right (by decide) (by omega); omega),
        Nat.and_two_pow_sub_one_eq_mod]
      omega
  have hb6 := ProverAsm.Bus.X64.FoldWindow.base_rs (rs := baseRs) hBr (by decide : 6 < 8) (k := k) (g := g) (d := d)
  have hb4 := ProverAsm.Bus.X64.FoldWindow.base_rs (rs := baseRs) hBr (by decide : 4 < 8) (k := k) (g := g) (d := d)
  have t21 := hB.loc
  simp only [alignB, alignFact, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact hal' 6 _ 6 hb6 (by show (g 21).toNat % 64 = 0; rw [t21]; omega) le_rfl
  · exact hal' 6 _ 5 hb6 (by show (g 21).toNat % 32 = 0; rw [t21]; omega) (by omega)
  · exact hal' 4 _ 5 hb4 (by show (g 19).toNat % 32 = 0; rw [hB.tab]; exact htal') (by omega)

/-- **A leaf at the next cut**, `Bs` carried: the ghosts 18 to 22 kept, the leaf's writes in `Wr`,
the new regions (from 8 on) of the kinds `ks`. The writes' ranges `lim` are the base regions'
(`limB`, checked) and the others' (`limX`, in `Wr` and `B`'s dirty ranges by the caller). -/
theorem fstep (hpre : VMessagePre rt S values ones eq task inp m0) (hS : 5816 ≤ S)
    {A B : Cut2} {P Q' : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 48 (Closure.Out S m0) (fun _ _ => False) A P g st)
    (hP : P g st.data → Bs S m0 g st.data)
    (hAr : A.rs.take 8 = baseRs) (hBr : B.rs.take 8 = baseRs)
    {al : List (Sym × Nat × Int)} (hBal : B.aliases = (.ptr 6 (-8), 7, 0) :: al)
    {bs : List (Sym × Nat)} (hBbd : B.bounds = alignB ++ bs)
    {Sy : SState} {st' : MachineState} (hm : Match (A.envAt k g st.data) Sy st'.data)
    (hpc : st'.pc = Host.addrOf (k + B.i)) {σ : List (Nat × Sym)} {lim : List (Nat × Nat × Nat)}
    (hok : edgeOk2 σ A B 8 Sy lim = true) {limB limX : List (Nat × Nat × Nat)} (hsp : lim = limB ++ limX)
    (hX : ∀ a, InLim (A.envAt k g st.data) limX a →
      Wr S m0 a ∧ InLim (B.envAt k (gOf σ (A.envAt k g st.data)) st'.data) B.dirty a)
    (hkeep : (List.range 5).all (fun j => σ.lookup (18 + j) == none) = true)
    (hlim : limOk limB = true) (hcov : (A.dirty ++ limB).all (covered σ [] A B) = true)
    (ks : List Kd) (hks : kindsOk B ks 8 = true) (hks0 : ks.take 8 = ksB)
    (hnew : ∀ j b len, 8 ≤ j → (B.regions (gOf σ (A.envAt k g st.data)))[j]? = some (b, len) →
      InK S inp (outs m0) labRs m0 (ks.getD j .frm) b len ∧ 0 < len)
    (hal : Bs S m0 (gOf σ (A.envAt k g st.data)) st'.data → ∀ q ∈ al,
      q.1.eval (B.envAt k (gOf σ (A.envAt k g st.data)) st'.data) =
        (B.envAt k (gOf σ (A.envAt k g st.data)) st'.data).base q.2.1 + BitVec.ofInt 64 q.2.2)
    (hbd : ∀ q ∈ bs, (q.1.eval (B.envAt k (gOf σ (A.envAt k g st.data)) st'.data)).toNat < q.2)
    (hQ : Q' (gOf σ (A.envAt k g st.data)) st'.data) :
    At2 k m0 48 (Closure.Out S m0) (fun _ _ => False) B (fun g d => Bs S m0 g d ∧ Q' g d)
      (gOf σ (A.envAt k g st.data)) st' := by
  have hB := hP hA.p
  have hf := hA.fixed
  have h18 := edgeOk2_low hok
  have keep : ∀ j, 18 ≤ j → j < 23 → gOf σ (A.envAt k g st.data) j = g j := fun j h1 h2 => by
    have := List.all_eq_true.mp hkeep (j - 18) (List.mem_range.mpr (by omega))
    rw [beq_iff_eq, show 18 + (j - 18) = j by omega] at this
    rw [gOf_keep this]; rfl
  have low : ∀ j < 18, gOf σ (A.envAt k g st.data) j = g j := fun j hj => by rw [gOf_low h18 hj]; rfl
  have hf' : Fixed m0 48 (gOf σ (A.envAt k g st.data)) := hf.of_low low
  have hw : writesWithin Sy lim = true := by
    simp only [edgeOk2, Bool.and_eq_true] at hok; exact hok.1.1.2
  have hB' : Bs S m0 (gOf σ (A.envAt k g st.data)) st'.data := by
    refine ⟨hm.df.trans hB.df, hB.mem.trans (hm.sameOutside_within hA.wf hw) |>.mono fun a h => ?_,
      by rw [keep 21 (by omega) (by omega)]; exact hB.loc,
      by rw [keep 22 (by omega) (by omega), keep 21 (by omega) (by omega)]; exact hB.ret,
      by rw [keep 18 (by omega) (by omega)]; exact hB.got,
      by rw [keep 19 (by omega) (by omega)]; exact hB.tab,
      by rw [keep 20 (by omega) (by omega)]; exact hB.one⟩
    rcases h with h | h
    · exact h
    · rw [hsp] at h
      rcases inLim_append.mp h with h | h
      · exact lim_wr hpre hS hAr hB hf hlim h
      · exact (hX a h).1
  have hk : Kept m0.dmem st'.data.dmem := hA.kept.trans (hm.kept_ro hA.wf)
  have hksB : ∀ j < 8, ks.getD j .frm = ksB.getD j .frm := fun j hj => by
    rw [← hks0, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_take,
      ite_eq_left_iff.mpr (fun h => absurd hj h)]
  refine hA.next (B := B) hm hpc (σ := σ) (p := 8) (lim := lim) hok
    (fresh_by hpre.1 (labs_ok hpre) (by omega) hk ks hks hnew fun j b len hj h => by
      rw [hksB j hj]; exact base_inK hpre hS hB' hf' hBr j hj b len h) ?_ ?_
    (fun a h => h.imp_left fun h => by
      rw [hsp, ← List.append_assoc] at h
      rcases inLim_append.mp h with h | h
      · exact covered_all (ex := []) (fun _ _ => rfl) hcov h
      · exact (hX a h).2) ⟨hB', hQ⟩
  · rw [hBal]
    intro q hq
    rcases List.mem_cons.mp hq with rfl | hq
    · exact base_alias hB' hBr
    · exact hal hB' q hq
  · rw [hBbd]
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · exact base_bounds hpre hS hB' hBr q hq
    · exact hbd q hq

end

/-- **What a walk of the task writes**: the frame, the message, the local area and the callees' return slot. -/
theorem wr_at [Host] {S : Nat} {m0 : MachineData} {C : ProverAsm.Runtime.X64.WConf} [ProverAsm.Runtime.X64.WIn C (ProverAsm.Runtime.X64.TaskW S [(reg m0 .rdi, 96)] m0)]
    (hst : StackOk m0 S) (hS : 5816 ≤ S) {g : Nat → BitVec 64} {d : MachineData} (hf : Fixed m0 48 g) (hB : Bs S m0 g d) {A : Cut2}
    (h : ProverAsm.Runtime.X64.wrIn A.toCut [(17, 56), (5, 96), (21, 5696), (22, 8)] = true := by decide) : A.toCut.WIn C.Wr g := by
  have h1 := hst.1
  have h2 := hst.2.1
  have t21 := hB.loc
  unfold locTop at t21
  have t22 : (g 22).toNat = (g 21).toNat - 8 := by
    rw [hB.ret, show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, ProverAsm.Commit.X64.toNat_sub_ofNat (by omega)]
  refine ProverAsm.Runtime.X64.wIn_of h fun p hp => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact ProverAsm.Runtime.X64.wIn_frame (outs := [(reg m0 .rdi, 96)]) hf (show 48 ≤ S by omega)
  · show ∀ i < 96, C.Wr (g 5 + BitVec.ofNat 64 i)
    rw [show g 5 = reg m0 .rdi from hf.regs .rdi]
    exact ProverAsm.Runtime.X64.wIn_out (m0 := m0) (S := S) (outs := [(reg m0 .rdi, 96)]) (List.mem_singleton_self _)
  · exact fun i hi => wIn_rng (b := g 21) (n := 5696) (S := S) (outs := [(reg m0 .rdi, 96)]) hst (by omega) (by omega) (NativeRustcX64.Sym.Cfg.inRange_base_add hi)
  · exact fun i hi => wIn_rng (b := g 22) (n := 8) (S := S) (outs := [(reg m0 .rdi, 96)]) hst (by omega) (by omega) (NativeRustcX64.Sym.Cfg.inRange_base_add hi)

end

end ProverAsm.Bus.X64.Products.VMessage

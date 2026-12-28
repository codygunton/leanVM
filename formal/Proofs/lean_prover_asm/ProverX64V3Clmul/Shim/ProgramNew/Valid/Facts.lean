module

public import ProverX64V3Clmul.Shim.ProgramNew.Valid.Spec
public import ProverX64V3Clmul.Shim.ProgramNew.Kit
public import ProverAsm.Bus.X64.Coarsen.Exit
public import ProverAsm.Runtime.LibcWitness.Bcmp

/-!
# `Program::new`'s check: the facts its walks share

- `frame_scratch`: a byte of the frame's range is on the call's stack;
- `pv0_leaf`: `valid0`'s facts (`PValid0`) across a leaf that writes the frame only: the runtime
  (`RtIn.frame`; `TABLES`' buffers are live, so off the stack, `gPowBlocks_live`) and the stacked
  words (a live block, off the stack);
- `load_word`: a loop cut's region `11 + i` is the word of slot `cols[i]` of instruction `pc`;
- `fresh_words`: those regions, new at an edge into a loop cut (`Fresh2`);
- the arithmetic of the ghosts (`ofNat_lt`, `ult_ofNat`, `bound_ok`).
-/

namespace ProverX64V3Clmul.Shim.ProgramNew.Valid

open ProverAsm.Commit.X64 (toNat_sub_ofNat)
open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Build.X64 ProverAsm.Model.End ProverAsm.Model.End.Repr
open ProverX64V3Clmul.Shim.DecodeOp (byteAt u32At u64At derefIdx OpAt)
open ProverX64V3Clmul.Isa.ProgramNew
open ProverX64V3Clmul.Shim.ProgramNew

set_option Elab.async false

@[expose] public section

variable {Tb : Prop}

/-! ## Arithmetic -/

/-- A small number's word. -/
theorem ofNat_lt {a : Nat} (h : a < 2 ^ 40) : (BitVec.ofNat 64 a).toNat = a :=
  Nat.mod_eq_of_lt (Nat.lt_trans h (by decide))

/-- `ult` of two small numbers' words. -/
theorem ult_ofNat {a b : Nat} (ha : a < 2 ^ 40) (hb : b < 2 ^ 40) :
    BitVec.ult (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) = decide (a < b) := by
  rw [BitVec.ult, ofNat_lt ha, ofNat_lt hb]

/-- Two small numbers' words are equal exactly when they are. -/
theorem ofNat_eq_iff {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    BitVec.ofNat 64 a = BitVec.ofNat 64 b ↔ a = b := by
  constructor
  · intro h
    have := congrArg BitVec.toNat h
    rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this
  · rintro rfl; rfl

/-- A word's `== 0`. -/
theorem ofNat_beq_zero {a : Nat} (ha : a < 2 ^ 64) :
    CmpOp.apply .eq .W64 (BitVec.ofNat 64 a) (BitVec.ofNat 64 0) = decide (a = 0) := by
  simp only [CmpOp.apply, low_W64]
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff, ofNat_eq_iff ha (by decide)]

/-- **A bounds check passes**: `c n + pc < 16 n` for `c < 16`, `pc < n ≤ 2^30`. -/
theorem bound_ok {n pc c : Nat} (hc : c < 16) (hpc : pc < n) (hn : n ≤ 2 ^ 30) :
    BitVec.ult (BitVec.ofNat 64 (c * n) + BitVec.ofNat 64 pc) (BitVec.ofNat 64 (16 * n)) = true := by
  have hcn : c * n ≤ 15 * n := Nat.mul_le_mul_right n (by omega)
  rw [← BitVec.ofNat_add, ult_ofNat (by omega) (by omega)]
  simp only [decide_eq_true_eq]
  have : c * n + n ≤ 16 * n := by
    have := Nat.mul_le_mul_right n (show c + 1 ≤ 16 by omega)
    rw [Nat.add_mul, Nat.one_mul] at this
    exact this
  omega

/-! ## The frame -/

section
variable [Host] {rt : Runtime} {S : Nat} {r : Run}

/-- **A byte of the frame's range is on the call's stack.** -/
theorem frame_scratch (hr : r.Ok rt S) (hS : fsz ≤ S) {c : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : r.At S c P g st) (h0 : c.rs[0]? = some (17, fsz + 8)) {d : MachineData}
    {a : BitVec 64} (h : InLim (c.envAt r.k g d) [(0, 0, fsz)] a) : scratchRet r.m0 S a := by
  obtain ⟨q, hq, b, sz, hb, h1, h2⟩ := h
  rw [List.mem_singleton] at hq
  subst hq
  have hb' : (c.regions g)[0]? = some (b, sz) := hb
  rw [Cut.regions_get, h0] at hb'
  simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hb'
  obtain ⟨rfl, rfl⟩ := hb'
  dsimp only at h1 h2
  obtain ⟨hS0, hS1⟩ := stack_facts hr.2
  rw [base17 hA, toNat_sub_ofNat (by omega)] at h1 h2
  exact frame_stack hr.2 hS (by omega) (by omega)

omit [Host] in
/-- `TABLES`' buffers are live blocks. -/
theorem gPowBlocks_live [Kraken.Labels] {σ : RtState} {d : DataMem} (h : GPowTablesAt σ d)
    {b : HeapBlock} (hb : b ∈ gPowBlocks d) : b ∈ σ.live := by
  obtain ⟨-, -, -, -, hst⟩ := h
  dsimp only [gPowBlocks] at hb
  split at hb
  · rename_i hw0
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hb
    rcases hst with h3 | ⟨-, hk2⟩
    · rw [h3.2] at hw0
      cases hw0
    · obtain ⟨buf, cap, hc, hp, -, -, hlive, -⟩ := hk2 k (List.mem_range.mp hk)
      rw [(ProverAsm.Bus.X64.wordAt_of_usizeAt hp).2, (ProverAsm.Bus.X64.wordAt_of_usizeAt hc).2,
        BitVec.ofNat_toNat, BitVec.setWidth_eq]
      exact hlive
  · cases hb

/-- The stacked buffer's byte `o`, a live block's. -/
theorem stacked_off_stack (hr : r.Ok rt S) {d : MachineData} {nb : List HeapBlock}
    {b : HeapBlock} (hb : b ∈ nb) (hrt : RtIn Tb rt r.σ0 r.m0 nb d) {o : Nat} (ho : o < b.2) :
    ¬scratchRet r.m0 S (b.1 + BitVec.ofNat 64 o) := by
  obtain ⟨-, σ, -, -, -, -, hown, hnf, -⟩ := hrt
  exact live_off_stack hr.2 hnf (hown.2 b hb).2.1 ho

omit [Host] in
/-- The stacked buffer's word `j`'s byte `i`. -/
theorem elem_byte (p : BitVec 64) (j i : Nat) :
    elemAddr p.toNat 8 j + BitVec.ofNat 64 0 + BitVec.ofNat 64 i = p + BitVec.ofNat 64 (8 * j + i) := by
  unfold elemAddr
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  simp only [← BitVec.natCast_eq_ofNat, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_zero]
  ring

omit [Host] in
/-- The stacked bytecode's words: `16 n`. -/
theorem stacked_length (prog : List ProverAsm.Model.Execute.Op) :
    (stackedOf prog).toList.length = 16 * prog.length := by
  rw [Array.length_toList, stackedOf_size, ProverAsm.Model.Shim.busBits, Nat.shiftLeft_eq]
  omega

/-- **`valid0`'s facts across a leaf that writes the frame only.** -/
theorem pv0_leaf (hr : r.Ok rt S) (hS : fsz ≤ S) {c : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st' : MachineState}
    {Sy : SState} (hA : r.At S c P g st) (h0 : c.rs[0]? = some (17, fsz + 8))
    (hm : Match (c.envAt r.k g st.data) Sy st'.data)
    (hlim : writesWithin Sy [(0, 0, fsz)] = true) (hv : PValid0 rt r g st.data) :
    PValid0 rt r g st'.data := by
  have hpre := hr.2
  obtain ⟨henc, hG, hrt, hw⟩ := hv
  have hso : SameOutside st.data.dmem st'.data.dmem
      (InLim (c.envAt r.k g st.data) [(0, 0, fsz)]) := hm.sameOutside_within hA.wf hlim
  have hk : Kept st.data.dmem st'.data.dmem := hm.kept_ro hA.wf
  have hfr : ∀ a, InLim (c.envAt r.k g st.data) [(0, 0, fsz)] a → scratchRet r.m0 S a :=
    fun a h => frame_scratch hr hS hA h0 h
  have hrt' := hrt
  obtain ⟨-, σ, -, htab, -, -, -, hnf, -⟩ := hrt'
  refine ⟨henc, hG, hrt.frame hso hk hm.df (fun a ha => ?_)
    (fun l hl i hi h => (got_mine hpre hl hi).2.2 (hfr _ h))
    (fun i hi h => (tables_safe hpre hi).1.2.2 (hfr _ h))
    (fun b hb i hi h => live_off_stack hpre hnf (gPowBlocks_live htab hb) hi (hfr _ h)), ?_⟩
  · obtain ⟨hmap, hno⟩ := stack_ok hpre (hfr a ha)
    refine .inl ⟨hno, fun hu => ?_⟩
    unfold Unm at hu
    rw [Option.isNone_iff_eq_none.mp hu] at hmap
    cases hmap
  · intro j hj
    obtain ⟨hmap, hu⟩ := hw j hj
    have hj' : j < 16 * r.prog.length := by rwa [stacked_length] at hj
    refine ⟨fun i hi => hk _ (hmap i hi), ?_⟩
    unfold u64At at hu ⊢
    rw [← hu]
    refine wordOf_eq fun i hi => hso _ fun h => ?_
    have hs := hfr _ h
    rw [elem_byte] at hs
    exact stacked_off_stack hr (List.mem_singleton_self _) hrt
      (show 8 * j + i < 128 * r.prog.length by omega) hs

/-! ## The words -/

omit [Host] in
/-- Word `s` of instruction `pc` is the stacked word `s n + pc`. -/
theorem word_getElem (prog : List ProverAsm.Model.Execute.Op) {s pc : Nat} (hs : s < 16)
    (hpc : pc < prog.length) :
    ∃ h : s * prog.length + pc < (stackedOf prog).toList.length,
      word prog s pc = (stackedOf prog).toList[s * prog.length + pc] := by
  have hlt : s * prog.length + pc < (stackedOf prog).toList.length := by
    rw [stacked_length]
    have := Nat.mul_le_mul_right prog.length (show s + 1 ≤ 16 by omega)
    rw [Nat.add_mul, Nat.one_mul] at this
    omega
  refine ⟨hlt, ?_⟩
  unfold word
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by simpa using hlt)]
  simp

omit [Host] in
/-- The slot of a column. -/
theorem cols_lt {i : Nat} (hi : i < 13) : cols.getD i 0 < 16 := by
  interval_cases i <;> decide

/-- **A word the check reads**: region `11 + i` of a loop cut is slot `cols[i]` of instruction
`pc`, below `2^64`. -/
theorem load_word {c : Cut2} {i : Nat} (hi : i < 13) (hrs : c.rs[11 + i]? = some (93 + i, 8))
    {pc : Nat} {g : Nat → BitVec 64} {d : MachineData} (hP : PLoop rt r pc g d) [Kraken.Labels] :
    (c.envAt r.k g d).load (11 + i) 0 8 = BitVec.ofNat 64 (word r.prog (cols.getD i 0) pc) ∧
      word r.prog (cols.getD i 0) pc < 2 ^ 64 := by
  obtain ⟨⟨-, -, -, hw⟩, -, hn30, hpc, h80, -, hcol, hel, -⟩ := hP
  obtain ⟨hlt, hword⟩ := word_getElem r.prog (cols_lt hi) hpc
  obtain ⟨hmap, hu⟩ := hw _ hlt
  have hb : (c.envAt r.k g d).regions[11 + i]? = some (g (93 + i), 8) := by
    show (c.regions g)[11 + i]? = _
    rw [Cut.regions_get, hrs]
    rfl
  have haddr : g (93 + i) + BitVec.ofNat 64 0 =
      elemAddr (g 31).toNat 8 (cols.getD i 0 * r.prog.length + pc) + BitVec.ofNat 64 0 := by
    rw [hel i hi, hcol i hi, h80]
    unfold elemAddr
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
    simp only [← BitVec.natCast_eq_ofNat, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat]
    ring
  have hlt64 : word r.prog (cols.getD i 0) pc < 2 ^ 64 := by
    rw [hword, ← hu]
    exact LibcWitness.wordOf_lt _ _
  refine ⟨?_, hlt64⟩
  refine ProverAsm.Bus.X64.Coarsen.load_usize hb ?_
  refine ProverAsm.Bus.X64.usizeAt_of_wordAt ⟨?_, ?_⟩ hlt64
  · rw [haddr]
    exact fun t ht => by rw [Sym.addr_add, Nat.zero_add]; exact hmap t ht
  · rw [haddr, hword, ← hu]
    rfl

end

end

end ProverX64V3Clmul.Shim.ProgramNew.Valid

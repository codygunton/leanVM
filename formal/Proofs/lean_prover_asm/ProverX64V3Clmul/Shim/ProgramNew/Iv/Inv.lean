module

public import ProverX64V3Clmul.Shim.ProgramNew.Kit.Rt
public import ProverX64V3Clmul.Shim.ProgramNew.Iv.Model
public import ProverX64V3Clmul.Shim.ProgramNew.Iv.Cuts

/-!
# `Program::new`'s IV phase: its cuts' facts

`n` is `prog.length`; `sb` the stacked buffer (`128 n` bytes at ghost `31`), `ib` the IV's input
(`9 + 128 n` bytes at ghost `73`, `__rust_alloc`'s first block).

| cut | facts |
|---|---|
| `a1` | `PA1`: the block null, or held (`RtIn` with `sb` and `ib`) |
| `bk` | `PBk`: the block held |
| `mc` | `PMc`: the block holding the tag and the stacked words' bytes |
| `kh` | `PKh`: the IV's words (`IvW`, ghosts `60` to `63`) |
| `fr` | `PFr`: the block freed |
| `a2` | `PA2`: `bytecode.blocks`' buffer (ghost `65`) null or held |

Each holds `IvG`: the check passed, `n`, the multiples of `n` the code reads, the stacked words.
Here too: a leaf's writes to the frame are on the call's stack (`lim_stack`), RSP at a call
(`rsp_call`), a live block across writes and calls (`live_kept_write`, `live_kept_post`).
-/

namespace ProverX64V3Clmul.Shim.ProgramNew.Iv

open ProverAsm.Commit.X64 (toNat_sub_ofNat)

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Build.X64 ProverAsm.Model.End ProverAsm.Model.End.Repr
open ProverAsm.Model.Execute (Op RHint)
open ProverX64V3Clmul.Shim.ProgramNew

set_option Elab.async false

@[expose] public section

/-- The stacked words' bytes, as `K` words. -/
def stackedBytes (prog : List Op) : List UInt8 :=
  ((stackedOf prog).toList.map ProverAsm.Model.Shim.kOf).flatMap LeanVM.Parameters.K.toBytes

theorem stackedBytes_length (prog : List Op) : (stackedBytes prog).length = 128 * prog.length := by
  rw [stackedBytes, ks_length, List.length_map, Array.length_toList, stackedOf_size]
  omega

section
variable [Host] (rt : Runtime) (r : Run)

/-- The stacked buffer. -/
abbrev sb (g : Nat → BitVec 64) : HeapBlock := (g 31, 128 * r.prog.length)

/-- The IV's input block. -/
abbrev ib (g : Nat → BitVec 64) : HeapBlock := (g 73, 9 + 128 * r.prog.length)

/-- **The phase's common facts**: the check passed; `n` (ghost `30`) positive, below `2^57`; the
stacked bytecode's capacity and length `16 n` (`36`, `40`); `128 n` (`55`); the stacked words,
their buffer 8-byte aligned. -/
def IvG (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  programNewE r.prog = .ok (stackedOf r.prog) ∧ 0 < r.prog.length ∧ r.prog.length < 2 ^ 57 ∧
    g 30 = BitVec.ofNat 64 r.prog.length ∧ g 36 = BitVec.ofNat 64 (16 * r.prog.length) ∧
    g 40 = BitVec.ofNat 64 (16 * r.prog.length) ∧ g 55 = BitVec.ofNat 64 (128 * r.prog.length) ∧
    WordsAt d.dmem (g 31).toNat (stackedOf r.prog).toList ∧ (g 31).toNat % 8 = 0

/-- The IV's words, ghosts `60` to `63`. -/
def IvW (g : Nat → BitVec 64) : Prop :=
  ∀ j < 4, g (60 + j) = BitVec.ofNat 64 (bsWord (ivBytes r.prog) (8 * j) 8)

/-- **At `bk`**: the block held. -/
def PBk (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  IvG r g d ∧ g 74 = BitVec.ofNat 64 (9 + 128 * r.prog.length) ∧ g 73 ≠ 0 ∧
    RtIn True rt r.σ0 r.m0 [sb r g, ib r g] d

/-- **At `a1`**: the block null, or held. -/
def PA1 (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  IvG r g d ∧ g 74 = BitVec.ofNat 64 (9 + 128 * r.prog.length) ∧
    ((g 73 = 0 ∧ RtIn True rt r.σ0 r.m0 [sb r g] d ∧ Host.refuses) ∨
      (g 73 ≠ 0 ∧ RtIn True rt r.σ0 r.m0 [sb r g, ib r g] d))

/-- **At `mc`**: the block holds the tag and the stacked words' bytes. -/
def PMc (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  PBk rt r g d ∧
    BytesAt d.dmem (g 73) (LeanVM.Protocol.Verifier.versionTag ++ stackedBytes r.prog)

/-- **At `kh`**: the IV's words. -/
def PKh (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  IvG r g d ∧ g 73 ≠ 0 ∧ RtIn True rt r.σ0 r.m0 [sb r g, ib r g] d ∧ IvW r g

/-- **At `fr`**: the block freed. -/
def PFr (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  IvG r g d ∧ RtIn True rt r.σ0 r.m0 [sb r g] d ∧ IvW r g

/-- **At `a2`**: `bytecode.blocks`' buffer null, or held. -/
def PA2 (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  IvG r g d ∧ IvW r g ∧ g 64 = BitVec.ofNat 64 (nBlk r.prog.length) ∧
    ((g 65 = 0 ∧ RtIn True rt r.σ0 r.m0 [sb r g] d ∧ Host.refuses) ∨
      (g 65 ≠ 0 ∧ RtIn True rt r.σ0 r.m0 [sb r g, (g 65, 24 * nBlk r.prog.length)] d))

end

/-! ## The executor's arithmetic at 64 bits -/

theorem add64 (x y : BitVec 64) : BinOp.apply .add .W64 x y = x + y := by
  simp [BinOp.apply, low, ext]

theorem and64 (x : BitVec 64) : BinOp.apply .and .W64 x x = x := by
  simp [BinOp.apply, low, ext]

theorem eq64 (x y : BitVec 64) : CmpOp.apply .eq .W64 x y = (x == y) := by
  simp [CmpOp.apply, low]

/-- A cut's ghost in its environment. -/
@[simp] theorem envAt_vars [Host] (c : Cut2) (k : Nat) (g : Nat → BitVec 64) (d : MachineData)
    (j : Nat) : (c.envAt k g d).vars j = g j := rfl

/-! ## Transport -/

/-- `IvG` in memory that agrees on the stacked buffer. -/
theorem IvG.frame [Host] {r : Run} {g : Nat → BitVec 64} {d d' : MachineData}
    (h : IvG r g d)
    (he : ∀ i < 128 * r.prog.length,
      d'.dmem.get? (g 31 + BitVec.ofNat 64 i) = d.dmem.get? (g 31 + BitVec.ofNat 64 i)) :
    IvG r g d' := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, hw, hal⟩ := h
  refine ⟨h1, h2, h3, h4, h5, h6, h7, WordsAt.frame hw fun i hi => ?_, hal⟩
  rw [Array.length_toList, stackedOf_size] at hi
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  exact he i (by omega)

/-- `IvG`'s facts hold for ghosts that agree on them. -/
theorem IvG.ghosts [Host] {r : Run} {g g' : Nat → BitVec 64} {d : MachineData}
    (h : IvG r g d) (he : ∀ j ∈ [30, 31, 36, 40, 55], g' j = g j) : IvG r g' d := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, hw, hal⟩ := h
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at he
  obtain ⟨e30, e31, e36, e40, e55⟩ := he
  exact ⟨h1, h2, h3, by rw [e30]; exact h4, by rw [e36]; exact h5, by rw [e40]; exact h6,
    by rw [e55]; exact h7, by rw [e31]; exact hw, by rw [e31]; exact hal⟩

/-- `IvW` for ghosts that agree on `60` to `63`. -/
theorem IvW.ghosts {r : Run} {g g' : Nat → BitVec 64} (h : IvW r g)
    (he : ∀ j < 4, g' (60 + j) = g (60 + j)) : IvW r g' := fun j hj => (he j hj).trans (h j hj)

section
variable [Host] {rt : Runtime} {S Sc : Nat} {σ0 : RtState} {cbs : List UInt8} {prog : List Op}
  {hints : List (Nat × List RHint)} {cbl : List HeapBlock} {m0 : MachineData}

/-- **A live block across writes to the call's stack.** -/
theorem live_kept_write (hpre : ProgramNewPre rt S σ0 cbs prog hints cbl m0) {σ : RtState}
    (hnf : NewFrom σ0 m0 σ) {b : HeapBlock} (hb : b ∈ σ.live) {d d' : DataMem}
    {R : BitVec 64 → Prop} (hs : SameOutside d d' R) (hR : ∀ a, R a → scratchRet m0 S a) :
    ∀ i < b.2, d'.get? (b.1 + BitVec.ofNat 64 i) = d.get? (b.1 + BitVec.ofNat 64 i) :=
  fun _ hi => hs _ fun h => live_off_stack hpre hnf hb hi (hR _ h)

/-- **A live block across a runtime call** (RSP `fsz` below the entry's) that gave the runtime
none of its bytes. -/
theorem live_kept_post (hpre : ProgramNewPre rt S σ0 cbs prog hints cbl m0) (hS : Sc + fsz ≤ S)
    {σ1 σ2 : RtState} {G Gr : BitVec 64 → Prop} {d1 d2 : MachineData}
    (hrt : ProverAsm.Bus.X64.RtAt rt σ0 m0 σ1 d1) (hnf : NewFrom σ0 m0 σ1)
    (hrsp : rspOf d1 = rspOf m0 - BitVec.ofNat 64 fsz) (hpost : RtPostRel rt Sc σ1 σ2 G Gr d1 d2)
    {b : HeapBlock} (hb : b ∈ σ1.live) (hG : ∀ i < b.2, ¬G (b.1 + BitVec.ofNat 64 i)) :
    ∀ i < b.2, d2.dmem.get? (b.1 + BitVec.ofNat 64 i) = d1.dmem.get? (b.1 + BitVec.ofNat 64 i) :=
  fun i hi => hpost.2.2.2.1 _ fun h => by
    rcases h with h | h | h | h
    · exact hrt.2.1.1.1 b hb i hi h
    · exact live_off_stack hpre hnf hb hi (scratch_m0 hpre hS hrsp h)
    · exact hG i hi h
    · have := (hrt.2.1.1.2.2 b hb).1 i hi
      rw [Option.isNone_iff_eq_none.mp h] at this
      cases this

variable {k : Nat} {c : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
  {st : MachineState}

omit [Host] in
/-- The frame is region `0` of a `mk` cut. -/
theorem rs0 {c : Cut2} (hc : BaseOk c = true) : c.rs[0]? = some (17, fsz + 8) := by
  simp only [BaseOk, Bool.and_eq_true, beq_iff_eq] at hc
  rw [← List.getElem?_take_of_lt (show 0 < 11 by decide), hc.1.1]
  rfl

/-- **A leaf's writes to the frame** are on the call's stack. -/
theorem lim_stack (hpre : ProgramNewPre rt S σ0 cbs prog hints cbl m0) (hS : fsz ≤ S)
    (hA : At2 k m0 fsz (Out σ0 S m0) (Hp σ0 m0) c P g st (rtRel σ0.own)) (hc : BaseOk c = true)
    {lim : List (Nat × Nat × Nat)} (hl : lim.all (fun q => q.1 == 0 && decide (q.2.2 ≤ fsz + 8)) = true)
    {a : BitVec 64} (ha : InLim (c.envAt k g st.data) lim a) : scratchRet m0 S a := by
  obtain ⟨hS0, hS1⟩ := stack_facts hpre
  obtain ⟨q, hq, b, sz, hb, h1, h2⟩ := ha
  have hq' := List.all_eq_true.mp hl q hq
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hq'
  have hb' : (c.regions g)[q.1]? = some (b, sz) := hb
  rw [hq'.1, Cut.regions_get, rs0 hc] at hb'
  simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hb'
  obtain ⟨rfl, rfl⟩ := hb'
  rw [base17 hA, toNat_sub_ofNat (by omega)] at h1 h2
  exact frame_stack hpre (by omega) (by omega) (by omega)

/-- **A byte of a `mk` cut's first eleven regions** was not handed out since the entry. -/
theorem base_notFresh (hpre : ProgramNewPre rt S σ0 cbs prog hints cbl m0) (hS : fsz ≤ S)
    (hA : At2 k m0 fsz (Out σ0 S m0) (Hp σ0 m0) c P g st (rtRel σ0.own)) (hc : BaseOk c = true) {r : Nat}
    (hr : r < 11) {b : BitVec 64} {n : Nat} (hb : (c.regions g)[r]? = some (b, n)) {i : Nat}
    (hi : i < n) : ¬Fresh σ0 m0 (b + BitVec.ofNat 64 i) := by
  obtain ⟨hS0, hS1⟩ := stack_facts hpre
  rcases base_cases hpre hA hc hr hb with ⟨-, rfl, rfl⟩ | hm
  · have hx : (rspOf m0 - BitVec.ofNat 64 fsz + BitVec.ofNat 64 i).toNat =
        (rspOf m0).toNat - fsz + i := by
      rw [toNat_add_ofNat _ _ (by rw [toNat_sub_ofNat (by omega)]; omega), toNat_sub_ofNat (by omega)]
    obtain ⟨hm, ho, -⟩ := frame_ok hpre hS (a := rspOf m0 - BitVec.ofNat 64 fsz +
      BitVec.ofNat 64 i) (by rw [hx]; omega) (by rw [hx]; omega)
    refine fun h => h.elim ho fun h => ?_
    unfold Unm at h; rw [Option.isNone_iff_eq_none.mp h] at hm; cases hm
  · exact fun h => Fresh.not_mine h (hm i hi)

omit [Host] in
/-- The base regions' sizes are positive. -/
theorem baseRs_pos {c : Cut2} (hc : BaseOk c = true) {r : Nat} (hr : r < 11) {q : Nat × Nat}
    (hq : c.rs[r]? = some q) : 0 < q.2 := by
  simp only [BaseOk, Bool.and_eq_true, beq_iff_eq] at hc
  rw [← List.getElem?_take_of_lt hr, hc.1.1] at hq
  have hall : ∀ q ∈ baseRs, 0 < q.2 := by decide
  exact hall q (List.mem_of_getElem? hq)

/-- **A block handed out since the entry, as the born region `11`** of a `mk` cut `B` with no
other new region, at the ghosts of a `mk` cut `c`. -/
theorem fresh_blk (hpre : ProgramNewPre rt S σ0 cbs prog hints cbl m0) (hS : fsz ≤ S)
    (hA : At2 k m0 fsz (Out σ0 S m0) (Hp σ0 m0) c P g st (rtRel σ0.own)) (hc : BaseOk c = true) {B : Cut2}
    (hB : BaseOk B = true) (hlen : B.rs.length = 12) (hborn : 11 ∈ B.born) {b : BitVec 64}
    {n : Nat} (h11 : (B.regions g)[11]? = some (b, n)) {d2 : MachineData}
    (hmap : Mapped d2.dmem b n) (hnw : NoWrap b n)
    (hfr : ∀ i < n, Fresh σ0 m0 (b + BitVec.ofNat 64 i)) (hn : 0 < n) :
    Fresh2 m0 d2 (Out σ0 S m0) B g 11 := by
  refine fresh2_new hlen hborn h11 hmap hnw (fun r2 b2 n2 hne hb2 _ => ?_) fun i hi =>
    (hfr i hi).elim (fun h => .inl (.inl h)) fun h => .inr (Option.isNone_iff_eq_none.mp h)
  have hr2 : r2 < 11 := by
    have := regions_lt (B := B.toCut) hb2
    omega
  have hrs : B.rs[r2]? = c.rs[r2]? := by
    simp only [BaseOk, Bool.and_eq_true, beq_iff_eq] at hc hB
    rw [← List.getElem?_take_of_lt hr2, hB.1.1, ← hc.1.1, List.getElem?_take_of_lt hr2]
  have hbc : (c.regions g)[r2]? = some (b2, n2) := by
    rw [Cut.regions_get, ← hrs, ← Cut.regions_get]
    exact hb2
  have hn2 : 0 < n2 := by
    rw [Cut.regions_get] at hbc
    obtain ⟨q, hq, he⟩ := Option.map_eq_some_iff.mp hbc
    simp only [Prod.mk.injEq] at he
    rw [← he.2]
    exact baseRs_pos hc hr2 hq
  refine Classical.byContradiction fun hap => ?_
  obtain ⟨a, ⟨h1, h2⟩, h3, h4⟩ := common_of_not_apart hn hn2 hap
  obtain ⟨i, hi, rfl⟩ := addr_of_range h1 h2
  obtain ⟨j, hj, hj'⟩ := addr_of_range h3 h4
  exact base_notFresh hpre hS hA hc hr2 hbc hj (hj' ▸ hfr i hi)

/-- **A leaf that writes nothing** keeps memory. -/
theorem leaf_same {Sy : SState} {st' : MachineState}
    (hA : At2 k m0 fsz (Out σ0 S m0) (Hp σ0 m0) c P g st (rtRel σ0.own))
    (hm : Match (c.envAt k g st.data) Sy st'.data) (hw : writesWithin Sy [] = true) :
    SameOutside st.data.dmem st'.data.dmem (fun _ ↦ False) :=
  (hm.sameOutside_within hA.wf hw).mono fun _ ⟨_, hq, _⟩ => by cases hq

/-- **A leaf that writes only the return address's slot** (a call's push) keeps memory off the
call's stack. -/
theorem leaf_stack (hpre : ProgramNewPre rt S σ0 cbs prog hints cbl m0) (hS : fsz ≤ S)
    (hA : At2 k m0 fsz (Out σ0 S m0) (Hp σ0 m0) c P g st (rtRel σ0.own)) (hc : BaseOk c = true) {Sy : SState}
    {st' : MachineState} (hm : Match (c.envAt k g st.data) Sy st'.data)
    (hw : writesWithin Sy [(0, 0, 8)] = true) :
    SameOutside st.data.dmem st'.data.dmem (scratchRet m0 S) :=
  (hm.sameOutside_within hA.wf hw).mono fun _ h =>
    lim_stack hpre hS hA hc (lim := [(0, 0, 8)]) (by decide) h

/-- **RSP at a call** from a `mk` cut, the leaf's RSP the frame's base. -/
theorem rsp_call (hA : At2 k m0 fsz (Out σ0 S m0) (Hp σ0 m0) c P g st (rtRel σ0.own)) (hc : BaseOk c = true)
    {Sy : SState} {d1 : MachineData} (hm : Match (c.envAt k g st.data) Sy d1)
    (hsp : Sy.reg .rsp = some (.ptr 0 0)) : rspOf d1 = rspOf m0 - BitVec.ofNat 64 fsz := by
  rw [show rspOf d1 = _ from hm.regs .rsp (.ptr 0 0) hsp]
  have hb : (c.envAt k g st.data).regions[0]? = some (g 17, fsz + 8) := by
    show (c.regions g)[0]? = _
    rw [Cut.regions_get, rs0 hc]
    rfl
  show (c.envAt k g st.data).base 0 + BitVec.ofInt 64 0 = _
  rw [Env.base_eq hb, base17 hA]
  exact BitVec.add_zero _

/-- The frame as region `0`, of a cut's environment. -/
theorem region0 (hc : BaseOk c = true) {d : MachineData} :
    (c.envAt k g d).regions[0]? = some (g 17, fsz + 8) := by
  show (c.regions g)[0]? = _
  rw [Cut.regions_get, rs0 hc]
  rfl

end

end

end ProverX64V3Clmul.Shim.ProgramNew.Iv

module

public import ProverX64V3Clmul.Shim.ProgramNew.Enc.GPowCall
public import ProverX64V3Clmul.Shim.ProgramNew.Enc.WalkTab
public import ProverX64V3Clmul.Shim.ProgramNew.Enc.St
public import ProverAsm.Bus.X64.Coarsen.Exit

/-!
# The calls of `g_pow` and the edge to the stores

From `tab j b` (`Ptab`: `TABLES` built, ghost `74` its first table's buffer) the arm reads the
opcode's power, word `j` of that buffer (`tab_word`), and calls `g_pow` on its first offset
(`tab_step`); the bounds check's panic (`.LBB188_26`) is dead, the table's length being `2^16`
(`lenC_false`). After call `t` (`aft j t`) it calls `g_pow` on offset `t` (`aft_step`), or, after
the last, goes to the stores (`to_st`): the tuple's other words zero (`tupOf`'s head is the words
known, `known_head`), the stored words' addresses (`stAddr_eval`), the stored words new regions of
the stacked buffer (`fresh_st`).
-/

namespace ProverX64V3Clmul.Shim.ProgramNew.Enc

open ProverAsm.Statement (AtAllocFailure allocFailureEntries)
open ProverAsm.Commit.X64 (toNat_sub_ofNat)

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Build.X64 ProverAsm.Model.End ProverAsm.Model.End.Repr
open ProverAsm.Model.Shim (encode gPowWord)
open ProverAsm.Model.Execute (Op RHint)
open ProverX64V3Clmul.Isa.ProgramNew
open ProverX64V3Clmul.Shim.ProgramNew

set_option Elab.async false

@[expose] public section

variable {Tb : Prop}

/-! ## Words of `F64`s -/

theorem flatMap_toBytes_getElem? : ∀ (xs : List LeanVM.Parameters.K) (i t : Nat), i < xs.length →
    t < 8 → (xs.flatMap LeanVM.Parameters.K.toBytes)[8 * i + t]? =
      (LeanVM.Parameters.K.toBytes (xs.getD i 0))[t]?
  | [], _, _, h, _ => absurd h (Nat.not_lt_zero _)
  | x :: xs, 0, t, _, ht => by
    rw [List.flatMap_cons, List.getElem?_append_left (by
      simp only [LeanVM.Parameters.K.toBytes, LeanVM.Protocol.KeccakHash.wordBytes, List.length_map,
        List.length_range]; omega)]
    simp
  | x :: xs, i + 1, t, h, ht => by
    have h8 : (LeanVM.Parameters.K.toBytes x).length = 8 := by
      simp only [LeanVM.Parameters.K.toBytes, LeanVM.Protocol.KeccakHash.wordBytes, List.length_map,
        List.length_range]
    rw [List.flatMap_cons, List.getElem?_append_right (by rw [h8]; omega), h8,
      show 8 * (i + 1) + t - 8 = 8 * i + t by omega,
      flatMap_toBytes_getElem? xs i t (by simp at h; omega) ht]
    rfl

/-- **Word `i` of the `F64`s at `a`** is a `usize`, its lane. -/
theorem ks_usize {d : DataMem} {a : BitVec 64} {xs : List LeanVM.Parameters.K} (h : KsAt d a xs)
    {i : Nat} (hi : i < xs.length) :
    UsizeAt d (a + BitVec.ofNat 64 (8 * i)) (xs.getD i 0).lane.toNat := by
  have hl : (xs.getD i 0).lane.toNat.toUInt64 = (xs.getD i 0).lane := UInt64.ofNat_toNat
  refine ⟨UInt64.toNat_lt _, fun t ht => ?_⟩
  have h8 : (LeanVM.Protocol.KeccakHash.wordBytes (xs.getD i 0).lane.toNat.toUInt64).length = 8 := by
    simp only [LeanVM.Protocol.KeccakHash.wordBytes, List.length_map, List.length_range]
  have ht8 : t < 8 := h8 ▸ ht
  have hb := h.2 (8 * i + t) (by rw [ks_length]; omega)
  have he := flatMap_toBytes_getElem? xs i t hi ht8
  rw [List.getElem?_eq_getElem (by rw [ks_length]; omega), LeanVM.Parameters.K.toBytes,
    ← hl, List.getElem?_eq_getElem ht] at he
  rw [Repr.addr_add]
  exact hb.trans he

/-! ## `TABLES` built -/

section
variable [Kraken.Labels]

/-- **`TABLES` built**: its first table's buffer `buf` (at `TABLES + 8`), live, one of its
buffers, of `2^16` powers of `g` (its length, at `TABLES + 16`). -/
theorem built_tables {σ : RtState} {d : DataMem} (ht : GPowTablesAt σ d)
    (hb : WordAt d (addrOf gPowTablesLabel + 48#64) 4 0) :
    ∃ (buf : BitVec 64) (cap : Nat), UsizeAt d (off (addrOf gPowTablesLabel) 8) buf.toNat ∧
      UsizeAt d (off (addrOf gPowTablesLabel) 16) (2 ^ 16) ∧ 2 ^ 16 ≤ cap ∧
      (buf, 8 * cap) ∈ gPowBlocks d ∧
      KsAt d buf ((List.range (2 ^ 16)).map fun i ↦ LeanVM.Parameters.g ^ (2 ^ (16 * 0) * i)) := by
  have h2 := ht.2
  unfold GPowTablesMem at h2
  obtain ⟨-, -, -, hst⟩ := h2
  rcases hst with h3 | ⟨-, hk2⟩
  · exact absurd (h3.2.symm.trans hb.2) (by decide)
  obtain ⟨buf, cap, hc, hp, hl, hcap, -, hks⟩ := hk2 0 (by decide)
  refine ⟨buf, cap, hp, hl, hcap, ?_, hks⟩
  have hwp : wordOf d (off (addrOf gPowTablesLabel) 8) 8 = buf.toNat :=
    (ProverAsm.Bus.X64.wordAt_of_usizeAt hp).2
  have hwc : wordOf d (off (addrOf gPowTablesLabel) 0) 8 = cap :=
    (ProverAsm.Bus.X64.wordAt_of_usizeAt hc).2
  have hw0 : wordOf d (addrOf gPowTablesLabel + 48#64) 4 = 0 := hb.2
  simp only [gPowBlocks, hw0, ↓reduceIte, List.mem_map, List.mem_range]
  refine ⟨0, by decide, ?_⟩
  show (BitVec.ofNat 64 (wordOf d (off (addrOf gPowTablesLabel) 8) 8),
    8 * wordOf d (off (addrOf gPowTablesLabel) 0) 8) = _
  rw [hwp, hwc, BitVec.ofNat_toNat, BitVec.setWidth_eq]

end

section
variable [Kraken.Labels] (rt : Runtime) (r : Run)

/-- **At `tab j b`**: the inner facts with `TABLES` built; ghost `74` its first table's buffer. -/
def Ptab (pc j : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  F rt r pc j (known0 j) true g d ∧
    g 74 = BitVec.ofNat 64 (wordOf d.dmem (addrOf gPowTablesLabel + BitVec.ofNat 64 8) 8)

end

/-! ## The model's words -/

/-- The arm's offsets' count is its calls'. -/
theorem opnds_length (op : Op) : (opnds op).length = nCalls (opTag op) := by
  cases op <;> rfl

theorem nCalls_le (j : Nat) : nCalls j ≤ 10 := by
  rcases Nat.lt_or_ge j 6 with h | h
  · interval_cases j <;> decide
  · simp only [nCalls, List.getD_eq_getElem?_getD]
    rw [List.getElem?_eq_none (by simpa using h)]
    decide

/-- The tuple's head: as many words as the arm knows (`knownAll`). -/
def headLen (j : Nat) : Nat := [4, 4, 5, 6, 4, 12].getD j 0

theorem headOf_length_eq (op : Op) : (headOf op).length = headLen (opTag op) := by
  cases op <;> rfl

theorem known_head : ∀ j < 6, ∀ i < headLen j, (knownAll j).contains i = true := by
  decide

theorem resIdx_eq {j t : Nat} (ht1 : 1 ≤ t) (ht : t ≤ nCalls j) : resIdx j t = t := by
  unfold resIdx
  split
  · subst_vars
    simp [nCalls] at ht
    omega
  · rfl

theorem known0_ge (j : Nat) : ∀ i ∈ known0 j, 2 ≤ i ∧ i < 12 := by
  unfold known0
  split <;> decide

theorem mem_knownAt_succ {j t i : Nat} (h : i ∈ knownAt j (t + 1)) :
    i ∈ knownAt j t ∨ i = resIdx j (t + 1) := by
  simp only [knownAt, List.range_succ, List.map_append, List.mem_append, List.mem_cons,
    List.mem_map] at h ⊢
  rcases h with h | h | ⟨a, ha, he⟩ | ⟨a, ha, he⟩
  · exact .inl (.inl h)
  · exact .inl (.inr (.inl h))
  · exact .inl (.inr (.inr ⟨a, ha, he⟩))
  · simp only [List.mem_nil_iff, or_false] at ha
    subst ha
    exact .inr he.symm

section
variable {r : Run}

/-- `Tup` of the instruction's tuple. -/
theorem tup_of {pc : Nat} (hpc : pc < r.prog.length) {known : List Nat} {g : Nat → BitVec 64}
    (h : ∀ i ∈ known, g (80 + i) = BitVec.ofNat 64 ((tupOf r.prog[pc]).getD i 0)) :
    Tup r pc known g := fun op hop i hi => by
  obtain rfl := Option.some.inj ((List.getElem?_eq_getElem hpc).symm.trans hop)
  exact h i hi

theorem Tup.get {pc : Nat} (hpc : pc < r.prog.length) {known : List Nat} {g : Nat → BitVec 64}
    (h : Tup r pc known g) :
    ∀ i ∈ known, g (80 + i) = BitVec.ofNat 64 ((tupOf r.prog[pc]).getD i 0) :=
  h _ (List.getElem?_eq_getElem hpc)

theorem Opnds.get {pc : Nat} (hpc : pc < r.prog.length) {g : Nat → BitVec 64} (h : Opnds r pc g) :
    ∀ s (hs : s < (opnds r.prog[pc]).length),
      (opnds r.prog[pc])[s] < 2 ^ 32 ∧ g (100 + s) = BitVec.ofNat 64 ((opnds r.prog[pc])[s]) :=
  h _ (List.getElem?_eq_getElem hpc)

/-- `Opnds` over ghosts that agree from `100` on. -/
theorem Opnds.congr {pc : Nat} {g g' : Nat → BitVec 64} (h : Opnds r pc g)
    (he : ∀ s, g' (100 + s) = g (100 + s)) : Opnds r pc g' := fun op hop s hs => by
  rw [he s]
  exact h op hop s hs

end

/-! ## Leaves -/

/-- A call leaf's writes are the frame's. -/
theorem callEdge_writes {σ : List (Nat × Sym)} {res : List (Reg64 × Nat)} {A B : Cut2} {Sy : SState}
    (h : callEdgeOk σ res A B Sy = true) : writesWithin Sy limF = true := by
  simp only [callEdgeOk, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.isEmpty_iff] at h
  obtain ⟨⟨⟨⟨⟨⟨hcok, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := h
  simp only [callOk2, Bool.and_eq_true] at hcok
  exact hcok.1.1.1.1.2

/-- RDI at a call of `g_pow` on the offset in ghost `q`. -/
theorem rdi_of [Kraken.Labels] {env : Env} {Sy : SState} {d : MachineData} (hm : Match env Sy d)
    {q e : Nat} (h : rdiOk q Sy = true) (hq : env.vars q = BitVec.ofNat 64 e) (he : e < 2 ^ 32) :
    (reg d .rdi).toNat % 2 ^ 32 = e := by
  have he64 : e < 2 ^ 64 := lt_trans he (by decide)
  simp only [rdiOk, Bool.or_eq_true, beq_iff_eq] at h
  rcases h with h | h
  · rw [show reg d .rdi = _ from hm.regs .rdi _ h]
    show (UnOp.apply .trunc .W32 (env.vars q)).toNat % 2 ^ 32 = e
    rw [hq]
    simp [UnOp.apply, ext, low, Width.bits]
    omega
  · rw [show reg d .rdi = _ from hm.regs .rdi _ h]
    show (UnOp.apply (.bytes 0 4) .W64 (env.vars q)).toNat % 2 ^ 32 = e
    rw [hq]
    simp [UnOp.apply, Sym.bytesOf]
    omega

/-- The ghosts after a call of `g_pow` from the loop, off its result and `σc`'s keys. -/
theorem gC_off [Host] {σc : List (Nat × Sym)} {res : List (Reg64 × Nat)} {E : Env}
    {d : MachineData} {q : Nat} (hσ : ∀ p ∈ σc, p.1 ≠ q) (hres : ∀ p ∈ res, p.2 ≠ q) :
    gC σc res [] E d q = E.vars q := by
  rw [gC_of_not_res hres, sv_of_none hσ]
  rfl

section
variable [Host] {rt : Runtime} {S Sc : Nat} {r : Run}

/-- **`TABLES`' bytes across a leaf that writes the frame only.** -/
theorem tables_leaf (hpre : ProgramNewPre rt S r.σ0 r.cbs r.prog r.hints r.cbl r.m0) (hS : fsz ≤ S)
    {c : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
    {s s' : MachineState} (hA : At2 r.k r.m0 fsz (Out r.σ0 S r.m0) (Hp r.σ0 r.m0) c P g s (rtRel r.σ0.own))
    (hc0 : c.rs[0]? = some (17, fsz + 8)) {Sy : SState} (hm : Match (c.envAt r.k g s.data) Sy s'.data)
    {lim : List (Nat × Nat × Nat)} (hw : writesWithin Sy lim = true) (hl : FrOnly lim = true) :
    ∀ i < 56, s'.data.dmem.get? (addrOf gPowTablesLabel + BitVec.ofNat 64 i) =
      s.data.dmem.get? (addrOf gPowTablesLabel + BitVec.ofNat 64 i) := fun _ hi =>
  (hm.sameOutside_within hA.wf hw) _ fun ha =>
    (tables_safe hpre hi).1.2.2 (frame_stack hpre hS (inLim_frame hpre hS hA hc0 hl ha).1
      (inLim_frame hpre hS hA hc0 hl ha).2)

/-- **At `tab j b`**: the first table's buffer `buf` (ghost `74`), one of `TABLES`' buffers of at
least `2^16` words, word `i` of which is `g^i`; the table's length `2^16`. -/
theorem tab_word {pc j : Nat} {g : Nat → BitVec 64} {d : MachineData} (h : Ptab rt r pc j g d) :
    ∃ cap, (g 74, 8 * cap) ∈ gPowBlocks d.dmem ∧ 2 ^ 16 ≤ cap ∧
      UsizeAt d.dmem (off (addrOf gPowTablesLabel) 16) (2 ^ 16) ∧
      ∀ i < 2 ^ 16, UsizeAt d.dmem (g 74 + BitVec.ofNat 64 (8 * i)) (gPowWord i) := by
  obtain ⟨⟨⟨-, -, -, -, -, -, ⟨-, σ, -, htab, -⟩, -⟩, -, -, hb⟩, h74⟩ := h
  obtain ⟨buf, cap, hp, hl, hcap, hmem, hks⟩ := built_tables htab (hb rfl)
  have hbuf : g 74 = buf := by
    rw [h74, show addrOf gPowTablesLabel + BitVec.ofNat 64 8 = off (addrOf gPowTablesLabel) 8 from rfl,
      (ProverAsm.Bus.X64.wordAt_of_usizeAt hp).2, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  rw [hbuf]
  refine ⟨cap, hmem, hcap, hl, fun i hi => ?_⟩
  have := ks_usize hks (i := i) (by simpa using hi)
  rwa [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi, Option.map_some,
    Option.getD_some, show 2 ^ (16 * 0) * i = i by simp] at this

/-- The table's length is not below `j + 1`: the bounds check passes. -/
theorem lenC_false {env : Env} {j : Nat} (hj : j < 6) (h : env.load 8 16 8 = BitVec.ofNat 64 (2 ^ 16)) :
    (lenC j).eval env = false := by
  interval_cases j <;>
    (show CmpOp.apply _ .W64 (env.load 8 16 8) (BitVec.ofNat 64 _) = false; rw [h]; decide)

/-- **From `tab j b`**: the first call of `g_pow`, back at `aft j 1` with the opcode's power and the
first offset's power, or a stop entry; the bounds check's panic is dead. -/
theorem tab_step (hr : r.Ok rt S) (hS : Sc + fsz ≤ S) (hgp : GPowSpec rt Sc) {pc j : Nat}
    {b : Bool} {g : Nat → BitVec 64} {s : MachineState}
    (hA : r.At S (tab j b) (Ptab rt r pc j) g s) :
    Eventually (step1 Host.exe) (fun s' ↦
      (∃ g', r.At S (aft j 1) (F rt r pc j (knownAt j 1) true) g' s') ∨ AtAllocFailure s') s := by
  have hpre := hr.2
  have hS' : fsz ≤ S := by omega
  have hP := hA.p
  obtain ⟨cap, hblk, hcap, hlen, hword⟩ := tab_word hP
  obtain ⟨⟨hcore, hop, htup, hbt⟩, h74⟩ := hP
  have hpc := hcore.1
  have hj : j < 6 := hcore.2.1 ▸ opTag_lt _
  have hn := opnds_length r.prog[pc]
  rw [hcore.2.1] at hn
  have h23 : g 23 = addrOf gPowTablesLabel := base_ghost hA (r := 8) rfl (by rfl)
  set E := (tab j b).envAt r.k g s.data with hE
  have hb8 : E.regions[8]? = some (g 23, 56) := by
    show ((tab j b).regions g)[8]? = _; rw [Cut.regions_get]; rfl
  have hb12 : E.regions[12]? = some (g 74, 48) := by
    show ((tab j b).regions g)[12]? = _; rw [Cut.regions_get]; rfl
  obtain ⟨lv, hw, hall⟩ := tab_ok hj b
  refine walk_leaves hr hA hw hall fun lf hlf s' ⟨hm, hc, hstop⟩ => ?_
  simp only [tabLeafOk, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hlf
  rcases hlf with ⟨-, hlc⟩ | ⟨⟨⟨hst, hrdi⟩, hok0⟩, hok1⟩
  · -- the bounds check's panic: dead
    exfalso
    have hl := cond_of_mem hc hlc
    rw [lenC_false hj (ProverAsm.Bus.X64.Coarsen.load_usize hb8 (by rw [h23]; exact hlen))] at hl
    cases hl
  have hok : callEdgeOk (σCall j) [(.rax, 80 + resIdx j 1)] (tab j b) (aft j 1) lf.S = true := by
    cases b <;> assumption
  have hc1 : 1 ≤ nCalls j := by interval_cases j <;> decide
  rw [resIdx_eq (le_refl 1) hc1] at hok
  have hw1 := callEdge_writes hok
  have hts := tables_leaf hpre hS' hA rfl hm hw1 rfl
  have h0 : 0 < (opnds r.prog[pc]).length := by omega
  obtain ⟨he32, h100⟩ := hop.get hpc 0 h0
  rw [hst] at hstop
  refine tab_call hr hS hA hcore ⟨fun q hq => by interval_cases q <;> rfl, rfl, rfl⟩ ?_ hm hstop rfl
    hok (fun p hp => by obtain rfl := List.mem_singleton.mp hp; omega) (Res := fun d2 ↦ (reg d2 .rax).toNat = gPowWord (opnds r.prog[pc])[0])
    (fun σ hcp => gpow_call hgp (built_leaf hpre hS' hA rfl hm hw1 rfl (hbt rfl))
      (rdi_of hm hrdi h100 he32) σ hcp) fun d2 hcore2 hb2 hres2 => ⟨hcore2, ?_, ?_, fun _ => hb2⟩
  · -- region 12: `TABLES`' first buffer
    intro q b' n hq hb' o ho
    have hlt := regions_lt (B := (tab j b).toCut) hb'
    have hlen' : (tab j b).rs.length = 13 := rfl
    obtain rfl : q = 12 := by omega
    rw [Cut.regions_get] at hb'
    simp only [show (tab j b).rs[12]? = some (74, 48) from rfl, Option.map_some, Option.some.injEq,
      Prod.mk.injEq] at hb'
    obtain ⟨rfl, rfl⟩ := hb'
    refine ⟨_, by rw [gPowBlocks_frame hts]; exact hblk, o, by omega, rfl⟩
  · -- the offsets
    refine Opnds.congr hop fun s => gC_off
      (fun p hp => by obtain rfl := List.mem_singleton.mp hp; show 80 ≠ _; omega)
      (fun p hp => by obtain rfl := List.mem_singleton.mp hp; show 80 + 1 ≠ _; omega)
  · -- word `0`, the opcode's power; word `1`, the first offset's
    refine tup_of hpc fun i hi => ?_
    simp only [knownAt, List.range_one, List.map_cons, List.map_nil, List.mem_append,
      List.mem_cons, List.mem_nil_iff, or_false, Nat.zero_add] at hi
    rw [resIdx_eq (le_refl 1) hc1] at hi
    rcases hi with hi | rfl | rfl
    · have h2 := known0_ge j i hi
      rw [gC_off (fun p hp => by obtain rfl := List.mem_singleton.mp hp; show 80 ≠ _; omega)
        (fun p hp => by obtain rfl := List.mem_singleton.mp hp; show 80 + 1 ≠ _; omega)]
      exact htup.get hpc i hi
    · rw [gC_of_not_res (by simp), show (sv (σCall j) 80) = .load 12 (8 * j) 8 from rfl]
      show E.load 12 (8 * j) 8 = _
      rw [ProverAsm.Bus.X64.Coarsen.load_usize hb12 (hword j (by omega)), tup_zero, hcore.2.1]
    · rw [gC_res, tup_opnd _ h0]
      have := tupOf_lt r.prog[pc] 1
      rw [tup_opnd _ h0] at this
      exact BitVec.eq_of_toNat_eq (by rw [hres2, BitVec.toNat_ofNat, Nat.mod_eq_of_lt this])

/-- **After call `t` of `g_pow`**: the next call, back at `aft j (t + 1)` with offset `t`'s power,
or a stop entry. -/
theorem aft_call (hr : r.Ok rt S) (hS : Sc + fsz ≤ S) (hgp : GPowSpec rt Sc) {pc j t : Nat}
    (ht1 : 1 ≤ t) (ht : t < nCalls j) {g : Nat → BitVec 64} {s : MachineState}
    (hA : r.At S (aft j t) (F rt r pc j (knownAt j t) true) g s) :
    Eventually (step1 Host.exe) (fun s' ↦
      (∃ g', r.At S (aft j (t + 1)) (F rt r pc j (knownAt j (t + 1)) true) g' s') ∨ AtAllocFailure s') s := by
  have hpre := hr.2
  have hS' : fsz ≤ S := by omega
  obtain ⟨hcore, hop, htup, hbt⟩ := hA.p
  have hpc := hcore.1
  have hj : j < 6 := hcore.2.1 ▸ opTag_lt _
  have hn := opnds_length r.prog[pc]
  rw [hcore.2.1] at hn
  obtain ⟨lv, hw, hall⟩ := aft_ok hj ht1 ht.le
  refine walk_leaves hr hA hw hall fun lf hlf s' ⟨hm, _, hstop⟩ => ?_
  simp only [aftLeafOk, ht, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at hlf
  obtain ⟨⟨hst, hrdi⟩, hok⟩ := hlf
  rw [resIdx_eq (by omega) ht] at hok
  have hw1 := callEdge_writes hok
  have hts := tables_leaf hpre hS' hA rfl hm hw1 rfl
  have hlt : t < (opnds r.prog[pc]).length := by omega
  obtain ⟨he32, h100⟩ := hop.get hpc t hlt
  rw [hst] at hstop
  refine tab_call hr hS hA hcore ⟨fun q hq => by interval_cases q <;> rfl, rfl, rfl⟩ ?_ hm hstop rfl
    hok (fun p hp => by obtain rfl := List.mem_singleton.mp hp; omega) (Res := fun d2 ↦ (reg d2 .rax).toNat = gPowWord (opnds r.prog[pc])[t])
    (fun σ hcp => gpow_call hgp (built_leaf hpre hS' hA rfl hm hw1 rfl (hbt rfl))
      (rdi_of hm hrdi h100 he32) σ hcp) fun d2 hcore2 hb2 hres2 => ⟨hcore2, ?_, ?_, fun _ => hb2⟩
  · intro q b' n hq hb'
    have hlt' := regions_lt (B := (aft j t).toCut) hb'
    have hlen' : (aft j t).rs.length = 12 := rfl
    exact absurd hq (by omega)
  · exact Opnds.congr hop fun s => gC_off (fun p hp => by cases hp)
      (fun p hp => by
        obtain rfl := List.mem_singleton.mp hp
        have := nCalls_le j
        show 80 + (t + 1) ≠ _; omega)
  · refine tup_of hpc fun i hi => ?_
    by_cases hit : i = t + 1
    · subst hit
      rw [gC_res, tup_opnd _ hlt]
      have := tupOf_lt r.prog[pc] (t + 1)
      rw [tup_opnd _ hlt] at this
      exact BitVec.eq_of_toNat_eq (by rw [hres2, BitVec.toNat_ofNat, Nat.mod_eq_of_lt this])
    · have hi' := (mem_knownAt_succ hi).resolve_right (by rw [resIdx_eq (by omega) ht]; exact hit)
      rw [gC_off (fun p hp => by cases hp)
        (fun p hp => by obtain rfl := List.mem_singleton.mp hp; show 80 + (t + 1) ≠ _; omega)]
      exact htup.get hpc i hi'

end

/-! ## The edge to the stores -/

/-- The address the stores compute for tuple word `k`. -/
theorem stAddr_eval [Kraken.Labels] (env : Env) (k : Nat) :
    (stAddr k).eval env = env.vars 48 + env.vars 32 * 8#64 + BitVec.ofNat 64 k * env.vars 46 := by
  have hrdx : ∀ k, (stRdx k).eval env =
      env.vars 48 + env.vars 32 * 8#64 + BitVec.ofNat 64 k * env.vars 46 := by
    intro k
    induction k with
    | zero =>
      show BinOp.apply .add .W64 (env.vars 48) (BinOp.apply .mul .W64 (env.vars 32) (BitVec.ofNat 64 8)) =
        _ + BitVec.ofNat 64 0 * _
      rw [show BitVec.ofNat 64 0 = (0 : BitVec 64) from rfl]
      simp only [BinOp.apply, low_W64, ext_W64]
      ring
    | succ k ih =>
      show BinOp.apply .add .W64 (env.vars 46) ((stRdx k).eval env) = _
      simp only [BinOp.apply, low_W64, ext_W64, ih, ← BitVec.natCast_eq_ofNat, Nat.cast_add,
        Nat.cast_one]
      ring
  cases k with
  | zero => exact hrdx 0
  | succ k =>
    show BinOp.apply .add .W64 ((stRdx k).eval env) (env.vars 46) = _
    simp only [BinOp.apply, low_W64, ext_W64, hrdx, ← BitVec.natCast_eq_ofNat, Nat.cast_add,
      Nat.cast_one]
    ring

/-- The lookup in a list whose first part does not hold the key. -/
theorem lookup_append_none {β : Type} {l1 l2 : List (Nat × β)} {a : Nat}
    (h : l1.lookup a = none) : (l1 ++ l2).lookup a = l2.lookup a := by
  induction l1 with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨k, v⟩ := x
    by_cases hk : a = k
    · subst hk
      simp [List.lookup] at h
    · have hk' : (a == k) = false := beq_eq_false_iff_ne.mpr hk
      have h' : xs.lookup a = none := by simpa [List.lookup, hk'] using h
      simpa [List.lookup, hk'] using ih h'

/-- The lookup in a list whose first part holds the key. -/
theorem lookup_append_some {β : Type} {l1 l2 : List (Nat × β)} {a : Nat} {v : β}
    (h : l1.lookup a = some v) : (l1 ++ l2).lookup a = some v := by
  induction l1 with
  | nil => cases h
  | cons x xs ih =>
    obtain ⟨k, w⟩ := x
    by_cases hk : a = k
    · subst hk
      simpa [List.lookup] using h
    · have hk' : (a == k) = false := beq_eq_false_iff_ne.mpr hk
      simpa [List.lookup, hk'] using ih (by simpa [List.lookup, hk'] using h)

/-- The stores' substitution: the words the arm leaves zero, the stored words' addresses. -/
theorem sv_σSt (j : Nat) :
    (∀ k < 12, sv (σSt j) (92 + k) = stAddr k) ∧
      (∀ i < 12, ¬(knownAll j).contains i → sv (σSt j) (80 + i) = .lit 0) ∧
      (∀ q, (∀ i < 12, ¬(knownAll j).contains i → q ≠ 80 + i) → (∀ k < 12, q ≠ 92 + k) →
        sv (σSt j) q = .var q) := by
  have hp1 : (((List.range 12).filter fun i ↦ !(knownAll j).contains i).map
      fun i ↦ (80 + i, Sym.lit 0)).Pairwise fun a b ↦ a.1 ≠ b.1 := by
    rw [List.pairwise_map]
    exact (List.pairwise_lt_range.sublist List.filter_sublist).imp fun h => by omega
  have hp2 : (((List.range 12).map fun k ↦ (92 + k, stAddr k))).Pairwise fun a b ↦ a.1 ≠ b.1 := by
    rw [List.pairwise_map]
    exact List.pairwise_lt_range.imp fun h => by omega
  have hn1 : ∀ q, (∀ i < 12, ¬(knownAll j).contains i → q ≠ 80 + i) →
      (((List.range 12).filter fun i ↦ !(knownAll j).contains i).map
        fun i ↦ (80 + i, Sym.lit 0)).lookup q = none := fun q h =>
    List.lookup_eq_none_iff.mpr fun p hp => bne_iff_ne.mpr fun he => by
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hp
      obtain ⟨hi1, hi2⟩ := List.mem_filter.mp hi
      exact h i (List.mem_range.mp hi1) (by simpa using hi2) he
  refine ⟨fun k hk => ?_, fun i hi hn => ?_, fun q h1 h2 => ?_⟩
  · unfold sv σSt
    rw [lookup_append_none (hn1 _ fun i hi _ => by omega),
      (ProverAsm.Model.Shim.lookup_eq_some_iff hp2).mpr
        (List.mem_map.mpr ⟨k, List.mem_range.mpr hk, rfl⟩)]
    rfl
  · unfold sv σSt
    rw [lookup_append_some ((ProverAsm.Model.Shim.lookup_eq_some_iff hp1).mpr
        (List.mem_map.mpr ⟨i, List.mem_filter.mpr ⟨List.mem_range.mpr hi, by simpa using hn⟩, rfl⟩))]
    rfl
  · unfold sv σSt
    rw [lookup_append_none (hn1 q h1), List.lookup_eq_none_iff.mpr fun p hp => bne_iff_ne.mpr
      fun he => by
        obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hp
        exact h2 k (List.mem_range.mp hk) he]
    rfl

section
variable [Host] {rt : Runtime} {S Sc : Nat} {r : Run}

/-- **The stored words are new regions of `st`**: data memory, not wrapping, born (the stacked
buffer, handed out since the entry), apart from each other and from every other region. -/
theorem fresh_st (hr : r.Ok rt S) (hS : fsz ≤ S) {A : Cut2}
    {Pa : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {s : MachineState}
    (hA : r.At S A Pa g s) (hAok : CutOk A) {pc j : Nat} (hcore : Core rt r pc j g s.data)
    {g' : Nat → BitVec 64} {d : MachineData} (hg : ∀ q < 80, g' q = g q) (hadr : StAddrs r pc g')
    (hrt : RtIn Tb rt r.σ0 r.m0 [(g 31, 128 * r.prog.length)] d) :
    Fresh2 r.m0 d (Out r.σ0 S r.m0) st g' 12 := by
  have hpre := hr.2
  obtain ⟨hrs, hlab, -⟩ := hAok
  have hpc := hcore.1
  obtain ⟨hnw, hprov⟩ := core_stk hcore
  obtain ⟨-, -, -, -, h35, ⟨-, -, -, -, h33, -⟩, -, -⟩ := hcore
  obtain ⟨-, σ, hrtσ, -, -, -, how, -⟩ := hrt
  obtain ⟨-, hlive, -⟩ := how.2 _ (List.mem_singleton_self _)
  have hmapB := (hrtσ.2.1.1.2.2 _ hlive).1
  have hadr' : ∀ k < 12, g' (92 + k) = g 31 + BitVec.ofNat 64 (8 * ((3 + k) * r.prog.length + pc)) :=
    fun k hk => by rw [hadr k hk, hg 31 (by omega)]
  have hwl : ∀ k < 12, 8 * ((3 + k) * r.prog.length + pc) + 8 ≤ 128 * r.prog.length :=
    fun k hk => by have := word_lt hpc hk; omega
  unfold NoWrap at hnw
  -- a byte of a stored word
  have hbyte : ∀ k < 12, ∀ t < 8, g' (92 + k) + BitVec.ofNat 64 t =
      g 31 + BitVec.ofNat 64 (8 * ((3 + k) * r.prog.length + pc) + t) := fun k hk t ht => by
    rw [hadr' k hk, Repr.addr_add]
  have htn : ∀ k < 12, (g' (92 + k)).toNat = (g 31).toNat + 8 * ((3 + k) * r.prog.length + pc) :=
    fun k hk => by
      rw [hadr' k hk, toNat_add_ofNat _ _ (by have := hwl k hk; omega)]
  intro q hq b n hb
  have hlt := regions_lt (B := st.toCut) hb
  have hlen : st.rs.length = 24 := rfl
  obtain ⟨k, hk, rfl, rfl, rfl⟩ := st_region hb hq
  have hk8 := hwl k hk
  refine ⟨fun t ht => by rw [hbyte k hk t ht]; exact hmapB _ (by omega),
    by unfold NoWrap; rw [htn k hk]; omega, fun r2 b2 n2 hne hb2 _ => ?_,
    fun h => absurd (List.mem_map.mpr ⟨k, List.mem_range.mpr hk, rfl⟩) h,
    fun _ t ht => ?_⟩
  · by_cases h12 : 12 ≤ r2
    · -- another stored word
      obtain ⟨k', hk', rfl, rfl, rfl⟩ := st_region hb2 h12
      have hkk : k ≠ k' := fun h => hne (by rw [h])
      have := hwl k' hk'
      unfold Apart
      rw [htn k hk, htn k' hk']
      have hne' : (3 + k) * r.prog.length + pc ≠ (3 + k') * r.prog.length + pc := fun h => by
        have := Nat.eq_of_mul_eq_mul_right (show 0 < r.prog.length by omega) (Nat.add_right_cancel h)
        omega
      omega
    · -- a base region or the instruction: the frame's or the function's to read
      refine Classical.byContradiction fun hap => ?_
      have hr2 : r2 < 12 := by omega
      have hsr : st.rs[r2]? = A.rs[r2]? := by
        rw [hrs r2 hr2]; interval_cases r2 <;> rfl
      obtain ⟨p, hp, hp80, hp0⟩ : ∃ p, A.rs[r2]? = some p ∧ p.1 < 80 ∧ 0 < p.2 := by
        rw [hrs r2 hr2]; interval_cases r2 <;> exact ⟨_, rfl, by decide, by decide⟩
      rw [Cut.regions_get, hsr, hp] at hb2
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hb2
      obtain ⟨hb2a, rfl⟩ := hb2
      have hb2' : (A.regions g)[r2]? = some (b2, p.2) := by
        rw [Cut.regions_get, hp, ← hb2a, hg _ hp80]
        rfl
      have hn2 : 0 < p.2 := hp0
      obtain ⟨a, ⟨h1, h2⟩, h3, h4⟩ := common_of_not_apart (by decide) hn2 hap
      obtain ⟨t, ht, rfl⟩ := addr_of_range h1 h2
      obtain ⟨o, ho, ho'⟩ := addr_of_range h3 h4
      have hx := base_regOk hr hS hA hrs hlab hpc h33 h35 (by omega) hb2' ho
      rw [← ho', hbyte k hk t ht] at hx
      have hlt' : 8 * ((3 + k) * r.prog.length + pc) + t < 128 * r.prog.length := by omega
      rcases hx with hf | hm
      · exact nb_not_frame hpre hS how ⟨_, List.mem_singleton_self _, _, hlt', rfl⟩ hf
      · exact (hprov _ hlt').elim hm.2.1 hm.not_unm
  · rw [hbyte k hk t ht]
    rcases hprov (8 * ((3 + k) * r.prog.length + pc) + t) (by omega) with h | h
    · exact .inl (.inl h)
    · exact .inr (Option.isNone_iff_eq_none.mp h)

/-- **After the last call of `g_pow`**: to the stores, the tuple's words known, the others zero,
the stored words' addresses. -/
theorem to_st (hr : r.Ok rt S) (hS : fsz ≤ S) {pc j : Nat} {g : Nat → BitVec 64} {s : MachineState}
    (hA : r.At S (aft j (nCalls j)) (F rt r pc j (knownAll j) true) g s) :
    Eventually (step1 Host.exe) (fun s' ↦ ∃ g', r.At S st (Pst rt r pc) g' s') s := by
  have hpre := hr.2
  obtain ⟨hcore, hop, htup, hbt⟩ := hA.p
  have hpc := hcore.1
  have htag := hcore.2.1
  have hj : j < 6 := htag ▸ opTag_lt _
  have hc1 : 1 ≤ nCalls j := by interval_cases j <;> decide
  obtain ⟨lv, hw, hall⟩ := aft_ok hj hc1 le_rfl
  refine walk_leaves hr hA hw hall fun lf hlf s' ⟨hm, _, hstop⟩ => ?_
  simp only [aftLeafOk, lt_self_iff_false, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at hlf
  obtain ⟨⟨⟨⟨hst, hed⟩, hcvd⟩, hcvl⟩, hk⟩ := hlf
  rw [hst] at hstop
  set E := (aft j (nCalls j)).envAt r.k g s.data with hE
  obtain ⟨hsA, hsW, hsV⟩ := sv_σSt j
  have hlow : ∀ q < 80, gOf (σSt j) E q = g q := fun q hq =>
    by rw [show gOf (σSt j) E q = (sv (σSt j) q).eval E from rfl,
      hsV q (fun i _ _ => by omega) (fun k _ => by omega)]; rfl
  have hadr : StAddrs r pc (gOf (σSt j) E) := fun k hk => by
    obtain ⟨-, -, h32, -, -, ⟨-, -, -, -, -, -, hmul, h48⟩, -, -⟩ := hcore
    rw [show gOf (σSt j) E (92 + k) = (sv (σSt j) (92 + k)).eval E from rfl, hsA k hk, stAddr_eval,
      hlow 31 (by omega)]
    show g 48 + g 32 * 8#64 + BitVec.ofNat 64 k * g (40 + 6) = _
    rw [h48, h32, hmul 6 (by decide) (by decide)]
    simp only [show encMult[6] = 8 from rfl, ← BitVec.natCast_eq_ofNat, Nat.cast_add, Nat.cast_mul,
      Nat.cast_ofNat]
    ring
  have hcore' := core_leaf hpre hS hA rfl hm (edge_writes hed) rfl hcore (g' := gOf (σSt j) E)
    fun i h1 h2 => hlow i (by omega)
  have hrt' := hcore'.2.2.2.2.2.2.1
  rw [hlow 31 (by omega)] at hrt'
  refine .done _ ⟨_, hA.next (B := st) hm hstop (σ := σSt j) (p := 12) hed
    (fresh_st hr hS hA ⟨fun q hq => by interval_cases q <;> rfl, rfl, rfl⟩ hcore
      (fun q hq => ?_) hadr hrt')
    (fun q hq => ?_) (fun q hq => by cases hq)
    (fun a h => h.elim (fun h => .inl (covered_all (ex := []) (fun _ _ => rfl)
      (by simp [List.all_append, hcvd, hcvl]) h)) .inr)
    ⟨⟨j, hcore'⟩, tup_of hpc fun i hi => ?_, hadr,
      built_leaf hpre hS hA rfl hm (edge_writes hed) rfl (hbt rfl)⟩⟩
  · exact hlow q hq
  · -- the stored words' aliases: their addresses
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hq
    have hk' := List.mem_range.mp hk
    show (stAddr k).eval _ = Env.base _ (12 + k) + BitVec.ofInt 64 0
    rw [Env.base_eq (n := 8) (show (st.regions (gOf (σSt j) E))[12 + k]? =
        some (gOf (σSt j) E (92 + k), 8) by rw [Cut.regions_get, st_rs hk']; rfl), stAddr_eval,
      show gOf (σSt j) E (92 + k) = (sv (σSt j) (92 + k)).eval E from rfl, hsA k hk', stAddr_eval]
    show gOf (σSt j) E 48 + gOf (σSt j) E 32 * 8#64 + BitVec.ofNat 64 k * gOf (σSt j) E 46 =
      g 48 + g 32 * 8#64 + BitVec.ofNat 64 k * g 46 + BitVec.ofInt 64 0
    rw [hlow 48 (by omega), hlow 32 (by omega), hlow 46 (by omega),
      show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
  · -- the tuple's words: those known, the others zero
    have hi' := List.mem_range.mp hi
    rw [show gOf (σSt j) E (80 + i) = (sv (σSt j) (80 + i)).eval E from rfl]
    by_cases hkn : (knownAll j).contains i = true
    · rw [hsV _ (fun i' _ hn h => hn (by obtain rfl : i' = i := (by omega); exact hkn))
        (fun k _ => by omega)]
      exact htup.get hpc i (List.contains_iff_mem.mp hkn)
    · rw [hsW i hi' hkn, tup_zeroes]
      · rfl
      rw [headOf_length_eq, htag]
      by_contra hlt
      exact hkn (known_head j hj i (by omega))

end

end

end ProverX64V3Clmul.Shim.ProgramNew.Enc

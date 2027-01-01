module

import ProverAsm.Runtime.X64.CallRuleTac
public import ProverX64V3Clmul.Shim.ProgramNew.Entry.Facts
public import ProverX64V3Clmul.Shim.ProgramNew.Entry.Walk
public import ProverX64V3Clmul.Shim.ProgramNew.Err.Facts
public import ProverX64V3Clmul.Shim.ProgramNew.Valid.Spec
public import ProverX64V3Clmul.Shim.ProgramNew.StopFail
public import ProverAsm.Heavy

/-!
# `Program::new`'s entry (P0): `EntryStep`

`entry_step`: from the entry (`entry_at`), `n` read from the compiled program (`cp_load`, `n < 2^56`):

- the capacity check passes (`cap_eval`): `.LBB188_2`'s panic is dead;
- `n = 0`: to `err`, no buffer (capacity `0`), `programNewE []` an error (`n` is no power of two);
- else `calloc(128 n, 1)` (`At2.call`, `CallocSpec`), back at `ent2` (`P2`); `128 n = 0` with `n ≠ 0`
  is dead. From `ent2` (`from_ent2`): a null block goes to `.LBB188_2`, `handle_error(8, 128 n)`, a
  stop entry (an allocation failure); else to `ent3` (`P3`: the stacked buffer the function's,
  holding zeros; the first instruction's tag `t`), the branch to `err` dead (`n > 0`). From `ent3`
  (`from_ent3`), the jump through `.LJTI188_0` (`arm_dispatch`) to arm `t`, the multiples of `n`
  `.LBB188_7` stores (`arm_mult`).
-/

namespace ProverX64V3Clmul.Shim.ProgramNew.Entry

open ProverAsm.Commit.X64 (toNat_sub_ofNat)

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Build.X64 ProverAsm.Model.End ProverAsm.Model.End.Repr
open ProverAsm.Model.Execute (Op RHint)
open ProverAsm.Model.Shim (busBits)
open ProverX64V3Clmul.Isa.ProgramNew

set_option Elab.async false
set_option linter.unusedSectionVars false

@[expose] public section

/-! ## The facts at `ent2` and `ent3` -/

section
variable [Host] (rt : Runtime) (r : Run)

/-- `n`'s ghosts: `n` (30) positive, `16 n` (40), `128 n` (55). -/
def NG (g : Nat → BitVec 64) : Prop :=
  0 < r.prog.length ∧ g 30 = BitVec.ofNat 64 r.prog.length ∧
    g 40 = BitVec.ofNat 64 (16 * r.prog.length) ∧ g 55 = BitVec.ofNat 64 (128 * r.prog.length)

/-- **The stacked buffer** (ghost `31`): `calloc`'s block of `128 n` bytes, 8-byte aligned, the
function's, its words zeros. -/
def Buf (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  g 31 ≠ 0 ∧ (g 31).toNat % 8 = 0 ∧ RtIn False rt r.σ0 r.m0 [(g 31, 128 * r.prog.length)] d ∧
    WordsAt d.dmem (g 31).toNat (List.replicate (r.prog.length <<< busBits) 0)

/-- **Back from `calloc`**: a null block, or the stacked buffer. -/
def P2 (g : Nat → BitVec 64) (d : MachineData) : Prop := NG r g ∧ (g 31 = 0 ∧ Host.refuses ∨ Buf rt r g d)

/-- **At the first instruction**: the stacked buffer; `prog`'s buffer (35), the capacity `16 n`
(36); the instruction's tag. -/
def P3 (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  NG r g ∧ Buf rt r g d ∧ g 35 = BitVec.ofNat 64 (bsWord r.cbs 8 8) ∧
    g 36 = BitVec.ofNat 64 (16 * r.prog.length) ∧
    ∃ h : 0 < r.prog.length, (tagSym.eval (ent3.envAt r.k g d)).toNat = opTag (r.prog[0]'h)

end

/-! ## The multiples of `n` -/

/-- A word, as a natural number's cast (for `ring`). -/
theorem lit (k : Nat) : BitVec.ofNat 64 k = ((k : ℕ) : BitVec 64) := rfl

/-- **The multiples of `n` at the first arm** (`encMult`): `.LBB188_7`'s `lea`s, ring identities. -/
theorem arm_mult [Kraken.Labels] {E : Env} {N : Nat} (hN : N < 2 ^ 56)
    (h30 : E.vars 30 = BitVec.ofNat 64 N) (h40 : E.vars 40 = BitVec.ofNat 64 (16 * N))
    (h55 : E.vars 55 = BitVec.ofNat 64 (128 * N)) :
    ∀ i (h : i < encMult.length), i ≠ 8 →
      gOf σArm E (40 + i) = BitVec.ofNat 64 (encMult[i] * N) := by
  intro i hi h8
  match i, hi, h8 with
  | 0, _, _ => exact h40
  | 1, _, _ =>
    show BinOp.apply .add .W64 (E.vars 30) (BinOp.apply .mul .W64 (E.vars 30) (BitVec.ofNat 64 2)) =
      BitVec.ofNat 64 (3 * N)
    rw [add64, mul64, h30, lit N, lit (3 * N), lit 2]
    rw [Nat.cast_mul]; ring
  | 2, _, _ =>
    show BinOp.apply .add .W64 (E.vars 30) (BinOp.apply .mul .W64
      (BinOp.apply .add .W64 (E.vars 30) (BinOp.apply .mul .W64 (E.vars 30) (BitVec.ofNat 64 2)))
      (BitVec.ofNat 64 4)) = BitVec.ofNat 64 (13 * N)
    rw [add64, mul64, add64, mul64, h30, lit N, lit (13 * N), lit 2, lit 4]
    rw [Nat.cast_mul]; ring
  | 3, _, _ =>
    show BinOp.apply .add .W64 (E.vars 30) (BinOp.apply .mul .W64 (E.vars 30) (BitVec.ofNat 64 4)) =
      BitVec.ofNat 64 (5 * N)
    rw [add64, mul64, h30, lit N, lit (5 * N), lit 4]
    rw [Nat.cast_mul]; ring
  | 4, _, _ =>
    show BinOp.apply .add .W64 (E.vars 30) (BinOp.apply .mul .W64 (E.vars 30) (BitVec.ofNat 64 8)) =
      BitVec.ofNat 64 (9 * N)
    rw [add64, mul64, h30, lit N, lit (9 * N), lit 8]
    rw [Nat.cast_mul]; ring
  | 5, _, _ =>
    show BinOp.apply .sub .W64 (BinOp.apply .mul .W64 (E.vars 30) (BitVec.ofNat 64 8)) (E.vars 30) =
      BitVec.ofNat 64 (7 * N)
    rw [sub64, mul64, h30, lit N, lit (7 * N), lit 8]
    rw [Nat.cast_mul]; ring
  | 6, _, _ =>
    show BinOp.apply .mul .W64 (E.vars 30) (BitVec.ofNat 64 8) = BitVec.ofNat 64 (8 * N)
    rw [mul64, h30, lit N, lit (8 * N), lit 8]
    rw [Nat.cast_mul]; ring
  | 7, _, _ =>
    show BinOp.apply .add .W64 (BinOp.apply .add .W64 (E.vars 30) (E.vars 30))
      (BinOp.apply .mul .W64 (BinOp.apply .add .W64 (E.vars 30) (E.vars 30)) (BitVec.ofNat 64 2)) =
      BitVec.ofNat 64 (6 * N)
    rw [add64, add64, mul64, h30, lit N, lit (6 * N), lit 2]
    rw [Nat.cast_mul]; ring
  | 8, _, h => exact absurd rfl h
  | 9, _, _ =>
    show BinOp.apply .add .W64 (E.vars 30) (BinOp.apply .mul .W64
      (BinOp.apply .add .W64 (E.vars 30) (BinOp.apply .mul .W64 (E.vars 30) (BitVec.ofNat 64 4)))
      (BitVec.ofNat 64 2)) = BitVec.ofNat 64 (11 * N)
    rw [add64, mul64, add64, mul64, h30, lit N, lit (11 * N), lit 2, lit 4]
    rw [Nat.cast_mul]; ring
  | 10, _, _ =>
    show BinOp.apply .add .W64 (BinOp.apply .add .W64 (E.vars 30) (E.vars 30))
      (BinOp.apply .mul .W64 (BinOp.apply .add .W64 (E.vars 30) (E.vars 30)) (BitVec.ofNat 64 4)) =
      BitVec.ofNat 64 (10 * N)
    rw [add64, add64, mul64, h30, lit N, lit (10 * N), lit 4]
    rw [Nat.cast_mul]; ring
  | 11, _, _ =>
    show BinOp.apply .sub .W64 (BinOp.apply .shl .W64 (E.vars 30) (BitVec.ofNat 64 4))
      (BinOp.apply .add .W64 (E.vars 30) (E.vars 30)) = BitVec.ofNat 64 (14 * N)
    rw [sub64, add64, h30, shl4_n hN, lit N, lit (16 * N), lit (14 * N)]
    rw [Nat.cast_mul, Nat.cast_mul]; ring
  | 12, _, _ =>
    show BinOp.apply .add .W64 (BinOp.apply .mul .W64 (E.vars 30) (BitVec.ofNat 64 4))
      (BinOp.apply .mul .W64 (BinOp.apply .mul .W64 (E.vars 30) (BitVec.ofNat 64 4))
        (BitVec.ofNat 64 2)) = BitVec.ofNat 64 (12 * N)
    rw [add64, mul64, mul64, h30, lit N, lit (12 * N), lit 2, lit 4]
    rw [Nat.cast_mul]; ring
  | 13, _, _ =>
    show BinOp.apply .add .W64 (E.vars 30) (E.vars 30) = BitVec.ofNat 64 (2 * N)
    rw [add64, h30, lit N, lit (2 * N)]
    rw [Nat.cast_mul]; ring
  | 14, _, _ =>
    show BinOp.apply .mul .W64 (E.vars 30) (BitVec.ofNat 64 4) = BitVec.ofNat 64 (4 * N)
    rw [mul64, h30, lit N, lit (4 * N), lit 4]
    rw [Nat.cast_mul]; ring
  | 15, _, _ => exact h55
  | i + 16, h, _ => exact absurd h (by simp [encMult])

/-! ## The runtime at the entry and across the frame's writes -/

section
variable [Host] {rt : Runtime} {S Sc : Nat} {r : Run}

/-- **The runtime at the entry**, holding no block. -/
theorem rtIn0 (hr : r.Ok rt S) : RtIn False rt r.σ0 r.m0 [] r.m0 := by
  have hpre := hr.2
  have hrt := pre_rt hpre
  refine ⟨hpre.2.1, r.σ0, ⟨hrt.2.1, ⟨hrt.2.2.1, hrt.2.2.2.2.1, rfl, rfl⟩, fun _ h => .inl h⟩,
    (tables_ok hpre).1, fun _ h => h, fun _ hb hb0 => absurd hb hb0, ⟨List.nodup_nil, nofun⟩,
    fun _ hb hb0 => absurd hb hb0, nofun, ⟨False.elim, fun _ hb => .inl hb, .inl fun _ _ => rfl⟩, HoleKept.refl _⟩

/-- **The stacked buffer across a leaf** that writes the frame only. -/
theorem buf_leaf (hr : r.Ok rt S) (hS : fsz ≤ S) {c : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st' : MachineState}
    (hA : r.At S c P g st) (hrs : c.rs.take 11 = baseRs) {Sy : SState}
    (hm : Match (c.envAt r.k g st.data) Sy st'.data) (hw : writesWithin Sy limF = true)
    (hB : Buf rt r g st.data) : Buf rt r g st'.data := by
  have hpre := hr.2
  obtain ⟨h0, hal, hrin, hws⟩ := hB
  have hc0 : c.rs[0]? = some (17, fsz + 8) := by
    rw [← List.getElem?_take_of_lt (show 0 < 11 by decide), hrs]; rfl
  have hs := hm.sameOutside_within hA.wf hw
  have hown := hrin.2.choose_spec.2.2.2.2.1
  refine ⟨h0, hal, Err.RtIn.leaf hpre hS hA hrs hrin hm (by decide) hw, ?_⟩
  refine Enc.wordsAt_keep hws (N := 128 * r.prog.length)
    (by simp only [List.length_replicate, busBits, Nat.shiftLeft_eq]; omega)
    fun i hi => hs _ fun ha => ?_
  exact Enc.nb_not_frame hpre hS hown ⟨_, List.mem_singleton_self _, i, hi, rfl⟩
    (Enc.inLim_frame hpre hS hA hc0 (by decide) ha)

/-- **The compiled program's bytes** at a cut whose dirty ranges are `DirtyOk`. -/
theorem cp_kept (hr : r.Ok rt S) (hS : fsz ≤ S) {c : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : r.At S c P g st) (hc : DirtyOk c = true) (hl : c.labels = labsIdx) {i : Nat}
    (hi : i < 128) : st.data.dmem.get? (reg r.m0 .rsi + BitVec.ofNat 64 i) =
      r.m0.dmem.get? (reg r.m0 .rsi + BitVec.ofNat 64 i) := by
  have hpre := hr.2
  have h23 : g 23 = addrOf gPowTablesLabel := base_ghost hA (r := 8) (by
    simp only [DirtyOk, Bool.and_eq_true, beq_iff_eq] at hc; exact hc.1.2) (by rw [hl]; rfl)
  refine mine_kept hpre hS hA hc (cp_mine hpre hi) ?_
  rw [h23]
  exact not_inRange_of_apart (objs_nw hpre).2.1 (tables_ok hpre).2.1.1
    (Apart.symm (tables_apart hpre (r := 2) (b := reg r.m0 .rsi) (n := 128) rfl (by decide)
      (by decide))) hi

end

/-! ## From `ent3`: the jump to the first instruction's arm -/

section
variable [Host] {rt : Runtime} {S Sc : Nat} {r : Run}

/-- **From `ent3`**: the jump through `.LJTI188_0` to the first instruction's arm. -/
theorem from_ent3 (hr : r.Ok rt S) (hS : fsz ≤ S) {g : Nat → BitVec 64} {st : MachineState}
    (hA : r.At S ent3 (P3 rt r) g st) :
    Eventually (step1 Host.exe) (fun st' => ∃ j, r.In S (arm j) (PArm rt r 0 j) st') st := by
  have hpre := hr.2
  have hN := pre_len hpre
  obtain ⟨⟨hn0, h30, h40, h55⟩, hB, h35, h36, hn0', htag⟩ := hA.p
  have ht6 := opTag_lt (r.prog[0]'hn0')
  have hjmp := arm_dispatch hr hS hA (by decide) rfl (by decide) (by decide) ht6 htag
  refine At2.walk hr.1 hA wEnt3 ⟨trivial, trivial⟩ ⟨fun st' ⟨hm, _, hpc⟩ => ?_, trivial⟩
  have hpc' : st'.pc = Host.addrOf (r.k + (arm (opTag (r.prog[0]'hn0'))).i) := hpc.trans hjmp
  obtain ⟨h0, hal, hrin, hws⟩ := buf_leaf hr hS hA (by decide) hm wArm hB
  have hmul := arm_mult (E := ent3.envAt r.k g st.data) hN h30 h40 h55
  refine .done _ ⟨_, _, hA.next (B := arm (opTag (r.prog[0]'hn0'))) hm hpc' (σ := σArm) (p := 12)
    (lim := limF) (eArm _ ht6) (fresh2_none (le_of_eq rfl)) (fun q hq => by cases hq)
    (fun q hq => by cases hq)
    (fun a h => h.elim (fun h => .inl (covered_all (ex := []) (fun _ _ => rfl) (cArm _ ht6) h)) .inr)
    ⟨hn0', rfl, by simp, rfl, ?_, ?_, ⟨hn0', Nat.lt_trans hN (by decide), hal, h30, h35, h36,
      hmul, ?_⟩, hrin.weaken fun h => absurd h (Nat.lt_irrefl _), ?_⟩⟩
  · show BinOp.apply .add .W64 (g 40) (BinOp.apply .mul .W64 (g 40) (BitVec.ofNat 64 2)) =
      BitVec.ofNat 64 (48 * (r.prog.length - 0))
    rw [add64, mul64, h40, Nat.sub_zero]; rw [lit (16 * r.prog.length), lit (48 * r.prog.length), lit 2]
    rw [Nat.cast_mul, Nat.cast_mul]; ring
  · show g 35 = g 35 + BitVec.ofNat 64 (48 * 0)
    simp
  · show BinOp.apply .add .W64 (g 31) (BinOp.apply .mul .W64
      (BinOp.apply .add .W64 (g 30) (BinOp.apply .mul .W64 (g 30) (BitVec.ofNat 64 2)))
      (BitVec.ofNat 64 8)) = g 31 + BitVec.ofNat 64 (24 * r.prog.length)
    rw [add64, mul64, add64, mul64, h30, lit r.prog.length, lit (24 * r.prog.length), lit 2, lit 8]
    rw [Nat.cast_mul]; ring
  · rw [stackedUpTo_zero, Array.toList_replicate]
    exact hws

end

/-! ## From `ent2`: `calloc`'s block -/

section
variable [Host] {rt : Runtime} {S Sc : Nat} {r : Run}

/-- **The first instruction's bytes** in `prog`'s buffer (`bsWord cbs 8 8`): the function's to read,
none of `TABLES`', in a block of `cbl` of `48 cap` bytes, `cap ≥ 1`. -/
theorem instr0 (hr : r.Ok rt S) (hn0 : 0 < r.prog.length) {o : Nat} (ho : o < 48) :
    Mine r.σ0 S r.m0 (BitVec.ofNat 64 (bsWord r.cbs 8 8) + BitVec.ofNat 64 o) ∧
      ¬InRange (addrOf gPowTablesLabel) 56 (BitVec.ofNat 64 (bsWord r.cbs 8 8) + BitVec.ofNat 64 o) := by
  have h := Enc.instr_mine hr (pc := 0) hn0 (g := fun _ => BitVec.ofNat 64 (bsWord r.cbs 8 8)) rfl
    (by simp) (o := o) ho
  exact h

/-- **The first instruction's tag** in memory that is the entry's there: its first byte. -/
theorem tag_byte (hr : r.Ok rt S) (hn0 : 0 < r.prog.length) {d : DataMem}
    (hd : d.get? (BitVec.ofNat 64 (bsWord r.cbs 8 8) + BitVec.ofNat 64 0) =
      r.m0.dmem.get? (BitVec.ofNat 64 (bsWord r.cbs 8 8) + BitVec.ofNat 64 0)) :
    ((d.get? (BitVec.ofNat 64 (bsWord r.cbs 8 8) + BitVec.ofNat 64 0)).getD 0).toNat =
      opTag (r.prog[0]'hn0) := by
  obtain ⟨hmem, hle, hcap, hvb⟩ := Enc.prog_block hr hn0
  have hop := opAt_tag (hvb.2.2.2.2 0 hn0).2
  have hr0 := restrict_of_mem (d := r.m0.dmem) hmem (i := 0) (by dsimp only; omega) (by decide)
  dsimp only at hr0
  rw [hd, ← hop]
  unfold ProverX64V3Clmul.Shim.DecodeOp.byteAt elemAddr
  rw [Repr.addr_add, Nat.mul_zero, Nat.add_zero, hr0]

/-- **`prog`'s buffer as region `11`** of `ent3`, new at the edge from `ent2`. -/
theorem fresh3 (hr : r.Ok rt S) (hS : fsz ≤ S) (hn0 : 0 < r.prog.length) {g : Nat → BitVec 64}
    {d : MachineData} (hk : KeptRel (rtRel r.σ0.own) r.m0.dmem d.dmem) (h17 : g 17 = rspOf r.m0 - BitVec.ofNat 64 fsz)
    (h5 : g 5 = reg r.m0 .rdi) (h23 : g 23 = addrOf gPowTablesLabel)
    (h35 : g 35 = BitVec.ofNat 64 (bsWord r.cbs 8 8)) :
    Fresh2 r.m0 d (Out r.σ0 S r.m0) ent3 g 11 := by
  have hpre := hr.2
  obtain ⟨hmem, hle, hcap, -⟩ := Enc.prog_block hr hn0
  have hlive := hpre.2.2.2.2.2.2.2.2.2.1 _ hmem
  have hnwB := ((pre_rt hpre).2.2.1.2.2 _ hlive).2.1
  have hnw : NoWrap (g 35) 48 := by
    rw [h35]
    unfold NoWrap at hnwB ⊢
    exact Nat.le_trans (Nat.add_le_add_left (by dsimp only; omega) _) hnwB
  intro rr hrr b n hb
  have hlt : rr < 12 := by
    have := regions_lt (B := ent3.toCut) hb
    exact this
  obtain rfl : rr = 11 := by omega
  have hb' : (ent3.regions g)[11]? = some (g 35, 48) := rfl
  rw [hb'] at hb
  simp only [Option.some.injEq, Prod.mk.injEq] at hb
  obtain ⟨rfl, rfl⟩ := hb
  have hmine : ∀ i < 48, Mine r.σ0 S r.m0 (g 35 + BitVec.ofNat 64 i) ∧
      ¬InRange (addrOf gPowTablesLabel) 56 (g 35 + BitVec.ofNat 64 i) := fun i hi => by
    rw [h35]; exact instr0 hr hn0 hi
  refine ⟨fun i hi => hk.getRt (hmine i hi).1.2.1 (hmine i hi).1.1, hnw, fun r2 b2 n2 hne hb2 hro => ?_,
    fun _ i hi => (hmine i hi).1.not_out hpre, fun h => by cases h⟩
  have hr2 : r2 < 12 := regions_lt (B := ent3.toCut) hb2
  have hro' : r2 ∉ ent3.ro := hro.resolve_left (by decide)
  have hn2 : 0 < n2 := by
    rw [Cut.regions_get] at hb2
    obtain ⟨q, hq, he⟩ := Option.map_eq_some_iff.mp hb2
    simp only [Prod.mk.injEq] at he
    rw [← he.2]
    have hall : ∀ q ∈ ent3.rs, 0 < q.2 := by decide
    exact hall q (List.mem_of_getElem? hq)
  refine Iv.apart_of_bytes (by decide) hn2 fun i hi j hj he => ?_
  -- the writable regions: the frame (0), the slot (1), `TABLES` (8)
  interval_cases r2
  · have e : (ent3.regions g)[0]? = some (g 17, fsz + 8) := rfl
    rw [e] at hb2
    simp only [Option.some.injEq, Prod.mk.injEq] at hb2
    obtain ⟨rfl, rfl⟩ := hb2
    rw [h17] at he
    exact (hmine i hi).1.2.2 (he ▸ (frame_byte hpre hS hj).1)
  · have e : (ent3.regions g)[1]? = some (g 5, 216) := rfl
    rw [e] at hb2
    simp only [Option.some.injEq, Prod.mk.injEq] at hb2
    obtain ⟨rfl, rfl⟩ := hb2
    rw [h5] at he
    refine obj_not_cbl hpre (q := (reg r.m0 .rdi, 216)) (.inl rfl) hj ⟨_, hmem, ?_⟩
    rw [← he, h35]
    exact Iv.inRange_self hnwB (by dsimp only; omega)
  all_goals try exact absurd hro' (by decide)
  · have e : (ent3.regions g)[8]? = some (g 23, 56) := rfl
    rw [e] at hb2
    simp only [Option.some.injEq, Prod.mk.injEq] at hb2
    obtain ⟨rfl, rfl⟩ := hb2
    rw [h23] at he
    exact (hmine i hi).2 (he ▸ Iv.inRange_self (tables_ok hpre).2.1.1 hj)

/-- **From `ent2`**: a null block to `handle_error` (an allocation failure), else to `ent3` and on
to the first instruction's arm; the branch to `err` is dead (`n > 0`). -/
theorem from_ent2 (hr : r.Ok rt S) (hS : fsz ≤ S) {g : Nat → BitVec 64} {st : MachineState}
    (hA : r.At S ent2 (P2 rt r) g st) :
    Eventually (step1 Host.exe)
      (fun st' => PnStop st' ∨ ∃ j, r.In S (arm j) (PArm rt r 0 j) st') st := by
  have hpre := hr.2
  have hN := pre_len hpre
  obtain ⟨⟨hn0, h30, h40, h55⟩, hcase⟩ := hA.p
  refine At2.walk hr.1 hA wEnt2 ⟨trivial, trivial, trivial, trivial⟩
    ⟨fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨_, hc, _⟩ => ?_, trivial⟩
  · -- a null block: `handle_error`
    have hz : g 31 = 0 := by have := hc.1; simpa [SBool.eval, Sym.eval, eq64, and64] using this
    exact (ent_fail hr.1 hA (Iv.region0 (by decide)) (by decide) hm rspN (lit_ne hm rdiN (by decide)) hpc (hcase.elim (·.2) fun h => absurd hz h.1)).mono
      fun _ h => .inl (.of_fail h)
  · -- the block: to `ent3`
    have h31 : g 31 ≠ 0 := fun h => by
      have h2 : CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (g 31) (g 31)) (BitVec.ofNat 64 0) =
        false := hc.2.1
      rw [and64, eq64, h] at h2
      exact absurd h2 (by decide)
    have hB := hcase.resolve_left fun h => h31 h.1
    have hk0 : KeptRel (rtRel r.σ0.own) r.m0.dmem st'.data.dmem := hA.kept.trans (hm.kept_ro hA.wf)
    have h23 : g 23 = addrOf gPowTablesLabel :=
      base_ghost hA (r := 8) (j := 23) (n := 56) (l := gPowTablesLabel) rfl (by decide)
    have hcp : ∀ i < 128, (ent2.envAt r.k g st.data).mem0.get? (reg r.m0 .rsi + BitVec.ofNat 64 i) =
        r.m0.dmem.get? (reg r.m0 .rsi + BitVec.ofNat 64 i) := fun i hi =>
      cp_kept hr hS hA (by decide) rfl hi
    have hb2 : (ent2.envAt r.k g st.data).base 2 = reg r.m0 .rsi :=
      (Env.base_eq (show (ent2.envAt r.k g st.data).regions[2]? = some (g 4, 128) from rfl)).trans
        (hA.fixed.regs .rsi)
    have h35 : gOf σE3 (ent2.envAt r.k g st.data) 35 = BitVec.ofNat 64 (bsWord r.cbs 8 8) :=
      cp_load hpre hb2 hcp (by decide)
    -- the instruction's first byte, as at the entry
    have hbyte : st'.data.dmem.get? (BitVec.ofNat 64 (bsWord r.cbs 8 8) + BitVec.ofNat 64 0) =
        r.m0.dmem.get? (BitVec.ofNat 64 (bsWord r.cbs 8 8) + BitVec.ofNat 64 0) := by
      obtain ⟨hmi, hnt⟩ := instr0 hr hn0 (o := 0) (by decide)
      have hc0 : ent2.rs[0]? = some (17, fsz + 8) := rfl
      rw [hm.sameOutside_within hA.wf wE3 _ fun ha =>
        hmi.2.2 (frame_stack hpre hS (Enc.inLim_frame hpre hS hA hc0 (by decide) ha).1
          (Enc.inLim_frame hpre hS hA hc0 (by decide) ha).2)]
      exact mine_kept hpre hS hA (by decide) hmi (by rw [h23]; exact hnt)
    have htag : (tagSym.eval (ent3.envAt r.k (gOf σE3 (ent2.envAt r.k g st.data)) st'.data)).toNat =
        opTag (r.prog[0]'hn0) := by
      have hb11 : (ent3.envAt r.k (gOf σE3 (ent2.envAt r.k g st.data)) st'.data).base 11 =
          BitVec.ofNat 64 (bsWord r.cbs 8 8) := by
        refine (Env.base_eq (show (ent3.envAt r.k (gOf σE3 (ent2.envAt r.k g st.data))
          st'.data).regions[11]? = some (gOf σE3 (ent2.envAt r.k g st.data) 35, 48) from rfl)).trans ?_
        exact h35
      show (UnOp.apply (.zext .W8) .W32
        ((ent3.envAt r.k (gOf σE3 (ent2.envAt r.k g st.data)) st'.data).load 11 0 1)).toNat = _
      rw [env_load, hb11, wordOf_one]
      have hlt : ((st'.data.dmem.get? (BitVec.ofNat 64 (bsWord r.cbs 8 8) + BitVec.ofNat 64 0)).getD
          0).toNat < 256 := UInt8.toNat_lt _
      rw [show (ent3.envAt r.k (gOf σE3 (ent2.envAt r.k g st.data)) st'.data).mem0 = st'.data.dmem
        from rfl, zext8 hlt]
      exact tag_byte hr hn0 hbyte
    have ht6 := opTag_lt (r.prog[0]'hn0)
    have hP3 : P3 rt r (gOf σE3 (ent2.envAt r.k g st.data)) st'.data :=
      ⟨⟨hn0, h30, h40, h55⟩, (buf_leaf hr hS hA (by decide) hm wE3 hB : Buf rt r g st'.data), h35, h40,
        hn0, htag⟩
    have h17 := base17 hA
    have h5 := hA.fixed.regs .rdi
    have hA3 : r.At S ent3 (P3 rt r) (gOf σE3 (ent2.envAt r.k g st.data)) st' :=
      hA.next (B := ent3) hm hpc (σ := σE3) (p := 11) (lim := limF) eE3
        (fresh3 hr hS hn0 hk0 (g := gOf σE3 (ent2.envAt r.k g st.data)) h17 h5 h23 h35)
        (fun q hq => by cases hq)
        (fun q hq => by
          change q ∈ [(tagSym, 6)] at hq
          rw [List.mem_singleton] at hq
          subst hq
          show (tagSym.eval _).toNat < 6
          rw [htag]
          exact ht6)
        (fun a h => h.elim (fun h => .inl (covered_all (ex := []) (fun _ _ => rfl) cE3 h)) .inr)
        hP3
    exact (from_ent3 hr hS hA3).mono fun _ h => .inr h
  · -- `n = 0` with a block: dead
    exfalso
    have h1 : (!(CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (g 30) (g 30)) (BitVec.ofNat 64 0))) =
      false := hc.1
    rw [and64, eq64, h30] at h1
    have h0 : (BitVec.ofNat 64 r.prog.length == BitVec.ofNat 64 0) = true := by
      revert h1
      cases (BitVec.ofNat 64 r.prog.length == BitVec.ofNat 64 0) <;> decide
    have := (ofNat_beq_zero (lt64 hN)).mp h0
    omega

end

/-! ## From the entry -/

section
variable [Host] {rt : Runtime} {S Sc : Nat} {r : Run}

/-- **P0**: from the entry to the first instruction's arm, or to `err` with no instruction. -/
theorem entry_step (hcal : CallocSpec rt Sc) (hS : Sc + fsz ≤ S) : EntryStep rt S := by
  intro r hr
  have hpre := hr.2
  have hS0 : fsz ≤ S := by omega
  have hN := pre_len hpre
  have hA := (entry_at (k := r.k) hpre hS0).toRel (rel := rtRel r.σ0.own)
  let E := entry.envAt r.k (g0 r.m0) r.m0
  have hb2 : E.base 2 = reg r.m0 .rsi :=
    (Env.base_eq (show E.regions[2]? = some (g0 r.m0 4, 128) from rfl)).trans (hA.fixed.regs .rsi)
  have hx : E.load 2 16 8 = BitVec.ofNat 64 r.prog.length := by
    rw [cp_load hpre hb2 (fun _ _ => rfl) (by decide), pre_n hpre]
  have hcap := cap_eval hN hx
  have hrs : entry.rs.take 11 = baseRs := by decide
  refine At2.walk hr.1 hA wEnt ⟨trivial, trivial, rfl, trivial, trivial⟩
    ⟨fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨_, hc, _⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_,
      fun st' ⟨_, hc, _⟩ => ?_, trivial⟩
  · -- `n = 0`: to `err`
    have h0 : r.prog.length = 0 := by
      have h1 : (SBool.cmp .eq .W64 (.bin .and .W64 (.load 2 16 8) (.load 2 16 8)) (.lit 0)).eval E =
        true := hc.1
      rw [n0_eval hx] at h1
      exact (ofNat_beq_zero (lt64 hN)).mp h1
    have hnil : r.prog = [] := List.eq_nil_of_length_eq_zero h0
    have herr : ∃ e, programNewE r.prog = .error e :=
      Valid.programNewE_err_n (by rw [hnil]; intro op h; cases h) fun ⟨hp, _⟩ => by
        have := Nat.pos_of_isPowerOfTwo hp
        omega
    refine .done _ (.inr (.inr ⟨_, hA.next (B := err) hm hpc (σ := σErr) (p := 11) (lim := limF)
      eErr (fresh2_none (le_of_eq rfl)) (fun q hq => by cases hq) (fun q hq => by cases hq)
      (fun a h => h.elim (fun h => .inl (covered_all (ex := []) (fun _ _ => rfl) cErr h)) .inr)
      ⟨herr, ?_⟩⟩))
    show RtIn False rt r.σ0 r.m0 [] st'.data
    exact Err.RtIn.leaf hpre hS0 hA hrs (rtIn0 hr) hm (by decide) wErr
  · -- `n ≠ 0` and `128 n = 0`: dead
    exfalso
    have h1 : (SBool.cmp .eq .W64 (.bin .and .W64 (.load 2 16 8) (.load 2 16 8)) (.lit 0)).eval E =
      false := hc.1
    have h2 : (SBool.cmp .eq .W64 (.bin .and .W64 (.bin .shl .W64 (.load 2 16 8) (.lit 7))
      (.bin .shl .W64 (.load 2 16 8) (.lit 7))) (.lit 0)).eval E = true := hc.2.1
    rw [n0_eval hx] at h1
    rw [n128_eval hN hx] at h2
    have := (ofNat_beq_zero (mul_lt hN (le_refl _))).mp h2
    have h1' : r.prog.length ≠ 0 := fun h => by
      rw [(ofNat_beq_zero (lt64 hN)).mpr h] at h1
      cases h1
    omega
  · -- `calloc(128 n, 1)`
    have h2 : (SBool.cmp .eq .W64 (.bin .and .W64 (.bin .shl .W64 (.load 2 16 8) (.lit 7))
      (.bin .shl .W64 (.load 2 16 8) (.lit 7))) (.lit 0)).eval E = false := hc.1
    rw [n128_eval hN hx] at h2
    have hn0 : r.prog.length ≠ 0 := fun h => by
      rw [(ofNat_beq_zero (mul_lt hN (le_refl _))).mpr (by omega)] at h2
      cases h2
    obtain ⟨hdf1, σ1, hB1⟩ := Err.RtIn.leaf hpre hS0 hA hrs (rtIn0 hr) hm (by decide) wCal
    have hrsp := Err.rsp_call hA (by decide) hm rspCal
    have hk0 : KeptRel (rtRel r.σ0.own) r.m0.dmem st'.data.dmem := hA.kept.trans (hm.kept_ro hA.wf)
    have hrdi : reg st'.data .rdi = BitVec.ofNat 64 (128 * r.prog.length) := by
      rw [show reg st'.data .rdi = _ from hm.regs .rdi _ rdiCal]
      show BinOp.apply .shl .W64 (E.load 2 16 8) (BitVec.ofNat 64 7) = _
      rw [hx, shl7_n hN]
    have hrsi : reg st'.data .rsi = BitVec.ofNat 64 1 := hm.regs .rsi _ rsiCal
    have hsz : (reg st'.data .rdi).toNat * (reg st'.data .rsi).toNat = 128 * r.prog.length := by
      rw [hrdi, hrsi, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (mul_lt hN (le_refl _)), Nat.mod_eq_of_lt (show 1 < 2 ^ 64 by decide),
        Nat.mul_one]
    have hPc : RtPre rt Sc σ1 st'.data ∧ 0 < (reg st'.data .rdi).toNat * (reg st'.data .rsi).toNat ∧
        CallRule st'.data :=
      ⟨rtPre_call hpre hS hB1.1 hk0 hrsp, by rw [hsz]; omega, by call_rule hdf1⟩
    refine Eventually.bind (At2.call (B := ent2) (P' := P2 rt r) (H' := Hp r.σ0 r.m0) hA hm hpc
      (hcal σ1) hPc rfl (σ := σCal) (res := [(.rax, 31)]) (resM := []) (p := 11) (lim := limF)
      (clim := []) (cp := [])
      (Rc := fun a => σ1.own a ∨ scratch st'.data Sc a ∨ False ∨ (st'.data.dmem.get? a).isNone)
      chkCal ?_) fun st2 h2 => (from_ent2 hr hS0 h2).mono fun _ h => h.imp_right .inl
    rintro st2 ⟨⟨σ2, hal, hz⟩, hdf2⟩
    have hpost := hal.1
    have hNG : NG r (gC σCal [(.rax, 31)] [] E st2.data) := by
      refine ⟨Nat.pos_of_ne_zero hn0, hx, ?_, ?_⟩
      · show BinOp.apply .shl .W64 (E.load 2 16 8) (BitVec.ofNat 64 4) = _
        rw [hx, shl4_n hN]
      · show BinOp.apply .shl .W64 (E.load 2 16 8) (BitVec.ofNat 64 7) = _
        rw [hx, shl7_n hN]
    refine ⟨Iv.rt_callEff hpre hS hA (by decide) (by decide) hm hrsp hB1.1 hpost.toFree (fun _ h => h.elim),
      (fun c hc => by cases hc), fresh2_none (le_of_eq rfl), (fun q hq => by cases hq),
      (fun q hq => by cases hq),
      fun a h => h.elim (fun h => .inl (covered_all (ex := exOf [(.rax, 31)] []) (gC_gok _ _ _ _ _)
        covCal h)) (fun h => .inr (.inl h)), hNG, ?_⟩
    rcases hal.2.1 with ⟨h0, -, hrf⟩ | ⟨h0, hH, halign, hl⟩
    · exact .inl ⟨h0, hrf⟩
    · rw [hsz] at hH hl halign
      obtain ⟨-, hbytes⟩ := hz h0
      rw [hsz] at hbytes
      refine .inr ⟨h0, halign 3 (by decide)
          (show 2 ^ 3 ≤ 128 * r.prog.length by rw [show (2 : Nat) ^ 3 = 8 from rfl]; omega),
        Iv.rtIn_iff.mpr ⟨hdf2, σ2,
          (Iv.RtB.alloc hpre hS hB1 hk0 hrsp hpost hH (by omega) hl hal.2.2).1⟩, ?_⟩
      refine wordsAt_zeros ?_
      rw [show 8 * (r.prog.length <<< busBits) = 128 * r.prog.length by
        simp only [busBits, Nat.shiftLeft_eq]; omega]
      exact hbytes
  · -- the capacity check failed: dead under `n < 2^56`
    exfalso
    have h4 : capC.eval E = false := hc.1
    rw [hcap] at h4
    cases h4

end

end

#guard_axioms entry_step

end ProverX64V3Clmul.Shim.ProgramNew.Entry

module

public import ProverX64V3Clmul.Shim.Drop.Compiled.Exec
public import ProverX64V3Clmul.Shim.Drop.Hints.Spec
public import ProverX64V3Clmul.Shim.ProgramNew.Contract

/-!
# The `CompiledProgram` drop: its context and the hint map's layout

`C0`: what the run of `drop_glue::<CompiledProgram>` holds after its pushes: `Pre` for the program at
`a` (`objs`: its 128 bytes and the jump table) and its blocks (`cb`: `prog`'s buffer, then the hint
map's), `Pushed`, the code placed, `free`'s contract, the hint map's table (at `hA a`, `72` bytes in)
well formed (`HintsTableOk`), the jump table's entries. `Cx`: `C0` for a table that is not the empty
singleton; from it, the table's block and the areas the drop reads in it (`Cx.group_in`, `Cx.bucket_in`), each
full bucket's `Vec<RHint>` and its elements (`Cx.elem_in`), and the blocks in the order the drop frees
them (`Cx.all_eq`), `prog`'s buffer before every `pre`.
-/

namespace ProverX64V3Clmul.Shim.Drop.Compiled

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime ProverX64V3Clmul.Calib
open ProverX64V3Clmul.KeccakGkr ProverAsm.Model.End ProverX64V3Clmul.Isa.IsaCompiledProgramCompiledProgram
open ProverX64V3Clmul.Shim.Drop.Hints (hF fi fiAt fi_getElem_mem bkt bblk table ups ups_succ
  ups_zero ups_prefix hintsBlocks_eq)

@[expose] public section

/-- The jump table's targets, by tag. -/
abbrev jtT : List Label := ProgramNew.compiledDropJt.2

/-- The jump table's address. -/
abbrev jtA [Kraken.Labels] : BitVec 64 := (Kraken.label! ProgramNew.compiledDropJt.1).toBitVec

/-- The jump table's entries: the `j`th `i32` the offset of target `j`'s address from the table. -/
def JtAt [Kraken.Labels] (d : DataMem) : Prop :=
  ∀ j (h : j < jtT.length), ∃ v : BitVec 32,
    BytesAt d (jtA + BitVec.ofNat 64 (4 * j)) ((List.range 4).map fun i ↦ (v.toNat / 256 ^ i % 256).toUInt8) ∧
    jtA + v.signExtend 64 = (Kraken.label! jtT[j]).toBitVec

/-- The drop's objects: the program's 128 bytes and the jump table. -/
abbrev objs [Kraken.Labels] (a : BitVec 64) : List Blk := [(a, 128), (jtA, 64)]

/-- The hint map's address. -/
abbrev hA (a : BitVec 64) : BitVec 64 := a + BitVec.ofNat 64 72

/-- `prog`'s buffer. -/
abbrev b0s (m0 : MachineData) (a : BitVec 64) : List Blk :=
  vecBlock 48 (fieldOf m0.dmem a 0) (fieldOf m0.dmem a 1)

/-- The program's blocks in the drop's order: `prog`'s buffer, the hint map's. -/
def cb (m0 : MachineData) (a : BitVec 64) : List Blk := b0s m0 a ++ hintsBlocks m0.dmem (hA a)

/-- The control bytes' address. -/
abbrev ctl (m0 : MachineData) (a : BitVec 64) : BitVec 64 := BitVec.ofNat 64 (fieldOf m0.dmem (hA a) 0)

/-- The bucket mask. -/
abbrev msk (m0 : MachineData) (a : BitVec 64) : Nat := fieldOf m0.dmem (hA a) 1

/-- The items. -/
abbrev itm (m0 : MachineData) (a : BitVec 64) : Nat := fieldOf m0.dmem (hA a) 3

/-- The `t`th full bucket's address. -/
abbrev bk (m0 : MachineData) (a : BitVec 64) (t : Nat) : BitVec 64 :=
  bkt (ctl m0 a) (fiAt m0.dmem (ctl m0 a) (msk m0 a) t)

/-- The `t`th full bucket's `Vec<RHint>`: capacity, buffer, length. -/
abbrev vcap (m0 : MachineData) (a : BitVec 64) (t : Nat) : Nat := fieldOf m0.dmem (bk m0 a t) 1
abbrev vptr (m0 : MachineData) (a : BitVec 64) (t : Nat) : Nat := fieldOf m0.dmem (bk m0 a t) 2
abbrev vlen (m0 : MachineData) (a : BitVec 64) (t : Nat) : Nat := fieldOf m0.dmem (bk m0 a t) 3

/-- The `j`th `RHint` of the `t`th full bucket. -/
abbrev elem (m0 : MachineData) (a : BitVec 64) (t j : Nat) : BitVec 64 :=
  BitVec.ofNat 64 (vptr m0 a t) + BitVec.ofNat 64 (40 * j)

/-- The blocks of the `t`th full bucket's `RHint`s. -/
abbrev rbk (m0 : MachineData) (a : BitVec 64) (t j : Nat) : List Blk := rhintBlocks m0.dmem (elem m0 a t j)

/-- The blocks given back before the `t`th full bucket's: `prog`'s buffer, the first `t` full
buckets'. -/
def pre (m0 : MachineData) (a : BitVec 64) (t : Nat) : List Blk :=
  b0s m0 a ++ ups (bblk m0.dmem (ctl m0 a) (msk m0 a)) t

/-- The `t`th full bucket's `Vec`'s buffer. -/
abbrev vblk (m0 : MachineData) (a : BitVec 64) (t : Nat) : List Blk := vecBlock 40 (vcap m0 a t) (vptr m0 a t)

/-- **The run's context after the pushes.** -/
structure C0 [Host] (k : Nat) (rt : Runtime) (S Sf : Nat) (σ : RtState) (a : BitVec 64)
    (m0 mp : MachineData) : Prop where
  V : Pre hF rt S σ (objs a) (cb m0 a) m0
  P : Pushed hF rt S σ m0 mp
  hp : Placed code k
  hdk : DfKept
  hfree : FreeSpec rt Sf
  hSf : Sf ≤ S
  tab : HintsTableOk m0.dmem (hA a)
  jt : JtAt m0.dmem

/-- **The context of the hint map's walk**: its table is not the empty singleton. -/
structure Cx [Host] (k : Nat) (rt : Runtime) (S Sf : Nat) (σ : RtState) (a : BitVec 64)
    (m0 mp : MachineData) : Prop extends C0 k rt S Sf σ a m0 mp where
  mask : msk m0 a ≠ 0

end

public section
variable [Host] {k : Nat} {rt : Runtime} {S Sf : Nat} {σ : RtState} {a : BitVec 64} {m0 mp : MachineData}

omit [Host] in
theorem bblk_eq (t : Nat) :
    bblk m0.dmem (ctl m0 a) (msk m0 a) t = ups (rbk m0 a t) (vlen m0 a t) ++ vblk m0 a t := rfl

omit [Host] in
/-- The blocks given back up to the `t`th full bucket's buffer. -/
theorem pfx_vec (t : Nat) :
    pre m0 a t ++ ups (rbk m0 a t) (vlen m0 a t) ++ vblk m0 a t = pre m0 a (t + 1) := by
  simp only [pre, ups_succ, bblk_eq, List.append_assoc]

omit [Host] in
theorem pre_le {i j : Nat} (h : i ≤ j) : pre m0 a i <+: pre m0 a j :=
  (List.prefix_append_right_inj _).mpr (ups_prefix _ h)

omit [Host] in
/-- The blocks up to the `j`th `RHint` of the `t`th full bucket come before the table's. -/
theorem pfx_el {t j : Nat} (ht : t < itm m0 a) (hj : j ≤ vlen m0 a t) :
    pre m0 a t ++ ups (rbk m0 a t) j <+: pre m0 a (itm m0 a) := by
  refine List.IsPrefix.trans ?_ (pre_le (show t + 1 ≤ itm m0 a by omega))
  rw [← pfx_vec, List.append_assoc]
  exact (List.prefix_append_right_inj _).mpr ((ups_prefix _ hj).trans (List.prefix_append _ _))

omit [Host] in
theorem pre_zero : pre m0 a 0 = b0s m0 a := by
  rw [pre, ups_zero, List.append_nil]

section
variable (C : Cx k rt S Sf σ a m0 mp)
include C

theorem Cx.fi_len : (fi m0.dmem (ctl m0 a) (msk m0 a)).length = itm m0 a := (C.tab C.mask).2.2.1

theorem Cx.all_eq : cb m0 a = pre m0 a (itm m0 a) ++ [table (ctl m0 a) (msk m0 a)] :=
  (congrArg (b0s m0 a ++ ·) (hintsBlocks_eq C.mask C.fi_len)).trans (List.append_assoc _ _ _).symm

theorem Cx.table_mem : table (ctl m0 a) (msk m0 a) ∈ cb m0 a := by
  rw [C.all_eq]; exact List.mem_append_right _ List.mem_cons_self

/-- The blocks given back before the table's do not include it. -/
theorem Cx.table_not {d : List Blk} (hd : d <+: pre m0 a (itm m0 a)) : table (ctl m0 a) (msk m0 a) ∉ d := by
  have hn := C.V.nodup
  rw [C.all_eq, List.nodup_append] at hn
  exact fun hm ↦ hn.2.2 _ (hd.subset hm) _ List.mem_cons_self rfl

/-- **The table's block**: below the control bytes by the buckets' bytes, not wrapping around. -/
theorem Cx.table_nat :
    (table (ctl m0 a) (msk m0 a)).1.toNat + 32 * (msk m0 a + 1) = (ctl m0 a).toNat ∧
      (ctl m0 a).toNat + msk m0 a + 17 ≤ 2 ^ 64 := by
  have hnw := (C.V.blk C.table_mem).2.2
  unfold NoWrap table at hnw
  unfold table
  simp only at hnw ⊢
  have h1 : 32 * (msk m0 a + 1) < 2 ^ 64 := by omega
  have := BitVec.toNat_sub (ctl m0 a) (BitVec.ofNat 64 (32 * (msk m0 a + 1)))
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h1] at this
  rw [this] at hnw ⊢
  have := (ctl m0 a).isLt
  constructor <;> omega

/-- Group `g`'s 16 control bytes, `16 g` at most the mask, in the table's block. -/
theorem Cx.group_in {g : Nat} (hg : 16 * g ≤ msk m0 a) :
    Within (ctl m0 a + BitVec.ofNat 64 (16 * g)) 16 (table (ctl m0 a) (msk m0 a)).1
      (table (ctl m0 a) (msk m0 a)).2 := by
  obtain ⟨h1, h2⟩ := C.table_nat
  unfold Within
  rw [toNat_add_of_lt (by omega)]
  unfold table at h1 ⊢
  simp only at h1 ⊢
  omega

/-- Bucket `i`'s 32 bytes, `i` at most the mask, in the table's block. -/
theorem Cx.bucket_in {i : Nat} (hi : i ≤ msk m0 a) :
    Within (bkt (ctl m0 a) i) 32 (table (ctl m0 a) (msk m0 a)).1 (table (ctl m0 a) (msk m0 a)).2 ∧
      (bkt (ctl m0 a) i).toNat + 32 * (i + 1) = (ctl m0 a).toNat := by
  obtain ⟨h1, h2⟩ := C.table_nat
  unfold bkt Within
  unfold table at h1 ⊢
  simp only at h1 ⊢
  rw [KeccakGkr.toNat_sub_of_le (S := 32 * (i + 1)) (by omega)]
  omega

/-- The `t`th full bucket: at most the mask, full. -/
theorem Cx.fiAt_le {t : Nat} (ht : t < itm m0 a) :
    fiAt m0.dmem (ctl m0 a) (msk m0 a) t ≤ msk m0 a ∧
      bucketFull m0.dmem (ctl m0 a) (fiAt m0.dmem (ctl m0 a) (msk m0 a) t) = true := by
  have ht' : t < (fi m0.dmem (ctl m0 a) (msk m0 a)).length := by rw [C.fi_len]; exact ht
  unfold fiAt
  rw [List.getD_eq_getElem _ _ ht']
  exact fi_getElem_mem ht'

/-- **The `t`th full bucket's `Vec<RHint>`**: no longer than its capacity, each `RHint`'s tag below
`16`. -/
theorem Cx.vec {t : Nat} (ht : t < itm m0 a) :
    vlen m0 a t ≤ vcap m0 a t ∧ ∀ j < vlen m0 a t, wordOf m0.dmem (elem m0 a t j) 4 < 16 := by
  have ht' : t < (fi m0.dmem (ctl m0 a) (msk m0 a)).length := by rw [C.fi_len]; exact ht
  have hmem : fiAt m0.dmem (ctl m0 a) (msk m0 a) t ∈
      fullBuckets m0.dmem (ctl m0 a) (msk m0 a) (itm m0 a) := by
    rw [fullBuckets, ← fi, ← C.fi_len, List.take_length]
    unfold fiAt
    rw [List.getD_eq_getElem _ _ ht']
    exact List.getElem_mem ht'
  exact (C.tab C.mask).2.2.2 _ hmem

/-- The blocks given back up to the `j`th `RHint` of the `t`th full bucket. -/
theorem Cx.pfx_elem {t j : Nat} (ht : t < itm m0 a) (hj : j ≤ vlen m0 a t) :
    pre m0 a t ++ ups (rbk m0 a t) j <+: cb m0 a := by
  rw [C.all_eq]
  exact (pfx_el ht hj).trans (List.prefix_append _ _)

/-- The blocks given back up to the `t`th full bucket, the table's last. -/
theorem Cx.pfx_pre {t : Nat} (ht : t ≤ itm m0 a) : pre m0 a t <+: cb m0 a := by
  rw [C.all_eq]
  exact (pre_le ht).trans (List.prefix_append _ _)

/-- **The `t`th full bucket's buffer**, when it holds an `RHint`: a block of the map's, given back
after the `RHint`s'. -/
theorem Cx.vec_blk {t : Nat} (ht : t < itm m0 a) (hl : 0 < vlen m0 a t) :
    vcap m0 a t ≠ 0 ∧ (BitVec.ofNat 64 (vptr m0 a t), 40 * vcap m0 a t) ∈ cb m0 a ∧
      ∀ j ≤ vlen m0 a t, (BitVec.ofNat 64 (vptr m0 a t), 40 * vcap m0 a t) ∉ pre m0 a t ++ ups (rbk m0 a t) j := by
  have hc : vcap m0 a t ≠ 0 := by have := (C.vec ht).1; omega
  have hv : vblk m0 a t = [(BitVec.ofNat 64 (vptr m0 a t), 40 * vcap m0 a t)] := by
    simp [vecBlock, hc]
  have hp : pre m0 a (t + 1) <+: cb m0 a := C.pfx_pre (by omega)
  refine ⟨hc, hp.subset (by rw [← pfx_vec, hv]; simp), fun j hj ↦ ?_⟩
  obtain ⟨r, hr⟩ := ups_prefix (rbk m0 a t) hj
  refine notin_of_pfx (r := r ++ vblk m0 a t) ?_ C.V.nodup (by rw [hv]; simp)
  rw [← List.append_assoc, List.append_assoc (pre m0 a t), hr, pfx_vec]
  exact hp

/-- **The `j`th `RHint`'s 40 bytes**, in its bucket's buffer. -/
theorem Cx.elem_in {t j : Nat} (ht : t < itm m0 a) (hj : j < vlen m0 a t) :
    Within (elem m0 a t j) 40 (BitVec.ofNat 64 (vptr m0 a t), 40 * vcap m0 a t).1
      (BitVec.ofNat 64 (vptr m0 a t), 40 * vcap m0 a t).2 := by
  obtain ⟨-, hm, -⟩ := C.vec_blk ht (by omega)
  have hnw := (C.V.blk hm).2.2
  have hle := (C.vec ht).1
  unfold NoWrap at hnw
  simp only at hnw ⊢
  unfold Within
  have : 40 * j + 40 ≤ 40 * vcap m0 a t := by omega
  rw [toNat_add_of_lt (by omega)]
  omega

end

end

end ProverX64V3Clmul.Shim.Drop.Compiled

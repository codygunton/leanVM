module

public import ProverX64V3Clmul.Shim.ProgramNew.Coll.SortEdge
public import ProverX64V3Clmul.Shim.ProgramNew.Chunk.Ins.Rt

/-!
# `Program::new`'s sort: the entries as bytes, and the buffer across a call

`driftsort_main` (`DriftsortBcSpec`) sees the `Vec`'s entries as 32 bytes each (`entBytes`): the
buffer holds `ys` exactly when it holds their bytes (`elems_bytes`, `bytes_elems`), and a
permutation of the bytes is the bytes of a permutation (`perm_map_ex`). `sortG_call`: the sort's
facts across a call that writes only the buffer, the scratch stack and the runtime's memory.
-/

namespace ProverX64V3Clmul.Shim.ProgramNew.Coll

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Model.End hiding arrayBlocks bucketBlocks bytecodeBlocks hintsBlocks rhintBlocks
open ProverAsm.Model.End.Repr ProverAsm.Statement.Build.X64
open ProverAsm.Commit.X64 (toNat_sub_ofNat)
open LeanVM.Protocol.KeccakHash (wordBytes)
open ProverX64V3Clmul.Shim.ProgramNew.Chunk (RtInAt rtIn_iff RtInAt.call)

set_option Elab.async false

@[expose] public section

/-! ## Entries as bytes -/

/-- An entry's 32 bytes: its key, capacity, buffer and length, little-endian. -/
def entBytes (v : Ent) : List UInt8 :=
  wordBytes v.1.toUInt64 ++ wordBytes v.2.1.toUInt64 ++ wordBytes v.2.2.1.toUInt64 ++
    wordBytes v.2.2.2.toUInt64

theorem wordBytes_length (w : UInt64) : (wordBytes w).length = 8 := by simp [wordBytes]

theorem entBytes_length (v : Ent) : (entBytes v).length = 32 := by
  simp [entBytes, wordBytes_length]

theorem bytesAt_append {d : DataMem} {a : BitVec 64} {l1 l2 : List UInt8} :
    BytesAt d a (l1 ++ l2) ↔ BytesAt d a l1 ∧ BytesAt d (a + BitVec.ofNat 64 l1.length) l2 := by
  constructor
  · intro h
    refine ⟨fun i hi => ?_, fun i hi => ?_⟩
    · have := h i (by simp; omega)
      rwa [List.getElem_append_left hi] at this
    · have := h (l1.length + i) (by simp; omega)
      rw [← Repr.addr_add] at this
      simpa [List.getElem_append_right] using this
  · rintro ⟨h1, h2⟩ i hi
    by_cases hlt : i < l1.length
    · rw [List.getElem_append_left hlt]; exact h1 i hlt
    · rw [List.getElem_append_right (by omega)]
      have := h2 (i - l1.length) (by simp at hi; omega)
      rwa [Repr.addr_add, Nat.add_sub_cancel' (by omega)] at this

/-- The bounds an entry's `ElemAt` carries besides its bytes. -/
def EntOk (v : Ent) : Prop :=
  v.1 < 2 ^ 64 ∧ v.2.2.1 < 2 ^ 64 ∧ v.2.2.2 ≤ v.2.1 ∧ v.2.1 < 2 ^ 63

/-- **An entry is its 32 bytes**, with its bounds. -/
theorem elemAt_iff {d : DataMem} {e : BitVec 64} {v : Ent} :
    ElemAt d e v ↔ BytesAt d e (entBytes v) ∧ EntOk v := by
  simp only [ElemAt, EntOk, UsizeAt, entBytes, bytesAt_append, List.length_append, wordBytes_length,
    off]
  constructor
  · rintro ⟨⟨h0, b0⟩, ⟨h8, b8⟩, ⟨h16, b16⟩, ⟨h24, b24⟩, hle, hlt⟩
    exact ⟨⟨⟨⟨b0, b8⟩, b16⟩, b24⟩, h0, h16, hle, hlt⟩
  · rintro ⟨⟨⟨⟨b0, b8⟩, b16⟩, b24⟩, h0, h16, hle, hlt⟩
    exact ⟨⟨h0, b0⟩, ⟨by omega, b8⟩, ⟨h16, b16⟩, ⟨by omega, b24⟩, hle, hlt⟩

theorem elemAddr_zero (buf : Nat) : elemAddr buf 32 0 = BitVec.ofNat 64 buf := by
  simp [elemAddr]

/-- **The buffer's entries as bytes.** -/
theorem elems_bytes {d : DataMem} :
    ∀ (ys : List Ent) (buf : Nat), ElemsAt d buf ys →
      BytesAt d (BitVec.ofNat 64 buf) (ys.map entBytes).flatten
  | [], _, _ => fun i hi => by simp at hi
  | y :: ys, buf, h => by
    rw [List.map_cons, List.flatten_cons, bytesAt_append, entBytes_length]
    refine ⟨?_, ?_⟩
    · have := (elemAt_iff.mp (h 0 (by simp))).1
      rwa [elemAddr_zero] at this
    · have := elems_bytes ys (buf + 32) fun i hi => by
        rw [elemAddr_succ]; exact h (i + 1) (by simp; omega)
      rwa [BitVec.ofNat_add] at this

/-- **Bytes as the buffer's entries**, each within its bounds. -/
theorem bytes_elems {d : DataMem} :
    ∀ (ys : List Ent) (buf : Nat), BytesAt d (BitVec.ofNat 64 buf) (ys.map entBytes).flatten →
      (∀ v ∈ ys, EntOk v) → ElemsAt d buf ys
  | [], _, _, _ => fun i hi => by simp at hi
  | y :: ys, buf, h, hok => by
    rw [List.map_cons, List.flatten_cons, bytesAt_append, entBytes_length] at h
    intro i hi
    cases i with
    | zero =>
      rw [elemAddr_zero]
      exact elemAt_iff.mpr ⟨h.1, hok y List.mem_cons_self⟩
    | succ i =>
      have := bytes_elems ys (buf + 32) (by rw [BitVec.ofNat_add]; exact h.2)
        (fun v hv => hok v (List.mem_cons_of_mem _ hv)) i (by simp at hi; omega)
      rwa [elemAddr_succ] at this

theorem elems_ok {d : DataMem} {buf : Nat} {ys : List Ent} (h : ElemsAt d buf ys) :
    ∀ v ∈ ys, EntOk v := by
  intro v hv
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hv
  exact (elemAt_iff.mp (h i hi)).2

/-- **A permutation of the images is the image of a permutation.** -/
theorem perm_map_ex {α β : Type} (f : α → β) {l2 l3 : List β} (h : l2.Perm l3) :
    ∀ l : List α, l3 = l.map f → ∃ l1 : List α, l1.Perm l ∧ l1.map f = l2 := by
  induction h with
  | nil => intro l hl; exact ⟨[], by cases l <;> simp_all, rfl⟩
  | cons x _ ih =>
    intro l hl
    cases l with
    | nil => cases hl
    | cons a t =>
      simp only [List.map_cons, List.cons.injEq] at hl
      obtain ⟨l1, hp, hm⟩ := ih t hl.2
      exact ⟨a :: l1, hp.cons a, by simp [hm, hl.1]⟩
  | swap x y l =>
    intro l' hl
    match l', hl with
    | a :: b :: t, hl =>
      simp only [List.map_cons, List.cons.injEq] at hl
      exact ⟨b :: a :: t, List.Perm.swap a b t, by simp [hl.1, hl.2.1, hl.2.2]⟩
  | trans _ _ ih1 ih2 =>
    intro l hl
    obtain ⟨l1, hp1, hm1⟩ := ih2 l hl
    obtain ⟨l0, hp0, hm0⟩ := ih1 l1 hm1.symm
    exact ⟨l0, hp0.trans hp1, hm0⟩

/-! ## The sort's facts across a call -/

/-- The scratch stack is on the call's stack. -/
theorem scratch_sub {m : MachineData} {S : Nat} {a : BitVec 64} (h : scratch m S a) :
    scratchRet m S a := by
  unfold scratch InRange at h
  unfold scratchRet InRange
  omega

section
variable [Host] {rt : Runtime} {S : Nat} {r : Run}

/-- **`SortG` across a call** from the function (its RSP `fsz` below the entry's, `Sd` bytes of
stack) whose `RtPost` takes the runtime from `σ1` to `σ2` and writes the buffer, every live block
kept, none new; the buffer then holding `ys'`. -/
theorem sortG_call (hr : r.Ok rt S) {Sd : Nat} (hSd : Sd + fsz ≤ S) {cj : Nat}
    {es ys ys' : List Ent} {g : Nat → BitVec 64} {d1 d2 : MachineData}
    (hs : SortG rt r cj es ys g d1) (hL0 : 0 < es.length) {σ1 σ2 : RtState}
    (hrt1 : RtInAt True rt r.σ0 r.m0 ((g 31, 128 * r.prog.length) ::
      bytecodeBlocks d1.dmem (nBlk r.prog.length) (g 65).toNat cj ++
        (es.flatMap valBlock ++ vecBlock 32 es.length (g 73).toNat)) σ1 d1)
    (hk0 : KeptRel (rtRel r.σ0.own) r.m0.dmem d1.dmem) (hrsp : rspOf d1 = rspOf r.m0 - BitVec.ofNat 64 fsz)
    (hpost : RtPost rt Sd σ1 σ2 (InRange (g 73) (32 * es.length)) d1 d2) (hdf : d2.df = false)
    (hkl : KeepsLive σ1 σ2) (hlv : ∀ b ∈ σ2.live, b ∈ σ1.live)
    (hys : ElemsAt d2.dmem (g 73).toNat ys') (hl : ys'.length = es.length) (hh : HoleKept d1 d2) :
    SortG rt r cj es ys' g d2 := by
  obtain ⟨⟨hb, hcj, h67, h72⟩, -, -, h77, hL, hmap, hnw⟩ := hs
  set nb := (g 31, 128 * r.prog.length) :: bytecodeBlocks d1.dmem (nBlk r.prog.length) (g 65).toNat cj ++
    (es.flatMap valBlock ++ vecBlock 32 es.length (g 73).toNat) with hnb
  have hrt0 := hrt1
  obtain ⟨-, hrtA, -, -, -, ⟨hnd, how⟩, hnf, -, -⟩ := hrt0
  have hxv : (g 73, 32 * es.length) ∈ vecBlock 32 es.length (g 73).toNat := by
    have := mem_vecBlock (size := 32) (ptr := (g 73).toNat) (cap := es.length) (by omega)
    rwa [BitVec.ofNat_toNat, BitVec.setWidth_eq] at this
  have hx : (g 73, 32 * es.length) ∈ nb := mem_nb_vec (List.mem_append_right (es.flatMap valBlock) hxv)
  have hsc : ∀ a, scratch d1 Sd a → scratchRet r.m0 S a := fun a h =>
    scratch_call hr.2 hSd hrsp (scratch_sub h)
  have hrt2 : RtInAt True rt r.σ0 r.m0 nb σ2 d2 :=
    RtInAt.call hr.2 hrt1 hpost hk0 hdf (fun a h => ⟨_, hx, h⟩) hsc (fun b hb _ => hkl b hb)
      (fun b hb => .inl (hlv b hb)) (fun b hb _ => hb) hnd (fun b hb => hkl b (how b hb).2.1)
      (fun b hb hbo => absurd hb hbo) hh
  -- the blocks besides the `Vec`'s buffer are kept
  have hag : ∀ b ∈ nb, b ≠ (g 73, 32 * es.length) → ∀ i < b.2,
      d2.dmem.get? (b.1 + BitVec.ofNat 64 i) = d1.dmem.get? (b.1 + BitVec.ofNat 64 i) := by
    intro b hb hbx i hi
    have hlb := (how b hb).2.1
    refine hpost.2.2.2.1 _ fun h => ?_
    rcases h with h | h | h | h
    · exact hrtA.2.1.1.1 b hlb i hi h
    · exact live_off_stack hr.2 hnf hlb hi (hsc _ h)
    · have hap := ProverAsm.Bus.X64.BTree.apart_of_mem hrtA.2.1.1.2.1 hlb (how _ hx).2.1 hbx
      exact not_inRange_of_apart (hrtA.2.1.1.2.2 b hlb).2.1 hnw hap hi h
    · have := (hrtA.2.1.1.2.2 b hlb).1 i hi
      rw [Option.isNone_iff_eq_none.mp h] at this
      cases this
  have hnd' : (((g 31, 128 * r.prog.length) :: bytecodeBlocks d1.dmem (nBlk r.prog.length) (g 65).toNat cj) ++
      (es.flatMap valBlock ++ vecBlock 32 es.length (g 73).toNat)).Nodup := hnd
  rw [List.nodup_append] at hnd'
  refine ⟨⟨blkG_congr2 hb (fun b hb' => hag b (List.mem_append_left _ hb') fun he =>
      hnd'.2.2 _ hb' _ (List.mem_append_right _ hxv) he) (rtIn_iff.mpr ⟨σ2, hrt2⟩), hcj, h67, h72⟩,
    hys, hl, h77, hL, fun i hi =>
      hpost.keep.getRt (hrtA.2.1.1.1 _ (how _ hx).2.1 i hi) (hmap i hi), hnw⟩

end

end

end ProverX64V3Clmul.Shim.ProgramNew.Coll

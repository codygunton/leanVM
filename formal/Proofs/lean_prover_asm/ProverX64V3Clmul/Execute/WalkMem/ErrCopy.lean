module

public import ProverX64V3Clmul.Execute.WalkMem.Handler
public import ProverX64V3Clmul.Execute.WalkMem.Callees
public import ProverAsm.Runtime.Bytes
public import Elf.X64.Sym.Cfg.Frame

/-!
# `walk::<Mem>`'s handlers: the error copied to the result (x86-64)

A handler that fails calls `ExecError::new` (or `Mem::conflict`, `Mem::spread`) into a frame
buffer (`NewErrAt`), then copies its 104 bytes to the walk's result (`.LBB484_1029`,
`.LBB484_1031`) and jumps to the error exit (`.LBB484_1099`, 7658), where `HintPost`/`OpPost` ask
`ErrAt` at the result. `ErrAt.of_copy`: the copy of a `NewErrAt` whose fault's tag is not `5` is
an `ErrAt`.
-/

namespace ProverX64V3Clmul.Execute.WalkMem

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun (ErrAt)
open ProverX64V3Clmul.Execute.SegWalk (NewErrAt errBytes)

@[expose] public section

/-- **A word copied**: the `n` bytes at `o` of `a`, copied to `o` of `a'`, hold the word they held. -/
theorem wordAt_copy {d d' : DataMem} {a a' : BitVec 64} {o n v : Nat}
    (hc : ∀ i < n, d'.get? (a' + BitVec.ofNat 64 (o + i)) = d.get? (a + BitVec.ofNat 64 (o + i)))
    (hw : WordAt d (a + BitVec.ofNat 64 o) n v) : WordAt d' (a' + BitVec.ofNat 64 o) n v := by
  have he : ∀ i < n, d'.get? (a' + BitVec.ofNat 64 o + BitVec.ofNat 64 i) =
      d.get? (a + BitVec.ofNat 64 o + BitVec.ofNat 64 i) := fun i hi ↦ by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact hc i hi
  refine ⟨fun i hi ↦ by rw [he i hi]; exact hw.1 i hi, ?_⟩
  rw [← hw.2]
  unfold wordOf
  congr 1
  exact List.map_congr_left fun i hi ↦ by rw [he i (List.mem_range.mp hi)]

/-- **The error copied**: memory whose 104 bytes at `res` are those of a `NewErrAt` at `out`, its
fault's tag `t` not `5`, holds the `ErrAt` at `res`, owning the same block. -/
theorem ErrAt.of_copy {d d' : DataMem} {out res : BitVec 64} {f : Nat → Option UInt8}
    {pc t : Nat} {eb : List Region} (h : NewErrAt d out f pc eb)
    (ht : WordAt d (out + 24#64) 4 t) (h5 : t ≠ 5)
    (hc : ∀ i < errBytes, d'.get? (res + BitVec.ofNat 64 i) = d.get? (out + BitVec.ofNat 64 i)) :
    ErrAt d' res eb := by
  obtain ⟨cap, ptr, hcap, hlt, hptr, heb, -, -⟩ := h
  have cp : ∀ {o n v : Nat}, o + n ≤ errBytes → WordAt d (out + BitVec.ofNat 64 o) n v →
      WordAt d' (res + BitVec.ofNat 64 o) n v := fun hle hw ↦
    wordAt_copy (fun i hi ↦ hc _ (by omega)) hw
  have h0 : ∀ a : BitVec 64, a + BitVec.ofNat 64 0 = a := fun a ↦ BitVec.add_zero a
  have hcap' := cp (o := 0) (n := 8) (v := cap) (by decide) (by rw [h0]; exact hcap)
  rw [h0] at hcap'
  refine ⟨cap, ptr, t, 0, 0, hcap', hlt, cp (o := 8) (n := 8) (v := ptr) (by decide) hptr,
    cp (o := 24) (n := 4) (v := t) (by decide) ht, fun h ↦ absurd h h5,
    fun _ h ↦ absurd h h5, ?_⟩
  rcases heb with ⟨rfl, rfl⟩ | ⟨hc, rfl⟩
  · simp
  · simp [hc]

/-! ## A walk's copy of frame bytes -/

/-- A written byte is region `0`'s byte at `o + i`: the write is a load of region `0` at `o'`, its
byte `t` of `n' ≤ 8`, `o' + t = o + i`. -/
def copyByteOk (x : Option (Sym × Nat)) (o i : Nat) : Bool :=
  match x with
  | some (.load r' o' n', t) => r' == 0 && o' + t == o + i && decide (t < n') && decide (n' ≤ 8)
  | _ => false

/-- **A walk copied `n` bytes** of region `0` from `o` to region `r` from `d`. -/
def copiesAt (mem : List Write) (r d n o : Nat) : Bool :=
  (List.range n).all fun i ↦ copyByteOk (findWrite r (d + i) mem) o i

theorem copyByteOk_spec {x : Option (Sym × Nat)} {o i : Nat} (h : copyByteOk x o i = true) :
    ∃ o' n' t, x = some (.load 0 o' n', t) ∧ o' + t = o + i ∧ t < n' ∧ n' ≤ 8 := by
  unfold copyByteOk at h
  split at h
  · rename_i r' o' n' t
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    obtain ⟨⟨⟨rfl, h1⟩, h2⟩, h3⟩ := h
    exact ⟨o', n', t, rfl, h1, h2, h3⟩
  · cases h

/-- **The copied bytes**: a leaf that `copiesAt` region `r` from `d` holds there region `0`'s
bytes from `o` as they were (mapped). -/
theorem Match.copy_bytes [Kraken.Labels] {env : Env} {S : SState} {m' : MachineData}
    (hm : Match env S m') {r d n o : Nat} (hok : copiesAt S.mem r d n o = true) {b : BitVec 64}
    {sz : Nat} (hb : env.regions[r]? = some (b, sz)) (hn : d + n ≤ sz)
    (hmap : ∀ i < n, (env.mem0.get? (env.base 0 + BitVec.ofNat 64 (o + i))).isSome) :
    ∀ i < n, m'.dmem.get? (b + BitVec.ofNat 64 (d + i)) =
      env.mem0.get? (env.base 0 + BitVec.ofNat 64 (o + i)) := by
  intro i hi
  obtain ⟨o', n', t, hf, hot, ht, hn8⟩ :=
    copyByteOk_spec (List.all_eq_true.mp hok i (List.mem_range.mpr hi))
  rw [hm.mem r b sz hb (d + i) (by omega)]
  unfold memByte
  rw [hf]
  show some (Sym.byteOf (env.load 0 o' n') t) = _
  rw [byteOf_load ht hn8, hot]
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp (hmap i hi)
  rw [hx]; rfl

/-- **A register's bytes written**: a leaf whose newest writes to region `r`'s bytes `d + i` are
register `x`'s byte `i` holds them. -/
theorem Match.reg_bytes [Kraken.Labels] {env : Env} {S : SState} {m' : MachineData}
    (hm : Match env S m') {r d n : Nat} {x : Reg64} {b : BitVec 64} {sz : Nat}
    (hb : env.regions[r]? = some (b, sz)) (hn : d + n ≤ sz)
    (hw : ∀ i < n, findWrite r (d + i) S.mem = some (.reg x, i)) :
    ∀ i < n, m'.dmem.get? (b + BitVec.ofNat 64 (d + i)) = some (Sym.byteOf (env.regs x) i) := by
  intro i hi
  rw [hm.mem r b sz hb (d + i) (by omega)]
  unfold memByte
  rw [hw i hi]
  rfl
end

end ProverX64V3Clmul.Execute.WalkMem

module

public import ProverX64V3Clmul.Execute.WalkMem.Callee.Spread.StoreErrArgs
public import ProverX64V3Clmul.Execute.WalkMem.Callee.Spread.StoreOkLeaves
public import ProverX64V3Clmul.Execute.WalkMem.ErrCopy
public meta import ProverX64V3Clmul.Execute.WalkMem.ErrCopy
public meta import ProverX64V3Clmul.Execute.WalkMem.Callee.Spread.StoreOkLeaves
import ProverAsm.Heavy

/-!
# `Mem::spread` (x86-64): the conflict's error copied to the result

`Mem::conflict` writes the error into the frame's `200..304` (region `0`); `wConf` loads its first
word into RCX and its byte `8` into AL, and moves its bytes `9..104` down to the frame's
`104..200` (`confW`); `wErr` writes RCX, AL and those bytes to the result (`errW`). So the result
holds the frame's `200..304` as `Mem::conflict` left them (`NewErrAt.of_copy`).

- `errW_reg`, `errW_al`, `errW_copy`, `confW_copy`: the writes' bytes (checked by `heavy_decide`);
- `Match.load_byte`: a byte a leaf wrote from a load of region `r0`;
- `NewErrAt.of_copy`: the error at bytes copied.
-/

namespace ProverX64V3Clmul.Execute.WalkMem.Spread

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegWalk (NewErrAt errBytes faultBytes)

public section

/-! ## The writes' bytes -/

/-- `errW`'s first 8 bytes: RCX's. -/
theorem errW_reg : (List.range 8).all (fun i ↦ findWrite 3 i errW == some (.reg .rcx, i)) = true := by
  heavy_decide

/-- `errW`'s byte 8: AL. -/
theorem errW_al : findWrite 3 8 errW = some (.un .trunc .W8 (.reg .rax), 0) := by
  heavy_decide

/-- `errW`'s bytes `9..104`: the frame's `104..200`. -/
theorem errW_copy : (List.range 95).all (fun j ↦ copyByteOk (findWrite 3 (9 + j) errW) 104 j) = true := by
  heavy_decide

/-- `confW`'s bytes `104..199` of the frame: its `209..304`. -/
theorem confW_copy :
    (List.range 95).all (fun j ↦ copyByteOk (findWrite 0 (104 + j) confW) 209 j) = true := by
  heavy_decide

/-- `findWrite` past a write to another region. -/
theorem findWrite_other {r i : Nat} {w : Write} {ws : List Write} (h : w.r ≠ r) :
    findWrite r i (w :: ws) = findWrite r i ws := by
  rw [findWrite_cons, ite_eq_right_of_eq_false _ _ (eq_false fun h' ↦ h h'.1)]

/-! ## A byte written from a load -/

variable [Kraken.Labels] {env : Env} {S : SState} {m' : MachineData}

/-- **A byte a leaf wrote from a load of region `r0`**: the byte there in `env.mem0`, mapped. -/
theorem Match.load_byte (hm : Match env S m') {r : Nat} {b : BitVec 64} {sz j : Nat}
    (hb : env.regions[r]? = some (b, sz)) (hj : j < sz) {r0 o' n' t : Nat}
    (hf : findWrite r j S.mem = some (.load r0 o' n', t)) (ht : t < n') (hn8 : n' ≤ 8)
    (hmap : (env.mem0.get? (env.base r0 + BitVec.ofNat 64 (o' + t))).isSome) :
    m'.dmem.get? (b + BitVec.ofNat 64 j) = env.mem0.get? (env.base r0 + BitVec.ofNat 64 (o' + t)) := by
  rw [hm.mem r b sz hb j hj]
  unfold memByte
  rw [hf]
  show some (Sym.byteOf (env.load r0 o' n') t) = _
  rw [byteOf_load ht hn8]
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp hmap
  rw [hx]; rfl

/-- **A byte a leaf wrote from a value**: its byte `t`. -/
theorem Match.val_byte (hm : Match env S m') {r : Nat} {b : BitVec 64} {sz j : Nat}
    (hb : env.regions[r]? = some (b, sz)) (hj : j < sz) {v : Sym} {t : Nat}
    (hf : findWrite r j S.mem = some (v, t)) :
    m'.dmem.get? (b + BitVec.ofNat 64 j) = some (Sym.byteOf (v.eval env) t) := by
  rw [hm.mem r b sz hb j hj]
  unfold memByte
  rw [hf]

/-- **A byte no write covers** keeps its value. -/
theorem Match.get?_off (hm : Match env S m') (hwf : env.WFRo) {q : BitVec 64}
    (h : ¬ Written env S q) : m'.dmem.get? q = env.mem0.get? q :=
  hm.get?_mem0_ro hwf h

omit [Kraken.Labels] in
/-- The low byte of a byte zero-extended and truncated. -/
theorem byteOf_trunc_zext (y : BitVec 64) :
    Sym.byteOf (UnOp.apply .trunc .W8 (UnOp.apply (.zext .W8) .W32 y)) 0 = Sym.byteOf y 0 := by
  apply UInt8.toNat_inj.mp
  simp [Sym.byteOf, UnOp.apply, ext, low, Width.bits, BitVec.toNat_setWidth]

omit [Kraken.Labels] in
/-- **The error at copied bytes**: memory whose 104 bytes at `a'` are those of a `NewErrAt` at `a`. -/
theorem NewErrAt.of_copy {d d' : DataMem} {a a' : BitVec 64} {f : Nat → Option UInt8} {pc : Nat}
    {eb : List Region} (h : NewErrAt d a f pc eb)
    (hc : ∀ i < errBytes, d'.get? (a' + BitVec.ofNat 64 i) = d.get? (a + BitVec.ofNat 64 i)) :
    NewErrAt d' a' f pc eb := by
  obtain ⟨cap, ptr, hcap, hlt, hptr, heb, hf, hpc⟩ := h
  have cp : ∀ {o n v : Nat}, o + n ≤ errBytes → WordAt d (a + BitVec.ofNat 64 o) n v →
      WordAt d' (a' + BitVec.ofNat 64 o) n v := fun hle hw ↦
    wordAt_copy (fun i hi ↦ hc _ (by omega)) hw
  have h0 : ∀ x : BitVec 64, x + BitVec.ofNat 64 0 = x := fun x ↦ BitVec.add_zero x
  have hcap' := cp (o := 0) (n := 8) (v := cap) (by decide) (by rw [h0]; exact hcap)
  rw [h0] at hcap'
  refine ⟨cap, ptr, hcap', hlt, cp (o := 8) (n := 8) (by decide) hptr, heb, fun i hi ↦ ?_,
    cp (o := 96) (n := 4) (by decide) hpc⟩
  rw [hc _ (by unfold faultBytes at hi; unfold errBytes; omega)]
  exact hf i hi

end

end ProverX64V3Clmul.Execute.WalkMem.Spread

module

public import ProverX64V3Clmul.Execute.WalkMem.E4.Deref.Tail.MatchAt
public import ProverX64V3Clmul.Execute.WalkMem.E4.Deref.Tail.Ok
public import ProverX64V3Clmul.Execute.WalkMem.RowChunkProof

/-!
# `walk::<Mem>`'s `Deref` handler (x86-64): the row pushed into a new chunk

From `5309` (the `Drow` table's `n` rows a multiple of `CHUNK`): `malloc(CHUNK · 24)` (null:
`handle_error`, a stop), `grow_one` of the chunks' `Vec` when it is full, the new chunk's header
(`5322`), then the row's walks (`5330`, `5335`, `5340`) into the new chunk, to the back edge `5720`
(`newChunkOk`). The loop's state after it is `newChunkPushOk`'s (`RowChunkProof.lean`).

- `at5322`: from the new chunk's header to the back edge, at a machine past the calls (`FrameAt`
  from the loop's state at `5309`, the frame above `R` kept off the `Drow` table).
- `newChunkOk`: `NewChunkOk`.
-/

namespace ProverX64V3Clmul.Execute.WalkMem.E4.Deref.Tail

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.ExecuteMem ProverX64V3Clmul.Execute.WalkMem
open ProverX64V3Clmul.Execute.WalkMem.E3
open ProverAsm.Model.Execute (emitOf)
open ProverAsm.Statement.RawVec (GrowOneSpecFor GrowOnePostFor RawVecAt)
open LeanVM.Semantics (DerefMode)

@[expose] public section

/-- `RawVec<Vec<Drow>>::grow_one`, the chunks' `Vec`'s. -/
def growChunksSym : Label :=
  "_RNvMs4_NtCsgFX3jaOk65H_5alloc7raw_vecINtB5_6RawVecINtNtB7_3vec3VecNtNtNtCsfRVUItdVKpH_23lean_vm_core_x86v3clmul3cpu5trace4DrowEE8grow_oneB18_"

variable [Host] {k : Nat} {c : Ctx} {s0 s : LS} {L : Nat} {m0 m : MachineData}

/-! ## Addresses -/

omit [Host] in
/-- The `Drow` table, table `3`. -/
theorem tableAddr_three : tableAddr c 3 = tbl3 c := by
  simp only [tableAddr, tbl3, Ctx.rows, Ctx.slot, BitVec.add_assoc]; rfl

omit [Host] in
/-- A word of the `Drow` table as region `0`'s. -/
theorem tbl3_off (o : Nat) : tbl3 c + BitVec.ofNat 64 o = c.R - 8#64 + BitVec.ofNat 64 (1592 + o) :=
  c.slot_add 1584 o

omit [Host] in
/-- **A byte of the `Drow` table's `[o, o + n)`**, as region `0`'s bytes `[1592 + o, 1592 + o + n)`. -/
theorem tbl3_range (hnw : NoWrap (c.R - 8#64) frameBytes) {o n : Nat} (h : 1592 + o + n ≤ frameBytes)
    (hn : 0 < n) {p : BitVec 64} :
    InRange (tbl3 c + BitVec.ofNat 64 o) n p ↔
      (c.R - 8#64).toNat + (1592 + o) ≤ p.toNat ∧ p.toNat < (c.R - 8#64).toNat + (1592 + o) + n := by
  rw [tbl3_off]; exact inRange_off_iff hnw h hn

section
variable [Kraken.Labels] {env : Env}

omit [Host] in
/-- **The new chunk's header** (`newHdrA`): `24 n` past the chunks' pointer `P`, RBX `n`. -/
theorem newHdrA_eval {P : BitVec 64} {n : Nat} (hp : env.load 0 1600 8 = P)
    (hbx : env.regs .rbx = BitVec.ofNat 64 n) :
    newHdrA.eval env = P + BitVec.ofNat 64 (24 * n) + BitVec.ofInt 64 0 := by
  simp only [newHdrA, Sym.eval, BinOp.apply, low_W64, ext_W64, hp, hbx]
  rw [ofNat_24, show BitVec.ofInt 64 0 = 0 by decide,
    show BitVec.ofNat 64 2 = 2 from rfl, show BitVec.ofNat 64 8 = 8 from rfl]
  ring

end

/-! ## A call's return slot -/

/-- **The return slot below `R` is a spill byte**. -/
theorem _root_.ProverX64V3Clmul.Execute.WalkMem.On.ret_scratch {L : Nat} (h : On c s L m)
    {p : BitVec 64} (hp : (c.R - 8#64).toNat ≤ p.toNat ∧ p.toNat < (c.R - 8#64).toNat + 8) :
    OpScratch c s p := by
  have hnw := h.frame_noWrap
  obtain ⟨hf, hn, hs⟩ := h.range_free (lo := 0) (hi := 8) (by decide) (p := p) ⟨by omega, hp.2⟩
  refine ⟨hf, hn, fun hl ↦ ?_⟩
  have hR : InRange c.R walkFrame p := local_above (hl := false) hnw (by
    rcases hl with hl | hl
    · exact .inl hl
    · exact .inr (.inl hl))
  exact not_leafW_ret (m := m) (ex := []) (ro := []) (ret := 0) hnw hR
    ⟨_, List.mem_singleton_self _, _, _, rfl, by simpa using hp.1, by simpa using hp.2⟩

/-- **A call leaf that wrote only its return slot** (region `0`'s `[0, 8)`), from a machine `x` of
the frame: a spill leaf from `x`, the frame above `R` kept. -/
theorem _root_.ProverX64V3Clmul.Execute.WalkMem.On.retSpill {L : Nat} (h : On c s L m)
    {x : MachineData} {ex : List Region} {ro : List Nat} {ret : BitVec 64}
    (hwf : (c.env x ex ro ret).WFRo) {S : SState} {st : MachineData}
    (hm : Match (c.env x ex ro ret) S st) (hw : writesWithin S [(0, 0, 8)] = true) :
    SpillLeaf c s x st ∧ FrameKept c x st := by
  have hnw := h.frame_noWrap
  have hs := hm.sameOutside_within hwf hw
  refine ⟨⟨hm.kept_ro hwf, LeafW c x ex ro ret [(0, 0, 8)], hs, fun p hp ↦ ?_⟩,
    fun p hp _ ↦ hs p (not_leafW_ret hnw hp)⟩
  obtain ⟨q, hq, b, sz, hb, h1, h2⟩ := hp
  simp only [List.mem_singleton] at hq
  subst hq
  have hb0 : (c.env x ex ro ret).regions[0]? = some (c.R - 8#64, frameBytes) := rfl
  rw [hb0, Option.some.injEq, Prod.mk.injEq] at hb
  obtain ⟨rfl, rfl⟩ := hb
  exact h.ret_scratch ⟨by simpa using h1, by simpa using h2⟩

end

end ProverX64V3Clmul.Execute.WalkMem.E4.Deref.Tail

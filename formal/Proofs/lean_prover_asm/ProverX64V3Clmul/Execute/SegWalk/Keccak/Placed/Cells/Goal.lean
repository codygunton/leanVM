module

public import ProverX64V3Clmul.Execute.SegWalk.Keccak.Placed.Cells.Alloc
public import ProverX64V3Clmul.Execute.SegWalk.Keccak.Placed.Iface
public import ProverX64V3Clmul.Execute.SegWalk.Keccak.Callees

/-!
# `walk::<Segment>`'s `KECCAK` handler (x86-64), the placed write's cells: the walk's ends

- `KOk`: what the cells' walk knows of its entry (`BaseDone`'s, the handler's precondition's);
- `Goal`: the end of the cells: at 7823 with `AtCells`, at the error exit 10562 with `ErrOut`, or
  a stop entry;
- `CellsG`, `ErrG`: the cells' ghosts, the error's;
- `errOut_of`: `ErrOut` from the placed write's state with the error's blocks as `T`;
- `frame_kept`: a frame word off a cut's dirty ranges is the entry's;
- `errX_goal` (at 10562), `done_goal` (at 7823).
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Keccak.Placed.Cells

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open LeanVM LeanVM.Parameters LeanVM.Semantics
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegWalk.RowKit
open ProverX64V3Clmul.Execute.SegWalk.CellsKit (wordOf_add)
open ProverX64V3Clmul.Execute.SegmentsSegment (code)
open ProverX64V3Clmul.Execute.WalkMem (lanesBytes)
open ProverX64V3Clmul.KeccakGkr (not_inRange_of_apart' isNone_of_kept not_isNone_of_isSome)
open ProverAsm.Model.Execute (maxCells)
open ProverAsm.Model.Segments (SegMem)
open ProverAsm.Model.Hints (GPow)

@[expose] public section

/-- **What the cells' walk knows of its entry** `q.r.m`. -/
structure KOk [Host] (ρ : RunCfg) (k : Nat) (q : PC) : Prop where
  op : OpPre q.r.c
  readsOff : ReadsOff q.r.c.toHCtx ((q.la, 24) :: rowBlocks q.r.c.rs ++ q.hk.block lanesBytes)
  callees : SegKeccakCallees ρ q.r.c.rt q.r.c.S
  placed : KOn ρ k q.r.c q.la
  /-- The bytes of the piece's entry are the run's. -/
  under : Under ρ k q.r.ctx
  loc : q.r.Loc
  baseLt : q.base < 2 ^ 28
  lanesW : LanesW q.r.c q.r.m.dmem (keccakF1600 q.lanes)
  w1320 : WordAt q.r.m.dmem (q.r.c.R + 1320#64) 8 (2 * q.cc.val)
  room : Room q.r.s
  rowW : RowW q.r.c q.r.m.dmem q.w

/-- **The end of the cells** at `st`. -/
def Goal [Host] (ρ : RunCfg) (k : Nat) (q : PC) (st : MachineState) : Prop :=
  (st.pc = Host.addrOf (k + 7823) ∧ q.base + placedCells q.cc ≤ maxCells ∧
      AtCells q.r.c q.la q.hk q.ks q.lanes q.cc q.base q.w q.r.s st.data) ∨
    (maxCells < q.base + placedCells q.cc ∧
      ErrAtExit k q.r.c q.la q.hk q.ks [10534, 10562] .outOfMemory st) ∨ ρ.Stp st

/-- **The cells `0` to `j - 1`**, ghosts `50 + i`: `base + i`. -/
def CellsG (q : PC) (j : Nat) (g : Nat → BitVec 64) : Prop :=
  ∀ i < j, u32v (g (50 + i)) = q.base + i

/-- **The error in the residual** by its ghosts: its capacity (`46`) below `2^63`, its blocks
`eb`, the fault's tag `6` (`57`'s low half). -/
def ErrG (g : Nat → BitVec 64) (eb : List Region) : Prop :=
  (g 46).toNat < 2 ^ 63 ∧
    eb = (if (g 46).toNat = 0 then [] else [(BitVec.ofNat 64 (g 55).toNat, (g 46).toNat)]) ∧
    (g 57).toNat % 2 ^ 32 = 6

end

public section

/-- **Bytes of a value at `a`**, its low `n` bytes: their word. -/
theorem wordAt_of_bytes_mod {d : DataMem} {a x : BitVec 64} {n : Nat}
    (h : ∀ i < n, d.get? (a + BitVec.ofNat 64 i) = some (Sym.byteOf x i)) :
    WordAt d a n (x.toNat % 256 ^ n) :=
  wordAt_of_digits (Nat.mod_lt _ (Nat.pow_pos (by decide))) fun i hi ↦ by
    rw [h i hi, LibcWitness.byteOf_eq]
    congr 1
    apply UInt8.toNat_inj.mp
    rw [UInt8.toNat_ofNat', UInt8.toNat_ofNat']
    have e : 256 ^ n = 256 ^ i * 256 ^ (n - i) := by rw [← Nat.pow_add]; congr 1; omega
    rw [e, Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd _ (show 2 ^ 8 ∣ 256 ^ (n - i) from
      Dvd.dvd.pow (dvd_refl 256) (by omega))]

/-- **A frame word of region `0`**, the low `n` bytes of the value. -/
theorem frame_word_mod {E : Env} {R : BitVec 64} (hb0 : E.base 0 = R - 8#64) {d : DataMem}
    {o n : Nat} {x : BitVec 64}
    (h : ∀ i < n, d.get? (E.base 0 + BitVec.ofNat 64 (o + 8 + i)) = some (Sym.byteOf x i)) :
    WordAt d (R + BitVec.ofNat 64 o) n (x.toNat % 256 ^ n) :=
  wordAt_of_bytes_mod fun i hi ↦ by rw [← fr_addr, ← hb0]; exact h i hi

/-- **The error's word at `a`**: four bytes of an eight-byte word, its low half. -/
theorem wordAt_low4 {d : DataMem} {a : BitVec 64} {v : Nat} (h : WordAt d a 8 v) :
    WordAt d a 4 (v % 2 ^ 32) := by
  refine ⟨fun i hi ↦ h.1 i (by omega), ?_⟩
  rw [← h.2, show (8 : Nat) = 4 + 4 from rfl, wordOf_add, show (2 : Nat) ^ 32 = 256 ^ 4 from rfl,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (ProverX64V3Clmul.Trace.wordOf_lt' _ _ _)]

variable [Host] {ρ : RunCfg} {k : Nat} {q : PC}

/-- **`ErrOut` from the placed write's state** with the error's blocks as the temporary ones, the
error at `errOff e`, its tag, the exit's registers. -/
theorem errOut_of {c : OpCtx} {la : BitVec 64} {hk hk' : VecHdr} {ks : Array KeccakState}
    {lanes : KeccakState} {σ1 : RtState} {h1 : SegHdrs} {s : SegMem GPow} {tb1 : Option GPowHdr}
    {eb : List Region} {d : MachineData} (M : PAt c la hk ks lanes σ1 h1 s tb1 hk' eb d) {e tag : Nat}
    (hErr : ErrAt d.dmem (c.R + BitVec.ofNat 64 (errOff e)) eb)
    (htag : WordAt d.dmem (c.R + BitVec.ofNat 64 (errOff e + 24)) 4 tag)
    (hR : ErrExitRegs c e d) : ErrOut c (fw c) la hk ks tag e d :=
  { M.toOpEnd with
    err := ⟨σ1, h1, s, tb1, c.rs, hk', ks.push lanes, eb, M.step, M.rows, M.lanes, M.lanesRows,
      hErr, htag, fun b hb hmem ↦ (by
        have hbL : b ∈ (la, 24) :: hk'.block lanesBytes ++ eb := List.mem_append_right _ hb
        have hpos := M.tempsPos b hb
        simp only [List.mem_append] at hmem
        rcases hmem with ((h | h) | h) | h
        · have := apart_self_pos (M.off.seg b hbL b (mem_segRegions h)); omega
        · have := apart_self_pos (M.tempsApart b hb b (List.mem_append_right _ h)); omega
        · have := apart_self_pos (M.tempsApart b hb b
            (List.mem_append_left _ (List.mem_cons_of_mem _ h))); omega
        · obtain ⟨-, x, hx, hzx⟩ := mem_tableNew h
          have := apart_self_pos ((M.off.table b hbL).2 x hx b hzx); omega), M.own⟩
    regs := hR }

/-- **A frame word off a cut's dirty ranges** is the piece's entry's. -/
theorem frame_kept {r : RC} (P : r.Loc) {B : Cut2} {more : List (Nat × Nat)}
    (hrs : B.rs = rs0 ++ more) {Q : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st : MachineState} (hA : r.At k B Q g st) {o n : Nat}
    (hon : o + n ≤ 2800) (hro : 0 ∉ B.ro)
    (hd : B.dirty.all (fun x ↦ x.1 != 0 || decide (x.2.2 ≤ o + 8) ||
      decide (o + 8 + n ≤ x.2.1)) = true)
    (hdz : B.dirty.all (fun x ↦ x.1 == 0 || decide (x.2.2 ≤ sizeAt B.toCut x.1)) = true) :
    ∀ i < n, st.data.dmem.get? (r.c.R + BitVec.ofNat 64 o + BitVec.ofNat 64 i) =
      r.m.dmem.get? (r.c.R + BitVec.ofNat 64 o + BitVec.ofNat 64 i) := by
  intro i hi
  obtain ⟨hg, -, -⟩ := hA.p
  set E := B.envAt k g st.data with hE
  have hreg := RC.regions_gh (k := k) hrs hg (d := st.data)
  have h0 : E.regions[0]? = some (r.c.R - 8#64, 2808) := by rw [hreg]; rfl
  obtain ⟨h8, e8, htop⟩ := RC.frame_nums P
  have ep : (r.c.R + BitVec.ofNat 64 o + BitVec.ofNat 64 i).toNat = r.c.R.toNat + o + i := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add,
      ProverX64V3Clmul.KeccakGkr.toNat_add_of_lt (by omega)]; omega
  have hj : o + 8 + i < 2808 := by omega
  have hpe := fr_addr r.c.R o i
  refine hA.frame _ fun h ↦ ?_
  rcases h with h | (h | h) | h | h
  · obtain ⟨x, hx, b, sz, hb, hb1, hb2⟩ := h
    have hx1 := List.all_eq_true.mp hd x hx
    have hx2 := List.all_eq_true.mp hdz x hx
    simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq, beq_iff_eq] at hx1 hx2
    by_cases hx0 : x.1 = 0
    · rw [hx0, h0] at hb
      simp only [Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, -⟩ := hb
      rw [e8, ep] at hb1 hb2
      omega
    · have hsz := hx2.resolve_left hx0
      have hb' : (B.regions g)[x.1]? = some (b, sz) := hb
      rw [sizeAt_of hb'] at hsz
      have hdis := hA.wf.disjointOf 0 x.1 _ _ _ _ hro (Ne.symm hx0) h0 hb
      rw [e8] at hdis
      rw [ep] at hb1 hb2
      omega
  · exact RC.out_frame P _ hj (by rw [hpe]; exact h)
  · exact not_isNone_of_isSome (by
      have := P.fr.mapped _ hj; rwa [show (frameReg r.c.R).1 = r.c.R - 8#64 from rfl, hpe] at this) h
  · exact RC.out_frame P _ hj (by rw [hpe]; exact h)
  · exact not_isNone_of_isSome (by
      have := P.fr.mapped _ hj; rwa [show (frameReg r.c.R).1 = r.c.R - 8#64 from rfl, hpe] at this) h

end

end ProverX64V3Clmul.Execute.SegWalk.Keccak.Placed.Cells

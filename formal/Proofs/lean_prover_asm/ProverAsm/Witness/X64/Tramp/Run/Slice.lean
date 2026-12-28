module

public import ProverAsm.Witness.X64.Tramp.Run.Alloc
public meta import ProverAsm.Witness.X64.Tramp.Run.Walks

/-!
# `run`'s trampoline: `block`'s first loop by its contract

`c98_step`: at `c98`, `SliceSpec`'s precondition holds; its run reaches `c507` with the state the
block's inputs sliced (`states … 0`), `u` zeros, or a stop entry.

The steps by a piece's contract use:
- `Ok.offOut`: a byte of the claim's own, off its stack and the column is not outer memory;
- `Ok.sameAtBase`: such a byte, data memory at the entry, is as at the entry at a cut from the head
  on (the inputs, the constants);
- `Ok.wordsMiss`: a cut's words miss a write in the outer memory, where there was no data memory, or
  in a range of the frame's region they avoid.
-/

namespace ProverAsm.Witness.X64.Tramp.Run

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Witness.X64.Lanes (TablesIn InTables)
open ProverAsm.Model.KeccakGkr.Witness (states blockInputs)

-- One declaration at a time, to bound the memory of this module's kernel checks.
set_option Elab.async false

@[expose] public section

/-- The block's inputs, as the model has them: block `t` of the inputs at the entry. -/
def blk (x : Ctx) (g : Nat → BitVec 64) :=
  blockInputs (decodeInputs x.inp x.nInputs x.m0.dmem) (g 25).toNat

/-- The state and `u` after round `r` of the block (`states`). -/
def StU (x : Ctx) (g : Nat → BitVec 64) (r : Nat) (d : DataMem) : Prop :=
  BufIs d (g 32) 12800 (states (blk x g) r).1 ∧ BufIs d (g 38) 12800 (states (blk x g) r).2

/-- At `block`'s first loop's end (`c507`): the state and `u` held, the inputs sliced. -/
def P507 [Kraken.Labels] (x : Ctx) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  PB0 x g d ∧ g 32 ≠ 0 ∧ g 38 ≠ 0 ∧
    Held x (blks g) d.dmem ∧ StU x g 0 d.dmem

section
variable [Host] {k : Nat} {x : Ctx}

/-- A byte of the claim's own, off its stack and the column is not outer memory. -/
theorem Ok.offOut (hx : Ok x) {p : BitVec 64} (h1 : ¬ scratchRet x.m0 x.S p) (h2 : ¬ x.Oth p)
    (h3 : ¬ InRange x.col (8 * (x.slots * x.n)) p) : ¬ x.Out p := by
  rintro (h | h | h)
  · exact h1 (hx.outLow h)
  · exact h2 h
  · exact h3 (hx.mine_col h)

/-- **A byte of the claim's own, off its stack and the column stays as at the entry** at a cut from
the head on. -/
theorem Ok.sameAtBase (hx : Ok x) {c : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st : MachineState} (hA : At2 k x.m0 48 x.Out (Hh x) c P g st (rtRel x.Oth))
    (hrs : c.rs = rs9) (hd : c.dirty = [(0, 0, 48), (4, 0, 1320)]) (h20 : g 20 = x.fr - 8#64)
    (ht : (g 25).toNat ≤ x.stop) {p : BitVec 64} (h1 : ¬ scratchRet x.m0 x.S p)
    (h2 : ¬ x.Oth p) (h3 : ¬ InRange x.col (8 * (x.slots * x.n)) p)
    (h4 : (x.m0.dmem.get? p).isSome) : st.data.dmem.get? p = x.m0.dmem.get? p :=
  hx.byteAtBase hA hrs hd h20 (fun _ h ↦ hx.cols_in ht h) h1 h3 (hx.offOut h1 h2 h3) h4

/-- **A cut's words miss a write** in the outer memory, where there was no data memory, or in the
bytes `[lo, hi)` of the frame's region, which the words avoid. -/
theorem Ok.wordsMiss (hx : Ok x) {H : (Nat → BitVec 64) → BitVec 64 → Prop} {c : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k x.m0 48 x.Out H c P g st (rtRel x.Oth)) (hrs : c.rs = rs9) (hl : c.labels = labs)
    (hborn : c.born = []) (hro : 4 ∉ c.ro) (hB : BaseG x g) {W : BitVec 64 → Prop} {lo hi : Nat}
    (hhi : hi ≤ 1320)
    (hW : ∀ p, W p → x.Out p ∨ Unm x.m0 p ∨ InRange (g 20 + BitVec.ofNat 64 lo) (hi - lo) p)
    {w : Write} (hfit : w.off + w.n ≤ sizeAt c.toCut w.r)
    (h4 : w.r = 4 → w.off + w.n ≤ lo ∨ hi ≤ w.off) :
    ∀ i < w.n, ¬ W ((c.envAt k g st.data).base w.r + BitVec.ofNat 64 (w.off + i)) := by
  intro i hi hw
  obtain ⟨b, sz, hb, hsz⟩ := regions_of_sizeAt (A := c.toCut) (g := g) hfit (by omega)
  have hb' : (c.envAt k g st.data).regions[w.r]? = some (b, sz) := hb
  rw [Env.base_eq (env := c.envAt k g st.data) hb'] at hw
  have hj : w.off + i < sz := by omega
  have hb4 : (c.envAt k g st.data).regions[4]? = some (g 20, 1320) := by
    show (c.regions g)[4]? = _
    rw [Cut.regions_get, hrs]; rfl
  have nw4 := hA.wf.noWrap 4 _ _ hb4
  have nwr := hA.wf.noWrap w.r _ _ hb'
  rcases hW _ hw with h | h | h
  · exact hA.outer w.r b sz hb (by rw [hborn]; exact List.not_mem_nil) _ hj h
  · unfold Unm at h
    have := hx.regionMapped hA hrs hl hB hb hj
    rw [Option.isNone_iff_eq_none.mp h] at this; cases this
  · unfold InRange at h
    by_cases hr : w.r = 4
    · rw [hr] at hb'
      rw [hb4] at hb'
      simp only [Option.some.injEq, Prod.mk.injEq] at hb'
      obtain ⟨rfl, rfl⟩ := hb'
      have e1 := toNat_add_ofNat (g 20) (w.off + i) (by omega)
      have e2 := toNat_add_ofNat (g 20) lo (by omega)
      rw [BitVec.toNat_sub, e1, e2] at h
      rcases h4 hr with h' | h' <;> omega
    · have hd := hA.wf.disjointOf 4 w.r _ _ _ _ hro (Ne.symm hr) hb4 hb'
      have e1 := toNat_add_ofNat b (w.off + i) (by omega)
      have e2 := toNat_add_ofNat (g 20) lo (by omega)
      rw [BitVec.toNat_sub, e1, e2] at h
      have := (b + BitVec.ofNat 64 (w.off + i)).isLt
      omega

omit [Host] in
/-- Zeros as words. -/
theorem bufIs_zero {d : DataMem} {a : BitVec 64} (h : BytesAt d a (List.replicate blockBytes 0)) :
    BufIs d a 12800 fun _ ↦ 0 := fun j hj ↦
  wordAt_of_digits (by simp) fun i hi ↦ by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add,
      h (8 * j + i) (by simp only [List.length_replicate, blockBytes]; omega)]
    simp

/-- A byte of a block that the claim holds is not its own at the entry: not its stack's, nor its tasks' blocks' of the column. -/
theorem Ok.blockByte (hx : Ok x) {bs : List (BitVec 64 × Nat)} {d : DataMem} (h : Held x bs d)
    {b : BitVec 64 × Nat} (hb : b ∈ bs) {p : BitVec 64} (hp : InRange b.1 b.2 p) :
    x.Oth p ∧ ¬ scratchRet x.m0 x.S p ∧ ¬ x.Mine p := by
  obtain ⟨e, hj⟩ := eq_add_of_inRange hp
  have ho := (h.1 b hb).2.2.2 _ hj
  rw [← e] at ho
  exact ⟨ho, fun hs ↦ (hx.stackOff hs).1 ho, fun hm ↦ (hx.mineOff hm).2 ho⟩

/-- RSP at a cut from the head on: the frame. -/
theorem rsp_cut {H : (Nat → BitVec 64) → BitVec 64 → Prop} {c : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k x.m0 48 x.Out H c P g st (rtRel x.Oth)) (hrs : c.rs = rs9)
    (hr : c.S.reg .rsp = some (.ptr 4 8)) (h20 : g 20 = x.fr - 8#64) : rspOf st.data = x.fr := by
  rw [show rspOf st.data = _ from hA.m.regs .rsp _ hr]
  show (c.envAt k g st.data).base 4 + BitVec.ofInt 64 8 = _
  rw [(base_rs9 hrs).1, h20, show BitVec.ofInt 64 8 = 8#64 from rfl, BitVec.sub_add_cancel]

/-- A frame word a cut knows. -/
theorem frameWord_of {H : (Nat → BitVec 64) → BitVec 64 → Prop} {c : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k x.m0 48 x.Out H c P g st (rtRel x.Oth)) (hrs : c.rs = rs9) (hrsp : rspOf st.data = x.fr)
    (h20 : g 20 = x.fr - 8#64) {o : Nat} {v : Sym} (hw : (⟨4, o + 8, 8, v⟩ : Write) ∈ c.words) :
    frameWord st.data o = (v.eval (c.envAt k g st.data)).toNat := by
  have h := (knownWord hA hw rfl).2
  unfold frameWord
  rw [hrsp]
  rw [(base_rs9 hrs).1, h20] at h
  rw [← h]
  congr 1
  rw [BitVec.ofNat_add, BitVec.add_comm (BitVec.ofNat 64 o), ← BitVec.add_assoc,
    BitVec.sub_add_cancel]

/-- **The constants at a cut from the head on**, as at the entry. -/
theorem Ok.tablesAt (hx : Ok x) {c : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st : MachineState} (hA : At2 k x.m0 48 x.Out (Hh x) c P g st (rtRel x.Oth))
    (hrs : c.rs = rs9) (hd : c.dirty = [(0, 0, 48), (4, 0, 1320)]) (h20 : g 20 = x.fr - 8#64)
    (ht : (g 25).toNat ≤ x.stop) : TablesIn st.data.dmem rdTables := fun t ht' ↦ by
  obtain ⟨hby, hnw, hal⟩ := hx.tables t ht'
  refine ⟨fun i hi ↦ ?_, hnw, hal⟩
  have hin : InTables rdTables (ProverAsm.Witness.X64.Lanes.tableAddr t + BitVec.ofNat 64 i) :=
    ⟨t, ht', inRange_add hi⟩
  have ho := hx.tabOff _ hin
  rw [hx.sameAtBase hA hrs hd h20 ht ho.1 ho.2.1.1 ho.2.2 (by rw [hby i hi]; rfl)]
  exact hby i hi

/-- **`block`'s first loop by its contract**: from `c98`, `SliceSpec` reaches `c507`, the state the
block's inputs sliced and `u` zeros, or a stop entry. -/
theorem c98_step (hx : Ok x) (hspec : SliceSpec x.rt k) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k x.m0 48 x.Out (Hh x) c98 (P98 x) g st (rtRel x.Oth)) :
    Eventually (x.tr (blks g))
      (fun st' ↦ At2 k x.m0 48 x.Out (Hh x) c507 (P507 x) g st' (rtRel x.Oth) ∧ x.Ran (blks g) st st' ∨ AtStop st') st := by
  obtain ⟨⟨hB, ht, hbg, hcol, hdf⟩, h32, h38, hheld, hz⟩ := hA.p
  obtain ⟨⟨f20, f21⟩, f26, f22, f23, f24, f28⟩ := hB
  have hB : BaseG x g := ⟨⟨f20, f21⟩, f26, f22, f23, f24, f28⟩
  obtain ⟨hwr, e33, e34, e35, e37⟩ := hbg
  have tle : (g 25).toNat ≤ x.stop := Nat.le_of_lt ht.2.1
  have hN : 200 * x.nInputs ≤ 2 ^ 64 := by have := hx.inpNoWrap; unfold NoWrap at this; omega
  have hbnd : 512 * (g 25).toNat + 512 ≤ x.nInputs + 511 := by have := hx.written_eq; omega
  have hinw := hx.inpNoWrap
  unfold NoWrap at hinw
  have hfr := hx.fr_toNat
  have hlo := hx.lo_toNat
  have hstk := hx.stack
  unfold StackOk at hstk
  -- the registers and frame words
  have hrsp : rspOf st.data = x.fr := rsp_cut hA rfl rfl f20
  have hr13 : reg st.data .r13 = g 32 := hA.m.regs .r13 (.var 32) rfl
  have hr14 : reg st.data .r14 = x.inp := (hA.m.regs .r14 (.var 34) rfl).trans e34
  have hrbx : reg st.data .rbx = BitVec.ofNat 64 (min 512 (x.nInputs - 512 * (g 25).toNat)) :=
    (hA.m.regs .rbx (.var 33) rfl).trans e33
  have hnr : (reg st.data .rbx).toNat = min 512 (x.nInputs - 512 * (g 25).toNat) := by
    rw [hrbx, BitVec.toNat_ofNat]; omega
  have h104 : frameWord st.data 104 = 102400 * (g 25).toNat := by
    rw [frameWord_of hA rfl hrsp f20 (o := 104) (v := .var 31) (by simp [c98, base, loopWords])]
    show (g 31).toNat = _
    rw [ht.2.2.2.2, BitVec.toNat_ofNat]; omega
  have hinp : sliceInputs st.data = x.inp + BitVec.ofNat 64 (102400 * (g 25).toNat) := by
    unfold sliceInputs; rw [hr14, h104]
  -- the state and `u`, the claim's blocks
  obtain ⟨-, hstM, hstW, -⟩ := hheld.1 (g 32, blockBytes) (by simp)
  obtain ⟨-, -, huW, -⟩ := hheld.1 (g 38, blockBytes) (by simp)
  have hsu : Apart (g 38) blockBytes (g 32) blockBytes := (List.pairwise_cons.mp hheld.2).1 (g 32, blockBytes) (by simp)
  have stB : ∀ i < blockBytes, x.Oth (g 32 + BitVec.ofNat 64 i) ∧ ¬ scratchRet x.m0 x.S (g 32 + BitVec.ofNat 64 i) ∧
      ¬ x.Mine (g 32 + BitVec.ofNat 64 i) := fun i hi ↦
    hx.blockByte hheld (b := (g 32, blockBytes)) (by simp) (inRange_add hi)
  -- the inputs' bytes: as at the entry, off the stack
  have inpB : ∀ j < 200 * x.nInputs, ¬ scratchRet x.m0 x.S (x.inp + BitVec.ofNat 64 j) ∧
      x.Off (x.inp + BitVec.ofNat 64 j) ∧
      ¬ InRange x.col (8 * (x.slots * x.n)) (x.inp + BitVec.ofNat 64 j) := fun j hj ↦
    hx.inpOff _ (inRange_add hj)
  have inpSame : ∀ p, inputsBytes x.inp x.nInputs p → st.data.dmem.get? p = x.m0.dmem.get? p :=
    fun p hp ↦ by
      obtain ⟨e, hj⟩ := eq_add_of_inRange hp
      have := hx.inpOff p hp
      refine hx.sameAtBase hA rfl rfl f20 tle this.1 this.2.1.1 this.2.2 ?_
      rw [e]; exact hx.inpMapped _ hj
  have hnr0 : 0 < min 512 (x.nInputs - 512 * (g 25).toNat) := by omega
  -- the frame's bytes
  have frS : ∀ i < 1312, scratchRet x.m0 x.S (x.fr + BitVec.ofNat 64 i) := fun i hi ↦ by
    apply hx.stackOf <;> rw [toNat_add_ofNat _ _ (by simp only [Ctx.rsp0] at *; omega)] <;>
      simp only [Ctx.rsp0] at * <;> omega
  have hpre : SlicePre st.data := by
    have hk := hA.kept.off
    refine ⟨⟨by rw [hrsp]; exact hfr.1, by
        rw [hrsp]; exact fun i hi ↦ hk _ (hx.stackOff (frS i hi)).1 (hx.stackMapped (frS i hi)),
        by rw [hrsp]; unfold NoWrap frameBytes; simp only [Ctx.rsp0] at *; omega⟩,
      by rw [hnr]; omega, by rw [hr13]; exact hstM, by rw [hr13]; exact hstW, ?_, ?_, ?_, ?_, ?_,
      ?_, fun p hp ↦ ?_⟩
    · rw [hinp, hnr]
      intro j hj
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact hk _ (hx.inpOff _ (inRange_at (by omega))).2.1.1 (hx.inpMapped _ (by omega))
    · rw [hinp, hnr]; unfold NoWrap
      rw [toNat_add_ofNat _ _ (by omega)]; omega
    · rw [hr13, hrsp]
      exact apart_of_ne (by decide) (by decide) fun i hi j hj e ↦
        (stB i hi).2.1 (e ▸ frS j hj)
    · rw [hinp, hnr, hr13]
      refine apart_of_ne (by omega) (by decide) fun i hi j hj e ↦ ?_
      have hb := inpB (102400 * (g 25).toNat + i) (by omega)
      rw [BitVec.ofNat_add, ← BitVec.add_assoc, e] at hb
      exact hb.2.1.1 (stB j hj).1
    · rw [hinp, hnr, hrsp]
      refine apart_of_ne (by omega) (by decide) fun i hi j hj e ↦ ?_
      have hb := inpB (102400 * (g 25).toNat + i) (by omega)
      rw [BitVec.ofNat_add, ← BitVec.add_assoc, e] at hb
      exact hb.1 (frS j hj)
    · intro t ht'
      exact hx.tablesAt hA rfl rfl f20 tle t (List.mem_append_left _ (List.mem_append_left _ ht'))
    · obtain ⟨t, ht', hin⟩ := hp
      have ho := hx.tabOff p ⟨t, List.mem_append_left _ (List.mem_append_left _ ht'), hin⟩
      refine ⟨fun hs ↦ ?_, fun hf ↦ ?_⟩
      · rw [hr13] at hs
        obtain ⟨e, hj⟩ := eq_add_of_inRange hs
        rw [e] at ho
        exact ho.2.1.1 (stB _ hj).1
      · rw [hrsp] at hf
        obtain ⟨e, hj⟩ := eq_add_of_inRange hf
        rw [e] at ho
        exact ho.1 (frS _ hj)
  have hst : st = ⟨st.data, Host.addrOf (k + 98)⟩ := by
    obtain ⟨d, pc⟩ := st
    exact congrArg (fun q ↦ (⟨d, q⟩ : MachineState)) hA.pc
  rw [hst]
  have own : ∀ {p}, ¬ x.Oth p → AllocRd x.S x.R x.W x.m0 (blks g) p := fun h ↦ (Classical.not_not.1 h).nil
  have hin : SliceIn (AllocRd x.S x.R x.W x.m0 (blks g)) (AllocWr x.S x.W x.m0 (blks g)) st.data := by
    refine ⟨fun i hi ↦ ?_, fun i hi ↦ ?_, fun i hi ↦ ?_, fun q ⟨t, ht', hq⟩ ↦
      own (hx.tabOff q ⟨t, List.mem_append_left _ (List.mem_append_left _ ht'), hq⟩).2.1.1⟩
    · rw [hrsp]; exact ⟨own (hx.stackOff (frS i hi)).1, .inr (.inl (frS i hi))⟩
    · rw [hr13]; exact held_rd (b := (g 32, blockBytes)) (by simp) (inRange_add hi)
    · rw [hnr] at hi
      rw [hinp, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact own (inpB _ (by omega)).2.1.1
  refine (hspec _ _ st.data hin hpre).monoR fun st' h ↦ h.imp (fun ⟨hpc, hpost⟩ ↦ ?_) id
  obtain ⟨hrsp', hrbp', hr13', hdf', hbuf, hso, hkept⟩ := hpost
  simp only [hrsp, hr13] at hso hrsp'
  rw [hr13, hinp, hnr] at hbuf
  let W : BitVec 64 → Prop := fun p ↦
    InRange (g 32) stateBytes p ∨ InRange (x.fr + 160#64) (frameBytes - 160) p
  have e168 : x.fr + 160#64 = g 20 + BitVec.ofNat 64 168 := by
    rw [f20, show (168 : Nat) = 8 + 160 from rfl, BitVec.ofNat_add, ← BitVec.add_assoc,
      BitVec.sub_add_cancel]
  have hWsub : ∀ p, W p → x.Out p ∨ Unm x.m0 p ∨
      InRange (g 20 + BitVec.ofNat 64 168) (1320 - 168) p := by
    rintro p (h | h)
    · obtain ⟨e, hj⟩ := eq_add_of_inRange h
      have h' := (stB _ hj).1
      rw [← e] at h'
      exact .inl (.inr (.inl h'))
    · rw [e168] at h; exact .inr (.inr h)
  have hchk : ∀ w ∈ c98.words, w.off + w.n ≤ sizeAt c98.toCut w.r ∧
      (w.r = 4 → w.off + w.n ≤ 168 ∨ 1320 ≤ w.off) ∧ symAvoids [] w.v = true := by decide
  -- `u` is not written
  have uNot : ∀ i < blockBytes, ¬ W (g 38 + BitVec.ofNat 64 i) := by
    rintro i hi (h | h)
    · have a1 := (inRange_iff (x := g 32) (n := blockBytes) hstW).mp h
      have hi' : i < 102400 := hi
      have a2 := toNat_add_ofNat (g 38) i (by unfold NoWrap at huW; simp only [blockBytes] at huW; omega)
      unfold Apart at hsu
      omega
    · have hb := hx.blockByte hheld (b := (g 38, blockBytes)) (by simp) (inRange_add hi)
      obtain ⟨e, hj⟩ := eq_add_of_inRange h
      have hs : scratchRet x.m0 x.S (g 38 + BitVec.ofNat 64 i) := by
        rw [e, BitVec.add_assoc, ← BitVec.ofNat_add]
        exact frS _ (by simp only [frameBytes] at hj; omega)
      exact hb.2.1 hs
  have hWs : ∀ p, InRange (x.fr + 160#64) (frameBytes - 160) p → scratchRet x.m0 x.S p := fun p h ↦ by
    obtain ⟨e, hj⟩ := eq_add_of_inRange h
    rw [e, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact frS _ (by simp only [frameBytes] at hj; omega)
  refine ⟨At2.ofPiece (B := c507) (H' := Hh x) (P' := P507 x) (W := W) hA hpc rfl rfl rfl
    (by decide) (fun _ h ↦ h) hkept hso (fun a ha ↦ ?_) (fun p hp ↦ ?_)
    (fun w hw ↦ ⟨hw, eval_avoids (env := c507.envAt k g st'.data) (env' := c98.envAt k g st.data)
      (fun _ _ ↦ rfl) w.v (hchk w hw).2.2,
      hx.wordsMiss hA rfl rfl rfl (by decide) hB (by decide) hWsub (hchk w hw).1 (hchk w hw).2.1⟩)
    (fun p hp ↦ by
      simp only [c507, base, labs, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl <;> rfl)
    (baseAliases_ok rfl rfl (by rw [f26, f21])) (frameAlign_ok hx rfl rfl f20) rfl ?_,
    hso.mono fun p hp ↦ hp.elim (fun h ↦ (held_rd (b := (g 32, blockBytes)) (by simp) h).2) fun h ↦ .inr (.inl (hWs p h)), hkept⟩
  · rcases hWsub a ha with h | h | h
    · exact .inr (.inr (.inl h))
    · exact .inr (.inr (.inr h))
    · refine .inl ⟨(4, 0, 1320), by decide, g 20, 1320, rfl, ?_, ?_⟩ <;>
      · have nw : (g 20).toNat + 1320 ≤ 2 ^ 64 := by
          rw [f20, BitVec.toNat_sub, BitVec.toNat_ofNat]; simp only [Ctx.rsp0] at *; omega
        have := (inRange_iff (by rw [toNat_add_ofNat _ _ (by omega)]; omega)).mp h
        rw [toNat_add_ofNat _ _ (by omega)] at this
        simp only; omega
  · simp only [c507, base, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
      or_false] at hp
    rcases hp with rfl | rfl | rfl
    · show rspOf st'.data = _
      rw [hrsp', ← hrsp]
      exact hA.m.regs .rsp _ rfl
    · show reg st'.data .rbp = _
      rw [hrbp']
      exact hA.m.regs .rbp _ rfl
    · show reg st'.data .r13 = _
      rw [hr13', hr13]; rfl
  · have hslice : decodeInputs (x.inp + BitVec.ofNat 64 (102400 * (g 25).toNat))
        (min 512 (x.nInputs - 512 * (g 25).toNat)) st.data.dmem = blk x g := by
      rw [ProverAsm.Witness.X64.Tramp.decodeInputs_block x.inp st.data.dmem rfl]
      unfold blk
      rw [decodeInputs_congr x.inp hN _ _ inpSame]
    rw [hslice] at hbuf
    refine ⟨⟨hB, ht, ⟨hwr, e33, e34, e35, e37⟩,
      hcol.frame tle hso (fun a ha hin ↦ ?_), hdf'.trans hdf⟩, h32, h38, hheld.frame hkept, hbuf, ?_⟩
    · rcases ha with h | h
      · obtain ⟨e, hj⟩ := eq_add_of_inRange h
        rw [e] at hin
        exact (stB _ hj).2.2 hin
      · exact (hx.mineOff hin).1 (hWs a h)
    · exact fun j hj ↦ (bufIs_zero hz j hj).of_sameOutside hso fun i hi _ ↦ by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact uNot _ (by simp only [blockBytes]; omega)

end

end

end ProverAsm.Witness.X64.Tramp.Run

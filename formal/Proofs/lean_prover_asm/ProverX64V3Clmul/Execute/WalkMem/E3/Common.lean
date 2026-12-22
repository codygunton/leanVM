module

public import ProverX64V3Clmul.Execute.WalkMem.StepTrans
public import ProverX64V3Clmul.Execute.WalkMem.Fields
public import ProverX64V3Clmul.Execute.WalkMem.Leaf
public import ProverX64V3Clmul.Execute.WalkMem.E1.Arith

/-!
# B-E3's op handlers: what their cuts share (x86-64)

An op handler (`Xor`/`Mul`, `Set`, `Jump`) runs from its entry `m0` in the loop's state `s0`
(`OpPre`) through cuts; at each, `OpRun`: the loop's state `s` at the machine (`On`), a `Step` from
`s0`, the fixed locals and the iteration's kept, the bytecode count's slot (`1264`).

- `slot_load`, `mem_load`: a walk's load of a frame slot or a `Mem` word, as the word.
- `OpPre.fields`: the op's fields (`opFields`) at its place; `reg_of_word`: a register the
  dispatch loaded a field into is the field.
- `On.slot_kept`: a leaf keeps a frame word its writes miss (the bytecode count's, `1264`, which
  is not among the locals `On.leaf` keeps).
-/

namespace ProverX64V3Clmul.Execute.WalkMem.E3

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverAsm.Model.Execute (Op)

@[expose] public section

variable [Host] {c : Ctx} {s s0 : LS} {L : Nat} {m m0 m' : MachineData}

/-- **At a cut of an op handler** entered at `m0` in `s0`: the loop in `s` (`On`), a `Step` from
`s0`, the fixed locals kept, the iteration's locals and the bytecode count's slot as at the entry. -/
structure OpRun (c : Ctx) (s0 : LS) (L : Nat) (m0 : MachineData) (s : LS) (m : MachineData) :
    Prop where
  on : On c s L m
  step : Step c s0 s [] m0 m
  keeps : KeepsSlots c m0 m
  iter : IterLocals c s0.r.pc s0.r.steps s0.r.fp m.dmem
  count : WordAt m.dmem (c.slot 1264) 8 (s0.r.bytecodeCount s0.r.pc - 1)

/-- A frame slot's word, as a walk's load from region `0`. -/
theorem slot_load {ex : List Region} {ro : List Nat} {ret : BitVec 64} {o n v : Nat}
    (h : WordAt m.dmem (c.slot o) n v) :
    (c.env m ex ro ret).load 0 (o + 8) n = BitVec.ofNat 64 v := by
  apply E1.load_of_wordAt
  rw [E1.env_base0, show c.R - 8#64 + BitVec.ofNat 64 (o + 8) = c.slot o by
    simpa using (c.slot_add o 0).symm]
  exact h

/-- A `Mem` word, as a walk's load from region `2`. -/
theorem mem_load {ex : List Region} {ro : List Nat} {ret : BitVec 64} {o n v : Nat}
    (h : WordAt m.dmem (c.ma + BitVec.ofNat 64 o) n v) :
    (c.env m ex ro ret).load 2 o n = BitVec.ofNat 64 v := by
  apply E1.load_of_wordAt
  rw [Env.base_eq (c.env_base_fixed m ex ro ret (j := 2) (r := (c.ma, memBytes)) rfl)]
  exact h

/-- **The op's fields** at its place in the plan. -/
theorem _root_.ProverX64V3Clmul.Execute.WalkMem.OpPre.fields {op : Op} (h : OpPre c s L op m) :
    opFields m.dmem (c.ph.ops + BitVec.ofNat 64 (48 * s.r.pc)) op := by
  obtain ⟨-, -, hf⟩ := (c.K.shared_plan _ _ _ _ _ h.on.held.shared).ops s.r.pc h.pcLt
  have hop : c.plan.prog[s.r.pc]'h.pcLt = op :=
    Option.some.inj ((getElem?_pos c.plan.prog s.r.pc h.pcLt).symm.trans h.op)
  rwa [hop] at hf

omit [Host] in
/-- A `u32` field the dispatch loaded into a register: the register is the field. -/
theorem reg_of_word {d : DataMem} {a : BitVec 64} {x : BitVec 64} {v : Nat}
    (hx : WordAt d a 4 x.toNat) (hv : WordAt d a 4 v) : x = BitVec.ofNat 64 v := by
  rw [← wordAt_unique hx hv, BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-! ## A frame word a leaf keeps -/

/-- **A leaf keeps a frame word** its writes miss: from the loop's state at `m`, a leaf's machine
`m'` whose writes lie in `lim` (`writesWithin`) holds slot `o`'s `n` bytes as `m` did when every
range of `lim` in region `0` misses the slot's offsets `[o + 8, o + 8 + n)` and every other range
lies in its region (the other regions are apart from the frame). -/
theorem _root_.ProverX64V3Clmul.Execute.WalkMem.On.slot_kept (h : On c s L m) {ex : List Region} {ro : List Nat} {ret : BitVec 64}
    (hwf : (c.env m ex ro ret).WFRo) {S : SState} (hm : Match (c.env m ex ro ret) S m')
    {lim : List (Nat × Nat × Nat)} (hw : writesWithin S lim = true) (hro : 0 ∉ ro)
    {o n v : Nat} (hle : o + 8 + n ≤ frameBytes) (hn : 0 < n)
    (hmiss : lim.all (fun q ↦ if q.1 = 0 then decide (q.2.2 ≤ o + 8) || decide (o + 8 + n ≤ q.2.1)
      else decide (q.2.2 ≤ ((fixedSizes ++ ex.map (·.2))[q.1]?).getD 0)) = true)
    (hword : WordAt m.dmem (c.slot o) n v) : WordAt m'.dmem (c.slot o) n v := by
  have hs := hm.sameOutside_within hwf hw
  have hnw := h.frame_noWrap
  have hb0 : (c.env m ex ro ret).regions[0]? = some (c.R - 8#64, frameBytes) := rfl
  refine hword.of_agree fun i hi ↦ hs _ ?_
  rintro ⟨q, hq, b, sz, hb, h1, h2⟩
  have hp := slot_range hnw hle hn (Hints.inRange_off0 (b := c.slot o) hi)
  have hq' := List.all_eq_true.mp hmiss q hq
  by_cases hq0 : q.1 = 0
  · rw [hq0, hb0, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    simp only [hq0, ↓reduceIte, Bool.or_eq_true, decide_eq_true_eq] at hq'
    omega
  · simp only [hq0, ↓reduceIte, decide_eq_true_eq] at hq'
    have hsz : sz = ((fixedSizes ++ ex.map (·.2))[q.1]?).getD 0 := by
      have : (c.fixedRegs ++ ex)[q.1]? = some (b, sz) := hb
      have hm := congrArg (Option.map (·.2)) this
      rw [← List.getElem?_map] at hm
      show sz = (((c.fixedRegs ++ ex).map (·.2))[q.1]?).getD 0
      rw [hm]; rfl
    have hap := hwf.disjointOf 0 q.1 (c.R - 8#64) b frameBytes sz hro (Ne.symm hq0) hb0 hb
    unfold NoWrap at hnw
    have hF : frameBytes = 2696 := rfl
    omega

end

end ProverX64V3Clmul.Execute.WalkMem.E3

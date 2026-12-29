module

import ProverAsm.Heavy
public import ProverX64V3Clmul.Shim.Start.Exit
public import ProverX64V3Clmul.Shim.Start.Kit
public import ProverX64V3Clmul.Shim.Start.Eval
public import ProverX64V3Clmul.Shim.StartK.Tables

/-!
# `start`'s return after `Program::new`'s success: the supporting text

A conditional supplier of `StartLeaves` for the success arm of `start`, from directive 694 to the return (directives 694 to 725, then 205 to 214). It is not a proof of `StartSpecK`.

This module has the facts of the cut (`RetFacts`, `P694K`), the shape of the return (`RetPost`), the return of a leaf with `StartPostK` for the same runtime state (`exit_finalK`), the runtime across the leaf (`leaf_rt`), the copy of the program's 216 bytes (`copyOk`, `copy_of_match`), the witness's `Vec` across a write elsewhere (`WitVec.frame`), and `RandomStatics` across a write that misses `hrkWrites`. The walk is in `Return/Walk.lean`.

The premises of `RetFacts` are explicit. The call side owes the program's slot, `TabRet` and the blocks' apartness from `TABLES`. The walk owes that the hole is left alone. `StartPreK` gives the slot's apartness from `TABLES` and the random statics. The entropy contract of `RandomState::new` gives `RandomStatics` and the `KeysDrawn` clause.

Open: phases B to H up to `Program::new`'s call, the call itself, and every failure arm, the niche arm (directives 696 to 743) included.
-/

namespace ProverX64V3Clmul.Shim.Start.Ret

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement
open ProverAsm.Model.End
open ProverAsm.Model.Execute (Op RHint)
open LeanVM.Parameters (E)
open ProverX64V3Clmul.Shim (RtNow TodoOk)
open ProverAsm.Model.End.Repr (shimRepr)
open ProverAsm.Statement.TranscriptTier (InRegions)
open ProverX64V3Clmul.Shim.StartK (TabRet)
open ProverX64V3Clmul.Shim.ProgramNew (tablesRegion)

set_option linter.unusedSectionVars false

@[expose] public section

/-! ## Words and bytes -/

theorem cmpEq_true [Kraken.Labels] {env : Env} {a b : Sym}
    (h : (SBool.cmp .eq .W64 a b).eval env = true) : a.eval env = b.eval env := by
  simpa [SBool.eval, CmpOp.apply] using h

theorem niche_of_eq {x N : Nat} (hx : x < 2 ^ 64) (hN : N = 2 ^ 64 - 1)
    (h : BitVec.ofNat 64 x = BitVec.ofNat 64 N) : x = 2 ^ 64 - 1 := by
  have hN' : N < 2 ^ 64 := by
    rw [hN]
    exact Nat.sub_lt (Nat.two_pow_pos 64) Nat.one_pos
  have h' := congrArg BitVec.toNat h
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hN'] at h'
  exact h'.trans hN

theorem field_shift (d : DataMem) (a : BitVec 64) (k : Nat) :
    fieldOf d (a + BitVec.ofNat 64 (8 * k)) 0 = fieldOf d a k := by
  unfold fieldOf
  rw [Nat.mul_zero, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]

theorem wordBytes {d : DataMem} {a x : BitVec 64}
    (h : ∀ i < 8, d.get? (a + BitVec.ofNat 64 i) = some (byteOf x i)) : wordOf d a 8 = x.toNat :=
  (LibcWitness.wordAt_of_byteOf (d := d) (a := a) (x := x) fun i hi ↦ by
    simp only [List.length_map, List.length_range] at hi
    simp only [List.getElem_map, List.getElem_range]
    exact h i hi).2

theorem written_word [Kraken.Labels] {env : Env} {S : SState} {m : MachineData}
    (hm : Match env S m) {r : Nat} {b : BitVec 64} {n o : Nat} {v : Sym}
    (hb : env.regions[r]? = some (b, n)) (hon : o + 8 ≤ n)
    (hw : ∀ i < 8, findWrite r (o + i) S.mem = some (v, i)) :
    fieldOf m.dmem (b + BitVec.ofNat 64 o) 0 = (v.eval env).toNat := by
  unfold fieldOf
  rw [Nat.mul_zero, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
  refine wordBytes fun i hi ↦ ?_
  rw [ProverAsm.Model.End.Repr.addr_add, hm.mem r b n hb (o + i) (by omega)]
  unfold memByte
  rw [hw i hi]

/-! ## The program's copy -/

/-- The bytes of `res` that a leaf copies from the slot at `608(%rsp)`: byte `i` is the frame's byte `616 + i`. -/
def copyOk (S : SState) : Bool :=
  (List.range 216).all fun i ↦ match findWrite 1 i S.mem with
    | some (.load r o n, t) => r == 0 && o + t == 616 + i && decide (t < n) && decide (n ≤ 8)
    | _ => false

section
variable [Host] {c : SC}

/-- The bytes of `res` copied from the slot by a leaf whose writes over `res` copy it (`copyOk`). -/
theorem copy_of_match {A : Cut2} (hrs : A.rs.take 6 = baseRs) {g : Nat → BitVec 64}
    (hfx : Fixed c.m0 fsz g) {d d1 : MachineData} {ret : BitVec 64} {S : SState}
    (hm : Match (A.env g d ret) S d1) (hc : copyOk S = true)
    (hmap : ∀ i < 216, (d.dmem.get? (c.base + BitVec.ofNat 64 (616 + i))).isSome)
    (hmem0 : (A.env g d ret).mem0 = d.dmem) :
    ∀ i < 216, d1.dmem.get? (c.res + BitVec.ofNat 64 i) =
      d.dmem.get? (c.base + BitVec.ofNat 64 (616 + i)) := by
  intro i hi
  have hb1 := base1 (rs_get hrs (by decide)) hfx d ret
  have hb0 : (A.env g d ret).base 0 = c.base := Env.base_eq (base0 (rs_get hrs (by decide)) hfx d ret)
  have hi' := List.all_eq_true.mp hc i (List.mem_range.mpr hi)
  rw [hm.mem 1 c.res 296 hb1 i (by omega)]
  unfold memByte
  rcases hf : findWrite 1 i S.mem with _ | ⟨v, t⟩
  · rw [hf] at hi'
    cases hi'
  · rw [hf] at hi'
    cases v <;> try cases hi'
    rename_i r o n
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hi'
    obtain ⟨⟨⟨rfl, hot⟩, htn⟩, hn8⟩ := hi'
    show some (byteOf ((A.env g d ret).load 0 o n) t) = _
    rw [byteOf_load htn hn8, hb0, hmem0, hot]
    cases hx : d.dmem.get? (c.base + BitVec.ofNat 64 (616 + i)) with
    | none => have := hmap i hi; rw [hx] at this; cases this
    | some x => rfl

/-- A fresh byte is none of a leaf's writes. -/
theorem fresh_not_lim {A : Cut2} (hrs : A.rs.take 6 = baseRs) {g : Nat → BitVec 64}
    (hfx : Fixed c.m0 fsz g) {d : MachineData} {ret : BitVec 64} {lim : List (Nat × Nat × Nat)}
    (h : SHyp c) (hlim : limOk A lim = true) {a : BitVec 64} (hf : c.rc.Fresh a) :
    ¬ InLim (A.env g d ret) lim a := fun hl ↦ by
  rcases lim_cases h hrs hfx hlim hl with ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩
  · exact (held_frame h ht).not_fresh hf
  · exact (held_res h ht).not_fresh hf
  · exact (held_outp h (by omega)).not_fresh hf

end

/-! ## The witness's `Vec` across a write elsewhere -/

def AgreeAt (d d' : DataMem) (a : BitVec 64) (n : Nat) : Prop :=
  ∀ i < n, d'.get? (a + BitVec.ofNat 64 i) = d.get? (a + BitVec.ofNat 64 i)

section
variable {d d' : DataMem}

theorem addr2 (a : BitVec 64) (o i : Nat) :
    a + BitVec.ofNat 64 o + BitVec.ofNat 64 i = a + BitVec.ofNat 64 (o + i) := by
  rw [BitVec.add_assoc, BitVec.ofNat_add]

theorem AgreeAt.shift {a : BitVec 64} {n o m : Nat} (h : AgreeAt d d' a n) (hm : o + m ≤ n) :
    AgreeAt d d' (a + BitVec.ofNat 64 o) m := fun i hi ↦ by
  rw [addr2]; exact h _ (by omega)

theorem AgreeAt.wordOf {a : BitVec 64} {n o w : Nat} (h : AgreeAt d d' a n) (ho : o + w ≤ n) :
    ProverAsm.Runtime.wordOf d' (a + BitVec.ofNat 64 o) w =
      ProverAsm.Runtime.wordOf d (a + BitVec.ofNat 64 o) w :=
  ProverAsm.Runtime.wordOf_congr fun i hi ↦ by rw [addr2]; exact h _ (by omega)

theorem AgreeAt.field {a : BitVec 64} {n k : Nat} (h : AgreeAt d d' a n) (hk : 8 * k + 8 ≤ n) :
    fieldOf d' a k = fieldOf d a k := h.wordOf hk

end

theorem WitVec.frame {d d' : DataMem} {g : Nat → BitVec 64} {w : List (String × List (List E))}
    (h : WitVec d g w)
    (hag : ∀ b ∈ wBlocks d (g 53).toNat (g 54).toNat (g 52).toNat, AgreeAt d d' b.1 b.2) :
    WitVec d' g w ∧ wBlocks d' (g 53).toNat (g 54).toNat (g 52).toNat =
      wBlocks d (g 53).toNat (g 54).toNat (g 52).toNat := by
  obtain ⟨⟨hp0, hpal, hlen, hel⟩, h54, hle, hcap, hsh⟩ := h
  have helem : ∀ j < (g 54).toNat, AgreeAt d d' (BitVec.ofNat 64 (g 53).toNat + BitVec.ofNat 64 (48 * j)) 48 := by
    intro j hj
    have hk : (g 52).toNat ≠ 0 := by omega
    have hmem : (BitVec.ofNat 64 (g 53).toNat, 48 * (g 52).toNat) ∈
        wBlocks d (g 53).toNat (g 54).toNat (g 52).toNat := by
      unfold wBlocks
      exact List.mem_append_right _ (by simp [vecBlock, hk])
    exact (hag _ hmem).shift (by omega)
  have hblk : ∀ j < (g 54).toNat, ∀ b ∈ elemBlocks d (BitVec.ofNat 64 (g 53).toNat + BitVec.ofNat 64 (48 * j)),
      AgreeAt d d' b.1 b.2 := fun j hj b hb ↦ hag b (by
    unfold wBlocks elemsBlocks
    exact List.mem_append_left _ (List.mem_flatMap.mpr ⟨j, List.mem_range'.mpr ⟨j, hj, by omega⟩, hb⟩))
  have haddr : ∀ j, BitVec.ofNat 64 ((g 53).toNat + 48 * j) =
      BitVec.ofNat 64 (g 53).toNat + BitVec.ofNat 64 (48 * j) := fun j ↦ BitVec.ofNat_add _ _
  have hcongr : ∀ j < (g 54).toNat, elemBlocks d' (BitVec.ofNat 64 (g 53).toNat + BitVec.ofNat 64 (48 * j)) =
      elemBlocks d (BitVec.ofNat 64 (g 53).toNat + BitVec.ofNat 64 (48 * j)) := by
    intro j hj
    have hx := hel j (by omega)
    rw [haddr] at hx
    refine ProverAsm.Model.End.Repr.elemBlocks_congr hx fun b hb i hi ↦ ?_
    rcases List.mem_cons.mp hb with rfl | hb
    · exact helem j hj i hi
    · exact hblk j hj b hb i hi
  refine ⟨⟨⟨hp0, hpal, hlen, fun i hi ↦ ?_⟩, h54, hle, hcap, fun i hi ↦ ?_⟩, ?_⟩
  · have hx := hel i hi
    rw [haddr] at hx ⊢
    exact shimRepr.witnessElem_frame hx (helem i (by omega)) (hblk i (by omega))
  · rw [(helem i hi).field (by omega), (helem i hi).field (by omega)]
    exact hsh i hi
  · unfold wBlocks elemsBlocks
    congr 1
    refine List.flatMap_congr fun j hj ↦ ?_
    exact hcongr j (by have := List.mem_range'.mp hj; omega)

/-! ## The runtime across the leaf -/

section
variable [Host] {c : SC}

/-- A leaf that writes within `limOk` ranges keeps the runtime's state `σ`: `RtNow` and `TodoOk` at the same `σ`. This is `leaf_base` with the state named. -/
theorem leaf_rt (h : SHyp c) (hgot : GotApart c.res 296 ∧ GotApart c.outp 32) {A : Cut2}
    (hrs : A.rs.take 6 = baseRs) {H : (Nat → BitVec 64) → BitVec 64 → Prop}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 c.k c.m0 fsz c.Out H A P g st (rtRel c.σ₀.own)) {S : SState} {st1 : MachineState}
    (hm : Match (A.envAt c.k g st.data) S st1.data) {lim : List (Nat × Nat × Nat)}
    (hw : writesWithin S lim = true) (hlim : limOk A lim = true) {todo : List HeapBlock} {σ : RtState}
    (hn : RtNow c.rc σ st.data.dmem) (ht : TodoOk c.rc σ todo st.data.dmem st.data.dmem) :
    RtNow c.rc σ st1.data.dmem ∧ TodoOk c.rc σ todo st1.data.dmem st1.data.dmem ∧
      ∀ a, ¬ InLim (A.envAt c.k g st.data) lim a → st1.data.dmem.get? a = st.data.dmem.get? a := by
  have hk := hm.kept_ro hA.wf
  have hso := hm.sameOutside_within hA.wf hw
  have hsame : ∀ a, ¬ InLim (A.envAt c.k g st.data) lim a →
      st1.data.dmem.get? a = st.data.dmem.get? a := fun a ha ↦ hso a ha
  have hwr : ∀ a, st1.data.dmem.get? a ≠ st.data.dmem.get? a → c.Writable a := fun a hne ↦
    writable_lim h hgot hrs hA.fixed hlim (Classical.byContradiction fun hn ↦ hne (hsame a hn))
  have hcalm : ProverX64V3Clmul.Shim.CalmDiff c.rc st.data.dmem st1.data.dmem := fun a hne ↦
    ⟨(hwr a hne).1.not_fresh, (hwr a hne).2.1⟩
  exact ⟨hn.frame hk hcalm, TodoOk.self (ht.frame hcalm), hsame⟩

end

/-! ## What the walk reads at `h694`, and what it gives -/

/-- The program `start` returns: the decoded one, `Program::new`'s stacked bytecode. -/
def progOf (c : SC) (prog : List Op) (byPc : List (Nat × List RHint))
    (w : List (String × List (List E))) (stacked : Array Nat) : ProverAsm.Model.Shim.Program :=
  ⟨⟨prog, byPc, c.hd.mainFrame, w, (ProverAsm.Model.Shim.eOf (c.hd.publicInput.take 3),
    ProverAsm.Model.Shim.eOf (c.hd.publicInput.drop 3))⟩, stacked⟩

/-- `RandomStatics` across a write that misses `hrkWrites`. -/
theorem randomStatics_frame [Kraken.Labels] {d d' : DataMem} (h : RandomStatics d)
    (hs : ∀ r ∈ hrkWrites, ∀ i < r.2, d'.get? (r.1 + BitVec.ofNat 64 i) = d.get? (r.1 + BitVec.ofNat 64 i)) :
    RandomStatics d' := by
  have w : ∀ {l : Label × Nat}, (addrOf l.1, l.2) ∈ hrkWrites → ∀ i < l.2,
      d'.get? (addrOf l.1 + BitVec.ofNat 64 i) = d.get? (addrOf l.1 + BitVec.ofNat 64 i) :=
    fun hl i hi ↦ hs _ hl i hi
  have e1 := w (l := (hrkAvail, 1)) (by simp [hrkWrites, getrandomStatics, addrOf, hrkAvail])
  have e2 := w (l := (hrkInsecure, 1)) (by simp [hrkWrites, getrandomStatics, addrOf, hrkInsecure])
  have e3 := w (l := (hrkDevice, 8)) (by simp [hrkWrites, getrandomStatics, addrOf, hrkDevice])
  obtain ⟨⟨a, ha, h1⟩, ⟨a', hb', h2⟩, h3⟩ := h
  exact ⟨⟨a, ha, h1.of_agree e1⟩, ⟨a', hb', h2.of_agree e2⟩, h3.imp
    (fun h ↦ h.of_agree fun i hi ↦ e3 i (Nat.lt_of_lt_of_le hi (by decide)))
    fun h ↦ h.of_agree fun i hi ↦ e3 i (Nat.lt_of_lt_of_le hi (by decide))⟩

/-- The facts at `h694` on `Program::new`'s success, for the runtime state `σ` that `SBase` names, the program's blocks `bl` and the witness's. The program's slot, `TabRet` and the blocks' apartness from `TABLES` (`hcons` to `htabSlot`, `hword`) are the call side's; `hhole` is the walk's; `hres0` and `hrapart` come from `StartPreK`; `hrand` and `hkd` are the entropy contract's. -/
structure RetFacts [Kraken.Labels] (c : SC) (tb : BitVec 64) (g : Nat → BitVec 64) (d : MachineData) (o : List Bool)
    (prog : List Op) (byPc : List (Nat × List RHint)) (w : List (String × List (List E)))
    (stacked : Array Nat) (p' : ProverAsm.Model.Shim.Program) (bl : List HeapBlock) (σ : RtState) : Prop where
  hcons : ProverAsm.Model.Shim.start c.hd c.ct o = .ok (progOf c prog byPc w stacked, [])
  hwv : WitVec d.dmem g w
  hpi : ∀ j < 6, (g (101 + j)).toNat = (publicInputWords c.x.input).getD j 0
  hne : fieldOf d.dmem c.mapA 0 ≠ 2 ^ 64 - 1
  hperm : HintPerm (progOf c prog byPc w stacked) p'
  hprog : shimRepr.programAt d.dmem c.mapA p' bl
  hdf : d.df = false
  hn : RtNow c.rc σ d.dmem
  ht : TodoOk c.rc σ (bl ++ wBlocks d.dmem (g 53).toNat (g 54).toNat (g 52).toNat) d.dmem d.dmem
  hlv : LiveFrom c σ
  hth : SameThreads c.σ₀ σ
  hR : ∀ p, c.R p → (c.m0.dmem.get? p).isSome → d.dmem.get? p = c.m0.dmem.get? p
  hhole : HoleKept c.m0 d
  htr : TabRet (c.S + fsz) c.σ₀ σ c.m0 d
  htabSlot : ∀ b ∈ Build.X64.gPowBlocks d.dmem, b ∉ bl ++ wBlocks d.dmem (g 53).toNat (g 54).toNat (g 52).toNat
  hword : WordAt d.dmem (tablesRegion.1 + 48#64) 4 0
  hres0 : ∀ r ∈ tablesRegion :: Build.X64.gPowBlocks c.m0.dmem, ∀ i < r.2,
    ¬ InRange c.res 296 (r.1 + BitVec.ofNat 64 i)
  hrand : RandomStatics d.dmem
  hkd : StartK.KeysDrawn tb c.m0.dmem → AgreeOn c.m0.dmem d.dmem hrkWrites
  hrapart : ∀ r ∈ hrkWrites, ∀ i < r.2, ¬ InRange c.res 296 (r.1 + BitVec.ofNat 64 i)

/-- The predicate of the cut `h694`. -/
def P694K [Kraken.Labels] (c : SC) (tb : BitVec 64) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ o prog byPc w stacked p' bl σ, RetFacts c tb g d o prog byPc w stacked p' bl σ

/-- `start`'s return with `StartPostK`. -/
def RetPost [Host] (c : SC) (tb : BitVec 64) (st : MachineState) : Prop :=
  st.pc = retOf c.m0 ∧ rspOf st.data = rspOf c.m0 + 8#64 ∧
    StartK.StartPostK shimRepr c.rt (c.S + fsz) c.SM tb c.σ₀ c.x c.m0 st.data

/-! ## The return -/

section
variable [Host] {c : SC}

/-- The return of a leaf with `StartK.StartPostK`: `exit_final` with `StartLeaves` for the same `σ'`, which `exit_final` hides in an existential. -/
theorem exit_finalK (h : SHyp c) {tb : BitVec 64} {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st st' : MachineState} (hA : AtS c A P g st)
    (hrs : A.rs.take 6 = baseRs) (hdirty : A.dirty = dirty0) (hw : ∀ w ∈ outW, w ∈ A.words)
    (hdf : st.data.df = false) {S : SState} {a : Sym}
    (hm : Match (A.envAt c.k g st.data) S st'.data)
    (hpc : st'.pc = Int64.ofBitVec (a.eval (A.envAt c.k g st.data)))
    {lim : List (Nat × Nat × Nat)} (hok : exitOk fsz A.toCut S a lim = true)
    (hlim : ∀ q ∈ lim, q.1 = 1 ∧ q.2.2 ≤ 296) {σ' : RtState}
    (hn : RtNow c.rc σ' st'.data.dmem) (hth : SameThreads c.σ₀ σ')
    (hpost : StartPost shimRepr c.x c.outp c.res c.σ₀ c.m0 σ' st'.data.dmem)
    (hl : StartK.StartLeaves (c.S + fsz) tb c.σ₀ σ' c.res c.m0 st'.data) : RetPost c tb st' := by
  obtain ⟨h1, h2, h3, h4⟩ := hA.exit hm hpc hok
  have hfx := hA.fixed
  have := h.rsp
  have hnwR : NoWrap c.res 296 := (h.pre.2.2.2.2.1 (c.res, 296) List.mem_cons_self).2.1
  have hnwO : NoWrap c.outp 32 := (h.pre.2.2.2.2.1 (c.outp, 32)
    (List.mem_cons_of_mem _ List.mem_cons_self)).2.1
  have hap : Apart c.res 296 c.outp 32 := h.pre.2.2.2.2.2.1
  have hlimR : ∀ p, InLim (A.envAt c.k g st.data) lim p → InRange c.res 296 p := by
    rintro p ⟨q, hq, b, sz, hb, hp1, hp2⟩
    obtain ⟨hq1, hq2⟩ := hlim q hq
    have hb1 : (A.envAt c.k g st.data).regions[1]? = some (c.res, 296) :=
      base1 (rs_get hrs (by decide)) hfx st.data _
    rw [hq1, hb1, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, -⟩ := hb
    unfold NoWrap at hnwR
    rw [inRange_iff hnwR]
    omega
  have hwl : writesWithin S lim = true := by
    simp only [exitOk, Bool.and_eq_true] at hok
    exact hok.2
  have hsame : ∀ p, ¬ InRange c.res 296 p → st'.data.dmem.get? p = st.data.dmem.get? p :=
    fun p hp ↦ (hm.sameOutside_within hA.wf hwl) p fun h' ↦ hp (hlimR p h')
  have hb3 : (A.envAt c.k g st.data).base 3 = c.outp :=
    Env.base_eq (base3 (rs_get hrs (by decide)) hfx st.data _)
  have hzero : ∀ o ∈ [16, 24], ∀ i < 8, st'.data.dmem.get? (c.outp + BitVec.ofNat 64 (o + i)) =
      some (byteOf (BitVec.ofNat 64 0) i) := by
    intro o ho i hi
    have hk := hA.m.known ⟨3, o, 8, .lit 0⟩
      (hw _ (by simp only [List.mem_cons, List.mem_nil_iff, or_false] at ho
                rcases ho with rfl | rfl <;> simp [outW])) i hi
    rw [hb3] at hk
    rw [hsame _ ?_]
    · exact hk
    · simp only [List.mem_cons, List.mem_nil_iff, or_false] at ho
      have hlt : o + i < 32 := by rcases ho with rfl | rfl <;> omega
      exact not_inRange_of_apart (Or.symm hap) hnwO hnwR hlt
  have hout : OutputWritten st'.data.dmem c.outp 0 0 := by
    refine ⟨natAt_of_bytes (Nat.two_pow_pos 64) fun i hi ↦ ?_,
      natAt_of_bytes (Nat.two_pow_pos 64) fun i hi ↦ ?_⟩
    · rw [at', ProverAsm.Model.End.Repr.addr_add]
      exact hzero 16 (by simp) i hi
    · rw [at', ProverAsm.Model.End.Repr.addr_add]
      exact hzero 24 (by simp) i hi
  have hown : ∀ p, σ'.own p → c.σ₀.own p ∨ (c.m0.dmem.get? p).isNone := fun p hp ↦
    hn.2.2.2 p hp
  refine ⟨h1, h2, σ', ⟨⟨rtPost_saved h3 fun _ h ↦ h, hn.1, hn.2.1, ?_, fun p hp ↦ (hown p hp).elim .inl
      (.inr ∘ .inl),
    hn.2.2.1, hth⟩, hown⟩, (hm.df.trans hdf), hout, hpost, hl⟩
  refine h4.mono fun q hq ↦ ?_
  rcases hq with hq | hq | hq | hq
  · rcases inLim_append.mp hq with hq | hq
    · rw [hdirty] at hq
      rcases dirty0_final h hrs hfx hq with hq | hq
      · exact .inr (.inl hq)
      · exact .inr (.inr (.inl hq))
    · exact .inr (.inr (.inl (.inl (hlimR q hq))))
  · exact hq.elim
  · rcases out_final h hq with hq | hq | hq
    · exact .inl hq
    · exact .inr (.inl hq)
    · exact .inr (.inr (.inl (.inr (.inr hq))))
  · exact .inr (.inr (.inr hq))

end

end

end ProverX64V3Clmul.Shim.Start.Ret

#guard_axioms ProverX64V3Clmul.Shim.Start.Ret.copy_of_match
#guard_axioms ProverX64V3Clmul.Shim.Start.Ret.fresh_not_lim
#guard_axioms ProverX64V3Clmul.Shim.Start.Ret.WitVec.frame
#guard_axioms ProverX64V3Clmul.Shim.Start.Ret.leaf_rt
#guard_axioms ProverX64V3Clmul.Shim.Start.Ret.randomStatics_frame
#guard_axioms ProverX64V3Clmul.Shim.Start.Ret.exit_finalK

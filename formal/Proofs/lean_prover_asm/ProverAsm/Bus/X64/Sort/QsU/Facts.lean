module

public import ProverAsm.Bus.X64.Sort.QsU.Walks
public import ProverAsm.Bus.X64.Sort.Qs.Call
public import ProverAsm.Bus.X64.Sort.Qs.Rec
public import ProverAsm.Bus.X64.Sort.Qs.Tails
public import ProverAsm.Bus.X64.Sort.Qs.Turn

/-!
# `quicksort<usize>`'s facts

The shared facts (`Qs.Base`) at `usize`s (`UsizeAt`, `8` bytes, by `≤`) and the frame `F`; each cut's own:

- `PPv b z`, `PPz z`: the pivot `cur[i]` chosen, its offset ghost 24; an ancestor pivot (`b`: one the function placed)
  or none; `z`: the pivot `v[0]`;
- `PPs eq`: a partition's start, the pivot at `v[0]` (`Qs.Part` with nothing partitioned);
- `TurnU eq`: a turn's state: the partition so far `M`, `Cyc` with the gap `gi` and the count `k`, the pivot (ghost
  33), the copy `tmp = ys[0]` (ghost 37), the base `v + 8` (ghost 34), the gap's address (ghost 31), the count (ghost
  30); `PT1`, `PT2`, `PTa`, `PEn`: at the unrolled step's two turns, the odd element's and the last;
- `PBk eq z`: the partition done, split at the count (`z`: `0`), the pivot still at the front;
- `PRc`: after the call on the left part.

The GOT slot (region 1, `got_regOk`, `got_apart`) and the entry's cut (`entry_at`).
-/

namespace ProverAsm.Bus.X64.Sort.QsU

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Sort ProverAsm.Model.Sort ProverAsm.Bus.X64.Sort.Qs
open ProverAsm.Bus.X64.LayoutTables (rsp_sub)
open ProverAsm.Commit.X64 (wfro_of)

set_option Elab.async false

@[expose] public section

/-- The order. -/
abbrev Le : Nat → Nat → Prop := (· ≤ ·)

/-- The partition's predicate: `x < p`, or `!(p < x)` in the equal partition (`eq`). -/
def qOf (eq : Bool) (p x : Nat) : Prop := if eq then x ≤ p else x < p

instance (eq : Bool) (p : Nat) : DecidablePred (qOf eq p) := fun x => by unfold qOf; split <;> infer_instance

section
variable [Kraken.Labels] (rt : Runtime) (S L : Nat) (σ : RtState) (xs : List Nat) (m0 : MachineData)

/-- The precondition. -/
abbrev Pre : Prop := Qs.Pre UsizeAt 8 Le rt S L σ xs m0

/-- At the ancestor test: the pivot `cur[i]`, the ancestor pivot the entry's (`b` false) or the last of `pre`; `z`:
the pivot `v[0]`. -/
def PPv (b z : Bool) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  Qs.Piv UsizeAt 8 Le rt S L σ xs m0 (fun pre _ i => g 23 ≠ 0 ∧ (b = true ↔ pre ≠ []) ∧ (z = true ↔ i = 0)) g d

/-- No ancestor pivot: the pivot `cur[i]`; `z`: the pivot `v[0]`. -/
def PPz (z : Bool) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  Qs.Piv UsizeAt 8 Le rt S L σ xs m0 (fun _ _ i => g 23 = 0 ∧ (z = true ↔ i = 0)) g d

/-- A partition's start: the pivot at `v[0]`, nothing partitioned. -/
def PPs (eq : Bool) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ σc pre p ys, Part UsizeAt 8 Le rt S L σ xs m0 eq g d σc pre p ys ys

/-- **A turn's state**: the partition `Part` of `ys` so far `M`, `Cyc` with the gap `gi` and the count `k`; the
pivot, the copy `tmp = ys[0]`, the base `v + 8`, the gap's address, the count. -/
structure TurnU (eq : Bool) (g : Nat → BitVec 64) (d : MachineData) (σc : RtState) (pre : List Nat) (p : Nat)
    (ys M : List Nat) (gi k : Nat) : Prop where
  part : Part UsizeAt 8 Le rt S L σ xs m0 eq g d σc pre p ys M
  cyc : Cyc (qOf eq p) ys M gi k
  piv : g 33 = BitVec.ofNat 64 p
  tmp : g 37 = BitVec.ofNat 64 (ys.getD 0 0)
  tmpLt : ys.getD 0 0 < 2 ^ 64
  base : g 34 = g 20 + BitVec.ofNat 64 8
  gap : g 31 = g 20 + BitVec.ofNat 64 (8 * (gi + 1))
  cnt : g 30 = BitVec.ofNat 64 k

/-- At a turn's cut: the turn's state with the count at the gap when `s`, else its element at ghost 36; and `Q`, the
cut's own facts, of the gap and the length of `ys`. -/
def PTurn (eq s : Bool) (Q : (Nat → BitVec 64) → Nat → Nat → Prop) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ σc pre p ys M gi k, TurnU rt S L σ xs m0 eq g d σc pre p ys M gi k ∧ (s = true ↔ k = gi) ∧
    (s = false → g 36 = g 20 + BitVec.ofNat 64 (8 * (k + 1))) ∧ Q g gi ys.length

/-- The unrolled step's end `v + 8 |ys|`, ghost 35. -/
def End35 (g : Nat → BitVec 64) (n : Nat) : Prop := g 35 = g 20 + BitVec.ofNat 64 (8 * n)

/-- The step's first turn: on `ys[gi + 1]` (ghost 44), `ys[gi + 2]` after it. -/
def Q1 (g : Nat → BitVec 64) (gi n : Nat) : Prop := gi + 2 < n ∧ End35 g n ∧ g 44 = g 31 + 8

/-- The equal partition's second turn: on `ys[gi + 1]`. -/
def Q2E (g : Nat → BitVec 64) (gi n : Nat) : Prop := gi + 1 < n ∧ End35 g n

/-- The other partition's second turn: on `ys[gi + 1]`, the count the step's first (ghost 46) and its increment (ghost
47). -/
def Q2L (g : Nat → BitVec 64) (gi n : Nat) : Prop := gi + 1 < n ∧ End35 g n ∧ g 30 = g 46 + g 47

/-- The odd element's turn: on `ys[gi + 1]` (ghost 44), the slice's end `v + 8 (|ys| + 1)` (ghost 32). -/
def Qa (g : Nat → BitVec 64) (gi n : Nat) : Prop :=
  gi + 1 < n ∧ g 32 = g 20 + BitVec.ofNat 64 (8 * (n + 1)) ∧ g 44 = g 31 + 8

/-- The last turn, on the copy. -/
def Qn (_ : Nat → BitVec 64) (gi n : Nat) : Prop := gi + 1 = n

/-- The partition done, split at the count `k` (`z`: `k = 0`), the pivot still at the front. -/
def PBk (eq z : Bool) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ σc pre p ys M k, Part UsizeAt 8 Le rt S L σ xs m0 eq g d σc pre p ys M ∧ M.Perm ys ∧ Split (qOf eq p) k M ∧
    k ≤ M.length ∧ (z = true ↔ k = 0) ∧ g 30 = BitVec.ofNat 64 k ∧
    (z = false → g 40 = g 20 + BitVec.ofNat 64 (8 * k))

/-- After the call on the left part: `pre` ends with the pivot (ghost 41); `cur` at ghost 42, its length ghost 43. -/
def PRc (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  d.df = false ∧ Qs.Lim1 L g ∧ ∃ σc pre cur, RtNow 8 rt S σ xs m0 σc d ∧
    ElemsAt UsizeAt 8 d.dmem (reg m0 .rdi) (pre ++ cur) ∧ (pre ++ cur).Perm xs ∧ Model.Sort.Done Le pre cur ∧
    pre ≠ [] ∧ g 41 = off (reg m0 .rdi) (8 * (pre.length - 1)) ∧ g 42 = off (reg m0 .rdi) (8 * pre.length) ∧
    g 43 = BitVec.ofNat 64 cur.length

end

/-! ## The cuts' shape -/

theorem cut_rs0 {i : Nat} {rs : List (Nat × Nat)} {regs : List (Reg64 × Sym)} {born : List Nat}
    {al : List (Sym × Nat × Int)} {ro : List Nat} {ret : Nat} :
    (cut i rs regs born al ro ret).rs[0]? = some (17, F + 8) := rfl

theorem cut_rs1 {i : Nat} {rs : List (Nat × Nat)} {regs : List (Reg64 × Sym)} {born : List Nat}
    {al : List (Sym × Nat × Int)} {ro : List Nat} {ret : Nat} :
    (cut i rs regs born al ro ret).rs[1]? = some (18, 8) := rfl

theorem cut_dirty {i : Nat} {rs : List (Nat × Nat)} {regs : List (Reg64 × Sym)} {born : List Nat}
    {al : List (Sym × Nat × Int)} {ro : List Nat} {ret : Nat} :
    (cut i rs regs born al ro ret).dirty = [(0, 0, F)] := rfl

theorem cut_dirty' {i : Nat} {rs : List (Nat × Nat)} {regs : List (Reg64 × Sym)} {born : List Nat}
    {al : List (Sym × Nat × Int)} {ro : List Nat} {ret : Nat} :
    ∀ q ∈ (cut i rs regs born al ro ret).dirty, q = (0, 0, F) := fun _ h => List.mem_singleton.mp h

/-- A region of a cut beyond the frame and the GOT slot: its own `rs`'s. -/
theorem cut_regions {i : Nat} {rs : List (Nat × Nat)} {regs : List (Reg64 × Sym)} {born : List Nat}
    {al : List (Sym × Nat × Int)} {ro : List Nat} {ret : Nat} {g : Nat → BitVec 64} {r : Nat} :
    ((cut i rs regs born al ro ret).regions g)[r + 2]? = (rs[r]?).map fun p => (g p.1, p.2) := by
  rw [Cut.regions_get]
  show ((rs0 ++ rs)[r + 2]?).map _ = _
  rw [List.getElem?_append_right (by simp [rs0])]
  rfl

theorem gotAddr_mem [Kraken.Labels] : "memcpy" ∈ runtimeSyms := by simp [runtimeSyms]

section
variable [Host] {rt : Runtime} {S L k : Nat} {σ σc : RtState} {xs : List Nat} {m0 : MachineData}

/-- The GOT slot's bytes: data memory, off the stack and the slice, none of the runtime's. -/
theorem got_byte (hpre : Pre rt S L σ xs m0) {i : Nat} (hi : i < 8) :
    (m0.dmem.get? (gotAddr "memcpy" + BitVec.ofNat 64 i)).isSome ∧ ¬σ.own (gotAddr "memcpy" + BitVec.ofNat 64 i) ∧
      ¬scratchRet m0 S (gotAddr "memcpy" + BitVec.ofNat 64 i) ∧ ¬Sl 8 xs m0 (gotAddr "memcpy" + BitVec.ofNat 64 i) := by
  have hgot : GotSlots σ m0.dmem := hpre.1.1.1.2.2.2.2.1
  obtain ⟨h1, h2⟩ := got_off hpre "memcpy" gotAddr_mem i hi
  exact ⟨by rw [ProverAsm.Bus.X64.LayoutTables.GotSlots.byte hgot gotAddr_mem hi]; rfl,
    (hgot.1 "memcpy" gotAddr_mem).2.2 i hi, h1, h2⟩

theorem got_noWrap (hpre : Pre rt S L σ xs m0) : NoWrap (gotAddr "memcpy") 8 :=
  (hpre.1.1.1.2.2.2.2.1.1 "memcpy" gotAddr_mem).2.1

/-- **The GOT slot is `RegOk`**, for any frame: not born, outside the outer memory and the stack, data memory. -/
theorem got_regOk (hpre : Pre rt S L σ xs m0) {F0 : Nat} {B : Cut2} {r : Nat} (h1 : r ∉ B.born) :
    RegOk 8 F0 S σ xs m0 B r (gotAddr "memcpy") 8 := by
  have hS0 : S ≤ (rspOf m0).toNat := hpre.1.1.1.1.1
  have hS1 : (rspOf m0).toNat + 8 ≤ 2 ^ 64 := hpre.1.1.1.1.2.1
  refine ⟨by decide, got_noWrap hpre, fun h => absurd h h1, fun _ i hi => ?_⟩
  obtain ⟨hm, hown, hsr, hsl⟩ := got_byte hpre (xs := xs) hi
  refine ⟨fun h => ?_, hm, hsr⟩
  rcases h with h | h | h
  · exact hown h
  · refine hsr ?_
    unfold scratchRet
    rw [inRange_iff (by rw [rsp_sub hS0]; omega), rsp_sub hS0]
    rw [inRange_iff (by rw [rsp_sub hS0]; omega), rsp_sub hS0] at h
    omega
  · exact hsl h

/-- **The GOT slot is apart** from `n` bytes inside the slice. -/
theorem got_apart_sl (hpre : Pre rt S L σ xs m0) {b : BitVec 64} {n : Nat} (hn : 0 < n) (h : InSl 8 xs m0 b n) :
    Apart (gotAddr "memcpy") 8 b n := by
  by_contra hna
  obtain ⟨a, ⟨h1, h2⟩, h3, h4⟩ := common_of_not_apart (by decide) hn hna
  obtain ⟨i, hi, rfl⟩ := addr_of_range h1 h2
  exact (got_byte hpre hi).2.2.2 (h.sl hpre h3 h4)

/-- **The GOT slot is apart** from `n` bytes in the stack below a frame. -/
theorem got_apart_stk (hpre : Pre rt S L σ xs m0) {F0 : Nat} {b : BitVec 64} {n : Nat} (hn : 0 < n)
    (h : InStk F0 S m0 b n) : Apart (gotAddr "memcpy") 8 b n := by
  by_contra hna
  obtain ⟨a, ⟨h1, h2⟩, h3, h4⟩ := common_of_not_apart (by decide) hn hna
  obtain ⟨i, hi, rfl⟩ := addr_of_range h1 h2
  exact (got_byte hpre hi).2.2.1 (scratch_scratchRet' (stk_scratch hpre (h.mem hpre h3 h4)))

/-- **The GOT slot is apart** from the entry's ancestor pivot. -/
theorem got_apart_anc (hpre : Pre rt S L σ xs m0) (h0 : reg m0 .rdx ≠ 0) : Apart (gotAddr "memcpy") 8 (reg m0 .rdx) 8 := by
  obtain ⟨hnw, -, -, hgot, -⟩ := anc_facts hpre h0
  by_contra hna
  obtain ⟨a, ⟨h1, h2⟩, h3, h4⟩ := common_of_not_apart (by decide) (by decide) hna
  obtain ⟨i, hi, rfl⟩ := addr_of_range h1 h2
  refine hgot "memcpy" gotAddr_mem i hi ?_
  rw [inRange_iff (by omega)]
  have := (got_noWrap hpre)
  unfold NoWrap at this
  rw [toNat_add_ofNat _ _ (by omega)] at h3 h4 ⊢
  omega

/-- At a cut, for any frame, ghost 18 is the GOT slot's address. -/
theorem base_got {F0 : Nat} {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
    {st : MachineState} (hA : AtQ 8 F0 k S σ xs m0 A P g st) (h1 : A.rs[1]? = some (18, 8)) (hl : A.labels = labels0) :
    g 18 = gotAddr "memcpy" := by
  have := hA.m.labels (gotLabel "memcpy") 1 (by
    show (A.S.labels).lookup _ = _
    simp [Cut2.S, init, hl, labels0])
  rw [Env.base_eq (show (A.envAt k g st.data).regions[1]? = some (g 18, 8) by
    show (A.regions g)[1]? = _; rw [Cut.regions_get, h1]; rfl)] at this
  exact this

/-! ## The entry -/

/-- The entry's ghosts. -/
abbrev g0 (m0 : MachineData) : Nat → BitVec 64 := entryG m0 F (gotLabs syms)

theorem g0_17 : g0 m0 17 = rspOf m0 - BitVec.ofNat 64 F := by
  rw [g0, entryG_low (by decide)]; rfl

theorem g0_18 : g0 m0 18 = gotAddr "memcpy" := by
  unfold g0 entryG
  rw [dite_eq_left ⟨by decide, by simp [gotLabs, syms]⟩]
  rfl

/-- **At the entry**: the frame and the GOT slot, apart from the outer memory. -/
theorem entry_at (hpre : Pre rt S L σ xs m0) (hS : F ≤ S) :
    AtQ 8 F k S σ xs m0 entry (fun _ d => d.df = false) (g0 m0) ⟨m0, Host.addrOf k⟩ := by
  have hS0 : S ≤ (rspOf m0).toNat := hpre.1.1.1.1.1
  have hS1 : (rspOf m0).toNat + 8 ≤ 2 ^ 64 := hpre.1.1.1.1.2.1
  have hgot : GotSlots σ m0.dmem := hpre.1.1.1.2.2.2.2.1
  have hF := rsp_sub (x := rspOf m0) (n := F) (by omega)
  have hrs : (entry.envAt k (g0 m0) m0).regions =
      [(rspOf m0 - BitVec.ofNat 64 F, F + 8), (gotAddr "memcpy", 8)] := by
    show [(g0 m0 17, F + 8), (g0 m0 18, 8)] = _
    rw [g0_17, g0_18]
  have hfr : ∀ i < F + 8, (rspOf m0 - BitVec.ofNat 64 F + BitVec.ofNat 64 i).toNat = (rspOf m0).toNat - F + i :=
    fun i hi => by rw [toNat_add_ofNat _ _ (by omega), hF]
  have hfsr : ∀ i < F + 8, scratchRet m0 S (rspOf m0 - BitVec.ofNat 64 F + BitVec.ofNat 64 i) := fun i hi => by
    unfold scratchRet; rw [inRange_iff (by rw [rsp_sub hS0]; omega), rsp_sub hS0, hfr i hi]; omega
  have hgnw := got_noWrap hpre (L := L) (xs := xs)
  refine At2.toRel ?_
  show At2 k m0 F _ _ (Cut2.entry F [] (gotLabs syms) (gotWords 0 syms) 0 (gotRo 0 syms.length)) _
    (entryG m0 F (gotLabs syms)) _
  have hrs' : ((Cut2.entry F [] (gotLabs syms) (gotWords 0 syms) 0 (gotRo 0 syms.length)).envAt k
      (entryG m0 F (gotLabs syms)) m0).regions = [(rspOf m0 - BitVec.ofNat 64 F, F + 8), (gotAddr "memcpy", 8)] := hrs
  clear hrs
  refine At2.entry2 (wfro_of (fun x hx => ?_) (fun x hx => ?_) ?_)
    (entryGot_words (rest := []) (syms := syms) (ret := 0) (fun l hl i hi => by
      simp only [syms, List.mem_singleton] at hl; subst hl
      exact ProverAsm.Bus.X64.LayoutTables.GotSlots.byte hgot gotAddr_mem hi))
    (fun r b n hr i hi hout => ?_) hpre.1.1.2.2.2.2.2.2.2.1
  · rw [hrs'] at hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · unfold NoWrap; rw [hF]; omega
    · exact hgnw
  · rw [hrs'] at hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · intro i hi
      exact (stack_byte hpre (hfsr i hi)).2
    · exact fun i hi => (got_byte hpre hi).1
  · rw [hrs']
    refine List.pairwise_pair.mpr ?_
    by_contra hna
    obtain ⟨a, ⟨h1, h2⟩, h3, h4⟩ := common_of_not_apart (n := F + 8) (n2 := 8) (by omega) (by omega) hna
    obtain ⟨i, hi, rfl⟩ := addr_of_range h1 h2
    obtain ⟨j, hj, e⟩ := addr_of_range h3 h4
    exact (got_byte hpre (xs := xs) hj).2.2.1 (e ▸ hfsr i hi)
  · have hr' : ((Cut2.entry F [] (gotLabs syms) (gotWords 0 syms) 0 (gotRo 0 syms.length)).envAt k
        (entryG m0 F (gotLabs syms)) m0).regions[r]? = some (b, n) := hr
    rw [hrs'] at hr'
    match r, hr' with
    | 0, hr' =>
      simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hr'
      obtain ⟨rfl, rfl⟩ := hr'
      have ha := hfr i hi
      rcases hout with h | h | h
      · exact hpre.1.1.1.2.2.2.1 _ (hfsr i hi) h
      · rw [inRange_iff (by rw [rsp_sub hS0]; omega), rsp_sub hS0, ha] at h
        omega
      · exact (sl_byte hpre h).2.2 (hfsr i hi)
    | 1, hr' =>
      simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hr'
      obtain ⟨rfl, rfl⟩ := hr'
      obtain ⟨-, hown, hsr, hsl⟩ := got_byte hpre (xs := xs) hi
      rcases hout with h | h | h
      · exact hown h
      · refine hsr ?_
        unfold scratchRet
        rw [inRange_iff (by rw [rsp_sub hS0]; omega), rsp_sub hS0]
        rw [inRange_iff (by rw [rsp_sub hS0]; omega), rsp_sub hS0] at h
        omega
      · exact hsl h
    | r + 2, hr' => simp at hr'

end

end

end ProverAsm.Bus.X64.Sort.QsU

module

public import ProverX64V3Clmul.Shim.ProgramNew.Coll.Mem

/-!
# `Program::new`: the base regions and the blocks the function holds

At a cut built by `mk` (`Cuts.lean`), each of the eleven base regions is the frame or bytes the
function only reads (`base_cases`): the slot, the compiled program, the GOT slots, `TABLES`, the
jump tables. A block the function holds (in `RtIn`'s `nb`) is apart from all of them
(`apart_base`): its bytes were the runtime's or not data memory at the entry.
-/

namespace ProverX64V3Clmul.Shim.ProgramNew.Coll

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Model.End hiding arrayBlocks bucketBlocks bytecodeBlocks hintsBlocks rhintBlocks
open ProverAsm.Model.End.Repr ProverAsm.Statement.Build.X64
open ProverAsm.Commit.X64 (toNat_sub_ofNat)

set_option Elab.async false

@[expose] public section

variable {Tb : Prop}

/-- A cut with the base regions and label regions of `mk`. -/
def BaseOk (c : Cut2) : Bool := c.rs.take 11 == baseRs && c.labels == labsIdx

/-- The `n` bytes from `x` and from `y`, with no byte in common, are apart. -/
theorem apart_of_bytes {x y : BitVec 64} {n m : Nat} (hx : NoWrap x n) (hy : NoWrap y m)
    (hn : 0 < n) (hm : 0 < m) (h : ∀ i < n, ¬InRange y m (x + BitVec.ofNat 64 i)) : Apart x n y m := by
  unfold NoWrap at hx hy
  unfold Apart
  by_contra hc
  rcases Nat.lt_or_ge x.toNat y.toNat with hl | hl
  · refine h (y.toNat - x.toNat) (by omega) ?_
    rw [inRange_iff hy, toNat_add_ofNat _ _ (by omega)]
    omega
  · refine h 0 (by omega) ?_
    rw [inRange_iff hy, toNat_add_ofNat _ _ (by omega)]
    omega

theorem baseRs_get : ∀ r (hr : r < labs.length), baseRs[r + 3]? = some (18 + r, labs[r].2) := by
  decide

theorem baseRs_pos : ∀ r < 11, ∀ q, baseRs[r]? = some q → 0 < q.2 := by decide

section
variable [Host] {rt : Runtime} {S : Nat} {σ0 : RtState} {cbs : List UInt8}
  {prog : List ProverAsm.Model.Execute.Op} {hints : List (Nat × List ProverAsm.Model.Execute.RHint)}
  {cbl : List HeapBlock} {m0 : MachineData} {k : Nat} {c : Cut2}
  {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}

/-- **A base region** is the frame (region `0`, on the call's stack) or bytes the function only reads. -/
theorem base_cases (hpre : ProgramNewPre rt S σ0 cbs prog hints cbl m0) (hS : fsz ≤ S)
    (hA : At2 k m0 fsz (Out σ0 S m0) (Hp σ0 m0) c P g st (rtRel σ0.own)) (hc : BaseOk c = true) {r : Nat}
    (hr : r < 11) {b : BitVec 64} {n : Nat} (hb : (c.regions g)[r]? = some (b, n)) :
    (r = 0 ∧ b = g 17 ∧ n = fsz + 8 ∧ ∀ i < n, scratchRet m0 S (b + BitVec.ofNat 64 i)) ∨
      ∀ i < n, Mine σ0 S m0 (b + BitVec.ofNat 64 i) := by
  simp only [BaseOk, Bool.and_eq_true, beq_iff_eq] at hc
  obtain ⟨hrs, hl⟩ := hc
  have hrs' : c.rs[r]? = baseRs[r]? := by rw [← hrs, List.getElem?_take_of_lt hr]
  rw [Cut.regions_get, hrs'] at hb
  have hlab : ∀ j (hj : j < labs.length), c.labels.lookup labs[j].1 = some (3 + j) := by
    intro j hj
    rw [hl]
    revert j
    decide
  have hg : ∀ j (hj : j < labs.length), g (18 + j) = (Kraken.label! labs[j].1).toBitVec := by
    intro j hj
    refine base_ghost hA (r := 3 + j) (n := labs[j].2) ?_ (hlab j hj)
    rw [← List.getElem?_take_of_lt (show 3 + j < 11 by revert j; decide), hrs]
    revert j
    decide
  obtain ⟨hS0, hS1⟩ := stack_facts hpre
  match r, hr with
  | 0, _ =>
    simp only [baseRs, List.getElem?_cons_zero, Option.map_some, Option.some.injEq,
      Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    refine .inl ⟨rfl, rfl, rfl, fun i hi => frame_stack hpre hS ?_ ?_⟩ <;>
      rw [base17 hA, toNat_add_ofNat _ _ (by rw [toNat_sub_ofNat (by omega)]; omega),
        toNat_sub_ofNat (by omega)] <;> omega
  | 1, _ =>
    simp only [baseRs, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some,
      Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    rw [show g Reg64.rdi.idx = reg m0 .rdi from hA.fixed.regs .rdi]
    exact .inr fun i hi => res_mine hpre hi
  | 2, _ =>
    simp only [baseRs, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some,
      Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    rw [show g Reg64.rsi.idx = reg m0 .rsi from hA.fixed.regs .rsi]
    exact .inr fun i hi => cp_mine hpre hi
  | r + 3, hr =>
    have hj : r < labs.length := by simp [labs, gotLabs, gotSyms]; omega
    rw [baseRs_get r hj] at hb
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    rw [hg r hj]
    refine .inr fun i hi => ?_
    match r, hj with
    | 0, _ => exact got_mine hpre (l := "calloc") (by decide) hi
    | 1, _ => exact got_mine hpre (l := "malloc") (by decide) hi
    | 2, _ => exact got_mine hpre (l := "free") (by decide) hi
    | 3, _ => exact got_mine hpre (l := "memcpy") (by decide) hi
    | 4, _ => exact got_mine hpre (l := "memmove") (by decide) hi
    | 5, _ => exact (tables_safe hpre hi).1
    | 6, _ => exact (jt_safe hpre (t := jumpTables[0]) (by simp)
        (by simpa [labs, gotLabs, gotSyms, jumpTables] using hi)).1
    | 7, _ => exact (jt_safe hpre (t := jumpTables[1]) (by simp)
        (by simpa [labs, gotLabs, gotSyms, jumpTables] using hi)).1

/-- **A block the function holds is apart from a base region.** -/
theorem apart_base (hpre : ProgramNewPre rt S σ0 cbs prog hints cbl m0) (hS : fsz ≤ S)
    (hA : At2 k m0 fsz (Out σ0 S m0) (Hp σ0 m0) c P g st (rtRel σ0.own)) (hc : BaseOk c = true) {nb : List HeapBlock}
    {d : MachineData} (hrt : RtIn Tb rt σ0 m0 nb d) {x : HeapBlock} (hx : x ∈ nb) {r : Nat} (hr : r < 11)
    {b : BitVec 64} {n : Nat} (hb : (c.regions g)[r]? = some (b, n)) (hnw : NoWrap b n) (hn : 0 < n) :
    Apart x.1 x.2 b n := by
  obtain ⟨-, σ, hrt', -, -, -, how, hnf, -⟩ := hrt
  have hl := (how.2 x hx).2.1
  have hxnw := (hrt'.2.1.1.2.2 x hl).2.1
  refine apart_of_bytes hxnw hnw (how.2 x hx).1 hn fun i hi hin => ?_
  obtain ⟨j, hj, he⟩ := off_of_inRange hnw hin
  rcases base_cases hpre hS hA hc hr hb with h | h
  · exact live_off_stack hpre hnf hl hi (he ▸ h.2.2.2 j hj)
  · have hm := h j hj
    rw [← he] at hm
    rcases (how.2 x hx).2.2 i hi with ho | hu
    · exact hm.2.1 ho
    · have := hm.1; rw [Option.isNone_iff_eq_none.mp hu] at this; simp at this

end


/-! ## The phases across writes on the stack -/

section
variable [Host] {rt : Runtime} {S : Nat} {r : Run}

omit [Host] in
theorem mem_nb_vec {extra : List HeapBlock} {g : Nat → BitVec 64} {d : MachineData} {cj : Nat}
    {b : HeapBlock} (hb : b ∈ extra) :
    b ∈ (g 31, 128 * r.prog.length) :: bytecodeBlocks d.dmem (nBlk r.prog.length) (g 65).toNat cj ++
      extra := List.mem_cons_of_mem _ (List.mem_append_right _ hb)

/-- **`PhaseG` across writes on the stack.** -/
theorem phaseG_stack (hr : r.Ok rt S) {cj : Nat} {ex : List HeapBlock} {g : Nat → BitVec 64}
    {d d' : MachineData} (h : PhaseG rt r cj ex g d) {R : BitVec 64 → Prop}
    (hs : SameOutside d.dmem d'.dmem R) (hk : Kept d.dmem d'.dmem) (hdf : d'.df = d.df)
    (hR : ∀ a, R a → scratchRet r.m0 S a) : PhaseG rt r cj ex g d' := by
  obtain ⟨hb, h2⟩ := h
  have hrt := hb.2.2.2.2.2.2.2.2.2.2.2
  exact ⟨blkG_congr hb (RtIn.agree hr.2 hrt hs hR) (RtIn.stack hr.2 hrt hs hk hdf hR), h2⟩

/-- **`VecG` across writes on the stack.** -/
theorem vecG_stack (hr : r.Ok rt S) {cj : Nat} {es : List (Nat × Nat × Nat × Nat)}
    {g : Nat → BitVec 64} {d d' : MachineData} (h : VecG rt r cj es g d) {R : BitVec 64 → Prop}
    (hs : SameOutside d.dmem d'.dmem R) (hk : Kept d.dmem d'.dmem) (hdf : d'.df = d.df)
    (hR : ∀ a, R a → scratchRet r.m0 S a) : VecG rt r cj es g d' := by
  obtain ⟨hp, he, h77, hL, hm, hnw⟩ := h
  have hrt := hp.1.2.2.2.2.2.2.2.2.2.2.2
  have ha := RtIn.agree hr.2 hrt hs hR
  have hbuf : ∀ i < 32 * es.length, d'.dmem.get? (g 73 + BitVec.ofNat 64 i) =
      d.dmem.get? (g 73 + BitVec.ofNat 64 i) := by
    intro i hi
    have hc : es.length ≠ 0 := by omega
    have := ha _ (mem_nb_vec (List.mem_append_right _ (mem_vecBlock hc))) i
      (by simp only; omega)
    rwa [BitVec.ofNat_toNat, BitVec.setWidth_eq] at this
  refine ⟨phaseG_stack hr hp hs hk hdf hR, elems_congr he fun i hi => ?_, h77, hL,
    mapped_congr hm hbuf, hnw⟩
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  exact hbuf i hi

end


/-! ## Writes on the frame, new regions in a block, ghosts -/

section
variable [Host] {rt : Runtime} {S : Nat} {σ0 : RtState} {cbs : List UInt8}
  {prog : List ProverAsm.Model.Execute.Op} {hints : List (Nat × List ProverAsm.Model.Execute.RHint)}
  {cbl : List HeapBlock} {m0 : MachineData} {k : Nat} {c : Cut2}
  {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}

/-- **A write on the frame** is on the call's stack. -/
theorem lim0_scratch (hpre : ProgramNewPre rt S σ0 cbs prog hints cbl m0) (hS : fsz ≤ S)
    (hA : At2 k m0 fsz (Out σ0 S m0) (Hp σ0 m0) c P g st (rtRel σ0.own)) (hc0 : c.rs[0]? = some (17, fsz + 8))
    {d : MachineData} {a : BitVec 64} (h : InLim (c.envAt k g d) [(0, 0, fsz)] a) :
    scratchRet m0 S a := by
  obtain ⟨hS0, hS1⟩ := stack_facts hpre
  obtain ⟨q, hq, b, sz, hb, h1, h2⟩ := h
  rw [List.mem_singleton] at hq
  subst hq
  replace hb : (c.regions g)[0]? = some (b, sz) := hb
  rw [Cut.regions_get, hc0] at hb
  simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hb
  obtain ⟨rfl, rfl⟩ := hb
  simp only at h1 h2
  rw [base17 hA, toNat_sub_ofNat (by omega)] at h1 h2
  exact frame_stack hpre hS (by omega) (by omega)

omit [Host] in
/-- The `n` bytes at `o` of a block apart from a range are apart from it. -/
theorem apart_sub {x y : BitVec 64} {N n m o : Nat} (h : Apart x N y m) (hon : o + n ≤ N)
    (hx : x.toNat + N < 2 ^ 64) : Apart (x + BitVec.ofNat 64 o) n y m := by
  unfold Apart at h ⊢
  rw [toNat_add_ofNat _ _ (by omega)]
  omega

/-- **A new region inside a block the function holds** (region `11`, born) is fresh. -/
theorem fresh_blk (hpre : ProgramNewPre rt S σ0 cbs prog hints cbl m0) (hS : fsz ≤ S)
    (hA : At2 k m0 fsz (Out σ0 S m0) (Hp σ0 m0) c P g st (rtRel σ0.own)) (hc : BaseOk c = true) {B : Cut2}
    {g' : Nat → BitVec 64} (hlen : B.rs.length = 12) (hborn : 11 ∈ B.born)
    (hbase : ∀ j < 11, (B.regions g')[j]? = (c.regions g)[j]?) {nb : List HeapBlock}
    (hrt : RtIn Tb rt σ0 m0 nb st.data) {x : HeapBlock} (hx : x ∈ nb) {o n : Nat} (hon : o + n ≤ x.2)
    (hn : 0 < n) (h11 : (B.regions g')[11]? = some (x.1 + BitVec.ofNat 64 o, n)) {d' : MachineData}
    (hk : Kept st.data.dmem d'.dmem) : Fresh2 m0 d' (Out σ0 S m0) B g' 11 := by
  have hrt0 := hrt
  obtain ⟨-, σ, hrt', -, -, -, how, -, -⟩ := hrt0
  have hl := (how.2 x hx).2.1
  obtain ⟨hmap, hnw, -, -, -, hlt⟩ := hrt'.2.1.1.2.2 x hl
  have hxo : (x.1 + BitVec.ofNat 64 o).toNat = x.1.toNat + o := toNat_add_ofNat _ _ (by omega)
  intro r hr b n' hb
  have hr11 : r = 11 := by
    have := regions_lt (B := B.toCut) (g' := g') hb
    omega
  subst hr11
  rw [h11, Option.some.injEq, Prod.mk.injEq] at hb
  obtain ⟨rfl, rfl⟩ := hb
  refine ⟨fun i hi => hk _ (by rw [Repr.addr_add]; exact hmap _ (by omega)),
    by unfold NoWrap; rw [hxo]; unfold NoWrap at hnw; omega, fun r2 b2 n2 hne hb2 _ => ?_,
    fun h => absurd hborn h, fun _ i hi => ?_⟩
  · have hr2 : r2 < 11 := by
      have := regions_lt (B := B.toCut) (g' := g') hb2
      omega
    rw [hbase r2 hr2] at hb2
    have hnw2 := hA.wf.noWrap r2 b2 n2 hb2
    have h0 : 0 < n2 := by
      simp only [BaseOk, Bool.and_eq_true, beq_iff_eq] at hc
      have hrs' : c.rs[r2]? = baseRs[r2]? := by rw [← hc.1, List.getElem?_take_of_lt hr2]
      replace hb2 : (c.regions g)[r2]? = some (b2, n2) := hb2
      rw [Cut.regions_get, hrs'] at hb2
      revert hb2
      generalize hq : baseRs[r2]? = q
      intro hb2
      cases q with
      | none => cases hb2
      | some q =>
        simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hb2
        rw [← hb2.2]
        exact baseRs_pos r2 hr2 q hq
    exact apart_sub (apart_base hpre hS hA hc hrt hx hr2 hb2 hnw2 h0) hon (Nat.lt_of_le_of_lt hlt (by norm_num))
  · rw [Repr.addr_add]
    rcases (how.2 x hx).2.2 (o + i) (by omega) with h | h
    · exact .inl (.inl h)
    · exact .inr (Option.isNone_iff_eq_none.mp h)

end

/-- A ghost `σ` does not give is the cut's. -/
theorem gOf_none [Host] {σ : List (Nat × Sym)} {env : Env} {j : Nat} (h : σ.lookup j = none) :
    gOf σ env j = env.vars j := by
  simp only [gOf, sv, h, Option.getD_none, Sym.eval]

/-- A ghost `σ` gives. -/
theorem gOf_some [Host] {σ : List (Nat × Sym)} {env : Env} {j : Nat} {v : Sym}
    (h : σ.lookup j = some v) : gOf σ env j = v.eval env := by
  simp only [gOf, sv, h, Option.getD_some]

/-- The ghosts `VecG` reads. -/
def vecGhosts : List Nat := [31, 36, 40, 60, 61, 62, 63, 64, 65, 66, 67, 72, 73, 77]

section
variable [Host] {rt : Runtime} {r : Run}

/-- **`VecG` reads only its ghosts.** -/
theorem vecG_ghosts {cj : Nat} {es : List (Nat × Nat × Nat × Nat)} {g g' : Nat → BitVec 64}
    {d : MachineData} (hg : ∀ j ∈ vecGhosts, g' j = g j) (h : VecG rt r cj es g d) :
    VecG rt r cj es g' d := by
  have e : ∀ j, j ∈ vecGhosts → g' j = g j := hg
  obtain ⟨⟨⟨h1, h2, h3, h31, h4, h5, h6, h7, h8, hw, hs, hrt⟩, hcj, h67, h72⟩, he, h77, hL, hm, hnw⟩ := h
  rw [← e 31 (by decide), ← e 65 (by decide), ← e 73 (by decide)] at *
  refine ⟨⟨⟨h1, h2, h3, h31, by rw [e 40 (by decide)]; exact h4, by rw [e 36 (by decide)]; exact h5,
    by rw [e 64 (by decide)]; exact h6, by rw [e 66 (by decide)]; exact h7, fun j hj => ?_, hw, hs, hrt⟩,
    hcj, by rw [e 67 (by decide)]; exact h67, by rw [e 72 (by decide)]; exact h72⟩, he,
    by rw [e 77 (by decide)]; exact h77, hL, hm, hnw⟩
  rw [e (60 + j) (by interval_cases j <;> decide)]
  exact h8 j hj

end

end

end ProverX64V3Clmul.Shim.ProgramNew.Coll

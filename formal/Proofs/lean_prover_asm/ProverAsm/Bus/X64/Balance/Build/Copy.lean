module

public import ProverAsm.Bus.X64.Balance.Build.Weights
public import ProverAsm.Bus.X64.Balance.Build.Levels

/-!
# `prove_balance`'s part A: a call of `memcpy` into a block

`StateB.memcpy`: the state's facts across `memcpy` of `n` bytes into a range within the blocks `L`, entered at the
frame's base; the blocks' other bytes kept. `memcpy_stepE`: a call leaf that `leafOk A (.callTo c)` checks, into
`memcpy` whose destination lies in a block of `L` and whose source is mapped, not wrapping and apart from it, is at
`c.B` (regions `rsF`) with `BaseE [] c.B Q'`, given `Q'` from `Q` and the blocks' bytes outside the destination kept.
-/

namespace ProverAsm.Bus.X64.Balance.Steps

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Contract.Bus.Balance ProverAsm.Bus.X64 ProverAsm.Bus.X64.Balance ProverAsm.Bus.X64.Balance.Forms
open ProverAsm.Bus.X64.LayoutOf.DyingNext (add_eq)
open ProverX64V3Clmul.Bus.LeafProveBalance (code)

@[expose] public section

section
variable [Kraken.Labels] {rt : Runtime} {S Sr : Nat} {σ0 : RtState} {a : BalanceArgs} {m0 : MachineData} {σ : RtState}
    {L : List (BitVec 64 × Nat)}

/-- **The state's facts across `memcpy`** into a range within the blocks, entered at the frame's base with `Sr`
bytes of stack; `memcpy` as a runtime call that the range is given to; the blocks' other bytes kept. -/
theorem StateB.memcpy (h : BalanceInputs rt S σ0 a m0) (hSr : Sr + fsz ≤ S) {d1 d2 : MachineData}
    (hd : rspOf d1 = rspOf m0 - BitVec.ofNat 64 fsz) (hs : StateB rt σ0 m0 a σ L d1)
    (hpost : UpToScratch Sr MemcpyPost d1 d2)
    (hin : ∀ q, InRange (reg d1 .rdi) (reg d1 .rdx).toNat q → InBlk L q) :
    StateB rt σ0 m0 a σ L d2 ∧ RtPost rt Sr σ σ (InRange (reg d1 .rdi) (reg d1 .rdx).toNat) d1 d2 ∧
      ∀ q, InBlk L q → ¬InRange (reg d1 .rdi) (reg d1 .rdx).toNat q → d2.dmem.get? q = d1.dmem.get? q := by
  obtain ⟨hrt, hk0, hB, hinp⟩ := hs
  obtain ⟨⟨dm, ⟨-, -, hso, hsav⟩, hsc⟩, hk⟩ := hpost
  have hfr : SameOutside d1.dmem d2.dmem (fun q => InRange (reg d1 .rdi) (reg d1 .rdx).toNat q ∨ scratch d1 Sr q) :=
    fun q hq => (hsc q fun h => hq (.inr h)).trans (hso q fun h => hq (.inl h))
  have hnsc : ∀ q, InBlk L q → ¬scratch d1 Sr q := fun q hq hc => by
    obtain ⟨-, hs⟩ := scratch_byte h hSr hd hc
    exact not_src (stack_entry h hs).1 (stack_entry h hs).2 (blk_byte hB hq).1
  have hpre := pre_rt h.toBalanceEntry
  have hrt2 : RtAt rt σ0 m0 σ d2 := hrt.frame hfr hk (fun q hq => by
      rcases hq with hq | hq
      · exact (blk_byte hB (hin q hq)).2.1
      · obtain ⟨-, hs⟩ := scratch_byte h hSr hd hq
        exact entry_not_own hrt (stack_entry h hs).1 (stack_entry h hs).2)
    fun l hl i hi hq => by
      obtain ⟨hw8, -, hno⟩ := hpre.2.2.2.2.1.1 l hl
      have hm8 : (m0.dmem.get? (gotAddr l + BitVec.ofNat 64 i)).isSome := by rw [WordAt.get? hw8 hi]; rfl
      rcases hq with hq | hq
      · exact not_src hm8 (hno i hi) (blk_byte hB (hin _ hq)).1
      · exact hpre.2.2.2.2.2 l hl i hi (scratch_byte h hSr hd hq).2
  refine ⟨⟨hrt2, hk0.trans hk, hB.step (fun b hb => hb) (Kept.toRel hk) fun x hx i hi => ((hB.2 x hx).2.1.2.2 i hi).2,
    fun q hq => ?_⟩, ⟨⟨hsav.1, fun p _ hp => hk p hp⟩, hrt2.1, hrt2.2.1.1, fun q hq => ?_, fun _ h => .inl h,
      hrt2.got, rfl, rfl⟩,
    fun q hq hr => hfr q fun hc => hc.elim hr (hnsc q hq)⟩
  · obtain ⟨hmq, hnq, hsq⟩ := input_byte h hq
    refine (hfr q fun hc => ?_).trans (hinp q hq)
    rcases hc with hc | hc
    · exact not_src hmq hnq (blk_byte hB (hin q hc)).1
    · exact hsq (scratch_byte h hSr hd hc).2
  · exact hfr q fun hc => hc.elim (fun h => hq (.inr (.inr (.inl h)))) fun h => hq (.inr (.inl h))

end

section
variable [Host] {rt : Runtime} {S Sr : Nat} {σ0 : RtState} {a : BalanceArgs} {m0 : MachineData} {k : Nat}

/-- **A call of `memcpy`** from `A` (its regions `rsF`, entry regions `entryB ++ XA`, the leaf writing
none of `XA`) with `BaseE XA A Q`, returning to `c.B` (regions `rsF`, no aliases, bounds `alignL`): the destination
(RDI, RDX bytes) within a block of `L`, the source (RSI) mapped, not wrapping and apart from
it; at `c.B` with `BaseE [] c.B Q'`, given `Q'` after the return, the blocks' bytes outside the destination kept and
the destination holding the source's bytes. -/
theorem memcpy_stepE (hcpy : MemcpySpec rt Sr) (h : BalanceInputs rt S σ0 a m0) (hSr : Sr + fsz ≤ S)
    {A : Cut2} {XA : List Nat} {Q Q' : RtState → List (BitVec 64 × Nat) → (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) A (BaseE rt S σ0 m0 a XA A Q) g st (rtRel σ0.own))
    (hrsA : A.rs = rsF ++ []) (hlabA : A.labels = labsF) {c : CallB}
    (hp7 : c.p = 7) (hcp : c.cp = [])
    (hrsB : c.B.rs = rsF ++ []) (halB : c.B.aliases = []) (hbdB : c.B.bounds = alignL)
    {lf : Leaf} (hok : leafOk A (.callTo c) lf = true) (hlimA : missesR XA lf = true)
    {st1 : MachineState} (hl : lf.Holds (A.envAt k g st.data) k st1) (hstop : lf.stop = .call "memcpy" c.B.i)
    (hB : ∀ σ L, StateB rt σ0 m0 a σ L st1.data → RegOk σ0 S m0 A (entryB ++ XA) g L → Q σ L g st.data →
      InL L (reg st1.data .rdi) (reg st1.data .rdx).toNat ∧
      Mapped st1.data.dmem (reg st1.data .rsi) (reg st1.data .rdx).toNat ∧
      NoWrap (reg st1.data .rsi) (reg st1.data .rdx).toNat ∧
      Apart (reg st1.data .rdi) (reg st1.data .rdx).toNat (reg st1.data .rsi) (reg st1.data .rdx).toNat ∧
      ∀ (st2 : MachineState),
        (∀ q, InBlk L q → ¬InRange (reg st1.data .rdi) (reg st1.data .rdx).toNat q →
          st2.data.dmem.get? q = st1.data.dmem.get? q) →
        BytesAt st2.data.dmem (reg st1.data .rdi) (bytesOf st1.data.dmem (reg st1.data .rsi) (reg st1.data
            .rdx).toNat) →
        Q' σ L (c.ghosts A lf.S (A.envAt k g st.data) st2.data) st2.data) :
    Eventually (step1 Host.exe) (fun st2 => At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) c.B
      (BaseE rt S σ0 m0 a [] c.B Q') (c.ghosts A lf.S (A.envAt k g st.data) st2.data) st2 (rtRel σ0.own)) st1 := by
  have hS : fsz ≤ S := by omega
  obtain ⟨hlim, hlow, hex, hrsp⟩ := leafOk_call_low hok
  have hw := leafOk_call_within hok
  obtain ⟨hdf, hargs, σ, L, hs, hreg, hq⟩ := hA.p
  have hm := hl.1
  have h0 : A.rs[0]? = some (17, fsz + 72) := by rw [hrsA, rsF_eq]; rfl
  have hs1 := StateB.leaf h hS hA hreg hs hm hw (limOkE_of hlim hlimA)
  have hrsp1 := call_rsp hA h0 hm hrsp
  have hk1 : Kept st.data.dmem st1.data.dmem := hm.kept_ro hA.wf
  obtain ⟨⟨x, hx, hx1, hx2⟩, hsmap, hsnw, hap, hQ⟩ := hB σ L hs1 hreg hq
  set d := reg st1.data .rdi
  set n := (reg st1.data .rdx).toNat
  obtain ⟨hxpos, ⟨-, hxnw, hxnew⟩, -⟩ := hs1.2.2.1.2 x hx
  have hdnw : NoWrap d n := by unfold NoWrap at hxnw ⊢; omega
  have hin : ∀ q, InRange d n q → InBlk L q := fun q hq => by
    rw [NativeRustcX64.Sym.inRange_iff hdnw] at hq
    exact ⟨x, hx, by omega, by omega⟩
  have hdmap : Mapped st1.data.dmem d n := fun i hi => (blk_byte hs1.2.2.1
      (hin _ (ProverAsm.Transcript.X64Tier.inRange_add _ hi))).2.2
  have hnew : ∀ q, InRange d n q → σ0.own q ∨ Unm m0 q := fun q hq => (blk_byte hs1.2.2.1 (hin q hq)).1
  have hPc : MemcpyPre st1.data ∧ StackOk st1.data Sr ∧ st1.data.df = false := by
    refine ⟨⟨(callee_rtPre (Sr := 0) h.toBalanceEntry (by omega) hrsp1 hs1.2.1 hs1.1).1, hdmap, hsmap, hdnw, hsnw,
        hap, ?_⟩,
      (callee_rtPre h.toBalanceEntry hSr hrsp1 hs1.2.1 hs1.1).1, hm.df.trans hdf⟩
    rw [hrsp1]
    have hxa : Apart x.1 x.2 (rspOf m0 - BitVec.ofNat 64 fsz) 8 := LayoutTables.apart_of_new hxpos
        (fun i hi => (hxnew i hi).1) (by decide)
      fun i hi => ⟨(frame_entry h.toBalanceEntry hS (i := i) (by omega)).1, (frame_entry h.toBalanceEntry hS (i := i)
        (by omega)).2.1⟩
    unfold Apart at hxa ⊢
    show d.toNat + n ≤ _ ∨ _ + 8 ≤ d.toNat
    omega
  have he : callEntry (A.envAt k g st.data) lf.stop = some (Kraken.Labels.label! "memcpy") := by rw [hstop]; rfl
  -- The library's fixed bytes: the runtime's at `σ`, none of them in the block or the callee's stack.
  have hrp := callee_rtPre h.toBalanceEntry hSr hrsp1 hs1.2.1 hs1.1
  have hrule : ProverAsm.Runtime.DataRule rt (ProverAsm.Runtime.CopyMem Sr st1.data) st1.data :=
    ProverAsm.Runtime.DataRule.of_inv
      (ProverAsm.Runtime.CallRule.of_sub h.toBalanceEntry.align hrsp1 (by decide) hPc.2.2) hrp.2.1
      fun q hq => hq.elim (fun hq => (blk_byte hs1.2.2.1 (hin q hq)).2.1) (hrp.2.2.2.1 q)
  refine (Balance.At2.callStep (Stp := fun _ => False) hA hok hl he
    (Qc := fun m m' => UpToScratch Sr MemcpyPost m m' ∧ m'.df = false)
    (fun m hm => (hcpy m hm).mono fun _ h => .inl h) ⟨hPc.1, hPc.2.1, hrule⟩
    (Rc := fun q => σ.own q ∨ scratch st1.data Sr q ∨ InRange d n q ∨ (st1.data.dmem.get? q).isNone)
    (H' := Hp σ0 m0) (P' := BaseE rt S σ0 m0 a [] c.B Q') (fun _ _ h => .inl h) fun st2 hq2 => ?_).mono
    fun _ h => h.resolve_right id
  obtain ⟨hpost, hdf2⟩ := hq2
  obtain ⟨hs2, hrtp, hkeep⟩ := StateB.memcpy h hSr hrsp1 hs1 hpost hin
  have hby : BytesAt st2.data.dmem d (bytesOf st1.data.dmem (reg st1.data .rsi) n) := by
    obtain ⟨⟨dm, ⟨-, hb, -, -⟩, hsc⟩, -⟩ := hpost
    intro i hi
    have hi' : i < n := by simpa [NativeRustcX64.bytesOf] using hi
    rw [hsc _ fun hc => ?_]
    · exact hb i hi
    · obtain ⟨-, hsr⟩ := scratch_byte h hSr hrsp1 hc
      exact not_src (stack_entry h hsr).1 (stack_entry h hsr).2 (hnew _ (ProverAsm.Transcript.X64Tier.inRange_add _
          hi'))
  have hq' := hQ st2 hkeep hby
  have hg : ∀ j < 31, c.ghosts A lf.S (A.envAt k g st.data) st2.data j = g j := fun j hj =>
    gC_low hlow hex _ _ hj
  have hl7 : c.B.rs.length = 7 := by rw [hrsB, rsF_eq]; rfl
  have hregB := regOkE_of (X := []) h hA hrsA hlabA hg hrsB (L := L) fun r b n h7 hb => (no_new hl7 h7 hb).elim
  have h0B : (c.B.envAt k (c.ghosts A lf.S (A.envAt k g st.data) st2.data) st2.data).regions[0]? =
      some (rspOf m0 - BitVec.ofNat 64 fsz, fsz + 72) := by
    show (c.B.regions _)[0]? = _
    rw [Cut.regions_get, hrsB, rsF_eq]
    simp only [List.cons_append, List.getElem?_cons_zero, Option.map_some, hg 17 (by decide), base17 hA]
  refine ⟨rt_call_eff h.toBalanceEntry hSr hA h0 hrsp1 hk1 hs1.1 hrtp (fun q hq => (hnew q hq).imp_left .inl)
      (fun r b nr hr i hi hc => ?_) (fun r b n hr i hi => RegOk.bytes h hS hreg hs1.1 hs1.2.2.1 hr hi),
    (fun q hq => by rw [hcp] at hq; cases hq),
    hp7 ▸ fresh2_none (by rw [hl7]),
    (fun q hq => by rw [halB] at hq; cases hq), fun q hq => ?_, hdf2,
    fun j hj => (hg _ (by omega)).trans (hargs j hj), σ, L, hs2, hregB, hq'⟩
  · obtain ⟨hsrc, -, -⟩ := blk_byte hs1.2.2.1 (hin _ hc)
    rcases hreg r b nr hr with ⟨rfl, rfl, rfl⟩ | ⟨-, -, he⟩ | ⟨hr0, hE, -⟩
    · obtain ⟨hm0, hn0, -⟩ := frame_entry h.toBalanceEntry hS hi
      exact not_src hm0 hn0 hsrc
    · exact not_src (he i hi).1 (he i hi).2.1 hsrc
    · have h7 : 7 ≤ r := Classical.byContradiction fun hlt => hE (List.mem_append_left _ (by
        simp only [entryB, List.mem_cons, List.not_mem_nil, or_false]
        omega))
      exact (no_new (B := A) (by rw [hrsA, rsF_eq]; rfl) h7 (show (A.regions g)[r]? = _ from hr)).elim
  · rw [hbdB] at hq
    rcases List.mem_append.mp hq with hq | hq
    · exact alignF_ok h hS h0B q hq
    · simp only [List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at hq
      obtain ⟨o, ho, rfl⟩ := hq
      exact alignFact_ok h hS h0B (by rcases ho with rfl | rfl | rfl | rfl <;> decide)
        (by rcases ho with rfl | rfl | rfl | rfl <;> decide)

/-- **An edge to a plain cut** (regions `rsF`, no aliases, bounds `alignL`), from `A` with `BaseE XA A Q`, the leaf
writing none of `XA`: at `B` with `BaseE [] B Q'`, given `Q'` on the state after the leaf. -/
theorem edge_plain (h : BalanceInputs rt S σ0 a m0) (hS : fsz ≤ S) {A B : Cut2} {XA : List Nat}
    {Q Q' : RtState → List (BitVec 64 × Nat) → (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
    {st : MachineState}
    (hA : At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) A (BaseE rt S σ0 m0 a XA A Q) g st (rtRel σ0.own))
    {extA : List (Nat × Nat)} (hrsA : A.rs = rsF ++ extA) (hlabA : A.labels = labsF) (hrs : B.rs = rsF ++ [])
    (halB : B.aliases = []) (hbd : B.bounds = alignL) {lf : Leaf} {σo : Option (List (Nat × Sym))}
    {wo : Option (List Write)} (hok : leafOk A (.edge B 7 σo wo) lf = true) (hlimA : missesR XA lf = true)
    {st' : MachineState} (hl : lf.Holds (A.envAt k g st.data) k st')
    (hQ : ∀ σ L, StateB rt σ0 m0 a σ L st'.data → RegOk σ0 S m0 A (entryB ++ XA) g L → Q σ L g st.data →
      Q' σ L (gOf (sigmaOf A B lf.S) (A.envAt k g st.data)) st'.data) :
    At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) B (BaseE rt S σ0 m0 a [] B Q')
      (gOf (sigmaOf A B lf.S) (A.envAt k g st.data)) st' (rtRel σ0.own) := by
  have hl7 : B.rs.length = 7 := by rw [hrs, rsF_eq]; rfl
  have hlo : ∀ j < 31, gOf (sigmaOf A B lf.S) (A.envAt k g st.data) j = g j :=
    fun j hj => gOf_low (leafOk_edge_low hok).2 _ hj
  refine edge_stepE (XB := []) h hS hA hrsA hlabA hrs (by rw [hrs, rsF_eq]; decide) (by rw [hl7]; rfl) hbd hok
    hlimA hl fun σ L hs' hreg hq => ⟨fun r b n h7 hb => (no_new hl7 h7 hb).elim, fun r hr => absurd hr List.not_mem_nil,
      fun r _ _ _ _ _ h7 _ _ hb _ _ => (no_new hl7 h7 hb).elim, fun q hq => (by rw [halB] at hq; cases hq),
      fun q hq => ?_, hQ σ L hs' hreg hq⟩
  have h0B : (B.envAt k (gOf (sigmaOf A B lf.S) (A.envAt k g st.data)) st'.data).regions[0]? =
      some (rspOf m0 - BitVec.ofNat 64 fsz, fsz + 72) := by
    show (B.regions _)[0]? = _
    rw [Cut.regions_get, hrs, rsF_eq]
    simp only [List.cons_append, List.getElem?_cons_zero, Option.map_some, hlo 17 (by decide), base17 hA]
  simp only [List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at hq
  obtain ⟨o, ho, rfl⟩ := hq
  exact alignFact_ok h hS h0B (by rcases ho with rfl | rfl | rfl | rfl <;> decide)
    (by rcases ho with rfl | rfl | rfl | rfl <;> decide)

/-- `keepA`'s ghosts after an edge whose leaf `hasG` checks them kept. -/
theorem gOf_keep {A B : Cut2} {vs : List (Nat × Sym)} {lf : Leaf} (hg : hasG A B [] vs lf = true)
    (hvs : ∀ j ∈ keepA, (j, Sym.var j) ∈ vs) (env : Env) : ∀ j ∈ keepA, gOf (sigmaOf A B lf.S) env j = env.vars j :=
  fun j hj => gOf_key hg env (hvs j hj)

/-- `keepA`'s ghosts after a call (no results) whose leaf `hasG` checks them kept. -/
theorem gC_keep {A B : Cut2} {vs : List (Nat × Sym)} {lf : Leaf} (hg : hasG A B [] vs lf = true)
    (hvs : ∀ j ∈ keepA, (j, Sym.var j) ∈ vs) (env : Env) (d : MachineData) :
    ∀ j ∈ keepA, gC (sigmaOf A B lf.S []) [] [] env d j = env.vars j :=
  fun j hj => gC_hasG hg rfl env d (hvs j hj)

omit [Host] in
theorem keepV_mem : ∀ j ∈ keepA, (j, Sym.var j) ∈ keepV := fun _ hj => List.mem_map_of_mem hj

/-- **The columns' slice's bytes are inputs** (`16 cols.len()` from stack argument 2): `BalancePre` gives the
columns in every memory that agrees on the inputs, so a byte outside them could be dropped. -/
theorem cols_inputs (h : BalanceInputs rt S σ0 a m0) {i : Nat} (hi : i < 16 * a.cols.length) :
    a.inputs (BitVec.ofNat 64 (stackArg m0 2) + BitVec.ofNat 64 i) := by
  refine Classical.byContradiction fun hn => ?_
  let q := BitVec.ofNat 64 (stackArg m0 2) + BitVec.ofNat 64 i
  have hagree : ∀ p, a.inputs p → (m0.dmem.erase q).get? p = m0.dmem.get? p := fun p hp => by
    rw [Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.getElem?_erase, Std.ExtHashMap.get?_eq_getElem?]
    split
    · rename_i he
      exact absurd (show a.inputs q by rw [show q = p from eq_of_beq he]; exact hp) hn
    · rfl
  obtain ⟨h0, h8, -⟩ := (h.stable _ hagree).2.2.2.2.2.2.1.2.2 (i / 16) (by omega)
  have key : ∀ (o v : Nat), o = i % 16 / 8 →
      UsizeAt (m0.dmem.erase q) (off (BitVec.ofNat 64 (stackArg m0 2)) (16 * (i / 16) + 8 * o)) v → False := by
    intro o v ho hu
    have hb := bytes_of_usizeAt hu (i % 8) (by omega)
    have e : off (BitVec.ofNat 64 (stackArg m0 2)) (16 * (i / 16) + 8 * o) + BitVec.ofNat 64 (i % 8) = q := by
      show BitVec.ofNat 64 (stackArg m0 2) + BitVec.ofNat 64 (16 * (i / 16) + 8 * o) + BitVec.ofNat 64 (i % 8) =
        BitVec.ofNat 64 (stackArg m0 2) + BitVec.ofNat 64 i
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, show 16 * (i / 16) + 8 * o + i % 8 = i by omega]
    rw [e, Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.getElem?_erase_self] at hb
    cases hb
  rcases (by omega : i % 16 / 8 = 0 ∨ i % 16 / 8 = 1) with hc | hc
  · exact key 0 _ hc.symm (by simpa using h0)
  · exact key 1 _ hc.symm (by simpa using h8)

omit [Host] in
/-- A range within a range apart from another is apart from it. -/
theorem apart_sub {b c b' : BitVec 64} {n m n' : Nat} (h : Apart b n c m) (h1 : b.toNat ≤ b'.toNat)
    (h2 : b'.toNat + n' ≤ b.toNat + n) : Apart b' n' c m := by
  unfold Apart at h ⊢
  omega

/-- **After the columns' block** (880): it the newest block of `L` (RBX, ghost 31), of `16 (g 36)` bytes, the
tuples' and the weights' blocks older ones; `g 36` the columns (`g 25`) and `16`; R14 (35) the columns' bytes; R13
(34) `16`; `PA`. -/
def Q880 (a : BalanceArgs) : RtState → List (BitVec 64 × Nat) → (Nat → BitVec 64) → MachineData → Prop :=
  fun _ L g _ =>
  (∃ L', L = (g 31, 16 * (g 36).toNat) :: L' ∧ (g 1075, 256) ∈ L' ∧ ∀ s < 3, (g (1239 + 8 * s), 384) ∈ L') ∧
    (g 36).toNat < 2 ^ 59 ∧
    (g 36).toNat = (g 25).toNat + 16 ∧ (g 35).toNat = 16 * (g 25).toNat ∧ g 34 = BitVec.ofNat 64 16 ∧ PA a L g

/-- **Part A's facts** (888, 889), the weights' blocks among the blocks. -/
def QPA (a : BalanceArgs) : RtState → List (BitVec 64 × Nat) → (Nat → BitVec 64) → MachineData → Prop :=
  fun _ L g _ => PA a L g

/-- **The columns' `memcpy`** (871 to 880). -/
theorem e871 (hcpy : MemcpySpec rt Sr) (h : BalanceInputs rt S σ0 a m0) (hSr : Sr + fsz ≤ S)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) c871 (BaseE rt S σ0 m0 a [] c871 (WQ a (Q871 a))) g st
      (rtRel σ0.own))
    {lf : Leaf} (hok : leafOk c871 (.callTo call871) lf = true)
    (hchk : (nzIn lf.conds (.var 31) && hasG c871 c880 [] w871vs lf && frameOnly lf) = true)
    {st1 : MachineState} (hl : lf.Holds (c871.envAt k g st.data) k st1) (hstop : lf.stop = .call "memcpy" 880) :
    Eventually (step1 Host.exe) (fun st2 => ∃ g', At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) c880
      (BaseE rt S σ0 m0 a [] c880 (WQ a (Q880 a))) g' st2 (rtRel σ0.own)) st1 := by
  simp only [Bool.and_eq_true] at hchk
  obtain ⟨⟨hnz, hg⟩, hfo⟩ := hchk
  have h31 : g 31 ≠ 0 := ne_of_nzIn hl.2.1 hnz
  obtain ⟨hlim, hlow, hex, -⟩ := leafOk_call_low hok
  have hrdi : reg st1.data .rdi = g 31 := hl.1.regs .rdi _ (leafOk_call_arg hok (r := .rdi) (v := .var 31)
      (by simp [call871]))
  have hrsi : reg st1.data .rsi = g 24 := hl.1.regs .rsi _ (leafOk_call_arg hok (r := .rsi) (v := .var 24)
      (by simp [call871]))
  have hrdx : reg st1.data .rdx = BinOp.apply .shl .W64 (g 25) (BitVec.ofNat 64 4) :=
    hl.1.regs .rdx _ (leafOk_call_arg hok (r := .rdx) (v := .bin .shl .W64 (.var 25) (.lit 4)) (by simp [call871]))
  obtain ⟨-, hargs, -⟩ := hA.p
  have hcols := h.inputsAt.2.2.2.2.2.2.1
  have hn3 := h.inputsAt.2.2.2.2.2.2.2.1
  have hnw := hcols.1
  unfold NoWrap at hnw
  have h24 : g 24 = BitVec.ofNat 64 (stackArg m0 2) := args_ofNat h hargs (k := 1) (by decide)
  have hlen : (g 25).toNat = a.cols.length := by
    rw [args_ofNat h hargs (k := 2) (by decide), BitVec.toNat_ofNat, hn3, Nat.mod_eq_of_lt (by omega)]
  refine (memcpy_stepE hcpy h hSr hA rfl rfl (c := call871) rfl rfl rfl rfl rfl hok
    (List.all_eq_true.mpr fun _ _ => rfl) hl hstop fun σ L hs1 hreg hq => ?_).mono fun _ h => ⟨_, h⟩
  obtain ⟨⟨hhead, -, h36l, h36e, h34, hPA⟩, hwv⟩ := hq
  obtain ⟨L', rfl, h1075, hW'⟩ := hhead.resolve_left h31
  have hk1 := leaf_keepB h (by omega) hA hreg hs1.2.2.1 hl.1 (leafOk_call_within hok)
    (limOkE_of hlim (List.all_eq_true.mpr fun _ _ => rfl)) hfo
  have hn : (reg st1.data .rdx).toNat = 16 * a.cols.length := by rw [hrdx, shl4_apply _ (by omega), hlen]
  have hnew := (hs1.2.2.1.2 _ List.mem_cons_self).2.1
  refine ⟨⟨_, List.mem_cons_self, by rw [hrdi], by rw [hrdi, hn]; dsimp only; omega⟩, fun i hi => ?_, ?_, ?_,
    fun st2 hkeep hby => ?_⟩
  · rw [hn] at hi
    rw [hrsi, h24, hs1.2.2.2 _ (cols_inputs h hi)]
    exact (input_byte h (cols_inputs h hi)).1
  · rw [hrsi, h24, hn]
    exact hcols.1
  · rcases Nat.eq_zero_or_pos a.cols.length with h0 | h0
    · unfold Apart
      rw [hn, h0]
      omega
    · rw [hrdi, hrsi, h24, hn]
      exact LayoutTables.apart_of_new (by omega) (fun i hi => (hnew.2.2 i (by omega)).1) (by omega)
        fun i hi => ⟨(input_byte h (cols_inputs h hi)).1, (input_byte h (cols_inputs h hi)).2.1⟩
  · have hv : ∀ j v, (j, v) ∈ w871vs →
        call871.ghosts c871 lf.S (c871.envAt k g st.data) st2.data j = v.eval (c871.envAt k g st.data) :=
      fun j v hj => gC_hasG hg rfl _ _ hj
    have hk : ∀ j ∈ keepA, call871.ghosts c871 lf.S (c871.envAt k g st.data) st2.data j = g j := fun j hj =>
      hv j (.var j) (List.mem_append_right _ (keepV_mem j hj))
    have hlo : ∀ j < 31, call871.ghosts c871 lf.S (c871.envAt k g st.data) st2.data j = g j := fun j hj =>
      gC_low hlow hex _ _ hj
    have h25 : 16 * (g 25).toNat < 2 ^ 64 := by omega
    have hkw : ∀ s < 3, call871.ghosts c871 lf.S (c871.envAt k g st.data) st2.data (1239 + 8 * s) =
        g (1239 + 8 * s) := fun s hs => hk _ (keepA_wv _ (List.mem_flatMap.mpr ⟨s, List.mem_range.mpr hs,
          List.mem_cons_self⟩))
    have hB1 := hs1.2.2.1
    have hp := List.pairwise_cons.mp hB1.1
    have hnw31 := (hB1.2 _ List.mem_cons_self).2.1.2.1
    refine ⟨⟨⟨L', by rw [hv 31 (.var 31) (by simp [w871vs]), hv 36 (.var 36) (by simp [w871vs])]; rfl, by
        rw [hk 1075 (by decide)]; exact h1075, fun s hs => by rw [hkw s hs]; exact hW' s hs⟩,
      by rw [hv 36 (.var 36) (by simp [w871vs])]; exact h36l,
      by rw [hv 36 (.var 36) (by simp [w871vs]), hlo 25 (by decide)]; exact h36e,
      by rw [hv 35 (.bin .shl .W64 (.var 25) (.lit 4)) (by simp [w871vs]), hlo 25 (by decide)]; exact shl4_apply _ h25,
      by rw [hv 34 (.var 34) (by simp [w871vs])]; exact h34, hPA.keep (fun x hx => hx) hk hlo⟩,
      (hwv.keepL hB1 (fun s hs => List.mem_cons_of_mem _ (hW' s hs)) (fun j hj => rfl) hk1).keepW hB1
        (fun s hs => List.mem_cons_of_mem _ (hW' s hs)) (fun j hj => hk _ (keepA_wv _ hj))
        (dst := g 31) (n := 16 * (g 36).toNat) hnw31 (fun s hs => hp.1 _ (hW' s hs))
        fun q hq hnr => hkeep q hq fun hr => hnr (by
          rw [hrdi, hn] at hr
          unfold InRange at hr ⊢
          omega)⟩

/-- **The publics' `memcpy`** (880 to 888), or none (`16 · 0` bytes, an edge). -/
theorem e880 (hcpy : MemcpySpec rt Sr) (h : BalanceInputs rt S σ0 a m0) (hSr : Sr + fsz ≤ S)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) c880 (BaseE rt S σ0 m0 a [] c880 (WQ a (Q880 a))) g st
      (rtRel σ0.own))
    {lf : Leaf} (hok : leafOk c880 (.callTo call880) lf = true) (hchk : hasG c880 c888 [] keepV lf = true)
    (hfo : frameOnly lf = true)
    {st1 : MachineState} (hl : lf.Holds (c880.envAt k g st.data) k st1) (hstop : lf.stop = .call "memcpy" 888) :
    Eventually (step1 Host.exe) (fun st2 => ∃ g', At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) c888
      (BaseE rt S σ0 m0 a [] c888 (WQ a (QPA a))) g' st2 (rtRel σ0.own)) st1 := by
  obtain ⟨hlim, hlow, hex, -⟩ := leafOk_call_low hok
  have hrdi : reg st1.data .rdi = BinOp.apply .add .W64 (g 35) (g 31) :=
    hl.1.regs .rdi _ (leafOk_call_arg hok (r := .rdi) (v := .bin .add .W64 (.var 35) (.var 31)) (by simp [call880]))
  have hrsi : reg st1.data .rsi = g 1075 :=
    hl.1.regs .rsi _ (leafOk_call_arg hok (r := .rsi) (v := .var 1075) (by simp [call880]))
  have hrdx : reg st1.data .rdx = BinOp.apply .shl .W64 (g 34) (BitVec.ofNat 64 4) :=
    hl.1.regs .rdx _ (leafOk_call_arg hok (r := .rdx) (v := .bin .shl .W64 (.var 34) (.lit 4)) (by simp [call880]))
  refine (memcpy_stepE hcpy h hSr hA rfl rfl (c := call880) rfl rfl rfl rfl rfl hok
    (List.all_eq_true.mpr fun _ _ => rfl) hl hstop fun σ L hs1 hreg hq => ?_).mono fun _ h => ⟨_, h⟩
  obtain ⟨⟨⟨L', rfl, h1075, hW'⟩, h36l, h36e, h35, h34, hPA⟩, hwv⟩ := hq
  have hn : (reg st1.data .rdx).toNat = 256 := by rw [hrdx, h34]; rfl
  obtain ⟨-, ⟨-, hnw31, -⟩, -⟩ := hs1.2.2.1.2 _ List.mem_cons_self
  obtain ⟨-, ⟨hm75, hnw75, -⟩, -⟩ := hs1.2.2.1.2 _ (List.mem_cons_of_mem _ h1075)
  unfold NoWrap at hnw31 hnw75
  have hd : (reg st1.data .rdi).toNat = (g 31).toNat + 16 * (g 25).toNat := by
    rw [hrdi, add_eq, BitVec.toNat_add, h35, Nat.mod_eq_of_lt (by dsimp only at hnw31; omega)]
    omega
  have hap := (List.pairwise_cons.mp hs1.2.2.1.1).1 _ h1075
  refine ⟨⟨_, List.mem_cons_self, by rw [hd]; dsimp only; omega, by rw [hd, hn]; dsimp only; omega⟩, ?_, ?_, ?_,
    fun st2 hkeep hby => ?_⟩
  · rw [hrsi, hn]
    exact hm75
  · rw [hrsi, hn]
    exact hnw75
  · rw [hrsi, hn]
    exact apart_sub hap (by rw [hd]; dsimp only; omega) (by rw [hd]; dsimp only; omega)
  · have hk := gC_keep hchk keepV_mem (c880.envAt k g st.data) st2.data
    have hB1 := hs1.2.2.1
    have hk1 := leaf_keepB h (by omega) hA hreg hB1 hl.1 (leafOk_call_within hok)
      (limOkE_of hlim (List.all_eq_true.mpr fun _ _ => rfl)) hfo
    have hW : ∀ s < 3, (g (1239 + 8 * s), 384) ∈ (g 31, 16 * (g 36).toNat) :: L' := fun s hs =>
      List.mem_cons_of_mem _ (hW' s hs)
    refine ⟨hPA.keep (fun x hx => hx) hk fun j hj => gC_low hlow hex _ _ hj,
      (hwv.keepL hB1 hW (fun j hj => rfl) hk1).keepW hB1 hW (fun j hj => hk _ (keepA_wv _ hj))
        (dst := reg st1.data .rdi) (n := 256) (by unfold NoWrap; rw [hd]; dsimp only at hnw31; omega) (fun s hs => ?_)
        fun q hq hnr => hkeep q hq (by rw [hn]; exact hnr)⟩
    exact apart_sub ((List.pairwise_cons.mp hB1.1).1 _ (hW' s hs)) (by rw [hd]; dsimp only; omega)
      (by rw [hd]; dsimp only; omega)

omit [Host] in
/-- The labels `.LCPI332_2`, `.LCPI332_3`: `63` and `1`, read by `c889`'s broadcasts. -/
theorem lcpi2_mem : (".LCPI332_2", wordsLE [63]) ∈ balanceRodata := by simp [balanceRodata]

omit [Host] in
theorem lcpi3_mem : (".LCPI332_3", wordsLE [1]) ∈ balanceRodata := by simp [balanceRodata]

omit [Host] in
theorem words63_len : (wordsLE [63]).length = 8 := by decide

omit [Host] in
theorem words1_len : (wordsLE [1]).length = 8 := by decide

/-- **A table's region apart from the regions below 7** that are not read-only: the frame and the result. -/
theorem table_low (h : BalanceInputs rt S σ0 a m0) (hS : fsz ≤ S) {A B : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g G : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) A P g st (rtRel σ0.own)) {extA ext : List (Nat × Nat)}
    (hrsA : A.rs = rsF ++ extA) (hlabA : A.labels = labsF) (hrs : B.rs = rsF ++ ext) (hlow : ∀ j < 31, G j = g j)
    (hro : ∀ r ∈ [2, 3, 4, 5, 6], r ∈ B.ro) {t : Label × List UInt8} (ht : t ∈ balanceRodata) {n : Nat}
    (hn : 0 < n) (hnl : n ≤ t.2.length) {r2 : Nat} {b2 : BitVec 64} {n2 : Nat} (h27 : r2 < 7)
    (hb2 : (B.regions G)[r2]? = some (b2, n2)) (hro2 : r2 ∉ B.ro) :
    Apart (Kraken.Labels.label! t.1).toBitVec n b2 n2 := by
  obtain ⟨hapF, hapR⟩ := table_apart_start h hS ht (by omega) hnl
  rcases c0_reg h hA hrsA hlabA h27 (b := b2) (n := n2) (by
      rw [Cut.regions_get, hrsA, List.getElem?_append_left (by rw [rsF_eq]; exact h27), ← rsF_regions hlow h27,
        ← List.getElem?_append_left (by rw [rsF_eq]; exact h27), ← hrs, ← Cut.regions_get]; exact hb2)
    with ⟨rfl, rfl, rfl⟩ | ⟨h0, -⟩
  · exact hapF
  · obtain rfl | hr2' : r2 = 1 ∨ 2 ≤ r2 := by omega
    · have hb1 : b2 = reg m0 .rdi ∧ n2 = 120 := by
        rw [Cut.regions_get, hrs, rsF_eq] at hb2
        simp only [List.cons_append, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some,
          Option.some.injEq, Prod.mk.injEq] at hb2
        exact ⟨hb2.1 ▸ (hlow 5 (by decide)).symm ▸ (hA.fixed.regs .rdi).symm ▸ rfl, hb2.2.symm⟩
      obtain ⟨rfl, rfl⟩ := hb1
      exact hapR
    · exact absurd (hro r2 (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)) hro2

/-- **A table's bytes as a region** at a cut after the entry: mapped, not wrapping, not outer memory. -/
theorem table_region (h : BalanceInputs rt S σ0 a m0) {d : MachineData} (hk : KeptRel (rtRel σ0.own) m0.dmem d.dmem)
    {t : Label × List UInt8} (ht : t ∈ balanceRodata) {n : Nat} (hnl : n ≤ t.2.length) :
    Mapped d.dmem (Kraken.Labels.label! t.1).toBitVec n ∧ NoWrap (Kraken.Labels.label! t.1).toBitVec n ∧
      ∀ i < n, ¬Quiet σ0 S a m0 ((Kraken.Labels.label! t.1).toBitVec + BitVec.ofNat 64 i) := by
  have hy := table_mem ht
  obtain ⟨⟨hnw, -⟩, -, -⟩ := (h.regionsRo).entry (List.mem_append_right _ hy)
  refine ⟨fun i hi => hk.getRt (table_byte h ht (by omega)).2.1 (table_byte h ht (by omega)).1, ?_,
    fun i hi => (table_byte h ht (by omega)).2.2.2.2⟩
  unfold NoWrap at hnw ⊢
  dsimp only at hnw
  omega

/-- **To the sides' loop's constants** (888 to 889): regions 7 and 8 the tables `.LCPI332_2` and `.LCPI332_3`, entry
regions. -/
theorem e888 (h : BalanceInputs rt S σ0 a m0) (hS : fsz ≤ S) {g : Nat → BitVec 64}
    {st : MachineState}
    (hA : At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) c888 (BaseE rt S σ0 m0 a [] c888 (WQ a (QPA a))) g st
      (rtRel σ0.own))
    {lf : Leaf} {σo : Option (List (Nat × Sym))} {wo : Option (List Write)}
    (hok : leafOk c888 (.edge c889 7 σo wo) lf = true)
    (hchk : hasG c888 c889 [] ((1402, .label ".LCPI332_2") :: (1403, .label ".LCPI332_3") :: keepV) lf = true)
    (hfo : frameOnly lf = true) {st' : MachineState} (hl : lf.Holds (c888.envAt k g st.data) k st') :
    At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) c889 (BaseE rt S σ0 m0 a [7, 8] c889 (WQ a (QPA a)))
      (gOf (sigmaOf c888 c889 lf.S) (c888.envAt k g st.data)) st' (rtRel σ0.own) := by
  have hrsA : c888.rs = rsF ++ [] := (List.append_nil _).symm
  have hrs : c889.rs = rsF ++ [(1402, 8), (1403, 8)] := rfl
  have hlow : ∀ j < 31, gOf (sigmaOf c888 c889 lf.S) (c888.envAt k g st.data) j = g j :=
    fun j hj => gOf_low (leafOk_edge_low hok).2 _ hj
  have hk := gOf_keep hchk (fun j hj => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (keepV_mem j hj)))
    (c888.envAt k g st.data)
  have hreg7 : (c889.regions (gOf (sigmaOf c888 c889 lf.S) (c888.envAt k g st.data)))[7]? =
      some ((Kraken.Labels.label! ".LCPI332_2").toBitVec, 8) := by
    rw [Cut.regions_get, hrs, rsF_eq]
    simp only [List.cons_append, List.nil_append, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some,
      gOf_key hchk _ List.mem_cons_self]
    rfl
  have hreg8 : (c889.regions (gOf (sigmaOf c888 c889 lf.S) (c888.envAt k g st.data)))[8]? =
      some ((Kraken.Labels.label! ".LCPI332_3").toBitVec, 8) := by
    rw [Cut.regions_get, hrs, rsF_eq]
    simp only [List.cons_append, List.nil_append, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some,
      gOf_key hchk _ (List.mem_cons_of_mem _ List.mem_cons_self)]
    rfl
  have hlen : ∀ {r b n}, (c889.regions (gOf (sigmaOf c888 c889 lf.S) (c888.envAt k g st.data)))[r]? = some (b, n) →
      r < 9 := fun {r b n} hb => by
    rw [Cut.regions_get] at hb
    exact Classical.byContradiction fun hc => by
      rw [List.getElem?_eq_none (by rw [hrs, rsF_eq]; simp; omega)] at hb
      cases hb
  have hro : ∀ r ∈ [2, 3, 4, 5, 6], r ∈ c889.ro := by decide
  have h0B : (c889.envAt k (gOf (sigmaOf c888 c889 lf.S) (c888.envAt k g st.data)) st'.data).regions[0]? =
      some (rspOf m0 - BitVec.ofNat 64 fsz, fsz + 72) := by
    show (c889.regions _)[0]? = _
    rw [Cut.regions_get, hrs, rsF_eq]
    simp only [List.cons_append, List.getElem?_cons_zero, Option.map_some, hlow 17 (by decide), base17 hA]
  refine edge_stepE (XA := []) (XB := [7, 8]) h hS hA hrsA rfl hrs (by decide) (by decide) rfl hok
    (List.all_eq_true.mpr fun _ _ => rfl) hl fun σ L hs' hreg hq => ⟨fun r b n h7 hb => ?_, fun r hr => ?_,
      fun r r2 b n b2 n2 h7 hne hx hb hb2 hro2 => ?_, fun q hq => ?_, fun q hq => ?_,
      ⟨hq.1.keep (fun x hx => hx) hk hlow, hq.2.keepL hs'.2.2.1 (fun s hs => (hq.1.2 s hs).2.2.1)
        (fun j hj => hk _ (keepA_wv _ hj)) (leaf_keepB h hS hA hreg hs'.2.2.1 hl.1 (leafOk_edge_within hok)
          (limOkE_of (leafOk_edge_low hok).1 (List.all_eq_true.mpr fun _ _ => rfl)) hfo)⟩⟩
  · obtain rfl | rfl : r = 7 ∨ r = 8 := by have := hlen hb; omega
    · rw [hreg7, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      exact .inl ⟨by decide, fun i hi => table_entry h lcpi2_mem (by rw [words63_len]; omega)⟩
    · rw [hreg8, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      exact .inl ⟨by decide, fun i hi => table_entry h lcpi3_mem (by rw [words1_len]; omega)⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · refine ⟨by decide, by decide, fun b n hb => ?_⟩
      rw [hreg7, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      exact table_region h hs'.2.1 lcpi2_mem (by rw [words63_len])
    · refine ⟨by decide, by decide, fun b n hb => ?_⟩
      rw [hreg8, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      exact table_region h hs'.2.1 lcpi3_mem (by rw [words1_len])
  · have hr := hlen hb
    have hr2 := hlen hb2
    have hr78 : r = 7 ∨ r = 8 := by
      rcases hx with hx | ⟨h72, hx⟩
      · simpa using hx
      · exfalso; exact hx (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)
    have hro' : r2 ∉ c889.ro := by
      rcases hro2 with hro2 | hro2
      · exact absurd (show r ∈ c889.ro by rcases hr78 with rfl | rfl <;> decide) hro2
      · exact hro2
    have h27 : r2 < 7 := Classical.byContradiction fun hc =>
      hro' (show r2 ∈ c889.ro by rcases (by omega : r2 = 7 ∨ r2 = 8) with rfl | rfl <;> decide)
    rcases hr78 with rfl | rfl
    · rw [hreg7, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      exact table_low h hS hA hrsA rfl hrs hlow hro lcpi2_mem (by decide) (by rw [words63_len]) h27 hb2 hro'
    · rw [hreg8, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      exact table_low h hS hA hrsA rfl hrs hlow hro lcpi3_mem (by decide) (by rw [words1_len]) h27 hb2 hro'
  · simp only [c889, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · show (Kraken.Labels.label! ".LCPI332_2").toBitVec = _ + BitVec.ofInt 64 0
      rw [Env.base_eq (show (c889.envAt k _ st'.data).regions[7]? = _ from hreg7), BitVec.ofInt_ofNat,
        BitVec.add_zero]
    · show (Kraken.Labels.label! ".LCPI332_3").toBitVec = _ + BitVec.ofInt 64 0
      rw [Env.base_eq (show (c889.envAt k _ st'.data).regions[8]? = _ from hreg8), BitVec.ofInt_ofNat,
        BitVec.add_zero]
  · simp only [List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at hq
    obtain ⟨o, ho, rfl⟩ := hq
    exact alignFact_ok h hS h0B (by rcases ho with rfl | rfl | rfl | rfl <;> decide)
      (by rcases ho with rfl | rfl | rfl | rfl <;> decide)

/-- **The columns' block** (`c871`): a stop (null), or after the columns' `memcpy` at `c880`. -/
theorem step_c871 (hp : Placed code k) (hcpy : MemcpySpec rt Sr) (h : BalanceInputs rt S σ0 a m0)
    (hSr : Sr + fsz ≤ S) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) c871 (BaseE rt S σ0 m0 a [] c871 (WQ a (Q871 a))) g st
      (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st => AtStop st ∨ ∃ g, At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0)
      c880 (BaseE rt S σ0 m0 a [] c880 (WQ a (Q880 a))) g st (rtRel σ0.own)) st := by
  have hw := w871_ok
  have hc := w871_chk
  rw [w871] at hw hc
  simp only [Option.all_some, walkB, List.zip_cons_cons, List.zip_nil_right, List.all_cons, List.all_nil,
    Bool.and_true, List.drop_succ_cons, List.drop_zero] at hw hc
  simp only [Bool.and_eq_true] at hw
  obtain ⟨-, h1, h2⟩ := hw
  have h1' := h1
  simp only [leafOk, Bool.and_eq_true, beq_iff_eq] at h1'
  refine At2.walk hp hA (cuts := cutsC) (jt := jumpTargets) w871 ⟨trivial, rfl, trivial⟩
    ⟨fun st' hl => (stop_leaf hp hA (by rfl) hl.1 h1'.2 (by decide) hl.2.2).mono fun _ h => .inl h,
     fun st1 hl => (e871 hcpy h hSr hA h2 hc hl rfl).mono fun _ h => .inr h, trivial⟩

/-- **After the columns' `memcpy`** (`c880`): after the publics' `memcpy`, at `c888`. -/
theorem step_c880 (hp : Placed code k) (hcpy : MemcpySpec rt Sr) (h : BalanceInputs rt S σ0 a m0)
    (hSr : Sr + fsz ≤ S) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) c880 (BaseE rt S σ0 m0 a [] c880 (WQ a (Q880 a))) g st
      (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st => ∃ g, At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0)
      c888 (BaseE rt S σ0 m0 a [] c888 (WQ a (QPA a))) g st (rtRel σ0.own)) st := by
  have hS : fsz ≤ S := by omega
  have hw := w880_ok
  have hc := w880_chk
  rw [w880] at hw hc
  simp only [Option.all_some, walkB, List.zip_cons_cons, List.zip_nil_right, List.all_cons, List.all_nil,
    Bool.and_true] at hw hc
  simp only [Bool.and_eq_true] at hw hc
  obtain ⟨-, h1, h2⟩ := hw
  refine At2.walk hp hA (cuts := cutsC) (jt := jumpTargets) w880 ⟨trivial, rfl, trivial⟩
    ⟨fun st' hl => .done _ ⟨_, edge_plain h hS hA rfl rfl rfl rfl rfl h1 (List.all_eq_true.mpr fun _ _ => rfl) hl
        fun σ L hs' hreg hq => by
          obtain ⟨⟨⟨L', rfl, -, hW'⟩, -, -, -, -, hPA⟩, hwv⟩ := hq
          have hk := gOf_keep hc.1.1 keepV_mem (c880.envAt k g st.data)
          exact ⟨hPA.keep (fun x hx => hx) hk fun j hj => gOf_low (leafOk_edge_low h1).2 _ hj,
            hwv.keepL hs'.2.2.1 (fun s hs => List.mem_cons_of_mem _ (hW' s hs)) (fun j hj => hk _ (keepA_wv _ hj))
              (leaf_keepB h hS hA hreg hs'.2.2.1 hl.1 (leafOk_edge_within h1)
                (limOkE_of (leafOk_edge_low h1).1 (List.all_eq_true.mpr fun _ _ => rfl)) hc.1.2)⟩⟩,
     fun st1 hl => e880 hcpy h hSr hA h2 hc.2.1 hc.2.2 hl rfl, trivial⟩

/-- **The publics copied** (`c888`): at the sides' loop's constants, `c889`. -/
theorem step_c888 (hp : Placed code k) (h : BalanceInputs rt S σ0 a m0) (hS : fsz ≤ S)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) c888 (BaseE rt S σ0 m0 a [] c888 (WQ a (QPA a))) g st
      (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st => ∃ g, At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0)
      c889 (BaseE rt S σ0 m0 a [7, 8] c889 (WQ a (QPA a))) g st (rtRel σ0.own)) st := by
  have hw := w888_ok
  have hc := w888_chk
  rw [w888] at hw hc
  simp only [Option.all_some, walkB, List.zip_cons_cons, List.zip_nil_right, List.all_cons, List.all_nil,
    Bool.and_true] at hw hc
  simp only [Bool.and_eq_true] at hw hc
  refine At2.walk hp hA (cuts := cutsC) (jt := jumpTargets) w888 ⟨trivial, trivial⟩
    ⟨fun st' hl => .done _ ⟨_, e888 h hS hA hw.2 hc.1 hc.2 hl⟩, trivial⟩

end

end

end ProverAsm.Bus.X64.Balance.Steps

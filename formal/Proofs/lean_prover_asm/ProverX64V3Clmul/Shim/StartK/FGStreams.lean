module

public import ProverX64V3Clmul.Shim.StartK.FGKitG
public import ProverX64V3Clmul.Shim.StartK.FGChecks

/-!
# `start`'s phase G: the streams' loop's head (`streams`)

The `k`th stream record (region `6`): its name's index past the names, `BAD_INPUT` to `errWit`;
else `name5`, the name's `&str` in the names' buffer a born region `7`.

- `srec_load`: the record's two words, the loads from region `6`;
- `GCore.of_dmem`: phase G's facts in a state with the same data memory;
- `fresh2_todo7`: a born region `7` in a block `start` owns, new at a cut;
- `streams_errWit`, `streams_name5`: the two leaves.
-/

namespace ProverX64V3Clmul.Shim.StartK

set_option linter.unusedSectionVars false

open ProverX64V3Clmul.Shim.Start
open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement
open ProverAsm.Model.End ProverAsm.Model.End.Repr ProverAsm.Model.Shim ProverAsm.Model.Execute
open ProverX64V3Clmul.Prove.LeanvmProverPinStart (code)
open LeanVM.Parameters (E)

@[expose] public section

/-- **Phase G's facts in a state with the same data memory**, `SBase` there. -/
theorem GCore.of_dmem [Host] {c : SC} {g : Nat → BitVec 64} {d d' : MachineData}
    {names : List String} {prog : List Op} {byPc : List (Nat × List RHint)}
    {w : List (String × List (List E))} {more : List HeapBlock}
    (hG : GCore c g d names prog byPc w more) (he : d'.dmem = d.dmem)
    (hb : SBase c (nameOpBlocks g ++ hintsBlocks d.dmem c.mapA ++
      wBlocks d.dmem (g 53).toNat (g 54).toNat (g 52).toNat ++ more) d') :
    GCore c g d' names prog byPc w more := by
  obtain ⟨-, hn, ho, hm, hw, hs, hc⟩ := hG
  rw [← he] at hn ho hm hw hs hb
  exact ⟨hb, hn, ho, hm, hw, hs, hc⟩

/-- **A ghost an edge leaves**: not one its substitution names. -/
theorem gOf_off [Host] {σ : List (Nat × Sym)} {env : Env} {g : Nat → BitVec 64}
    (henv : env.vars = g) {j : Nat} (hj : ∀ q ∈ σ, j ≠ q.1) : gOf σ env j = g j := by
  rw [gOf_none (lookup_none hj), henv]

section
variable [Host] {c : SC}

/-- **The `k`th stream record's words**, loaded from region `6` at it. -/
theorem srec_load (h : SHyp c) {A : Cut2} {g : Nat → BitVec 64} {s : MachineState}
    {todo : List HeapBlock} (hb : SBase c todo s.data) {k : Nat} (hk : k < c.A.streams.length)
    (hb6 : (A.envAt c.k g s.data).base 6 = BitVec.ofNat 64 (c.pS + 16 * k)) {t : Nat} (ht : t < 2) :
    (Sym.load 6 (8 * t) 8).eval (A.envAt c.k g s.data) =
      BitVec.ofNat 64 (if t = 0 then (c.A.streams[k]!).1 else (c.A.streams[k]!).2) := by
  obtain ⟨hby, hw, -⟩ := srec_word h hk ht
  simp only [Sym.eval]
  rw [load8, hb6, ← BitVec.ofNat_add, show (A.envAt c.k g s.data).mem0 = s.data.dmem from rfl,
    Shim.wordOf_congr fun i hi ↦ hb.2.2.1 _ (hby i hi).1 (hby i hi).2, hw]

/-- **A born region `7` in a block `start` owns, new at a cut** whose region `6` is read-only too. -/
theorem fresh2_todo7 (h : SHyp c) {A B : Cut2} (hrsA : A.rs.take 6 = baseRs)
    (hlab : A.labels = labsIdx) {H : (Nat → BitVec 64) → BitVec 64 → Prop}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 c.k c.m0 fsz c.Out H A P g st (rtRel c.σ₀.own)) (hrsB : B.rs.take 6 = baseRs) (hlen : B.rs.length = 8)
    (hborn : 7 ∈ B.born) (hro : 6 ∈ B.ro ∧ 7 ∈ B.ro) {g' : Nat → BitVec 64}
    (hg' : ∀ k, k < 20 → g' k = g k) {d : MachineData} {todo : List HeapBlock} (hb : SBase c todo d)
    {b : BitVec 64} {n : Nat} (h7 : (B.regions g')[7]? = some (b, n)) (hn : 0 < n)
    (hnw : NoWrap b n) (hin : ∀ i < n, InTodo todo (b + BitVec.ofNat 64 i)) :
    Fresh2 c.m0 d c.Out B g' 7 := by
  obtain ⟨-, ⟨σ, hnow, ht, -⟩, -⟩ := hb
  have hf : ∀ i < n, c.rc.Fresh (b + BitVec.ofNat 64 i) ∧ (d.dmem.get? (b + BitVec.ofNat 64 i)).isSome :=
    fun i hi ↦ ⟨(inTodo_facts hnow (TodoOk.self ht) (hin i hi)).2.2.1,
      (inTodo_facts hnow (TodoOk.self ht) (hin i hi)).2.2.2⟩
  intro r hr b' n' hb'
  have hr7 : r = 7 := by
    by_contra hne
    rw [Cut.regions_get, List.getElem?_eq_none (by omega)] at hb'
    cases hb'
  subst hr7
  rw [h7] at hb'
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb')
  refine ⟨fun i hi ↦ (hf i hi).2, hnw, fun r2 b2 n2 hne hb2 hro2 ↦ ?_, fun hnb ↦ absurd hborn hnb,
    fun _ i hi ↦ ?_⟩
  · have hr2 : r2 < 8 := by
      by_contra h8
      rw [Cut.regions_get, List.getElem?_eq_none (by omega)] at hb2
      cases hb2
    by_cases h6 : r2 = 6
    · subst h6
      rcases hro2 with h' | h'
      · exact absurd hro.2 h'
      · exact absurd hro.1 h'
    have hr2' : r2 < 6 := by omega
    have hbA : (A.envAt c.k g st.data).regions[r2]? = some (b2, n2) := by
      show (A.regions g)[r2]? = _
      rw [base_region hrsA hr2', ← hb2, base_region hrsB hr2']
      interval_cases r2 <;> simp only [baseRs, List.getElem?_cons_succ, List.getElem?_cons_zero,
        Option.map_some] <;> rw [hg' _ (by decide)]
    have hnw2 := hA.wf.1 r2 b2 n2 hbA
    have hn2 : 0 < n2 := by
      rw [base_region hrsB hr2'] at hb2
      interval_cases r2 <;> simp only [baseRs, List.getElem?_cons_succ, List.getElem?_cons_zero,
        Option.map_some, Option.some.injEq, Prod.mk.injEq] at hb2 <;> omega
    refine apart_of_bytes hnw hnw2 hn hn2 fun i hi hin' ↦ ?_
    obtain ⟨t, ht', he⟩ := ProverX64V3Clmul.Shim.inRange_exists hnw hin'
    exact (held_base h hrsA hlab hA hr2' hbA hi).not_fresh (he ▸ (hf t ht').1)
  · rcases (hf i hi).1 with ho | hu
    · exact .inl (.inl ho)
    · exact .inr (Option.isNone_iff_eq_none.mp hu)

/-- `streams`' region `6`: the record at ghost `84`. -/
theorem streams_base6 {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
    {s : MachineState} (hA : AtS c streams P g s) : (streams.envAt c.k g s.data).base 6 = g 84 := by
  have := hA.m.aliases (.var 84) 6 0 (by decide)
  simp only [Sym.eval, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero] at this
  exact this.symm

/-- The stream record `k` as the list's head from `k`. -/
theorem streams_drop {k : Nat} (hk : k < c.A.streams.length) :
    c.A.streams.drop k = ((c.A.streams[k]!).1, (c.A.streams[k]!).2) :: c.A.streams.drop (k + 1) := by
  rw [List.drop_eq_getElem_cons hk, getElem!_pos c.A.streams k hk]

/-- **The name's index past the names**: `BAD_INPUT`, to `errWit`. -/
theorem streams_errWit (h : SHyp c) {g : Nat → BitVec 64} {s : MachineState}
    (hA : AtS c streams (PStreams c) g s) {s1 : MachineState}
    (hm : Match (streams.envAt c.k g s.data) wStreams.S0 s1.data)
    (hc : ((SBool.cmp .ult .W64 (.load 6 0 8) (.var 32)).not).eval
      (streams.envAt c.k g s.data) = true)
    (hpc : s1.pc = Host.addrOf (c.k + errWit.i)) :
    AtS c errWit (PErrWit c) (gOf σStreams0_errWit (streams.envAt c.k g s.data)) s1 := by
  obtain ⟨o, names, prog, byPc, w, k, ke, kv, hlead, -, hk, h84, -, -, hG⟩ := hA.p
  have henv : (streams.envAt c.k g s.data).vars = g := rfl
  have hld := srec_load h hG.base hk (by rw [streams_base6 hA, h84]) (t := 0) (by decide)
  simp only [Nat.mul_zero, ↓reduceIte] at hld
  have hidx : names.length ≤ (c.A.streams[k]!).1 := by
    have hc' : ¬ BitVec.ult ((Sym.load 6 0 8).eval (streams.envAt c.k g s.data)) (g 32) = true := by
      have := hc
      simp only [SBool.eval, CmpOp.apply, Bool.not_eq_true'] at this
      rw [Bool.not_eq_true]
      exact this
    rw [hld] at hc'
    have hlt : (c.A.streams[k]!).1 < 2 ^ 64 := by
      have := (srec_word h hk (t := 0) (by decide)).2.1
      simp only [↓reduceIte] at this
      rw [← this]; exact LibcWitness.wordOf_lt _ _
    simp only [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt, decide_eq_true_eq] at hc'
    have := hG.names.1
    omega
  have hfail : Leads (start c.hd c.ct) (o ++ []) (fail badInput) := by
    refine hlead.trans fun r ↦ ?_
    rw [streams_drop hk]
    exact Leads.bind_error (streamsAt_name_bad hidx) r
  obtain ⟨hok, hlim, hcv⟩ := ckStreams0_errWit
  refine errWit_of_gfail (edge_step h rfl hA hG.base hm hpc (B := errWit)
    (P' := fun g d ↦ GFail c g d []) (σs := σStreams0_errWit) (p := 6) (lim := []) hok hlim hcv
    (fresh2_none (by decide)) (fun _ hq ↦ (List.not_mem_nil hq).elim)
    (fun _ hq ↦ (List.not_mem_nil hq).elim) fun hb1 hsame ↦ ?_)
  have hdm := dmem_nil hsame
  have hk' : ∀ j, j ≠ 29 → gOf σStreams0_errWit (streams.envAt c.k g s.data) j = g j :=
    fun j hj ↦ gOf_off henv fun q hq ↦ by simp only [σStreams0_errWit, List.mem_singleton] at hq; subst hq; exact hj
  have hG' := GCore.congr (g' := gOf σStreams0_errWit (streams.envAt c.k g s.data))
    (fun j h1 h2 ↦ hk' j (by omega)) (fun j h1 h2 ↦ hk' j (by omega)) (hG.of_dmem hdm hb1)
  exact ⟨o ++ [], badInput, w, ⟨hfail, fun h ↦ absurd h (by decide)⟩, by rw [gOf_some rfl]; rfl, by decide, hG'.base,
    hG'.map.tableOk, hG'.wit⟩


/-- `y << 4` of a value below `2 ^ 60`. -/
theorem shl4_ofNat {x : Nat} (hx : 16 * x < 2 ^ 64) :
    BinOp.apply .shl .W64 (BitVec.ofNat 64 x) (BitVec.ofNat 64 4) = BitVec.ofNat 64 (16 * x) := by
  have hs : shiftCount .W64 (BitVec.ofNat 64 4) = 4 := by decide
  simp only [BinOp.apply, low_W64, ext_W64, hs]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  have hx' : x < 2 ^ 64 := by omega
  rw [Nat.mod_eq_of_lt hx', show x * 2 ^ 4 = 16 * x by ring]

/-- **The name's index in range**: `name5`, the name's `&str` in the names' buffer a born region
`7`. -/
theorem streams_name5 (h : SHyp c) {g : Nat → BitVec 64} {s : MachineState}
    (hA : AtS c streams (PStreams c) g s) {s1 : MachineState}
    (hm : Match (streams.envAt c.k g s.data) wStreams.S1 s1.data)
    (hc : ((SBool.cmp .ult .W64 (.load 6 0 8) (.var 32)).not).eval
      (streams.envAt c.k g s.data) = false)
    (hpc : s1.pc = Host.addrOf (c.k + name5.i)) :
    AtS c name5 (PName5 c) (gOf σStreams1_name5 (streams.envAt c.k g s.data)) s1 := by
  obtain ⟨o, names, prog, byPc, w, k, ke, kv, hlead, hwk, hk, h84, h85, hL, hG⟩ := hA.p
  have henv : (streams.envAt c.k g s.data).vars = g := rfl
  have hk' : ∀ j, j ≠ 86 → j ≠ 88 → (gOf σStreams1_name5 (streams.envAt c.k g s.data)) j = g j := fun j h1 h2 ↦ gOf_off henv fun q hq ↦ by
    simp only [σStreams1_name5, List.mem_cons, List.mem_nil_iff, or_false] at hq
    rcases hq with rfl | rfl
    · exact h1
    · exact h2
  have hld := srec_load h hG.base hk (by rw [streams_base6 hA, h84]) (t := 0) (by decide)
  simp only [Nat.mul_zero, ↓reduceIte] at hld
  have hlt64 : (c.A.streams[k]!).1 < 2 ^ 64 := by
    have := (srec_word h hk (t := 0) (by decide)).2.1
    simp only [↓reduceIte] at this
    rw [← this]; exact LibcWitness.wordOf_lt _ _
  obtain ⟨h32, h30, hle, hcap, -, -⟩ := hG.names
  have hidx : (c.A.streams[k]!).1 < names.length := by
    have hc' : BitVec.ult ((Sym.load 6 0 8).eval (streams.envAt c.k g s.data)) (g 32) = true := by
      have := hc
      simp only [SBool.eval, CmpOp.apply, Bool.not_eq_false'] at this
      exact this
    rw [hld] at hc'
    simp only [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64, decide_eq_true_eq] at hc'
    omega
  have g86 : (gOf σStreams1_name5 (streams.envAt c.k g s.data)) 86 = BitVec.ofNat 64 (c.A.streams[k]!).1 := by rw [gOf_some rfl]; exact hld
  have h16 : 16 * (c.A.streams[k]!).1 < 2 ^ 64 := by omega
  have g88 : (gOf σStreams1_name5 (streams.envAt c.k g s.data)) 88 = g 31 + BitVec.ofNat 64 (16 * (c.A.streams[k]!).1) := by
    rw [gOf_some rfl]
    show BinOp.apply .add .W64 (g 31) (BinOp.apply .shl .W64
      ((Sym.load 6 0 8).eval (streams.envAt c.k g s.data)) (BitVec.ofNat 64 4)) = _
    rw [hld, shl4_ofNat h16]
    simp only [BinOp.apply, low_W64, ext_W64]
  -- The leaf writes nothing: `SBase` after it.
  obtain ⟨hok, hlim, hcv⟩ := ckStreams1_name5
  have hw : writesWithin wStreams.S1 [] = true := by
    have := hok
    simp only [edgeOk2, Bool.and_eq_true] at this
    exact this.1.1.2
  obtain ⟨hb1, -, hsame⟩ := leaf_base h h.got rfl hA hm hw hlim hG.base
  -- The names' buffer, a block `start` owns.
  have hg30 : (g 30).toNat ≠ 0 := by omega
  have hblk : (g 31, 16 * (g 30).toNat) ∈ nameOpBlocks g ++ hintsBlocks s.data.dmem c.mapA ++
      wBlocks s.data.dmem (g 53).toNat (g 54).toNat (g 52).toNat ++ [] := by
    refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ ?_))
    unfold nameOpBlocks vecBlock
    simp [hg30]
  have hb1c := hb1
  obtain ⟨-, ⟨σ, hn, ht, -⟩, -⟩ := hb1c
  have hnwB : NoWrap (g 31) (16 * (g 30).toNat) := (hn.2.1.2.2 _ (ht.2 _ hblk).1).2.1
  have hnwB' := hnwB
  unfold NoWrap at hnwB'
  have hreg7 : (name5.regions (gOf σStreams1_name5 (streams.envAt c.k g s.data)))[7]? = some ((gOf σStreams1_name5 (streams.envAt c.k g s.data)) 88, 16) := rfl
  have hfr : Fresh2 c.m0 s1.data c.Out name5 (gOf σStreams1_name5 (streams.envAt c.k g s.data)) 7 := by
    refine fresh2_todo7 h rfl rfl hA rfl rfl (by decide) (by decide)
      (fun j hj ↦ hk' j (by omega) (by omega)) hb1 hreg7 (by decide) ?_ fun i hi ↦ ?_
    · unfold NoWrap; rw [g88, toNat_add_ofNat _ _ (by omega)]; omega
    · refine ⟨_, hblk, ?_⟩
      rw [g88, ProverAsm.Model.End.Repr.addr_add]
      exact ProverX64V3Clmul.Shim.inRange_of hnwB (by omega)
  refine edge_step h rfl hA hG.base hm hpc (B := name5) (P' := PName5 c) (σs := σStreams1_name5)
    (p := 7) hok hlim hcv hfr (fun q hq ↦ ?_) (fun q hq ↦ by simp [name5, mk] at hq)
    fun hb2 hsame' ↦ ?_
  · simp only [name5, mk, List.mem_cons, List.mem_nil_iff, or_false] at hq
    rcases hq with rfl | rfl
    · show (gOf σStreams1_name5 (streams.envAt c.k g s.data)) 84 = (name5.envAt c.k (gOf σStreams1_name5 (streams.envAt c.k g s.data)) s1.data).base 6 + BitVec.ofInt 64 0
      rw [Env.base_eq (n := 16) rfl, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
    · show BinOp.apply .add .W64 ((gOf σStreams1_name5 (streams.envAt c.k g s.data)) 31) (BinOp.apply .shl .W64 ((gOf σStreams1_name5 (streams.envAt c.k g s.data)) 86) (BitVec.ofNat 64 4)) =
        (name5.envAt c.k (gOf σStreams1_name5 (streams.envAt c.k g s.data)) s1.data).base 7 + BitVec.ofInt 64 0
      rw [Env.base_eq (n := 16) rfl, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero,
        hk' 31 (by decide) (by decide), g86, shl4_ofNat h16, g88]
      simp only [BinOp.apply, low_W64, ext_W64]
  · have hdm := dmem_nil hsame'
    have hG' := GCore.congr (g' := gOf σStreams1_name5 (streams.envAt c.k g s.data)) (fun j h1 h2 ↦ hk' j (by omega) (by omega))
      (fun j h1 h2 ↦ hk' j (by omega) (by omega)) (hG.of_dmem hdm hb2)
    obtain ⟨l1, l2, l3, l4, l5, l6⟩ := hL
    refine ⟨o, names, prog, byPc, w, k, ke, kv, ⟨hwk, hlead⟩, ⟨hk, ?_, ?_⟩, ⟨l1, l2, ?_, ?_, ?_, ?_⟩, ?_,
      hidx, hG'⟩
    · rw [hk' 84 (by decide) (by decide)]; exact h84
    · rw [hk' 85 (by decide) (by decide)]; exact h85
    · rw [hk' 39 (by decide) (by decide)]; exact l3
    · rw [hk' 38 (by decide) (by decide)]; exact l4
    · rw [hk' 41 (by decide) (by decide)]; exact l5
    · rw [hk' 40 (by decide) (by decide)]; exact l6
    · rw [g86, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64]

end

end

end ProverX64V3Clmul.Shim.StartK

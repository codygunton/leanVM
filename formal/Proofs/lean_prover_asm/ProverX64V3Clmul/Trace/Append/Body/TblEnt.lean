module

public import ProverX64V3Clmul.Trace.Append.Body.XDropEnd
public import ProverX64V3Clmul.Trace.Append.Body.MulLoop
public import ProverX64V3Clmul.Trace.Append.Body.SetLoop
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverX64V3Clmul.Trace.Append.Body.MulLoop
public meta import ProverX64V3Clmul.Trace.Append.Body.SetLoop

/-!
# A table's tasks' loop's entry (x86-64)

Before a table's tasks' loop (`.LBB507_105` for the `MUL` table, `.LBB507_213` for the `SET` table, directive 0 of its
segment), `RowSet::append` resets the tasks' `Vec` (`F + 56` to `F + 72`: `0`, `8`, `0`), stores the table's length (the
`RowSet`'s word at `H + 24`, RBX the `RowSet`) at `F + 16` as `end`, and tests the parts' count at `F + 152`: with none, to the
tasks' end (directive `iEnd`), else to part `0`'s head (directive `iOut`), RAX the tasks' pointer `8`, RBP `0`. The two tables'
code is the same but for the `RowSet`'s word (`56(%rbx)`, `88(%rbx)`) and the cuts.

`EntCode t seg` says what the walk from directive 0 does; `mul_entCode` and `set_entCode` prove it of each table's own code by
its own walk (`wEntMul`, `wEntSet`). `tbl_entry` is the one proof of the entry: from the machine `m0` there, with the
runtime's state (`RsRt`), the table's `THyp`, its length word and the frame's words, to part `0`'s head (`TOut`) or the tasks'
end (`TEnd`), against `m0`.
-/

namespace ProverX64V3Clmul.Trace.Append.Body

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime ProverX64V3Clmul.Trace
open ProverAsm.Statement.TranscriptTier ProverAsm.Statement.RawVec ProverX64V3Clmul.Execute.RowSetAppend

@[expose] public section

/-- At a table's entry: region 0 the frame from the return slot, region 1 the table's length in the `RowSet` (RBX the
`RowSet`, `H + 24` below it), read-only. -/
def entS (t : Tbl) : SState :=
  initRo [1] [176, 8] [(.rsp, .ptr 0 8), (.rbx, .ptr 1 (-((t.H + 24 : Nat) : Int)))] [] [] []

/-- The entry's branch: no part. -/
def entC : SBool := .cmp .eq .W64 (.load 0 160 8) (.lit 0)

/-- The entry's state after each leaf: the frame's words at `F + 16` (the table's length), `F + 72`, `F + 64`, `F + 56`
written, nothing else; RSP the frame, R14 kept. -/
abbrev EntPost (S' : SState) : Prop :=
  S'.mem = [⟨0, 24, 8, .load 1 0 8⟩, ⟨0, 80, 8, .lit 0⟩, ⟨0, 72, 8, .lit 8⟩, ⟨0, 64, 8, .lit 0⟩] ∧
    writesIn [0] S' = true ∧ S'.reg .rsp = some (.ptr 0 8) ∧ S'.reg .r14 = some (.reg .r14)

/-- **What a table's entry does**, its code `seg`: with no part, to the tasks' end; else to part `0`'s head, RAX `8`, RBP `0`. -/
structure EntCode (t : Tbl) (seg : List Directive) : Prop where
  w0 : ∃ L0 L1 : Leaf, run seg (jumpTable seg) t.cutsT 0 (entS t) = some [L0, L1] ∧
    (L0.conds = [(entC, true)] ∧ L0.stop = .at t.iEnd ∧ EntPost L0.S) ∧
    L1.conds = [(entC, false)] ∧ L1.stop = .at t.iOut ∧ EntPost L1.S ∧ L1.S.reg .rax = some (.lit 8) ∧
      L1.S.reg .rbp = some (.lit 0)

end

set_option Elab.async false

sym_walk wEntMul := run mulTSeg (jumpTable mulTSeg) Tbl.mul.cutsT 0 (entS .mul)
sym_walk wEntSet := run setSeg (jumpTable setSeg) Tbl.set.cutsT 0 (entS .set)

/-- Each fact of a walk's end by `rfl` or by `decide`. -/
local macro "leaf_facts" : tactic => `(tactic| ((repeat' apply And.intro) <;> first | rfl | decide))

public section

/-- **The `MUL` table's entry** (`.LBB507_105`), by its own walk. -/
theorem mul_entCode : EntCode .mul mulTSeg := ⟨⟨_, _, wEntMul, by leaf_facts⟩⟩

/-- **The `SET` table's entry** (`.LBB507_213`), by its own walk. -/
theorem set_entCode : EntCode .set setSeg := ⟨⟨_, _, wEntSet, by leaf_facts⟩⟩

theorem idx_zero (Q : Parts) : Q.idx 0 0 = 0 := by simp [Parts.idx, Parts.chunksBefore]

theorem rowsBefore_zero (Q : Parts) : Q.rowsBefore 0 0 = 0 := by simp [Parts.rowsBefore]

section
variable [Host] {F : BitVec 64}

/-- An entry's writes are the frame's words at `F + 16`, `F + 56`, `F + 64` and `F + 72`: no other byte of the frame. -/
theorem ent_unw {S : Nat} (hF : FrameFit S F) {env : Env} {S' : SState} {d : MachineData} (hm : Match env S' d)
    (hwf : env.WFRo) (hb0 : env.regions[0]? = some (F - 8#64, 176))
    (hmem : S'.mem = [⟨0, 24, 8, .load 1 0 8⟩, ⟨0, 80, 8, .lit 0⟩, ⟨0, 72, 8, .lit 8⟩, ⟨0, 64, 8, .lit 0⟩])
    {o i : Nat} (ho : o + 8 ≤ 16 ∨ (24 ≤ o ∧ o + 8 ≤ 56) ∨ 80 ≤ o) (ho' : o + 8 ≤ 168) (hi : i < 8) :
    d.dmem.get? (slot F o + BitVec.ofNat 64 i) = env.mem0.get? (slot F o + BitVec.ofNat 64 i) := by
  have hfb := hF.fb
  have hlo := hF.lo
  have e := hF.slot_toNat (o := o) (by omega)
  have hh := hF.hi
  have ea : (slot F o + BitVec.ofNat 64 i).toNat = F.toNat + o + i := by rw [toNat_add_ofNat _ _ (by omega), e]
  refine hm.get?_mem0_ro hwf fun ⟨w, hw, b, sz, hb, h1, h2⟩ ↦ ?_
  rw [hmem] at hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl <;> (rw [hb0] at hb; cases hb; dsimp only at h1 h2; rw [ea, hfb] at h1 h2; omega)

end

section
variable [Host] {rt : Runtime} {S Sw Sd : Nat} {C : CallG} {m : MachineData}

/-- **A table's tasks' loop's entry** (x86-64): at directive 0 of the table's code `seg` (`EntCode`), placed at `k`, the
machine `st` with the runtime's state at `σF` (`RsRt`), the table's `THyp` there (its kept bytes the parts' words, not the
runtime's), its length word (off `low`) and the frame's words that the loop keeps, RSP `F`, RBX the `RowSet`, R14 the parts'
array: the code resets the tasks' `Vec`, stores the table's length as `end` and reaches part `0`'s head (`TOut t`) or, with no
part, the tasks' end (`TEnd t`), against the machine `st.data` and the runtime `σF`. No contract is called. -/
theorem tbl_entry {t : Tbl} {seg : List Directive} {k : Nat} (hp : Placed seg k) (hX : EntCode t seg)
    (h : AppendCallPre rt S Sw Sd C m) {hb : BitVec 64} {σF : RtState} {st : MachineState}
    (hrF : RsRt rt S m C.F (fun _ ↦ False) hb σF st.data.dmem)
    (hy : THyp t.H S st.data C.F (PartsBytes t.H (C.Q t)) (fun _ ↦ False) [] (C.Q t) (C.start t))
    (hkeep : ∀ q, PartsBytes t.H (C.Q t) q → ¬ σF.own q)
    (hlenF : WordAt st.data.dmem (C.sf + BitVec.ofNat 64 (t.H + 24)) 8 (C.start t))
    (hlenL : ∀ i < 8, ¬ low C.F S (C.sf + BitVec.ofNat 64 (t.H + 24) + BitVec.ofNat 64 i))
    (hwTls : WordAt st.data.dmem (slot C.F 8) 8 C.it.toNat) (hwSf : WordAt st.data.dmem (slot C.F 80) 8 C.sf.toNat)
    (hwPp : WordAt st.data.dmem (slot C.F 88) 8 (C.Q t).pp.toNat)
    (hwLast : WordAt st.data.dmem (slot C.F 128) 8 ((C.Q t).ent (C.Q t).P).toNat)
    (hwP : WordAt st.data.dmem (slot C.F 152) 8 (C.Q t).P)
    (hpc : st.pc = Host.addrOf (k + 0)) (hrsp : reg st.data .rsp = C.F) (hdf : st.data.df = false)
    (hrbx : reg st.data .rbx = C.sf) (hr14 : reg st.data .r14 = (C.Q t).pp) (hrp : t.rPart = .r14) :
    Eventually (step1 Host.exe) (fun st' ↦
      TOut t k rt S st.data σF st.data.dmem C.F (PartsBytes t.H (C.Q t)) (fun _ ↦ False) [] (C.Q t) (C.start t) C.it C.sf 0
        st' ∨
      TEnd t k rt S st.data σF st.data.dmem C.F (PartsBytes t.H (C.Q t)) (fun _ ↦ False) [] (C.Q t) (C.start t) C.it C.sf
        st') st := by
  have hF : FrameFit S C.F := h.frameFit
  have hA := append_call_pre h
  have hlenNw : NoWrap (C.sf + BitVec.ofNat 64 (t.H + 24)) 8 := hA.lenNw t
  have hst := h.rowsLt t
  have hP64 := h.P64
  obtain ⟨L0, L1, hw, ⟨c0, s0, p0⟩, c1, s1, p1, ax1, bp1⟩ := hX.w0
  let env : Env :=
    { Env.ofMachine st.data [(C.F - 8#64, 176), (C.sf + BitVec.ofNat 64 (t.H + 24), 8)] with roRegions := [1] }
  have hap : Apart (C.F - 8#64) 176 (C.sf + BitVec.ofNat 64 (t.H + 24)) 8 :=
    apart_of_not_inRange (by decide) (by decide) fun i hi hin ↦ hlenL i hi (low_of_frame hF hin)
  have hwf : env.WFRo := by
    refine Env.wf_of_ro (env := env) ⟨⟨fun i hi ↦ (hrF.lowOk _ (frame_low hF hi)).1, hF.noWrap⟩,
      ⟨hlenF.1, hlenNw⟩, trivial⟩ ?_
    intro r r' b b' n n' hr hne h1 h2
    have hr2 : r < 2 := (List.getElem?_eq_some_iff.mp h1).1
    have hr2' : r' < 2 := (List.getElem?_eq_some_iff.mp h2).1
    have hr0 : r = 0 := by
      simp only [env, List.mem_cons, List.not_mem_nil, or_false] at hr
      omega
    subst hr0
    cases h1
    obtain rfl : r' = 1 := by omega
    cases h2
    exact hap
  have hm0 : Match env (entS t) st.data := by
    refine match_ofMachine_ro ⟨rfl, rfl, trivial⟩ ⟨?_, ?_, trivial⟩ trivial trivial trivial
    · show reg st.data .rsp = C.F - 8#64 + BitVec.ofInt 64 8
      rw [hrsp, fb_add8]
    · show reg st.data .rbx = C.sf + BitVec.ofNat 64 (t.H + 24) + BitVec.ofInt 64 (-((t.H + 24 : Nat) : Int))
      rw [hrbx, sf_of_hb0 rfl]
  have hlen : env.load 1 0 8 = BitVec.ofNat 64 (C.start t) := eval_load (by rw [add_ofNat_zero]; exact hlenF)
  have h152 : env.load 0 160 8 = BitVec.ofNat 64 C.P := frame_load (env := env) rfl rfl hwP
  have hcond : entC.eval env = decide (C.P = 0) := by
    show CmpOp.apply .eq .W64 (env.load 0 160 8) (BitVec.ofNat 64 0) = _
    rw [h152, eq_zero_apply]
    simp only [decide_eq_decide]
    exact ofNat_eq_zero_iff' hP64
  -- After either leaf: the frame's words, the loop's state against `st.data`.
  have post : ∀ {S' : SState} {d : MachineData}, Match env S' d → EntPost S' →
      LoopRt rt S st.data σF st.data.dmem C.F (PartsBytes t.H (C.Q t)) (fun _ ↦ False) [] σF ⟨0#64, 8#64⟩ d.dmem ∧
        TFrame t (C.Q t) C.F C.it C.sf ⟨0#64, 8#64⟩ ((C.Q t).idx 0 0) (C.start t + (C.Q t).rowsBefore 0 0) d := by
    rintro S' d hm' ⟨hmem, hwi, hsp, -⟩
    have hk' : Kept st.data.dmem d.dmem := hm'.kept_ro hwf
    have hsame : SameOutside st.data.dmem d.dmem (InRange (C.F - 8#64) 176) := fun q hq ↦
      get?_of_unwritten hm' hwf (rs := [0]) hwi fun r hr b sz hb hin ↦ by
        simp only [List.mem_singleton] at hr
        subst hr
        cases hb
        exact hq hin
    have unw : ∀ {o v : Nat}, o + 8 ≤ 16 ∨ (24 ≤ o ∧ o + 8 ≤ 56) ∨ 80 ≤ o → o + 8 ≤ 168 →
        WordAt st.data.dmem (slot C.F o) 8 v → WordAt d.dmem (slot C.F o) 8 v := fun {o v} ho ho' hw' ↦
      hw'.of_agree fun i hi ↦ ent_unw hF hm' hwf rfl hmem ho ho' hi
    have w16 : WordAt d.dmem (slot C.F 16) 8 (C.start t) := by
      have := wordAt_of_bytesAt (hm'.bytesAt_write (r := 0) rfl (o := 24) (n := 8) (by omega)
        (wroteAt_get (v := .load 1 0 8) (by rw [hmem]; rfl)))
      rw [(slot_eq C.F 16 : C.F - 8#64 + BitVec.ofNat 64 24 = slot C.F 16),
        show (Sym.load 1 0 8).eval env = BitVec.ofNat 64 (C.start t) from hlen, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega)] at this
      exact this
    have w56 : WordAt d.dmem (slot C.F 56) 8 0 := by
      have := wordAt_of_bytesAt (hm'.bytesAt_write (r := 0) rfl (o := 64) (n := 8) (by omega)
        (wroteAt_get (v := .lit 0) (by rw [hmem]; rfl)))
      rw [(slot_eq C.F 56 : C.F - 8#64 + BitVec.ofNat 64 64 = slot C.F 56)] at this
      exact this
    have w64 : WordAt d.dmem (slot C.F 64) 8 8 := by
      have := wordAt_of_bytesAt (hm'.bytesAt_write (r := 0) rfl (o := 72) (n := 8) (by omega)
        (wroteAt_get (v := .lit 8) (by rw [hmem]; rfl)))
      rw [(slot_eq C.F 64 : C.F - 8#64 + BitVec.ofNat 64 72 = slot C.F 64)] at this
      exact this
    have w72 : WordAt d.dmem (slot C.F 72) 8 0 := by
      have := wordAt_of_bytesAt (hm'.bytesAt_write (r := 0) rfl (o := 80) (n := 8) (by omega)
        (wroteAt_get (v := .lit 0) (by rw [hmem]; rfl)))
      rw [(slot_eq C.F 72 : C.F - 8#64 + BitVec.ofNat 64 80 = slot C.F 72)] at this
      exact this
    refine ⟨
      { rt := RtAt.of_same hrF.rt hk' hsame (fun q hq ↦ (hrF.lowOk q (low_of_frame hF hq)).2.1)
          fun l hl i hi hq ↦ h.got l hl i hi (inRange_le (low_of_frame hF hq) (by omega))
        live := fun b hb ↦ by simp [VecHdr.block] at hb
        cap := by simp
        lowOk := fun q hq ↦ ⟨hk' q (hrF.lowOk q hq).1, (hrF.lowOk q hq).2.1, fun ⟨b, hb, _⟩ ↦ by simp [VecHdr.block] at hb⟩
        keep := fun q hq ↦ ⟨hsame q fun hin ↦ hy.keepLow q hq (low_of_frame hF hin), hkeep q hq,
          fun ⟨b, hb, _⟩ ↦ by simp [VecHdr.block] at hb⟩
        kept := fun q _ hm ↦ hk' q hm
        lowLive := fun q hq ↦ (hrF.lowOk q hq).2.2
        zLive := fun _ h ↦ h.elim
        bLive := fun _ h ↦ absurd h List.not_mem_nil
        laL := hrF.rt.2.1
        liveL := fun _ h ↦ h
        ownL := fun _ h ↦ .inl h
        growL := fun b hb hn ↦ absurd hb hn
        freshT := fun q ⟨b, hb, _⟩ ↦ by simp [VecHdr.block] at hb
        threads := ⟨rfl, rfl⟩
        same := fun q hq ↦ hsame q fun hin ↦ hq (.inl (low_of_frame hF hin)) },
      { rsp := (hm'.regs .rsp _ hsp).trans (fb_add8 C.F)
        df := hm'.df.trans hdf
        cap := w56
        ptr := w64
        wn := by rw [idx_zero]; exact w72
        wend := by rw [rowsBefore_zero, Nat.add_zero]; exact w16
        last := unw (by omega) (by omega) hwLast
        wtls := unw (by omega) (by omega) hwTls
        wsf := unw (by omega) (by omega) hwSf
        le := Nat.le_refl _
        wpp := fun _ ↦ unw (by omega) (by omega) hwPp
        wP := unw (by omega) (by omega) hwP }⟩
  refine walk_then hp hw hwf ⟨retOk_at s0, retOk_at s1, trivial⟩ hpc hm0 ⟨?_, ?_, trivial⟩
  · -- No part: the tasks' end.
    rintro ⟨d, pc⟩ ⟨hm', hcs, hpc'⟩
    rw [c0] at hcs
    rw [s0] at hpc'
    obtain ⟨hc1, -⟩ := hcs
    simp only [Stop.Ok] at hpc'
    rw [hcond] at hc1
    have hP0 : (C.Q t).P = 0 := of_decide_eq_true hc1
    obtain ⟨hl, tf⟩ := post hm' p0
    refine .done _ (.inr ⟨hpc', σF, ⟨0#64, 8#64⟩, hl, ?_, ?_⟩)
    · rw [hP0]; exact tf
    · rw [hP0]; exact DoneAt.zero
  · -- Part `0`'s head.
    rintro ⟨d, pc⟩ ⟨hm', hcs, hpc'⟩
    rw [c1] at hcs
    rw [s1] at hpc'
    obtain ⟨hc1, -⟩ := hcs
    simp only [Stop.Ok] at hpc'
    rw [hcond] at hc1
    have hP0 : ¬ (C.Q t).P = 0 := of_decide_eq_false hc1
    obtain ⟨hl, tf⟩ := post hm' p1
    exact .done _ (.inl ⟨hpc', Nat.pos_of_ne_zero hP0, σF, ⟨0#64, 8#64⟩, hl, tf,
      hm'.regs .rax _ ax1, (hm'.regs .rbp _ bp1).trans (by rw [idx_zero]; rfl),
      by rw [hrp]; exact (hm'.regs .r14 _ p1.2.2.2).trans (hr14.trans (by unfold Parts.ent; rw [Nat.mul_zero, add_ofNat_zero])),
      DoneAt.zero⟩)

end

end

end ProverX64V3Clmul.Trace.Append.Body

#guard_axioms ProverX64V3Clmul.Trace.Append.Body.mul_entCode
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.set_entCode
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.ent_unw
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.tbl_entry

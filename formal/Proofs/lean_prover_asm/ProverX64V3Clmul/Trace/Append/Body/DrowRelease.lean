module

public import ProverX64V3Clmul.Trace.Append.Body.DrowWait
public import ProverAsm.Heavy
public import Elf.X64.Sym.Cfg.Acc

/-!
# From a `.drow` table's wait to the dispatch lock's release (x86-64)

From the wait's `out` (`drow_quiet`'s `out`), with R13 the `Pool` `p`, RSP the frame `F`, RBP `0` and the guard's word at `F
+ 24` the dispatch lock's address `p + 536` (`DOut`): the result mutex taken, `GLOBAL_PANIC_COUNT` tested, the mutex's poison
byte, the payload taken and `p + 552 := 0`, the mutex released, the dispatch lock released through the guard, and no payload:
the dispatch's end (`D.lEnd`). With the tested bytes known (`XVals`) every side exit's test fails (`drow_relSel`); the side
exits (the mutex contended or poisoned, a panicking thread, a waiter, a payload) are not claimed. The walk is
`DrowPool.Ok.wRel`.
-/

namespace ProverX64V3Clmul.Trace.Append.Body

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime
open ProverX64V3Clmul.Execute.RowSetAppend

@[expose] public section

section
variable [Host] {D : DrowTab} {P : DrowPool D}

/-- **At the wait's `out`** (`XOut` for a `.drow` table). -/
structure DOut {D : DrowTab} (P : DrowPool D) (k : Nat) (p F : BitVec 64) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + P.oRel)
  rsp : reg st.data .rsp = F
  r13 : reg st.data .r13 = p
  rbp : reg st.data .rbp = 0
  df : st.data.df = false
  frameM : Mapped st.data.dmem (slot F 24) 8
  frameNw : NoWrap (slot F 24) 8
  gpcM : Mapped st.data.dmem (addrOf globalPanicCountLabel) 8
  gpcNw : NoWrap (addrOf globalPanicCountLabel) 8
  poolM : Mapped st.data.dmem (p + BitVec.ofNat 64 536) 32
  poolNw : NoWrap (p + BitVec.ofNat 64 536) 32
  apF : Apart (p + BitVec.ofNat 64 536) 32 (slot F 24) 8
  apG : Apart (p + BitVec.ofNat 64 536) 32 (addrOf globalPanicCountLabel) 8
  guard : WordAt st.data.dmem (slot F 24) 8 (p + BitVec.ofNat 64 536).toNat

end

end

public section

section
variable [Host] {D : DrowTab} {P : DrowPool D} {k : Nat} {p F : BitVec 64}

/-- **A table's release with the bytes it tests known** (`XVals`, `xrel_sel` for the table): the dispatch lock `1`, the
result mutex and its poison byte `0`, no payload, `GLOBAL_PANIC_COUNT` `0`. Every side exit's test fails, so the release ends
at the dispatch's end (`D.lEnd`) with its writes. -/
theorem drow_relSel (hX : P.Ok) (hp : Placed code k) {st : MachineState} (h : DOut P k p F st) (hv : XVals p st.data.dmem) :
    Eventually (step1 Host.exe) (fun st' ↦
      st'.pc = Kraken.label! D.lEnd ∧ XRelW p F st.data.dmem st'.data) st := by
  have hs := hX.inRel.placed hp
  let env : Env := { Env.ofMachine st.data [(slot F 24, 8), (addrOf globalPanicCountLabel, 8), (p + BitVec.ofNat 64 536, 32)] with
    roRegions := [0, 1] }
  have hwf : env.WFRo := by
    refine Env.wf_of_ro (env := env) ⟨⟨h.frameM, h.frameNw⟩, ⟨h.gpcM, h.gpcNw⟩, ⟨h.poolM, h.poolNw⟩, trivial⟩ ?_
    intro r r' b b' n n' hr hne h1 h2
    have hr3 : r < 3 := (List.getElem?_eq_some_iff.mp h1).1
    have hr3' : r' < 3 := (List.getElem?_eq_some_iff.mp h2).1
    have hr2 : r = 2 := by
      rcases (show r = 0 ∨ r = 1 ∨ r = 2 by omega) with h0 | h0 | h0
      · subst h0; exact absurd List.mem_cons_self hr
      · subst h0; exact absurd (List.mem_cons_of_mem _ List.mem_cons_self) hr
      · exact h0
    subst hr2
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h1).symm
    rcases (show r' = 0 ∨ r' = 1 by omega) with rfl | rfl <;> obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h2).symm
    · exact h.apF
    · exact h.apG
  have hb2 : env.regions[2]? = some (p + BitVec.ofNat 64 536, 32) := rfl
  have e24 : slot F 24 + BitVec.ofInt 64 (-24) = F := by
    unfold slot
    rw [BitVec.add_assoc, show BitVec.ofNat 64 24 + BitVec.ofInt 64 (-24) = 0#64 by decide, BitVec.add_zero]
  have e536 : p + BitVec.ofNat 64 536 + BitVec.ofInt 64 (-536) = p := by
    rw [BitVec.add_assoc, show BitVec.ofNat 64 536 + BitVec.ofInt 64 (-536) = 0#64 by decide, BitVec.add_zero]
  have hm0 : Match env xrelS st.data := by
    refine match_ofMachine_ro ⟨rfl, rfl, rfl, trivial⟩ ⟨?_, ?_, ?_, trivial⟩ ⟨rfl, trivial⟩ trivial ⟨?_, trivial⟩
    · show reg st.data .rsp = slot F 24 + BitVec.ofInt 64 (-24)
      rw [h.rsp, e24]
    · show reg st.data .r13 = p + BitVec.ofNat 64 536 + BitVec.ofInt 64 (-536)
      rw [h.r13, e536]
    · exact h.rbp
    · have hg : WordAt env.mem0 (env.base 0 + BitVec.ofNat 64 0) 8 (p + BitVec.ofNat 64 536).toNat := by
        show WordAt st.data.dmem (slot F 24 + BitVec.ofNat 64 0) 8 _
        rw [add_ofNat_zero]
        exact h.guard
      show env.load 0 0 8 = p + BitVec.ofNat 64 536 + BitVec.ofInt 64 0
      rw [eval_load hg, BitVec.ofNat_toNat, BitVec.setWidth_eq, add_ofInt_zero]
  -- The release's writes, from a leaf's facts.
  have post : ∀ {S' : SState} {d : MachineData}, Match env S' d → writesIn [2] S' = true →
      keepsOff 2 32 [(0, 4), (8, 12), (16, 24)] S'.mem = true →
      wroteAt 2 0 4 (.lit 0) S'.mem = true → wroteAt 2 8 4 (.lit 0) S'.mem = true →
      wroteAt 2 16 8 (.lit 0) S'.mem = true →
      S'.reg .rsp = some (.ptr 0 (-24)) → S'.reg .r13 = some (.ptr 2 (-536)) → XRelW p F st.data.dmem d := by
    intro S' d hm hwi hko w536 w544 w552 hsp h13
    have wr : ∀ {o n : Nat}, o + n ≤ 32 → n ≤ 8 → wroteAt 2 o n (.lit 0) S'.mem = true →
        WordAt d.dmem (p + BitVec.ofNat 64 536 + BitVec.ofNat 64 o) n 0 := fun {o n} ho hn hw ↦ by
      have := wordAt_of_bytesAt_n' (hm.bytesAt_write hb2 ho (wroteAt_get hw)) (by
        show (BitVec.ofNat 64 0).toNat < 256 ^ n
        simp only [BitVec.toNat_ofNat, Nat.zero_mod]
        exact Nat.pow_pos (by decide))
      exact this
    have w0 := wr (by omega) (by omega) w536
    have w8 := wr (by omega) (by omega) w544
    have w16 := wr (by omega) (by omega) w552
    rw [add_ofNat_zero] at w0
    rw [add_ofNat_add_ofNat] at w8 w16
    refine ⟨hm.kept_ro hwf, fun q hq ↦ ?_, w0, w8, w16, (hm.regs .rsp _ hsp).trans e24, (hm.regs .r13 _ h13).trans e536,
      hm.df.trans h.df⟩
    simp only [not_or] at hq
    obtain ⟨q1, q2, q3⟩ := hq
    have hnw := h.poolNw
    by_cases hin : InRange (p + BitVec.ofNat 64 536) 32 q
    · have e := hm.mem 2 _ 32 hb2 _ hin
      unfold memByte at e
      have hi : (q - (p + BitVec.ofNat 64 536)).toNat < 32 := hin
      have hn : findWrite 2 (q - (p + BitVec.ofNat 64 536)).toNat S'.mem = none := keepsOff_none hko hi fun ab hab hab' ↦ by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hab
        unfold NoWrap at hnw
        rcases hab with rfl | rfl | rfl
        · exact q1 (by unfold InRange at hin ⊢; bv_omega)
        · exact q2 (by unfold InRange at hin ⊢; bv_omega)
        · exact q3 (by unfold InRange at hin ⊢; bv_omega)
      rw [hn, addr_of_sub'] at e
      exact e
    · exact get?_of_unwritten hm hwf (rs := [2]) hwi fun r hr b sz hb hin' ↦ by
        rw [List.mem_singleton] at hr
        subst hr
        rw [hb2] at hb
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb)
        exact hin hin'
  -- The tested bytes' values in the walk's environment.
  have hb1 : env.base 1 = addrOf globalPanicCountLabel := rfl
  have hb2' : env.base 2 = p + BitVec.ofNat 64 536 := rfl
  have hG : env.load 1 0 8 = BitVec.ofNat 64 0 :=
    eval_load (by rw [hb1, add_ofNat_zero]; exact hv.gpc)
  have hL : env.load 2 0 4 = BitVec.ofNat 64 1 :=
    eval_load (by rw [hb2', add_ofNat_zero]; exact hv.lock)
  have hMu : env.load 2 8 4 = BitVec.ofNat 64 0 := eval_load (by
    have := WordAt.zero_sub hv.mutex (o := 0) (m := 4) (by omega)
    rw [add_ofNat_zero] at this
    rw [hb2', add_ofNat_add_ofNat]
    exact this)
  have hP : env.load 2 12 1 = BitVec.ofNat 64 0 := eval_load (by
    have := WordAt.zero_sub hv.mutex (o := 4) (m := 1) (by omega)
    rw [add_ofNat_add_ofNat] at this
    rw [hb2', add_ofNat_add_ofNat]
    exact this)
  have hY : env.load 2 16 8 = BitVec.ofNat 64 0 := eval_load (by
    rw [hb2', add_ofNat_add_ofNat]
    exact hv.payload)
  have hpc0 : st.pc = Host.addrOf (k + P.oRel + 0) := h.pc.trans (by rw [Nat.add_zero])
  have w1 := hX.wRel
  rw [wMRel] at w1
  simp only [Option.map_some, List.map_cons, List.map_nil, Leaf.relabel, stopRelabel, hX.fEnd] at w1
  refine walk_then hs w1 hwf ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩ hpc0 hm0
    ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, trivial⟩
  · rintro ⟨d, pc⟩ ⟨-, ⟨hc1, -⟩, -⟩
    simp only [SBool.eval, Sym.eval, hG] at hc1
    exact absurd hc1 (by decide)
  · rintro ⟨d, pc⟩ ⟨-, ⟨hc1, -⟩, -⟩
    simp only [SBool.eval, Sym.eval, hP] at hc1
    exact absurd hc1 (by decide)
  · rintro ⟨d, pc⟩ ⟨-, ⟨hc1, -⟩, -⟩
    simp only [SBool.eval, Sym.eval, hG] at hc1
    exact absurd hc1 (by decide)
  · rintro ⟨d, pc⟩ ⟨-, ⟨hc1, -⟩, -⟩
    simp only [SBool.eval, Sym.eval, hG] at hc1
    exact absurd hc1 (by decide)
  · rintro ⟨d, pc⟩ ⟨-, ⟨hc1, -⟩, -⟩
    simp only [SBool.eval, Sym.eval, hL] at hc1
    exact absurd hc1 (by decide)
  · rintro ⟨d, pc⟩ ⟨hm', -, hpc'⟩
    obtain ⟨l1, l2, l3, l4, l5, l6, l7⟩ := mrel_leaf
    exact .done _ ⟨hpc', post hm' l1 l2 l3 l4 l5 l6 l7⟩
  · rintro ⟨d, pc⟩ ⟨-, ⟨hc1, -⟩, -⟩
    simp only [SBool.eval, Sym.eval, hY] at hc1
    exact absurd hc1 (by decide)
  · rintro ⟨d, pc⟩ ⟨-, ⟨hc1, -⟩, -⟩
    simp only [SBool.eval, Sym.eval, hMu] at hc1
    exact absurd hc1 (by decide)

end

end

end ProverX64V3Clmul.Trace.Append.Body

#guard_axioms ProverX64V3Clmul.Trace.Append.Body.drow_relSel

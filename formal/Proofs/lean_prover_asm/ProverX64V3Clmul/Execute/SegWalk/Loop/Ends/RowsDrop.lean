module

public import Bridge.ProverX64V3Clmul.Code.Execute.TraceRowSetRowSet
public meta import Bridge.ProverX64V3Clmul.Code.Execute.TraceRowSetRowSet
public import ProverX64V3Clmul.Execute.Ends.DropE
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd

/-!
# `drop_glue::<RowSet>` on a `RowSet` of no rows, under a run (x86-64)

`walk::<Segment>`'s write-back drops the `Run`'s placeholder `RowSet`, whose six tables have capacity and length `0`. The drop then frees nothing: one path, which
writes its own pushes only. `RowsDropE E S`: its contract with `S` bytes of stack under the run `E`; `rowsDrop_spec` proves it from the code.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Loop

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Hints (inRange_off0)

@[expose] public section

/-- `drop_glue::<RowSet>`'s entry. -/
abbrev rowsDropLabel : Label := TraceRowSetRowSet.entryLabel

/-- **The drop of an empty `RowSet`**: the `RowSet` at RDI, each table's capacity and length `0`, the run's to read and off the call's stack; the call writes its
stack only. -/
def RowsDropE [Host] (E : RunCfg) (S : Nat) : Prop :=
  E.Fn S (Kraken.label! rowsDropLabel)
    (fun m ↦ StackOk m S ∧ m.df = false ∧ NoWrap (reg m .rdi) 184 ∧ Mapped m.dmem (reg m .rdi) 184 ∧
      (∀ j < 6, WordAt m.dmem (reg m .rdi + BitVec.ofNat 64 (32 * j)) 8 0 ∧ WordAt m.dmem (reg m .rdi + BitVec.ofNat 64 (32 * j + 16)) 8 0) ∧
      ∀ q, InRange (reg m .rdi) 184 q → E.Rd m.dmem q ∧ ¬ scratchRet m S q)
    (fun m m' ↦ (∀ r, calleeSaved r = true → m'.regs.get64 r = m.regs.get64 r) ∧ Kept m.dmem m'.dmem ∧
      SameOutside m.dmem m'.dmem (scratch m S) ∧ m'.df = false)

/-- The branches of the path that finds no row, and their targets. -/
def rowsDropJt : List (Nat × Nat) :=
  [(10, 25), (27, 30), (34, 49), (51, 54), (58, 73), (75, 78), (82, 97), (99, 102), (106, 121), (123, 126), (130, 145), (147, 155)]

/-- The six tables' capacities and lengths, `0`. -/
def rowsDropW : List Write := (List.range 6).flatMap fun j ↦ [⟨1, 32 * j, 8, .lit 0⟩, ⟨1, 32 * j + 16, 8, .lit 0⟩]

/-- The state at the entry: region `0` the five pushes and the return address, region `1` the `RowSet`, read only. -/
def rowsDropS : SState := { initRo [1] [48, 184] [(.rsp, .ptr 0 40), (.rdi, .ptr 1 0)] with known := rowsDropW }

end

set_option Elab.async false

sym_walk wRowsDrop := run TraceRowSetRowSet.code rowsDropJt [] 0 rowsDropS

public section

theorem RowsDropE.spec [Host] {E : RunCfg} {S : Nat} (h : RowsDropE E S) :
    NativeRustcX64.Sym.Cfg.SpecR E.tr (Kraken.label! rowsDropLabel)
    (fun m ↦ (StackOk m S ∧ m.df = false ∧ NoWrap (reg m .rdi) 184 ∧ Mapped m.dmem (reg m .rdi) 184 ∧
      (∀ j < 6, WordAt m.dmem (reg m .rdi + BitVec.ofNat 64 (32 * j)) 8 0 ∧ WordAt m.dmem (reg m .rdi + BitVec.ofNat 64 (32 * j + 16)) 8 0) ∧
      ∀ q, InRange (reg m .rdi) 184 q → E.Rd m.dmem q ∧ ¬ scratchRet m S q) ∧ E.OnStk S m)
    (fun m m' ↦ (∀ r, calleeSaved r = true → m'.regs.get64 r = m.regs.get64 r) ∧ Kept m.dmem m'.dmem ∧
      SameOutside m.dmem m'.dmem (scratch m S) ∧ m'.df = false) := h

theorem rowsDrop_leaves : run TraceRowSetRowSet.code rowsDropJt [] 0 rowsDropS = some [⟨[], wRowsDrop.S0, .ret (.load 0 40 8)⟩] := by
  rw [wRowsDrop]

/-- The leaf: its pushes written, the callee-saved registers popped, RSP past the return address. -/
theorem rowsDrop_S0 : writesWithin wRowsDrop.S0 [(0, 0, 40)] = true ∧ wRowsDrop.S0.reg .rsp = some (.ptr 0 48) ∧
    ∀ r ∈ [Reg64.rbx, .rbp, .r12, .r13, .r14, .r15], wRowsDrop.S0.reg r = some (.reg r) := by
  decide +kernel

/-- **The drop of an empty `RowSet` meets its contract**, its code at `k`. -/
theorem rowsDrop_spec [Host] {E : RunCfg} (hE : E.Ok) {k S : Nat} (hpl : NativeRustcX64.Placed TraceRowSetRowSet.code k) (hS : 40 ≤ S) : RowsDropE E S := by
  rintro m ⟨⟨hsk, hdf, hnw, hmap, hz, hrd⟩, hstk⟩
  obtain ⟨hN, hT, -⟩ := id hsk
  have h40 : (rspOf m - 40#64).toNat = (rspOf m).toNat - 40 := KeccakGkr.toNat_sub_of_le (S := 40) (by omega)
  have hfr : ∀ {q : BitVec 64}, InRange (rspOf m - 40#64) 48 q → scratchRet m S q := fun {q} hq ↦ by
    rw [ProverX64V3Clmul.Runtime.inRange_iff (by omega), h40] at hq
    rw [KeccakGkr.scratchRet_iff hN hT]
    omega
  have hnwF : NoWrap (rspOf m - 40#64) 48 := by unfold NoWrap; omega
  have hap : Apart (rspOf m - 40#64) 48 (reg m .rdi) 184 :=
    LoopEnv.apart_of_forall hnwF hnw (by decide) (by decide) fun j hj hin ↦ (hrd _ hin).2 (hfr (inRange_off0 hj))
  set fixed : List Region := [(rspOf m - 40#64, 48), (reg m .rdi, 184)] with hfixed
  have hR0 : fixed[0]? = some (rspOf m - 40#64, 48) := rfl
  have hR1 : fixed[1]? = some (reg m .rdi, 184) := rfl
  set env := LoopEnv.env m fixed [] [1] 0 with henv
  have hwf : env.WFRo := by
    refine LoopEnv.env_wf (fun r hr ↦ ?_) (fun i j a b hij ha hb ↦ ?_) (by simp) (by simp) (by simp)
    · simp only [hfixed, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact ⟨fun i hi ↦ KeccakGkr.stackOk_mapped hsk (hfr (inRange_off0 hi)), hnwF⟩
      · exact ⟨hmap, hnw⟩
    · have hi := (List.getElem?_eq_some_iff.mp ha).1
      have hj := (List.getElem?_eq_some_iff.mp hb).1
      simp only [hfixed, List.length_cons, List.length_nil] at hi hj
      have : (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) := by omega
      rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · cases ha; cases hb; exact hap
      · cases ha; cases hb; exact KeccakGkr.apart_symm hap
  have hrsp : (Sym.ptr 0 40).eval env = rspOf m := by
    rw [show (Sym.ptr 0 40 : Sym) = Sym.ptr 0 ((40 : Nat) : Int) from rfl, LoopEnv.env_ptr hR0]
    exact BitVec.sub_add_cancel _ _
  have hrdi : (Sym.ptr 1 0).eval env = reg m .rdi := by
    rw [show (Sym.ptr 1 0 : Sym) = Sym.ptr 1 ((0 : Nat) : Int) from rfl, LoopEnv.env_ptr hR1]
    exact BitVec.add_zero _
  have hm : Match env rowsDropS m :=
    { match_ofMachine_ro (m := m) (vars := fun _ ↦ 0) (ret := 0) (ro := [1]) (sregions := [48, 184]) (bounds := []) (aliases := [])
        (known := [(.rsp, .ptr 0 40), (.rdi, .ptr 1 0)]) (labels := []) (LoopEnv.regionsOk_snd fixed) ⟨hrsp.symm, hrdi.symm, trivial⟩ trivial trivial trivial with
      known := by
        intro w hw i hi
        change m.dmem.get? (env.base w.r + BitVec.ofNat 64 (w.off + i)) = some (Sym.byteOf (w.v.eval env) i)
        obtain ⟨j, hj, hw⟩ := List.mem_flatMap.1 hw
        obtain ⟨h0, h2⟩ := hz j (List.mem_range.1 hj)
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with rfl | rfl
        · rw [LoopEnv.env_base hR1]
          exact LoopEnv.known_of_wordAt h0 rfl hi
        · rw [LoopEnv.env_base hR1]
          exact LoopEnv.known_of_wordAt h2 rfl hi }
  have hpc : (Kraken.label! rowsDropLabel : Int64) = Host.addrOf (k + 0) := by
    rw [hpl.label TraceRowSetRowSet.entry_at, show TraceRowSetRowSet.entryOffset = 0 by decide +kernel]
  obtain ⟨hwithin, hsp, hregs⟩ := rowsDrop_S0
  refine walkE hE hpl rowsDrop_leaves hwf ⟨trivial, trivial⟩ (fun r b n hr i hi ↦ ?_) (fun r b n hr hro i hi ↦ ?_) hpc hm ⟨fun st ⟨hm', _, hpc'⟩ ↦ .done _ ?_, trivial⟩
  · change (fixed ++ [])[r]? = some (b, n) at hr
    rcases r with _ | _ | r
    · cases hr
      exact (hE.stk _ _ (hstk _ (hfr (inRange_off0 hi)))).1
    · cases hr
      exact (hrd _ (inRange_off0 hi)).1
    · simp [hfixed] at hr
  · change (fixed ++ [])[r]? = some (b, n) at hr
    change r ∉ [1] at hro
    rcases r with _ | _ | r
    · cases hr
      exact (hE.stk _ _ (hstk _ (hfr (inRange_off0 hi)))).2
    · simp at hro
    · simp [hfixed] at hr
  · refine ⟨?_, ?_, fun r hr ↦ ?_, hm'.kept_ro hwf, (hm'.sameOutside_within hwf hwithin).mono fun p ⟨q, hq, b, sz, hb, h1, h2⟩ ↦ ?_, hm'.df.trans hdf⟩
    · have hret : WordAt m.dmem (rspOf m - 40#64 + BitVec.ofNat 64 40) 8 (retOf m).toBitVec.toNat := by
        rw [show rspOf m - 40#64 + BitVec.ofNat 64 40 = rspOf m from BitVec.sub_add_cancel _ _]
        exact Ends.wordAt_retOf fun i hi ↦ KeccakGkr.stackOk_mapped hsk (by
          rw [KeccakGkr.scratchRet_iff hN hT, KeccakGkr.toNat_add_of_lt (by omega)]; omega)
      rw [hpc']
      show Int64.ofBitVec (env.load 0 40 8) = _
      rw [LoopEnv.load_of_wordAt (LoopEnv.env_base hR0) hret, BitVec.ofNat_toNat, BitVec.setWidth_eq, Int64.ofBitVec_toBitVec]
    · show reg st.data .rsp = _
      rw [show reg st.data .rsp = _ from hm'.regs _ _ hsp, show (Sym.ptr 0 48 : Sym) = Sym.ptr 0 ((48 : Nat) : Int) from rfl, LoopEnv.env_ptr hR0]
      show rspOf m - 40#64 + 48#64 = rspOf m + 8#64
      rw [show (48#64 : BitVec 64) = 40#64 + 8#64 from rfl, ← BitVec.add_assoc, BitVec.sub_add_cancel]
    · exact hm'.regs _ _ (hregs r (by cases r <;> simp_all [calleeSaved]))
    · simp only [List.mem_singleton] at hq
      subst hq
      rw [show env.regions[0]? = _ from LoopEnv.env_fixed hR0, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, -⟩ := hb
      rw [KeccakGkr.scratch_iff hN]
      simp only at h1 h2
      omega

end

end ProverX64V3Clmul.Execute.SegWalk.Loop

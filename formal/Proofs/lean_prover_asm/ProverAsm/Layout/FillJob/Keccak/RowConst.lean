module

public import ProverAsm.Layout.FillJob.Keccak.RowEdge

/-!
# `KECCAK`'s rows: the walks that start with constants' words

The windows' walks and the inlined product's start with words of the read-only tables known (`winWs`, `clWs`).
`cstOk` checks such words against the tables' bytes; `walkKn` is a cut's walk from its state with them.
-/

namespace ProverAsm.Layout.FillJob.Keccak

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Layout
open ProverAsm.Statement.Build.X64 (tableFillTables keccakRunsTables keccakWindowsTables)
open ProverAsm.Layout.FillJob.Block
open ProverAsm.Contract.Layout.FillJobKeccak (code)

@[expose] public section

/-- **Words `ws` are the tables'**: each a literal, its bytes its region's table's. -/
def cstOk (ws : List Write) : Bool :=
  ws.all fun w => decide (7 ≤ w.r) && decide (w.r < 21) && match w.v with
    | .lit n => (List.range w.n).all fun i =>
        (cstTab w.r).2[w.off + i]? == some (Sym.byteOf (BitVec.ofNat 64 n) i)
    | _ => false

/-- A state with more known words. -/
def withKn (S : SState) (ws : List Write) : SState := { S with known := S.known ++ ws }

end

public section

section
variable [Host] {k : Nat} {J : Job}

/-- **A cut's walk with the constants' words `ws` known.** -/
theorem walkKn (hp : Placed code k) (hJ : Start J) {A : Cut2} (hcA : RCut A)
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k J.m0 8 J.Out H0 A P g st) (hC : Common J g st.data) {ws : List Write} (hws : cstOk ws = true)
    {lv : List Leaf} (hw : run code jt cuts A.i (withKn A.S ws) = some lv)
    (hret : AllOf (fun lf => lf.stop.RetOk (A.envAt k g st.data) k) lv) {R : MachineState → Prop}
    (cont : AllOf (fun lf => ∀ st', lf.Holds (A.envAt k g st.data) k st' → Eventually (J.tr shape) R st') lv) :
    Eventually (J.tr shape) R st := by
  have hin := cut_in hJ.pre hJ.s8 hcA.k hA
  refine walk_thenR (J.lift shape) hp hw hA.wf hret (hin.rd _ _) (hin.wr _ _) hA.pc
    { regs := hA.m.regs, flags := hA.m.flags, regions := hA.m.regions, mem := hA.m.mem, labels := hA.m.labels
      bounds := hA.m.bounds, aliases := hA.m.aliases, outside := hA.m.outside, roRegions := hA.m.roRegions
      vregs := hA.m.vregs, df := hA.m.df, known := fun w hw i hi => ?_ } cont
  rcases List.mem_append.mp hw with hw | hw
  · exact hA.m.known w hw i hi
  · have h := List.all_eq_true.mp hws w hw
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨h7, h21⟩, h⟩ := h
    split at h
    · rename_i n hv
      have hb := beq_iff_eq.mp (List.all_eq_true.mp h i (List.mem_range.mpr hi))
      obtain ⟨hlt, hb⟩ := List.getElem?_eq_some_iff.mp hb
      have hm := List.mem_append_left ProverAsm.Statement.Keccak.keccakFTables
        (List.mem_append_left ProverAsm.Statement.Build.X64.unwrittenCellTables (cstTab_mem h7 h21))
      obtain ⟨hk, hs⟩ := cstTab_base J.y J.m0 w.r h7 h21
      rw [base_row hcA (by omega), hC.2.2 _ hk, hs, hv]
      show st.data.dmem.get? ((Kraken.label! (cstTab w.r).1).toBitVec + BitVec.ofNat 64 (w.off + i)) = _
      rw [BlockMem.reads hJ.pre hJ.s8 hC.1.1 (.inl (table_reads hm hlt)),
        (hJ.pre.2.1.2.2.2.2.2.1 _ hm).1 _ hlt, hb]
      rfl
    · cases h

end

end

end ProverAsm.Layout.FillJob.Keccak

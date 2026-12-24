module

public import ProverX64V3Clmul.Trace.Append.InlineX
public import ProverX64V3Clmul.Trace.Append.InlineK
public import ProverX64V3Clmul.Trace.Append.JoinR

/-!
# The six tables' inline paths, one statement (x86-64)

`tbl_inline` states `set_inline`, `drow_inline` and `kec_inline` for any table, with no pool: with
fewer than two threads there is none (`PubEntry.pool` gives one only from two), and with one the
pool's bytes are kept as any byte off the rows and the spill slot (`AppendBytes`), which the caller
reads off (`PoolAt.of_agree`). The inline path ends at the table's join's end (`Tbl.lJ`).
-/

namespace ProverX64V3Clmul.Trace.Append

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime ProverX64V3Clmul.Trace
open ProverX64V3Clmul.Execute.RowSetAppend

@[expose] public section

/-- The bytes the inline path writes besides the rows: a `Drow` table's spill slot at `F + 32`. -/
def Tbl.spill (t : Tbl) (F q : BitVec 64) : Prop := t.D ∧ InRange (slot F 32) 16 q

theorem Tbl.lJ_d : ∀ t : Tbl, t.D → t.lEndD = t.lJ
  | xor, _ => rfl | mul, _ => rfl | deref, _ => rfl | jump, _ => rfl
  | set, h => absurd h (by unfold Tbl.D; decide) | kec, h => absurd h (by unfold Tbl.D; decide)

theorem Tbl.kind_d : ∀ t : Tbl, t.D → t.kind = .drow
  | xor, _ => rfl | mul, _ => rfl | deref, _ => rfl | jump, _ => rfl
  | set, h => absurd h (by unfold Tbl.D; decide) | kec, h => absurd h (by unfold Tbl.D; decide)

theorem Tbl.d_or : ∀ t : Tbl, t.D ∨ t = .set ∨ t = .kec
  | xor => .inl (.inl rfl) | mul => .inl (.inr (.inl rfl)) | deref => .inl (.inr (.inr (.inl rfl)))
  | jump => .inl (.inr (.inr (.inr rfl))) | set => .inr (.inl rfl) | kec => .inr (.inr rfl)

section
variable [Host]

/-- **A table's inline path** (`PInline`): with the job's layout `L` (its environment at `F + 96`,
its `n` tasks) and its invariant in memory, the tasks' ranges consecutive and the rows apart, the
frame data memory, not wrapping, 16-aligned and in no row, its spill bytes (`F + 32` to `F + 56`) none
of the job's bytes, the row-copy loops reach
the table's join's end `Tbl.lJ`: RSP `F`, the direction flag clear, the table's rows their bytes
and every other byte as before but the spill slot's (`AppendBytes`), data memory kept. -/
theorem tbl_inline (t : Tbl) {K0 : Nat} (hcode : Placed code K0) {F it : BitVec 64} {n C : Nat}
    {dp : BitVec 64} {T : Nat} {d0 : DataMem} {L : AppendLayout} {cell : BitVec 64}
    (hc : Consecutive L.pos L.len) (hr : RowsApart t.kind L.chunkPtr (L.pos L.n) cell)
    (hL : L.data = slot F 96) (hLn : L.n = n) {st : MachineState}
    (h : PInline t F it n C dp T d0 st) (hinv : AppendInv t.kind L st.data.dmem)
    (hfm : Mapped st.data.dmem (F - 8#64) 176) {S : Nat} (hF : FrameFit S F) (hal : F.toNat % 16 = 0)
    (hfr : ∀ q, InRange (F - 8#64) 176 q → OffRows t.kind L q)
    (hsp : ∀ q, InRange (slot F 32) 24 q → ¬ L.J t.kind q) :
    Eventually (step1 Host.exe) (fun st' ↦ st'.pc = Kraken.label! t.lJ ∧
      reg st'.data .rsp = F ∧ st'.data.df = false ∧
      AppendBytes t.kind L.chunkPtr L.bytes L.pos L.n (t.spill F) st.data.dmem st'.data.dmem ∧
      Kept st.data.dmem st'.data.dmem) st := by
  obtain ⟨hpc, -, ⟨hrsp, hdf, -⟩, hpn⟩ := h
  have hfnw := hF.noWrap
  rcases t.d_or with htb | rfl | rfl
  · obtain ⟨hr15, hn64⟩ := Tbl.pnAt_d htb hpn
    have hk := t.kind_d htb
    rw [hk] at hr hinv hsp ⊢
    have hp := t.iseg_placed htb hcode
    have hx : InCtxD L F st.data := ⟨hc, hinv, hL, hfm, hfnw, hal, hsp⟩
    refine Eventually.mono (ind_loop htb hp hx (hpc.trans (hp.label (t.iseg_label htb))) hrsp hdf
      (hLn ▸ hr15) (hLn ▸ hn64) rfl) fun st' ⟨hpc', hrsp', hdf', hk', hm⟩ ↦ ?_
    have hrun : ∀ q, ¬ t.spill F q → st'.data.dmem.get? q =
        (tasksRun (appendTask .drow L.chunkPtr L.bytes L.pos L.len L.n) L.n st.data.dmem).get? q :=
      fun q hq ↦ by
        rw [hm q (fun h ↦ hq ⟨htb, spillM_scratch.mp h⟩), doneTo_eff 0 L.n 0, appendEff, regionsEff_whole]
    exact ⟨hpc'.trans (by rw [t.lJ_d htb]), hrsp', hdf', appendBytes_of_tasksRun hc hr hrun, hk'⟩
  · have hp := inlineSeg_placed hcode
    have hoff : ∀ q, InRange (F - 8#64) 176 q → OffRows .srow L q := hfr
    have hfr24 : ∀ i < 8, OffRows .srow L (slot F 24 + BitVec.ofNat 64 i) := fun i hi ↦
      hoff _ (frame_of_inRange hF (slot_inRange (by omega) hF.hi))
    have hx : InCtx L F st.data := ⟨hc, hinv, hL, hfm, hfnw, hLn ▸ hpn, hfr24⟩
    refine Eventually.mono (in_loop hp hx (hpc.trans (hp.label (j := 0) rfl)) hrsp hdf rfl)
      fun st' ⟨hpc', hrsp', hdf', hm⟩ ↦ ?_
    have hrun : ∀ q, ¬ Tbl.set.spill F q → st'.data.dmem.get? q =
        (tasksRun (appendTask .srow L.chunkPtr L.bytes L.pos L.len L.n) L.n st.data.dmem).get? q :=
      fun q _ ↦ by
        rw [hm q (not_scratch_zero _ _), doneTo_eff 0 L.n 0, appendEff, regionsEff_whole]
    refine ⟨hpc', hrsp', hdf', appendBytes_of_tasksRun hc hr hrun, fun q hq ↦ ?_⟩
    rw [hm q (not_scratch_zero _ _)]
    exact doneTo_kept 0 L.n 0 _ q hq
  · have hp := kecISeg_placed hcode
    have hx : InCtxK L F st.data := ⟨hc, hinv, hL, hfm, hfnw, hfr, hsp, hLn ▸ hpn⟩
    refine Eventually.mono (kin_loop hp hx (hpc.trans (hp.label (j := 0) rfl)) hrsp hdf rfl)
      fun st' ⟨hpc', hrsp', hdf', hk, hm⟩ ↦ ?_
    have hrun : ∀ q, ¬ Tbl.kec.spill F q → st'.data.dmem.get? q =
        (tasksRun (appendTask .krow L.chunkPtr L.bytes L.pos L.len L.n) L.n st.data.dmem).get? q :=
      fun q _ ↦ by rw [hm q spillM_scratch0, doneTo_eff 0 L.n 0, appendEff, regionsEff_whole]
    exact ⟨hpc', hrsp', hdf', appendBytes_of_tasksRun hc hr hrun, hk⟩

end

end

end ProverX64V3Clmul.Trace.Append

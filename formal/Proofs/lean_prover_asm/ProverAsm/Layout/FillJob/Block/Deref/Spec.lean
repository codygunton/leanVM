module

public import ProverAsm.Layout.FillJob.Block.Deref.RowEnd
public import ProverAsm.Heavy

/-!
# `DEREF`'s block closure's contract

`derefBlockIn`: `DerefBlockIn`, with 56 bytes of stack below the piece's frame (`clmul`'s 48 and its return address).
A row
runs from its head through its loads, its `Op`'s tag check, the two cells' pages and loads and the nine sites to the
end
or the next row's head (`row_run`); the block, from its start through its rows (`Block.rows_run`).
-/

namespace ProverAsm.Layout.FillJob.Block.Deref

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Layout

public section

section
variable [Host] {k : Nat} {B : Blk} {g : Nat → BitVec 64} {st : MachineState}

/-- **From the second cell's load**: the nine sites, then the end, a stop, or the next row's head. -/
theorem celB_run (hp : Placed code k) (hpre : B.Pre shape) (hS8 : 8 ≤ B.S) {Sc : Nat} (hcl : B.Clmul shape Sc)
    (hSc : Sc + 8 ≤ B.S) (hA : AtC shape B k celB (AtCelB B) g st) :
    Eventually (B.tr shape) (RowNext B k g) st :=
  (celB_step hp hpre hS8 hA).bindR fun _ h => row_sites (gC := gC) (cC := cC) (loC := loC) (rC := rC) (n := 9)
      (by decide)
    (fun _ h1 h9 _ _ h => cC_step hp hpre hS8 hcl hSc h1 h9 h)
    (fun _ h1 h9 _ _ h => h.elim (gC_next hp hpre hS8 h1 (by omega)) fun h =>
      h.elim (rC_next hp hpre hS8 h1 (by omega)) (loC_next hp hpre hS8 h1 (by omega)))
    (fun _ _ h => h.elim (gC9_step hp hpre hS8) fun h => h.elim (rC9_step hp hpre hS8) (loC9_step hp hpre hS8)) h

/-- **From the first cell's load.** -/
theorem celA_run (hp : Placed code k) (hpre : B.Pre shape) (hS8 : 8 ≤ B.S) {Sc : Nat} (hcl : B.Clmul shape Sc)
    (hSc : Sc + 8 ≤ B.S) (hA : AtC shape B k celA (AtCelA B) g st) :
    Eventually (B.tr shape) (RowNext B k g) st :=
  (celA_step hp hpre hS8 hA).bindR fun _ h => h.elim (fun h => .done _ (.inl h)) fun ⟨_, h, e⟩ =>
    (celB_run hp hpre hS8 hcl hSc h).monoR fun _ h => h.rebase e

/-- **From the second cell's page's load.** -/
theorem pgB_run (hp : Placed code k) (hpre : B.Pre shape) (hS8 : 8 ≤ B.S) {Sc : Nat} (hcl : B.Clmul shape Sc)
    (hSc : Sc + 8 ≤ B.S) (hA : AtC shape B k pgB (AtPgB B) g st) :
    Eventually (B.tr shape) (RowNext B k g) st :=
  (pgB_step hp hpre hS8 hA).bindR fun _ h => h.elim (fun h => .done _ (.inl h)) fun ⟨_, h, e⟩ =>
    (celA_run hp hpre hS8 hcl hSc h).monoR fun _ h => h.rebase e

/-- **From the first cell's page's load.** -/
theorem pgA_run (hp : Placed code k) (hpre : B.Pre shape) (hS8 : 8 ≤ B.S) {Sc : Nat} (hcl : B.Clmul shape Sc)
    (hSc : Sc + 8 ≤ B.S) (hA : AtC shape B k pgA (AtPgA B) g st) :
    Eventually (B.tr shape) (RowNext B k g) st :=
  (pgA_step hp hpre hS8 hA).bindR fun _ h => h.elim (fun h => .done _ (.inl h)) fun ⟨_, h, e⟩ =>
    (h.elim (pgB_run hp hpre hS8 hcl hSc) (celA_run hp hpre hS8 hcl hSc)).monoR fun _ h => h.rebase e

/-- **A row**: from its head to the end, a stop, or the next row's head. -/
theorem row_run (hst : B.Stops) (hp : Placed code k) (hpre : B.Pre shape) (hS8 : 8 ≤ B.S) {Sc : Nat}
    (hcl : B.Clmul shape Sc)
    (hSc : Sc + 8 ≤ B.S) (g : Nat → BitVec 64) (st : MachineState)
    (hA : AtC shape B k loopC (AtLoop shape B) g st) : Eventually (B.tr shape) (RowNext B k g) st := by
  refine (loop_step hp hpre hS8 hA).bindR fun st1 h => h.elim (fun h => .done _ (.inl h)) fun ⟨g1, h1, e1⟩ => ?_
  refine (row_step hst hp hpre hS8 h1).bindR fun st2 h => h.elim (fun h => .done _ (.inl h)) fun ⟨g2, h2, e2⟩ => ?_
  refine (op_step hst hp hpre hS8 h2).bindR fun st3 h => h.elim (fun h => .done _ (.inl h)) fun ⟨g3, h3, e3⟩ => ?_
  exact (h3.elim (pgA_run hp hpre hS8 hcl hSc) fun h => h.elim (pgB_run hp hpre hS8 hcl hSc)
    (celA_run hp hpre hS8 hcl hSc)).monoR fun _ h => h.rebase (e3.trans (e2.trans e1))

end

/-- **The facts at the start**, from the block's precondition. -/
theorem atHd_start [Kraken.Labels] {B : Blk} (hpre : B.Pre shape) : AtHd B (startG B.y B.m0) B.m0 := by
  obtain ⟨hrbx, -, hrax, h32, h40, h48, h96, -⟩ := hpre.1
  have w : ∀ {o v : Nat}, slotAt B.m0 o v →
      (BitVec.ofNat 64 (wordOf B.m0.dmem (rspOf B.m0 + BitVec.ofNat 64 o) 8)).toNat = v := fun h => by
    rw [h.2, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (h.2 ▸ ProverAsm.Commit.X64.LeafHash.wordOf_lt _ _ (by decide))]
  refine ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, rfl, ?_, hrax, w h32, ?_, ?_⟩
  · apply BitVec.eq_of_toNat_eq
    show (reg B.m0 .rbx).toNat = _
    have hlt := (reg B.m0 .rbx).isLt
    rw [hrbx] at hlt
    rw [hrbx, BitVec.toNat_ofNat, Blk.start, Nat.mul_comm, Nat.mod_eq_of_lt (by rw [Nat.mul_comm]; exact hlt)]
  · apply BitVec.eq_of_toNat_eq
    show (BitVec.ofNat 64 (wordOf B.m0.dmem (rspOf B.m0 + BitVec.ofNat 64 40) 8)).toNat = _
    rw [w h40, BitVec.toNat_ofNat, Nat.mod_mod_of_dvd _ (dvd_refl _), Blk.start, Nat.mul_comm]
  · show (BitVec.ofNat 64 (wordOf B.m0.dmem (rspOf B.m0 + BitVec.ofNat 64 48) 8)).toNat = _
    rw [w h48, Blk.start, Nat.mul_comm]

/-- **`DEREF`'s block closure's contract**, `clmul` placed, with 56 bytes of stack below the piece's frame. -/
theorem derefBlockIn [Host] {rt : Runtime} {S kc : Nat} (hc : Placed ProverX64V3Clmul.Verifier.FieldClmul.code kc)
    (hS : 56 ≤ S) : FillJobDeref.DerefBlockIn rt S := by
  intro k hp y a tb t m Stp hst hpre
  let B : Blk := ⟨rt, S, y, a, tb, t, m, Stp⟩
  have hpre' : B.Pre shape := hpre
  have hS8 : 8 ≤ B.S := by show 8 ≤ S; omega
  have hcl : B.Clmul shape 48 := ProverAsm.Bus.X64.LayoutTables.Clmul.clmul_specR (B.lift shape) hc le_rfl
  exact (hd_step hp hpre' hS8 (hd_at hpre hS8 (atHd_start hpre'))).bindR fun st' h =>
    h.elim (fun h => .done _ h) fun ⟨_, h'⟩ => rows_run (row_run hst hp hpre' hS8 hcl hS) h'

#guard_axioms derefBlockIn

end

end ProverAsm.Layout.FillJob.Block.Deref

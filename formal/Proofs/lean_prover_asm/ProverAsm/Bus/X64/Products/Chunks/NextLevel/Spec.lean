module

public import ProverAsm.Bus.X64.Products.Chunks.NextLevel.Task
public import ProverAsm.Bus.X64.ProductsInto.Spec
public import ProverAsm.Runtime.X64.CallRule

/-!
# `next_level`'s trampoline meets its job's contract (x86-64)

- `loop`: from task `t`'s head, each task (`task_step`) to the epilogue (`EpiAt`).
- `claim_run`: a claim's run, the prologue, the task loop from the claim's first task and the
  epilogue: back at the return address with the claim's tasks done (`ChunksView.Done`) but on the
  trampoline's stack, the callee-saved registers and mapped memory kept.
- `nextLevelJob_spec`: with `products_into` and its kernel placed (`products_into_ret`, on `Spi`
  bytes of stack) and `memcpy`'s contract on `Sm`, each below the trampoline's frame within its `S`,
  the trampoline placed at `k` meets `NextLevelJobSpec`; the claim's end is `JobSpec`'s
  postcondition by `ChunksView.Done.post`.
-/

namespace ProverAsm.Bus.X64.Products.NextLevelTramp

open NativeRustcX64 NativeRustcX64.Sym LeanVM.Parameters ProverX64V3Clmul.Pool
open ProverX64V3Clmul.Bus.NextLevelClosure0Closure0
open ProverAsm.Runtime ProverAsm.Runtime.X64 ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64 ProverAsm.Model.Gkr
open ProverAsm.Bus.X64.Products.FoldScalarTramp (JF)

public section

variable [Host] {C : WConf} {k : Nat} {rt : Runtime} {S Spi Sm : Nat} {y : ChunksView} {a h cp : BitVec 64}
  {cur : List E} {inputs : BitVec 64 → Prop} {cl : Claim} {m : MachineData} [ChW C S y cl m]

/-- **The task loop**: from task `t`'s head, `j` tasks before the claim's end, the epilogue. -/
theorem loop (hp : Placed code k) (hpi : ProductsIntoW C rt Spi)
    (hmc : MemcpyW C rt Sm)
    (hx : Hyp rt S Spi Sm y a h cp cur inputs cl m) :
    ∀ j t (st : MachineState), t + j = cl.stop → LoopAt k S y (vals cur y) cl m t st →
      Eventually C.tr (EpiAt k S y (vals cur y) cl m) st
  | 0, _, _, hj, h => absurd h.ht.2 (by omega)
  | j + 1, t, st, hj, h => (task_step hp hpi hmc hx h).bindR fun st' h' ↦ by
    rcases h' with ⟨-, hl⟩ | ⟨-, he⟩
    · exact loop hp hpi hmc hx j (t + 1) st' (by omega) hl
    · exact .done _ he

/-- **A claim's run**: the prologue, the task loop, the epilogue: back at the return address, the
claim's tasks done but on the trampoline's stack, the callee-saved registers and mapped memory
kept, the direction flag clear. -/
theorem claim_run (hp : Placed code k) (hpi : ProductsIntoW C rt Spi)
    (hmc : MemcpyW C rt Sm)
    (hx : Hyp rt S Spi Sm y a h cp cur inputs cl m) :
    Eventually C.tr (fun st ↦ st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧
      y.Done (vals cur y) m.dmem cl (scratch m S) cl.stop st.data.dmem ∧ Saved m st.data ∧
      st.data.df = false) ⟨m, Host.addrOf (k + 0)⟩ :=
  (prologue hp hx).bindR fun st1 h1 ↦
    (loop hp hpi hmc hx (cl.stop - cl.start) cl.start st1 (by have := hx.lt; omega) h1).bindR
      fun st2 he ↦ (epilogue hp hx he).monoR fun st3 ⟨hpc, hrsp, hd, hsv, hdf⟩ ↦
        ⟨hpc, hrsp, hd ▸ he.done, hsv, hdf⟩

/-- **`next_level`'s trampoline meets its job's contract**: placed at `k`, with `products_into`
placed at `kpi` and its kernel at `kk` (`products_into_ret`, on a stack of `Spi` bytes) and
`memcpy`'s contract on `Sm`, each within the trampoline's `S` below its frame. -/
theorem nextLevelJob_spec {kpi kk : Nat} (hp : Placed code k)
    (hpp : Placed ProverX64V3Clmul.Bus.GkrProductsInto.code kpi)
    (hpk : Placed ProverX64V3Clmul.Bus.ProductsIntoClosure0.code kk) (hmc : MemcpySpec rt Sm)
    (hSmi : Sm + 3704 ≤ Spi) (hSk : 4096 ≤ Spi)
    (hSpi : Spi + 12376 ≤ S) (hSm : Sm + 12376 ≤ S) (dtp : Nat) (cell : BitVec 64) :
    NextLevelJobSpec rt S dtp cell := by
  have hpi : ProductsIntoW .seq rt Spi := fun c ↦ Spec.toW (ProverAsm.Bus.X64.ProductsInto.products_into_ret hpp hpk hmc hSmi hSk c)
  intro y vt a h cp cur inputs hch hnwh hinro hw hd8 hl4 hcur T tbs _ cl hcl σ lines m hpre
  obtain ⟨⟨hrdi, hrsi, hrdx, hst, hal, hJ, -, ⟨hinv, hro, hreads, hap⟩, -, hdf⟩, -, hrt, hts, hoff⟩ :=
    hpre
  have hx : Hyp rt S Spi Sm y a h cp cur inputs cl m :=
    { st := hst, al := hal, hSpi := hSpi, hSm := hSm, rdi := hrdi, rsi := hrsi, rdx := hrdx, lt := hcl.1,
      le := hcl.2.1, inv := hinv.at cl, J := hJ, df := hdf, chain := hch, nwh := hnwh, w512 := hw,
      dst8 := hd8, len4 := hl4, cur63 := hcur, ro := hro, reads := hreads, ap := hap,
      inro := hinro
      got := fun l hl ↦ have h := hrt.2.2.1 l ((show ["memcpy", "memset"].Sublist runtimeSyms by decide).subset hl); ⟨h.1, h.2.1⟩
      gotSep := hrt.2.2.2.2.sublist (by decide)
      gotOff := fun q hq ↦ (hoff q hq.symm).2.1
      data := Runtime.DataOk.of_inv hrt.1 fun q hq ↦ (hoff q (hq.symm.imp_left fun h ↦ .inl (.inl h))).1 }
  have : ChW .seq S y cl m := ⟨fun _ _ ↦ trivial, fun _ _ ↦ trivial⟩
  have hentry : Kraken.label! (trampoline 5) = Host.addrOf (k + b0Offset) := hp.label entry_at
  show Eventually (step1 Host.exe) _ ⟨m, Kraken.label! (trampoline 5)⟩
  rw [hentry]
  refine (claim_run (C := .seq) hp hpi hmc.toW hx).mono fun st ⟨hpc, hrsp, hD, hsv, hdf'⟩ ↦
    .inl ⟨hpc, hrsp, ChunksView.Done.post (fits hx.len4) hx.inv.2.2.1 (J := JF y inputs)
      (fun _ hp ↦ .inl (.inl hp)) hinv.2.1 hst hrt hts hoff hD hsv hdf'⟩

end

#guard_axioms nextLevelJob_spec

end ProverAsm.Bus.X64.Products.NextLevelTramp

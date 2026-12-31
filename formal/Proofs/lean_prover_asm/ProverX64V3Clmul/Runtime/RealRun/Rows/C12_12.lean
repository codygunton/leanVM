module

public import ProverX64V3Clmul.Runtime.RealRun.RowKit
public import ProverX64V3Clmul.Runtime.RealRun.Rows.W2Port
public import Bridge.ProverX64V3Clmul.Code.Pool.Closure0Closure0

/-!
# C12.12: 

`Deployment.C12.Target.powersClaimsSafe`. The entry of the `g_powers` job trampoline.

The variables, and how each is read from the record:

- `k : ℕ`: the directive where the code is placed on the record's host (`placeOf`)
- `rt : Runtime`: the model's runtime: no value; `rt.Inv` is a free predicate
- `S : ℕ`: the stack of `RtPre`: `libStackW2` (the row has no other value)
- `T : ℕ`: read from the record's threads, `POOL` and `TOPOLOGY` words and image.json's dtpoff: no value yet (`PoolReady` is not checked)
- `off : ℕ`: read from the record's threads, `POOL` and `TOPOLOGY` words and image.json's dtpoff: no value yet (`PoolReady` is not checked)
- `n : ℕ`: a ghost of the theorem: no value chosen by the row; its premises are `not checked`
- `cap : ℕ`: a ghost of the theorem: no value chosen by the row; its premises are `not checked`
- `σ : RtState`: the runtime's state at the stop, as `Stop.σ` chooses it (`rtPreB` prints it)
- `lines : ℕ → BitVec 64 × ℕ`: a ghost of the theorem: no value chosen by the row; its premises are `not checked`
- `tbs : ℕ → BitVec 64`: a ghost of the theorem: no value chosen by the row; its premises are `not checked`
- `m : MachineData`: the state at the stop (`Stop.data`)
- `cell : BitVec 64`: read from the record's threads, `POOL` and `TOPOLOGY` words and image.json's dtpoff: no value yet (`PoolReady` is not checked)
- `data : BitVec 64`: a ghost of the theorem: no value chosen by the row; its premises are `not checked`
- `vt : BitVec 64`: a ghost of the theorem: no value chosen by the row; its premises are `not checked`
- `e : BitVec 64`: a ghost of the theorem: no value chosen by the row; its premises are `not checked`
- `v : BitVec 64`: a ghost of the theorem: no value chosen by the row; its premises are `not checked`
- `base : BitVec 64`: a ghost of the theorem: no value chosen by the row; its premises are `not checked`
- `slot : BitVec 64 → Prop`: a ghost of the theorem: no value chosen by the row; its premises are `not checked`
- `priv : BitVec 64 → Prop`: a ghost of the theorem: no value chosen by the row; its premises are `not checked`
- `stk : ℕ → BitVec 64`: a ghost of the theorem: no value chosen by the row; its premises are `not checked`
- `mem : DataMem`: a ghost of the theorem: no value chosen by the row; its premises are `not checked`

What the theorem claims; look for a premise that hides in it (an existence, a disjunction):

- claim ∃ X I fp, Safe { rt := rt, S := S, T := T, tbs := tbs, off := off, job := gPowersJob data vt n, cell := cell, σ := σ, lines := lines, first := 0, m := m, stk := stk, mem := mem, idAt := fun w => tbs w + addrOf workerIdDtpoffLabel, idsOk := WorkerIdsOk S T tbs off cell σ lines m, slot := slot, priv := priv, st …


-/

namespace ProverX64V3Clmul.Runtime.RealRun.Rows

open NativeRustcX64 ProverAsm.Runtime

@[expose] public section

def rowC12_12 : Row :=
  { id := "C12.12", thm := "Deployment.C12.Target.powersClaimsSafe", work := ["C12.12"]
    stops := [{ id := "c1212_site", sym := some "_RNvNtCsfRVUItdVKpH_23lean_vm_core_x86v3clmul3cpu15prove_execution", off := some 1315 }, { id := "c1212_drain", sym := some "_RNvCsbEINLP2WzYj_8parallel5drain", directive := some 0, after := some "c1212_site", sameThread := true }]
    premises := [
      placedPremise "Placed" (ProverX64V3Clmul.Pool.Closure0Closure0.code),
      .notChecked "le" "free: the stacks of the model (S): chosen, no run fixes them",
      .notChecked "lt" "open: 0 < T",
      .notChecked "lt#2" "open: 0 < n",
      .notChecked "le#2" "open: 8 * n ≤ cap",
      { name := "mem", stops := ["c1212_drain"]
        check := fun c ↦ c.at "c1212_drain" fun s ↦
          let w := fun (a : BitVec 64) ↦ BitVec.ofNat 64 (wordVal s a 8)
          let data := w (s.reg .rdi + BitVec.ofNat 64 ProverAsm.Runtime.poolJob)
          let e := w data
          let v := w (e + 8#64)
          let base := w v
          let n := wordVal s (v + 16#64) 8
          match liveSizeOf s base with
          | some cap => (verdictOf (decide ((base, cap) ∈ (s.σ c.rcd).live)) s!"base = {base.toNat}, cap = {cap}",
              s!"base = {base.toNat}, cap = {cap} (traced), n = {n}")
          | none => (.fails (s!"base = {base.toNat} (n = {n}) is not a traced live block; rdi = {(s.reg .rdi).toNat}, " ++
              s!"data = {data.toNat}, e = {e.toNat}, v = {v.toNat}, pc = {s.pc}"), "") },
      .notChecked "JobAt.Ne" "open: (gPowersJob data vt n).data ≠ 0",
      .notChecked "JobAt.WordAt" "open: WordAt m.dmem (reg m rdi + ofNat 64 poolJob) 8 (gPowersJob data vt n).",
      .notChecked "JobAt.WordAt#2" "open: WordAt m.dmem (reg m rdi + ofNat 64 (poolJob + 8)) 8 (gPowersJob data ",
      .notChecked "JobAt.WordAt#3" "open: WordAt m.dmem (reg m rdi + ofNat 64 (poolJob + 16)) 8 (gPowersJob data",
      .notChecked "JobAt.VtableSlotAt" "open: VtableSlotAt m.dmem (gPowersJob data vt n).vtable vtableCall (gPowersJ",
      .notChecked "GPowersInv.WordAt" "open: WordAt m.dmem data 8 e.toNat",
      .notChecked "GPowersInv.WordAt#2" "open: WordAt m.dmem (e + 8#64) 8 v.toNat",
      .notChecked "GPowersInv.WordAt#3" "open: WordAt m.dmem v 8 base.toNat",
      .notChecked "GPowersInv.WordAt#4" "open: WordAt m.dmem (v + 8#64) 8 4096",
      .notChecked "GPowersInv.WordAt#5" "open: WordAt m.dmem (v + 16#64) 8 n",
      .notChecked "GPowersInv.le" "open: v.toNat + 24 ≤ 2 ^ 64",
      .notChecked "GPowersInv.Mapped" "open: Mapped m.dmem base (8 * n)",
      .notChecked "GPowersInv.lt" "open: base.toNat + 8 * n < 2 ^ 64",
      .notChecked "GPowersInv.WordAt#6" "open: WordAt m.dmem (addrOf gPowersConst) 16 gPowersConstWord",
      .notChecked "GPowersInv.eq_hMod" "open: (addrOf gPowersConst).toNat % 16 = 0",
      .notChecked "GPowersInv.forall" "open: ∀ a ∈ gPowersWords data e v, a.toNat + 8 ≤ 2 ^ 64 ∧ ∀ i < 8, ¬InRange ",
      .notChecked "GPowersInv.forall#2" "open: ∀ i < 16, ¬InRange base (8 * n) (addrOf gPowersConst + ofNat 64 i)",
      .notChecked "WorkerIdsOk" "open: WorkerIdsOk S T tbs off cell σ lines m",
      .notChecked "forall" "open: ∀ i < 8, ¬InRange base (8 * n) (cell + ofNat 64 i) ∧ ¬GPowersR data e ",
      .notChecked "Placed#2.room" "open: ∀ w < T, S ≤ (stk w).toNat ∧ (stk w).toNat + 8 ≤ 2 ^ 64 ∧ (stk w).toNa",
      .notChecked "Placed#2.new" "open: ∀ w < T, ∀ (q : BitVec 64), InRange (stk w - ofNat 64 S) (S + 8) q → (",
      .notChecked "Placed#2.same" "open: ∀ (q : BitVec 64), (∀ w < T, ¬InRange (stk w - ofNat 64 S) (S + 8) q) ",
      .notChecked "EntryAt.idsOk" "open: { rt := rt✝, S := S, T := T, tbs := tbs, off := off, job := gPowersJob",
      .notChecked "EntryAt.idAt" "open: ∀ (i : ℕ), { rt := rt✝, S := S, T := T, tbs := tbs, off := off, job :=",
      .notChecked "EntryAt.rt" "open: RtAt { rt := rt✝, S := S, T := T, tbs := tbs, off := off, job := gPowe",
      .notChecked "EntryAt.tls" "open: TlsScratch { rt := rt✝, S := S, T := T, tbs := tbs, off := off, job :=",
      .notChecked "EntryAt.loc" "open: ∀ (q : BitVec 64), scratch { rt := rt✝, S := S, T := T, tbs := tbs, of",
      .notChecked "EntryAt.cell" "open: ∀ (q : BitVec 64), { rt := rt✝, S := S, T := T, tbs := tbs, off := off",
      .notChecked "EntryAt.bar" "open: ∀ (q : BitVec 64), { rt := rt✝, S := S, T := T, tbs := tbs, off := off",
      .notChecked "EntryAt.fix" "open: ∀ (q : BitVec 64), { rt := rt✝, S := S, T := T, tbs := tbs, off := off",
      .notChecked "EntryAt.there" "open: PoolThere { rt := rt✝, S := S, T := T, tbs := tbs, off := off, job := ",
      .notChecked "BarFix.bar" "open: ∀ (q : BitVec 64), { rt := rt, S := S, T := T, tbs := tbs, off := off,",
      .notChecked "BarFix.fix" "open: ∀ (q : BitVec 64), { rt := rt, S := S, T := T, tbs := tbs, off := off,",
      .notChecked "BarFix.got" "open: ∀ l ∈ runtimeSyms, l ≠ \"__tls_get_addr\" → ∀ (q : BitVec 64), InRange (",
      .notChecked "JobOk.mapped" "open: ∀ (q : BitVec 64), GPowersJ data e v base n q → (get? { rt := rt, S :=",
      .notChecked "JobOk.off" "open: ∀ (q : BitVec 64), GPowersJ data e v base n q → ¬scratch { rt := rt, S",
      .notChecked "JobOk.reads" "open: ∀ (c : Claim) (q : BitVec 64), ClaimOf { rt := rt, S := S, T := T, tbs",
      .notChecked "JobOk.writes" "open: ∀ (c : Claim) (q : BitVec 64), ClaimOf { rt := rt, S := S, T := T, tbs"
] }

end

end ProverX64V3Clmul.Runtime.RealRun.Rows

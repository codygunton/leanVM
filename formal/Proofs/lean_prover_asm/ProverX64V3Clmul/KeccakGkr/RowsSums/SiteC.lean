module

public import ProverX64V3Clmul.KeccakGkr.RowsSums.SiteKit
public import ProverX64V3Clmul.KeccakGkr.RowsSums.Run12
public import ProverX64V3Clmul.KeccakGkr.RowsSums.Sources

/-!
# `rows_and_sums`' dispatch in `open`, on its own row closure (x86-64)

- `site`, `site_ok`: the site's piece of code and its checks: the opening is directive 1010, `drain`'s call 1021, the end of the wait 1041;
- `rows_at`: from the site's state at the opening, the job's memory at the call, the pool's one contract and the closure's proof, the whole dispatch:
  every row is the row closure's, and the slots' sums, as elements, add up to the model's.
-/

namespace ProverX64V3Clmul.KeccakGkr.RowsSums.C12

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime
open ProverX64V3Clmul.KeccakGkr.OpenSite

/-- The site. -/
@[expose] public def site : Site where
  C := ⟨1021, 1902, [.rbp], [], [], [(".LOpenOpen_305", 1891), (".LOpenOpen_306", 1897), (".LOpenOpen_307", 1901), (".LOpenOpen_181", 1019), (".LOpenOpen_523", 3504)]⟩
  o := 1010
  n := 19

public section

theorem site_ok : site.Ok := by
  constructor <;> decide +kernel

variable [Host] {k kT : Nat} {rt : Runtime} {S T n : Nat} {tbs : Nat → BitVec 64} {off : Nat} {cell : BitVec 64} {σ : RtState}
  {lines : Nat → BitVec 64 × Nat} {p wp F : BitVec 64} {o : MachineState} {E : RsEnv} {vt : BitVec 64} {A : OpenAddrs} {I : OpenIn}

/-- **The rows' dispatch at the site**: from the opening, the machine gets past the wait with the frame, the pool's register, every row the
row closure's and the slots' sums the model's; memory and the pool are as `DrainEnd` and `Woken` say. -/
theorem rows_at (h : AtOpen site k rt S T tbs off cell σ lines p wp F (rsJob E n vt (Host.addrOf kT)) o) (hp : Placed OpenOpen.code k)
    (hpT : Placed OpenRowsAndSumsClosure12.code kT) (hd : DrainSpecMachine rt S cell off) (hS : rt.budget + fsz ≤ S)
    (hinv : RsInv E (openSrc A n I) tabL T n (view site k S T p wp F σ.thr o.data).dmem) (hrow : 0 < E.rowsP.toNat)
    (hnw : ∀ w < T, NoWrap (tbs w + addrOf workerIdDtpoffLabel) 8)
    (hb : ∀ slot, (∀ q, ¬ slot q) → ∀ stk mem, SiteBytes E (openSrc A n I) tabL T n (dispOf rt S T tbs off (rsJob E n vt (Host.addrOf kT)) cell σ lines 0
      (view site k S T p wp F σ.thr o.data) slot (fun _ ↦ False) AtStop stk mem))
    (he : ∀ w < T, ¬ slotFull (view site k S T p wp F σ.thr o.data).dmem (slotAddr E w)) :
    Eventually (step1 Host.exe) (fun st ↦ st.pc = Host.addrOf (k + site.out) ∧ reg st.data .rsp = F ∧ reg st.data .r12 = p ∧
      st.data.df = false ∧ (∃ j, Waited p j st.data.dmem) ∧
      (∃ σ' lines', DrainEnd S T (rsJob E n vt (Host.addrOf kT)) 0 (rsEff E T (openSrc A n I).row n) (LateFree σ wp T tbs) rt σ tbs off lines
        (view site k S T p wp F σ.thr o.data) { view site k S T p wp F σ.thr o.data with dmem := st.data.dmem } σ' lines') ∧
      Woken T wp σ.thr (view site k S T p wp F σ.thr o.data).dmem st.data.dmem ∧
      (∀ q, RowsB E n q → st.data.dmem.get? q = some (rowsVal E (openSrc A n I).row q)) ∧
      ((List.range T).map fun w ↦ sumsE (slotAcc st.data.dmem (slotAddr E w))).sum =
        (ProverAsm.Model.KeccakGkr.rowsAndSums n (rowE (openSrc A n I).row)).2 ∧
      ∀ w < T, slotFull st.data.dmem (slotAddr E w) ∨
        ∀ q, slotV E T w q → st.data.dmem.get? q = (view site k S T p wp F σ.thr o.data).dmem.get? q) o := by
  have hloc : (openSrc A n I).Local := openSrc_local A n I
  have hK : ∀ q, ¬ (waitCtx p (view site k S T p wp F σ.thr o.data)).Slot q := fun q ⟨_, ho, _⟩ ↦ absurd ho List.not_mem_nil
  refine (rows_dispatch hd (rows_run hpT hS hloc hrow) hloc (h.dispatchAtTo stopsOk_none site_ok hp) hinv hrow hnw
    (fun stk mem ↦ ⟨(hb _ hK stk mem).off, (hb _ hK stk mem).fixed⟩) he).mono
    fun st hst ↦ hst.elim False.elim fun ⟨hpc, hI, hw, hrest⟩ ↦ ?_
  obtain ⟨e1, e2, e3, e4⟩ := site_end site_ok hp hI hpc
  rw [e4] at hw
  exact ⟨hpc, e1, e2, e3, hw, hrest⟩

end

#guard_axioms rows_at

end ProverX64V3Clmul.KeccakGkr.RowsSums.C12

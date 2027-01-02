module

public import ProverAsm.Runtime.X64.DispSite.End

/-!
# A pool's dispatch inlined in a function: the statement's step of the runtime and the pool

`SiteEnd.dispatchRt`: the site's end is `DispatchRt` after the state before the publication.
-/

namespace ProverAsm.Runtime.X64.DispSite

open NativeRustcX64 NativeRustcX64.Sym
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverX64V3Clmul.Runtime

public section

variable [Host] {C : SiteC} {k : Nat} {rt : Runtime} {Sd : Nat} {σ σ1 : RtState} {T : Nat} {pool wp cell F : BitVec 64} {sc : Scratches}
  {l1 : Nat → BitVec 64 × Nat} {s : MachineData} {st : MachineState} {job : Job} {J : BitVec 64 → Prop} {eff : Claim → DataMem → DataMem}
  {Wr : BitVec 64 → Prop}

<<<<<<< HEAD
/-- **The step of the runtime and the pool**, for any job: the pool was ready before the site, and no worker's line has a byte that the pool or a worker uses. -/
theorem SiteTo.dispatchRt {End : MachineData → DataMem → RtState → (Nat → BitVec 64 × Nat) → Prop}
    (E : SiteTo C k rt T pool wp cell sc F Sd sc.lines σ J End Wr s σ1 l1 st) (hT : 2 ≤ T)
||||||| 98db9c5866
/-- **The step of the runtime and the pool**: the pool was ready before the site, and no worker's line has a byte that the pool or a worker uses. -/
theorem SiteEnd.dispatchRt (E : SiteEnd C k rt T pool wp cell sc F Sd sc.lines σ job J eff Wr s σ1 l1 st) (hT : 2 ≤ T)
=======
/-- **The step of the runtime and the pool**, from what a site's end says of them: the pool was ready before the site, and no worker's line has a byte that the pool or a worker uses. -/
theorem rt_of (step : RtStep rt T sc.tbs sc.off σ sc.lines σ1 l1 s st.data) (idle : 2 ≤ T → PoolIdle pool wp T st.data.dmem)
    (statics : ∀ q, DispatchStatics cell q ∨ InRange (addrOf globalPanicCountLabel) 8 q → st.data.dmem.get? q = s.dmem.get? q) (woken : 2 ≤ T → Woken T wp σ.thr s.dmem st.data.dmem)
    (ids : WorkerIdsSet T wp sc.tbs s.dmem → WorkerIdsSet T wp sc.tbs st.data.dmem) (arr0 : 2 ≤ T → ∀ q, InRange wp workerBytes q → st.data.dmem.get? q = s.dmem.get? q)
>>>>>>> 8aa2952f0c
    (hP : PoolReady σ T pool wp cell sc s.dmem)
    (hline : ∀ i < T, ∀ q, InRange (lineBlock (sc.lines i)).1 (lineBlock (sc.lines i)).2 q → ¬ PoolMem pool wp T s.dmem q)
    (hthr : ∀ i, 0 < i → i < T → ∀ j < T, (σ.thr i, threadBytes) ≠ lineBlock (sc.lines j)) :
    DispatchRt rt σ σ1 pool wp cell T sc [] l1 s st.data := by
  obtain ⟨g1, g2, g3, g4, g5, g6, g7⟩ := step
  have hready : PoolReady σ1 T pool wp cell { sc with lines := l1 } st.data.dmem :=
    PoolReady.carry (sc := sc) (lines' := l1) hP g7 g1.2.1 g1.2.2 g2
      (fun b hb ⟨q, hq, hm⟩ ↦ g4 b hb fun i hi e ↦ hline i hi q (e ▸ hq) hm)
      (fun i h0 hi ↦ g4 _ ((hP.1.2.2.2.2.2.2.1 (by omega)).2.2.2 i h0 hi).1 (hthr i h0 hi))
      (fun hT ↦ ⟨(idle hT).lock, (idle hT).panicLock, (idle hT).payload, (idle hT).workers, (idle hT).len, (idle hT).closed⟩)
      (fun q hq ↦ hq.elim (fun hq ↦ statics q (.inl hq)) fun hq ↦ hq.elim (fun hq ↦ statics q (.inr hq)) fun hq ↦ arr0 hq.1 q hq.2)
      woken ids
  refine ⟨g1, fun b hb hn _ ↦ g4 b hb fun i hi e ↦ hn (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, e.symm⟩), hready,
    fun q hq ↦ PoolMem.back woken arr0 hq,
    fun i hi q hq ↦ .inl (g3 i hi q hq), fun b hb hn q hq ↦ .inl (g6 b hb hn q hq), fun q hq ↦ ?_, g7⟩
  refine (g5 q hq).imp_right fun hx ↦ hx.imp_right fun ⟨i, hi, hx⟩ ↦ ⟨_, ?_, hx⟩
  exact List.mem_append_right _ (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩)

<<<<<<< HEAD
/-- `SiteTo.dispatchRt` for a job of effects. -/
theorem SiteEnd.dispatchRt (E : SiteEnd C k rt T pool wp cell sc F Sd sc.lines σ job J eff Wr s σ1 l1 st) (hT : 2 ≤ T)
    (hP : PoolReady σ T pool wp cell sc s.dmem)
    (hline : ∀ i < T, ∀ q, InRange (lineBlock (sc.lines i)).1 (lineBlock (sc.lines i)).2 q → ¬ PoolMem pool wp T s.dmem q)
    (hthr : ∀ i, 0 < i → i < T → ∀ j < T, (σ.thr i, threadBytes) ≠ lineBlock (sc.lines j)) :
    DispatchRt rt σ σ1 pool wp cell T sc [] l1 s st.data :=
  SiteTo.dispatchRt (J := fun _ ↦ False) (End := fun _ _ _ _ ↦ True)
    { E with ends := ⟨s, st.data.dmem, trivial, fun _ h ↦ h.elim, fun _ h ↦ h.elim, fun _ h ↦ h.elim, fun _ h ↦ h, fun _ _ ↦ rfl⟩ } hT hP hline hthr

||||||| 98db9c5866
=======
/-- `rt_of` at the end of a job of effects. -/
theorem SiteEnd.dispatchRt (E : SiteEnd C k rt T pool wp cell sc F Sd sc.lines σ job J eff Wr s σ1 l1 st) (_ : 2 ≤ T)
    (hP : PoolReady σ T pool wp cell sc s.dmem)
    (hline : ∀ i < T, ∀ q, InRange (lineBlock (sc.lines i)).1 (lineBlock (sc.lines i)).2 q → ¬ PoolMem pool wp T s.dmem q)
    (hthr : ∀ i, 0 < i → i < T → ∀ j < T, (σ.thr i, threadBytes) ≠ lineBlock (sc.lines j)) :
    DispatchRt rt σ σ1 pool wp cell T sc [] l1 s st.data :=
  rt_of E.step (fun _ ↦ E.idle) E.statics (fun _ ↦ E.woken) E.ids (fun _ ↦ E.arr0) hP hline hthr

>>>>>>> 8aa2952f0c
end

#guard_axioms ProverAsm.Runtime.X64.DispSite.SiteTo.dispatchRt
#guard_axioms ProverAsm.Runtime.X64.DispSite.SiteEnd.dispatchRt

end ProverAsm.Runtime.X64.DispSite

module

public import ProverX64V3Clmul.Pool.Leaves.Head
public import ProverX64V3Clmul.Pool.Leaves.Arith

/-!
# `build_leaves`' trampoline: an edge between cuts, in general

`Ok.edge`: `At2.next` for an edge between two cuts whose first region is the frame and whose dirty
range is the frame's `[0, fsz)`, the leaf writing only the frame. `Ok.leaf`: what a leaf that
writes only the frame keeps (the runtime, the output, the inputs, so what the job reads).

The values of the executor's tests (`ult_eval`, `eq_eval`) and loads (`load_usize`).
-/

namespace ProverX64V3Clmul.Pool.Leaves

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Contract.Bus.BalanceCallees ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverX64V3Clmul.Bus.BuildLeavesClosure8Closure0

public section

/-- A ghost `σ` does not give. -/
theorem gOf_var [Kraken.Labels] {σ : List (Nat × Sym)} {env : Env} {j : Nat} (h : σ.lookup j = none) :
    gOf σ env j = env.vars j := by
  simp only [gOf, sv, h, Option.getD_none, Sym.eval]

/-- A ghost `σ` gives. -/
theorem gOf_some [Kraken.Labels] {σ : List (Nat × Sym)} {env : Env} {j : Nat} {e : Sym}
    (h : σ.lookup j = some e) : gOf σ env j = e.eval env := by
  simp only [gOf, sv, h, Option.getD_some]

theorem base_of [Host] {c : Cut2} {k r j n : Nat} {g : Nat → BitVec 64} {d : MachineData}
    (h : c.rs[r]? = some (j, n)) : (c.envAt k g d).base r = g j := by
  show ((c.regions g)[r]?.map (·.1)).getD 0 = g j
  rw [Cut.regions_get, h]; rfl

theorem regions_of [Host] {c : Cut2} {k r j n : Nat} {g : Nat → BitVec 64} {d : MachineData}
    (h : c.rs[r]? = some (j, n)) : (c.envAt k g d).regions[r]? = some (g j, n) := by
  show (c.regions g)[r]? = _
  rw [Cut.regions_get, h]; rfl

theorem lookup_none_of {σ : List (Nat × Sym)} {j : Nat} (h : j ∉ σ.map Prod.fst) : σ.lookup j = none := by
  induction σ with
  | nil => rfl
  | cons q σ ih =>
    obtain ⟨a, b⟩ := q
    simp only [List.map_cons, List.mem_cons, not_or] at h
    simp only [List.lookup]
    rw [show (j == a) = false from beq_eq_false_iff_ne.mpr h.1]
    exact ih h.2

theorem ult_eval (a b : BitVec 64) : CmpOp.apply .ult .W64 a b = decide (a.toNat < b.toNat) := by
  simp only [CmpOp.apply, low_W64, BitVec.ult]

theorem eq_eval (a b : BitVec 64) : CmpOp.apply .eq .W64 a b = decide (a = b) := by
  simp only [CmpOp.apply, low_W64]
  by_cases h : a = b <;> simp [h]

theorem ofNat_toNat' (a : BitVec 64) : BitVec.ofNat 64 a.toNat = a := by
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]

section
variable [Host] {k : Nat} {x : Ctx}

/-- A region that is read only, of input bytes. -/
theorem InRun.ro {ρ : RunCfg} (hρ : InRun ρ x) {d : DataMem} {ro : List Nat} {r n : Nat} {b b' : BitVec 64} (hr : r ∈ ro) (e : b = b')
    (h : ∀ i < n, x.y.inputs (b' + BitVec.ofNat 64 i)) : ∀ i < n, ρ.Rd d (b + BitVec.ofNat 64 i) ∧ (r ∉ ro → ρ.Wr d (b + BitVec.ofNat 64 i)) :=
  roIn hr fun i hi ↦ by rw [e]; exact hρ.inp _ _ (h i hi)

/-- **A cut's regions are the run's**, given its regions after the common ones: the frame is the claim's stack's, the others are read only. -/
theorem InRun.cut {ρ : RunCfg} (hρ : InRun ρ x) (hx : Ok x) {c : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k x.m0 fsz x.Out NoH c P g st (rtRel x.σ0.own)) {l : List (Nat × Nat)} (hrs : c.rs = rs4 ++ l) (h1 : 1 ∈ c.ro) (h2 : 2 ∈ c.ro) (h3 : 3 ∈ c.ro)
    (hl : c.labels = labsAt) {d : DataMem} (hin : RegsIn (ρ.Rd d) (ρ.Wr d) c.ro 4 (l.map fun p ↦ (g p.1, p.2))) : c.In (ρ.Rd d) (ρ.Wr d) g := by
  have h17 : g 17 = x.fb := hA.fixed.base_eq
  have h5 : g 5 = x.y.data := (hA.fixed.regs .rdi).trans hx.rdi
  have hb : ∀ r, ((c.envAt k g st.data).base r) = ((((rs4 ++ l).map fun p ↦ (g p.1, p.2))[r]?).map (·.1)).getD 0 := fun r ↦ by
    show (((c.regions g)[r]?).map (·.1)).getD 0 = _
    unfold Cut.regions; rw [hrs]
  have h18 : g 18 = gotAddr "memcpy" := by
    have := hA.m.labels (gotLabel "memcpy") 2 (by show List.lookup _ c.labels = _; rw [hl]; rfl)
    rwa [hb 2] at this
  have h19 : g 19 = addrOf oneL := by
    have := hA.m.labels oneL 3 (by show List.lookup _ c.labels = _; rw [hl]; rfl)
    rwa [hb 3] at this
  have h0 : RegsIn (ρ.Rd d) (ρ.Wr d) c.ro 0 (c.regions g) := by
    unfold Cut.regions
    rw [hrs]
    exact ⟨rwIn fun i hi ↦ by show ρ.Rd d (g 17 + _) ∧ ρ.Wr d (g 17 + _); rw [h17]; exact hρ.acc.stk _ _ (hρ.stk _ (hx.frameByte hi).2), hρ.ro h1 h5 fun i hi ↦ hx.dataIn hi,
      roIn h2 fun i hi ↦ by show ρ.Rd d (g 18 + _); rw [h18]; exact hρ.acc.got d _ memcpy_mem (by decide) _ (inRange_at _ hi), hρ.ro h3 h19 fun i hi ↦ hx.oneIn hi, hin⟩
  intro r b n hb i hi
  have := h0.get r b n hb i hi
  rwa [Nat.zero_add] at this

/-- **An edge between frame cuts.** -/
theorem frameEdge {A B : Cut2} {P P' : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
    {st st' : MachineState} (hA : At2 k x.m0 fsz x.Out NoH A P g st (rtRel x.σ0.own))
    (hA0 : A.rs[0]? = some (17, fsz + 8)) (hAd : ∀ q ∈ A.dirty, q.1 = 0 ∧ q.2.2 ≤ fsz)
    {S : SState} (hm : Match (A.envAt k g st.data) S st'.data) (hpc : st'.pc = Host.addrOf (k + B.i))
    {σ : List (Nat × Sym)} {p : Nat} (hok : edgeOk2 σ A B p S limF = true)
    (hB0 : B.rs[0]? = some (17, fsz + 8)) (hBd : B.dirty = [(0, 0, fsz)])
    (hfr : Fresh2 x.m0 st'.data x.Out B (gOf σ (A.envAt k g st.data)) p)
    (hal : ∀ q ∈ B.aliases, q.1.eval (B.envAt k (gOf σ (A.envAt k g st.data)) st'.data) =
      (B.envAt k (gOf σ (A.envAt k g st.data)) st'.data).base q.2.1 + BitVec.ofInt 64 q.2.2)
    (hbd : ∀ q ∈ B.bounds,
      (q.1.eval (B.envAt k (gOf σ (A.envAt k g st.data)) st'.data)).toNat < q.2)
    (hP : P' (gOf σ (A.envAt k g st.data)) st'.data) :
    At2 k x.m0 fsz x.Out NoH B P' (gOf σ (A.envAt k g st.data)) st' (rtRel x.σ0.own) := by
  have hσ : σ.all (fun q => decide (18 ≤ q.1)) = true := by
    simp only [edgeOk2, Bool.and_eq_true] at hok
    exact hok.1.1.1.1.1.1.1.1
  have h17 : gOf σ (A.envAt k g st.data) 17 = g 17 := by
    simp only [gOf, fixed_sv hσ (by decide : 17 < 18)]; rfl
  refine hA.next hm hpc hok hfr hal hbd (fun a h ↦ ?_) hP
  rcases h with h | h
  · exact .inl <| cov_frame hA0 hB0 hBd h17 (fun q hq ↦ by
      rcases List.mem_append.mp hq with hq | hq
      · exact hAd q hq
      · simp only [List.mem_singleton] at hq; subst hq; exact ⟨rfl, le_rfl⟩) h
  · exact h.elim

/-- **What a leaf writing only the frame keeps**: the runtime, the output's bytes, the inputs. -/
theorem Ok.leaf (hx : Ok x) {c : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st : MachineState} (hA : At2 k x.m0 fsz x.Out NoH c P g st (rtRel x.σ0.own))
    (hd : c.dirty = [(0, 0, fsz)] ∨ c.dirty = []) (hr0 : c.rs[0]? = some (17, fsz + 8))
    {S : SState} {d' : MachineData} (hm : Match (c.envAt k g st.data) S d')
    (hw : writesWithin S limF = true) :
    SameOutside st.data.dmem d'.dmem (scratchRet x.m0 x.S) ∧ Kept st.data.dmem d'.dmem ∧
      (∀ p, x.y.inputs p → d'.dmem.get? p = x.m0.dmem.get? p) ∧ x.y.ReadsAt d'.dmem := by
  obtain ⟨hs, hk⟩ := hx.frameWrites hA hr0 hm hw
  have hin : ∀ p, x.y.inputs p → d'.dmem.get? p = x.m0.dmem.get? p := fun p hp ↦ by
    rw [hs p fun h ↦ (hx.inputOff hp).2.1 h]
    refine hA.frame p fun h ↦ ?_
    rcases h with h | h | h | h
    · obtain ⟨q, hq, b, sz, hb, h1, h2⟩ := h
      rcases hd with hd | hd <;> rw [hd] at hq
      · simp only [List.mem_singleton] at hq
        subst hq
        obtain ⟨rfl, rfl⟩ := region0 hr0 hb
        have h17 : g 17 = x.fb := by
          have := hA.fixed.base
          simp only [Ctx.fb, Ctx.rsp0]
          rw [← this, BitVec.add_sub_cancel]
        rw [h17] at h1 h2
        exact (hx.inputOff hp).2.1 (hx.frameRet (by simp only at h1; omega) (by simp only at h2; omega))
      · cases hq
    · exact h
    · exact hx.inputNotOut hp h
    · have := (hx.inputOff hp).1
      unfold Unm at h
      rw [Option.isNone_iff_eq_none.mp h] at this
      cases this
  exact ⟨hs, hk, hin, hx.reads hin⟩

end

end

end ProverX64V3Clmul.Pool.Leaves

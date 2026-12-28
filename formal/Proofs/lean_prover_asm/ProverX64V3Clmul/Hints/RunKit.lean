module

public import ProverX64V3Clmul.Runtime.Ghost.Cfg
public import ProverX64V3Clmul.KeccakGkr.Frame
public import Elf.X64.Sym.Cfg.AccRo

/-!
# The bytes of a run, for `cpu::hints`' functions (x86-64)

The proofs of `cpu::hints` run under a `RunCfg` (`Runtime/Ghost/Cfg.lean`), so that one proof gives the sequential run and a
claim's. Here is what they take of it at each cut and call:

- `Mine`: the bytes that the run may read and write in every memory; the stack (`stk_mine`) and the caller's own;
- `OkW`: a run that may write every live block, so the run of a function that allocates and frees; `live_rw`: the bytes of a live
  block of it; `got_rd`: the GOT slots;
- `OnStk.below`: the callee's stack at a call;
- `run_blk`, `run_blkRo`: one block, all its regions written or those of `ro` only read;
- `FnS`: a contract whose run may stop; `At2.callRS`: its call from a cut.
-/

namespace ProverAsm.Runtime

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.KeccakGkr (toNat_sub_of_le scratchRet_iff)

@[expose] public section

/-- **The run may read and write the byte `q`**, in every memory. -/
def RunCfg.Mine (C : RunCfg) (q : BitVec 64) : Prop := ∀ d, C.Rd d q ∧ C.Wr d q

/-- **The bytes `[b, b + n)` are the run's to read, and to write unless `ro`**, in the memory `d`. -/
def RunCfg.Has (C : RunCfg) (d : DataMem) (ro : Prop) (b : BitVec 64) (n : Nat) : Prop :=
  ∀ i < n, C.Rd d (b + BitVec.ofNat 64 i) ∧ (¬ ro → C.Wr d (b + BitVec.ofNat 64 i))

/-- **The regions `rs` are the run's**, those of `ro` only to read. -/
def RunCfg.HasAll (C : RunCfg) (d : DataMem) (ro : List Nat) (rs : List (BitVec 64 × Nat)) : Prop :=
  ∀ (r : Nat) (b : BitVec 64) (n : Nat), rs[r]? = some (b, n) → C.Has d (r ∈ ro) b n

/-- **A contract with `S` bytes of stack whose run returns or reaches `Stp`**, under the run `C`. -/
def RunCfg.FnS (C : RunCfg) (Stp : MachineState → Prop) (S : Nat) (entry : Int64) (P : MachineData → Prop)
    (Q : MachineData → MachineData → Prop) : Prop :=
  ∀ m, P m → C.OnStk S m → Eventually C.tr (fun st ↦ (st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ Q m st.data) ∨
    Stp st) ⟨m, entry⟩

end

public section

variable {C : RunCfg}

theorem RunCfg.Ok.stk_mine [Host] (hC : C.Ok) {q : BitVec 64} (h : C.Stk q) : C.Mine q := fun d ↦ hC.stk d q h

/-- **A run that may write every live block**: no byte is frozen. It is what a function that writes, grows or frees a live block
needs. -/
structure RunCfg.OkW [Host] (C : RunCfg) : Prop extends C.Ok where
  thaw : ∀ d q, ¬ C.Frozen d q

/-- The program's own run writes every live block. -/
theorem RunCfg.OkW.seq [Host] {rt : Runtime} (h : (seqCfg rt).Ok) : (seqCfg rt).OkW := ⟨h, fun _ _ h ↦ h⟩

/-- **A byte of a live block.** -/
theorem RunCfg.OkW.live_rw [Host] (hC : C.OkW) {σ : RtState} {d : DataMem} (hi : C.rt.Inv σ d) (hl : LiveApart σ d) {b : BitVec 64}
    {n : Nat} (hb : (b, n) ∈ σ.live) {q : BitVec 64} (hq : InRange b n q) : C.Rd d q ∧ C.Wr d q :=
  (hC.live σ d hi hl q ⟨(b, n), hb, hq⟩).imp_right (· (hC.thaw d q))

/-- **A callee's stack is the run's**: RSP `j` below the caller's, `S + j` of the caller's `T` bytes. -/
theorem RunCfg.OnStk.below {T S j : Nat} {m0 m : MachineData} (h : C.OnStk T m0) (hr : rspOf m = rspOf m0 - BitVec.ofNat 64 j)
    (hS : S + j ≤ T) (hT : T ≤ (rspOf m0).toNat) (htop : (rspOf m0).toNat + 8 ≤ 2 ^ 64) : C.OnStk S m := fun p hp ↦ by
  have hrm : (rspOf m).toNat = (rspOf m0).toNat - j := by rw [hr]; exact toNat_sub_of_le (by omega)
  refine h p ?_
  rw [scratchRet_iff (by rw [hrm]; omega) (by rw [hrm]; omega), hrm] at hp
  rw [scratchRet_iff hT htop]
  omega

theorem RunCfg.HasAll.nil {d : DataMem} {ro : List Nat} : C.HasAll d ro [] := fun _ _ _ h ↦ by simp at h

/-- The regions of a block, one at a time from the last: region `r` is the head of what is left. -/
theorem RunCfg.HasAll.cons {d : DataMem} {ro : List Nat} {b : BitVec 64} {n : Nat} {rs : List (BitVec 64 × Nat)}
    (h : C.Has d (0 ∈ ro) b n) (hs : C.HasAll d (ro.filterMap fun r ↦ if r = 0 then none else some (r - 1)) rs) :
    C.HasAll d ro ((b, n) :: rs) := fun r b' n' hb ↦ by
  cases r with
  | zero => obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb); exact h
  | succ r =>
    refine fun i hi ↦ ((hs r b' n' (by simpa using hb)) i hi).imp_right fun h hr ↦ h fun hm ↦ hr ?_
    obtain ⟨a, ha, he⟩ := List.mem_filterMap.mp hm
    split at he
    · cases he
    · obtain rfl : a = r + 1 := by have := Option.some.inj he; omega
      exact ha

theorem RunCfg.Has.of_mine {d : DataMem} {ro : Prop} {b : BitVec 64} {n : Nat} (h : ∀ i < n, C.Mine (b + BitVec.ofNat 64 i)) :
    C.Has d ro b n := fun i hi ↦ ⟨(h i hi d).1, fun _ ↦ (h i hi d).2⟩

theorem RunCfg.Has.of_rd {d : DataMem} {ro : Prop} {b : BitVec 64} {n : Nat} (hr : ro)
    (h : ∀ i < n, C.Rd d (b + BitVec.ofNat 64 i)) : C.Has d ro b n := fun i hi ↦ ⟨h i hi, fun hn ↦ absurd hr hn⟩

/-- A live block. -/
theorem RunCfg.OkW.has_live [Host] (hC : C.OkW) {σ : RtState} {d : DataMem} (hi : C.rt.Inv σ d) (hl : LiveApart σ d) {ro : Prop}
    {b : BitVec 64} {n : Nat} (hb : (b, n) ∈ σ.live) : C.Has d ro b n := fun i hj ↦ by
  have := hC.live_rw hi hl hb (inRange_lt hj)
  exact ⟨this.1, fun _ ↦ this.2⟩

/-- A GOT slot, to read. -/
theorem RunCfg.Ok.has_got [Host] (hC : C.Ok) {d : DataMem} {l : Label} (hl : l ∈ runtimeSyms) (hne : l ≠ "__tls_get_addr") {ro : Prop}
    (hr : ro) : C.Has d ro (gotAddr l) 8 := .of_rd hr fun _ hi ↦ hC.got d l hl hne _ (inRange_lt hi)

/-- **One block of the program under the run `C`**, its environment's regions the run's to read and write. -/
theorem run_blk [Host] (hC : C.Ok) {ds : List Directive} {k : Nat} {S S' : SState} {ex : Exit} {env : Env} {st : MachineState}
    {R : MachineState → Prop} (hk : ds.IsInfixAt Host.prog k) (hx : exec ds S = some (S', ex)) (hwf : env.WF)
    (hin : C.HasAll st.data.dmem [] env.regions) (hret : ∀ l, ex = .call l → env.ret = (Host.addrOf (k + ds.length)).toBitVec)
    (hpc : st.pc = Host.addrOf k) (hm : Match env S st.data)
    (cont : ∀ st', Match env S' st'.data → PcOk env ex (Host.addrOf (k + ds.length)) st' → st'.data.df = st.data.df →
      Eventually C.tr R st') : Eventually C.tr R st :=
  Eventually.bindR (hC.run st _ (exec_atAcc (R := fun st' ↦ Match env S' st'.data ∧ PcOk env ex (Host.addrOf (k + ds.length)) st')
    hk hx hwf.toWFRo hret hpc hm (fun r b n h i hi ↦ (hin r b n h i hi).1)
    (fun r b n h _ i hi ↦ (hin r b n h i hi).2 List.not_mem_nil) fun _ h1 h2 ↦ .done _ ⟨h1, h2⟩))
    fun st' h ↦ cont st' h.1 h.2 (h.1.df.trans hm.df.symm)

/-- **One block that only reads the regions `ro`** (`hx`: the executor refuses a store to them). -/
theorem run_blkRo [Host] (hC : C.Ok) (ro : List Nat) {ds : List Directive} {k : Nat} {S S' : SState} {ex : Exit} {env : Env} {st : MachineState}
    {R : MachineState → Prop} (hk : ds.IsInfixAt Host.prog k)
    (hx : exec ds { S with roRegions := ro } = some ({ S' with roRegions := ro }, ex) ∧ S'.roRegions = [])
    (hwf : env.WF) (hr0 : env.roRegions = [])
    (hin : C.HasAll st.data.dmem ro env.regions) (hret : ∀ l, ex = .call l → env.ret = (Host.addrOf (k + ds.length)).toBitVec)
    (hpc : st.pc = Host.addrOf k) (hm : Match env S st.data)
    (cont : ∀ st', Match env S' st'.data → PcOk env ex (Host.addrOf (k + ds.length)) st' → st'.data.df = st.data.df →
      Eventually C.tr R st') : Eventually C.tr R st := by
  refine Eventually.bindR (hC.run st _ (exec_atAcc (env := { env with roRegions := ro })
    (R := fun st' ↦ Match { env with roRegions := ro } { S' with roRegions := ro } st'.data ∧
      PcOk { env with roRegions := ro } ex (Host.addrOf (k + ds.length)) st')
    hk hx.1 (hwf.toWFRo.withRo (by rw [hr0]; exact fun _ h ↦ absurd h List.not_mem_nil)) hret hpc hm.withRo
    (fun r b n h i hi ↦ (hin r b n h i hi).1) (fun r b n h hr i hi ↦ (hin r b n h i hi).2 hr) fun _ h1 h2 ↦ .done _ ⟨h1, h2⟩))
    fun st' h ↦ cont st' ?_ ?_ (h.1.df.trans hm.df.symm)
  · have hS' : S'.roRegions = env.roRegions := hx.2.trans hr0.symm
    have := h.1.withRo (ro := env.roRegions)
    rw [← hS'] at this
    have e : ({ { env with roRegions := ro } with roRegions := S'.roRegions } : Env) = env := by rw [hS']
    exact e ▸ this
  · have := h.2
    cases ex <;> simpa only [PcOk, eval_withRo, evalB_withRo] using this

/-- **`At2.callS` under any step relation**: the callee's run returns, to the cut `B`, or reaches `Stp`. -/
theorem At2.callRS [Host] {tr : MachineState → (MachineState → Prop) → Prop} {k : Nat} {m0 : MachineData} {fsz : Nat}
    {Out : BitVec 64 → Prop} {H H' : (Nat → BitVec 64) → BitVec 64 → Prop} {A B : Cut2} {P P' : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st : MachineState} {S : SState} {rel : Option (BitVec 64 → Prop)} {Stp : MachineState → Prop}
    (hA : At2 k m0 fsz Out H A P g st rel) {st1 : MachineState} (hm : Match (A.envAt k g st.data) S st1.data) {i : Nat}
    {Qc : MachineData → MachineData → Prop} {l : Label} (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.call l i))
    {Pc : MachineData → Prop}
    (hspec : ∀ m, Pc m → Eventually tr (fun st ↦ (st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ Qc m st.data) ∨ Stp st)
      ⟨m, Kraken.Labels.label! l⟩) (hPc : Pc st1.data)
    (hi : B.i = i) {σ : List (Nat × Sym)} {res : List (Reg64 × Nat)} {resM : List (Nat × Nat × Nat)} {p : Nat}
    {lim clim : List (Nat × Nat × Nat)} {cp : List (Nat × Nat × Nat)} {Rc : BitVec 64 → Prop}
    (hok : callOk2 σ res resM A B p S lim clim cp = true)
    (hB : ∀ st2 : MachineState, Qc st1.data st2.data →
      CallEff (A.envAt k g st.data) Out m0 B (gC σ res resM (A.envAt k g st.data) st2.data) p clim
        Rc st1.data st2.data rel ∧
      (∀ c ∈ cp, ∀ j < c.2.2, st2.data.dmem.get?
        ((B.envAt k (gC σ res resM (A.envAt k g st.data) st2.data) st2.data).base c.1 +
          BitVec.ofNat 64 j) =
        st1.data.dmem.get? ((A.envAt k g st.data).base c.2.1 + BitVec.ofNat 64 j)) ∧
      Fresh2 m0 st2.data Out B (gC σ res resM (A.envAt k g st.data) st2.data) p ∧
      (∀ q ∈ B.aliases,
        q.1.eval (B.envAt k (gC σ res resM (A.envAt k g st.data) st2.data) st2.data) =
        (B.envAt k (gC σ res resM (A.envAt k g st.data) st2.data) st2.data).base q.2.1 +
          BitVec.ofInt 64 q.2.2) ∧
      (∀ q ∈ B.bounds,
        (q.1.eval (B.envAt k (gC σ res resM (A.envAt k g st.data) st2.data) st2.data)).toNat <
          q.2) ∧
      (∀ a, InLim (A.envAt k g st.data) (A.dirty ++ lim ++ clim) a ∨ H g a →
        InLim (B.envAt k (gC σ res resM (A.envAt k g st.data) st2.data) st2.data) B.dirty a ∨
          H' (gC σ res resM (A.envAt k g st.data) st2.data) a ∨ Out a ∨ Unm m0 a) ∧
      P' (gC σ res resM (A.envAt k g st.data) st2.data) st2.data) :
    Eventually tr (fun st2 ↦ At2 k m0 fsz Out H' B P' (gC σ res resM (A.envAt k g st.data) st2.data) st2 rel ∨ Stp st2) st1 :=
  call_leafSR hpc hspec hPc (fun _ hpc2 hsp2 hq ↦ .done _ (.inl (At2.call_result hA hm hi hok hpc2 hsp2 hq hB)))
    fun _ h ↦ .done _ (.inr h)

/-- **A call from a block's exit whose callee may stop.** -/
theorem fnS_then [Host] {env : Env} {l : Label} {next : Int64} {st : MachineState} {Stp : MachineState → Prop} {S : Nat}
    {P : MachineData → Prop} {Q : MachineData → MachineData → Prop} {R : MachineState → Prop} (hpc : PcOk env (.call l) next st)
    (hspec : C.FnS Stp S (Kraken.label! l) P Q) (hP : P st.data) (hstk : C.OnStk S st.data)
    (cont : ∀ st', st'.pc = next → rspOf st'.data = rspOf st.data + 8#64 → Q st.data st'.data → Eventually C.tr R st')
    (hstop : ∀ st', Stp st' → Eventually C.tr R st') : Eventually C.tr R st := by
  obtain ⟨m, pc⟩ := st
  obtain ⟨h1, h2⟩ := hpc
  simp only at h1
  subst h1
  exact Eventually.bindR (hspec m hP hstk) fun st' h ↦ h.elim (fun h ↦ cont st' (h.1.trans h2) h.2.1 h.2.2) (hstop st')

end

end ProverAsm.Runtime

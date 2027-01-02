module

public import ProverAsm.Whir.Rec.Weights.GlueChunks
public import ProverAsm.Whir.Rec.Sparse.Walks2
public import ProverAsm.Whir.Open.Calls.DispAlloc
public import ProverAsm.Whir.Rec.Commit.SumAll
import all ProverAsm.Whir.Rec.Sparse.Walks2
import ProverAsm.Whir.Rec.Commit.SlotsNew
import ProverAsm.Whir.Rec.Commit.Sum58Walk
import ProverAsm.Whir.Open.Free
import ProverAsm.Whir.Open.Calls.Body
import ProverAsm.Commit.X64.Keep.PlanArith
import ProverAsm.Heavy

/-!
# The sparse arm's jobs: the code around a dispatch (x86-64)

Both jobs of the arm have their closure's data at `3136(%rsp)`. The lemmas take the walks as hypotheses, so they serve both sites.

- `job_enter`: `IN_TASK` is set. `job_go`: the closure is called for all tasks. `job_leave`: `IN_TASK` is clear again.
- `job_end`: what stays from before the job, and the job's bytes after it.
-/

namespace ProverAsm.Whir.Rec.Sparse

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Whir
open ProverAsm.Statement.Whir ProverAsm.Statement.Whir.X64 ProverAsm.Whir.Rec.Kit ProverAsm.Whir.Rec.Commit ProverAsm.Whir.Rec.Weights
open ProverAsm.Whir.Open (FrLow itAt Lead one_eq own_live own_eq Dispatched)
open ProverAsm.Runtime.X64.DispSite
open ProverAsm.Commit.X64.Keep (add_nat ult_nat)
open LeanVM.Parameters LeanVM.Protocol.Verifier LeanVM.Prover

set_option linter.unusedSectionVars false

@[expose] public section

/-- The ghosts of the code around a job. -/
def gS [Kraken.Labels] (m0 : MachineData) (tb : BitVec 64) (perf eff t : Nat) : Nat → BitVec 64
  | 17 => rspOf m0 - BitVec.ofNat 64 (recFrame + 8)
  | 30 => addrOf topologyLabel
  | 31 => itAt tb
  | 23 => BitVec.ofNat 64 perf
  | 24 => BitVec.ofNat 64 eff
  | 20 => BitVec.ofNat 64 t
  | _ => 0

/-- What the leaves are of the code that sets `IN_TASK`, calls the closure and clears `IN_TASK`. R12 stays. -/
def sOk (S : SState) : Bool := writesWithin S [(2, 0, 1)] && S.reg .rsp == some (.ptr 0 8) && S.reg .r14 == some (.var 20) && S.reg .r12 == some (.reg .r12)
def cOk (S : SState) : Bool := writesWithin S [(0, 0, 8)] && S.reg .rsp == some (.ptr 0 0) && S.reg .rdi == some (.ptr 0 3144) && S.reg .rsi == some (.lit 0) && S.reg .r12 == some (.reg .r12)
def eOk (S : SState) : Bool := writesWithin S [(1, 0, 1)] && S.reg .rsp == some (.ptr 0 8) && findWrite 1 0 S.mem == some (.lit 0, 0) && S.reg .r12 == some (.reg .r12)

end

public section

theorem site_leaves : sOk uS1.S0 = true ∧ sOk uS1.S1 = true ∧ cOk uC1.S1 = true ∧ eOk uE1.S0 = true ∧ sOk uS2.S0 = true ∧ cOk uC2.S0 = true ∧ eOk uE2.S0 = true ∧ eOk uE3.S0 = true := by
  decide +kernel

section
variable [Host] {rt : Runtime} {S : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {blocks : List (BitVec 64 × Nat)} {ps : BitVec 64}
  {m0 : MachineData} {lines' : Nat → BitVec 64 × Nat} {own : List (BitVec 64 × Nat)} {k t : Nat} {s0 st : MachineState} {R : MachineState → Prop}

variable (H : Home rt S σ T pool wp tb cell sc blocks ps m0) (hAr : Args σ T pool wp tb cell sc blocks ps m0 8) (hS : recFrame + 8 ≤ S)
include H hAr hS

/-- **`IN_TASK` is set** (directive `i`). `hv`: each way the code goes, and the number of the threads on the pool's. -/
theorem job_enter {i lone pub : Nat} {jt : List (Nat × Nat)} {cuts : List Nat} {lv : List Leaf} (hw : run recCode jt cuts (atS i).i (atS i).S = some lv)
    (hv : ∀ lf ∈ lv, sOk lf.S = true ∧ ((∃ c S0, lf = ⟨c, S0, .at lone⟩) ∨ ∃ c S0, lf = ⟨c, S0, .at pub⟩ ∧ ∀ {env : Env} {st : MachineState}, BinOp.apply .add .W64 (env.vars 24) (env.vars 23) = BitVec.ofNat 64 T → lf.Holds env k st → 2 ≤ T))
    (hto : ¬ InRange (addrOf topologyLabel) topoBytes (itAt tb)) (hp : Placed recCode k) (hk : CallKept rt S σ T pool wp tb cell sc recFrame blocks ps m0 σ' lines' own st.data)
    (r14 : reg st.data .r14 = BitVec.ofNat 64 t) (w8 : FrWord m0 8 (itAt tb).toNat st.data) (hpc : st.pc = Host.addrOf (k + i)) (hr : Reaches s0 st)
    (cont : ∀ st', Lead m0 recFrame tb st.data st'.data → FrSame m0 recFrame frN [] st.data.dmem st'.data.dmem → reg st'.data .r14 = BitVec.ofNat 64 t → reg st'.data .r12 = reg st.data .r12 → (st'.pc = Host.addrOf (k + pub) ∧ 2 ≤ T ∨ st'.pc = Host.addrOf (k + lone)) → Reaches s0 st' →
      Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  obtain ⟨⟨perf, eff, t1, t2, t3, t4, t5⟩, hro1, -⟩ := topo_readOk H hAr hk
  have hro2 := task_readOk H hAr hS hAr.task hk
  have hap : Apart (addrOf topologyLabel) 20 (itAt tb) 1 := Fragment.apart_of_disjoint (by decide) (by decide) hro1.wrap hro2.wrap fun q h1 h2 ↦ hto (one_eq h2 ▸ h1)
  have hA : Reads (atS i) recFrame 8 S m0 st.data.dmem (gS m0 tb perf eff t) [(addrOf topologyLabel, 20), (itAt tb, 1)] := by
    refine ⟨rfl, fun r hr ↦ ?_, List.pairwise_pair.mpr hap, by decide⟩
    rcases List.mem_cons.mp hr with rfl | hr
    · exact hro1
    · obtain rfl := List.mem_singleton.mp hr
      exact hro2
  have e1 : BinOp.apply .add .W64 (BitVec.ofNat 64 eff) (BitVec.ofNat 64 perf) = BitVec.ofNat 64 T := by rw [add_nat, t4, Nat.add_comm]
  refine ro_walk H hAr hA hk hS hp hw hpc ?_ ?_ ?_ ?_ ?_ rfl rfl (allOf_of_forall fun lf hl ↦ ?_) hr (allOf_of_forall fun lf hlf st' hl hr' ↦ ?_)
  · intro q hq
    simp only [atS, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · rw [show (Sym.ptr 0 8) = Sym.ptr 0 ((0 + 8 : Nat) : Int) from rfl, hA.eval_ptr (k := k) 0]
      exact hk.rsp.trans (by unfold slot; simp)
    · exact r14
  · intro w hw hw0
    simp only [atS, topoW, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with (rfl | rfl) | rfl | rfl | rfl
    · refine ⟨rfl, by decide, ?_⟩
      have e : (Sym.ptr 2 0).eval ((atS i).envAt k (gS m0 tb perf eff t) st.data) = itAt tb := by
        show itAt tb + BitVec.ofInt 64 0 = _
        rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
      rw [e]
      exact w8
    all_goals exact absurd hw0 (by decide)
  · intro w hw hw0
    simp only [atS, topoW, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with (rfl | rfl) | rfl | rfl | rfl
    · exact absurd rfl hw0
    · intro i hi
      have hi : i < 1 := hi
      obtain rfl : i = 0 := by omega
      exact (hk.inTask.byte (i := 0) (by decide)).trans rfl
    · intro i hi
      have := known_word (d := st.data) (word_nat t1) hi
      show st.data.dmem.get? (addrOf topologyLabel + BitVec.ofNat 64 (0 + i)) = _
      rw [Nat.zero_add]
      exact this
    · intro i hi
      have := known_word (d := st.data) (word_nat t2) hi
      show st.data.dmem.get? (addrOf topologyLabel + BitVec.ofNat 64 (8 + i)) = _
      rw [BitVec.ofNat_add, ← BitVec.add_assoc]
      exact this
    · intro i hi
      have hi : i < 4 := hi
      have := t3.byte hi
      show st.data.dmem.get? (addrOf topologyLabel + BitVec.ofNat 64 (16 + i)) = _
      rw [BitVec.ofNat_add, ← BitVec.add_assoc]
      refine this.trans ?_
      have h4 : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
      rcases h4 with rfl | rfl | rfl | rfl <;> rfl
  · intro q hq
    simp only [atS, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl
    rfl
  · exact fun p hp' ↦ absurd hp' List.not_mem_nil
  · rcases (hv lf hl).2 with ⟨c, S0, rfl⟩ | ⟨c, S0, rfl, -⟩ <;> exact trivial
  have hwf := hA.wf (k := k) H hAr hk hS
  obtain ⟨hok, hv'⟩ := hv lf hlf
  simp only [sOk, Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨⟨hw, r1⟩, r2⟩, r3⟩ := hok
  obtain ⟨l1, l2, l3⟩ := lead_leaf H hAr hS hA hwf hl (F' := recFrame) (b := 8) rfl hw (fun p hp ↦ by
    obtain rfl := List.mem_singleton.mp hp
    exact .inr ⟨1, rfl, rfl, Nat.le_refl _⟩)
  have rs : rspOf st'.data = rspOf st.data := by
    refine ((hl.1.regs .rsp _ r1).trans ((hA.eval_ptr (k := k) 0).trans ?_)).trans hk.rsp.symm
    unfold slot; simp
  refine cont st' ⟨rs, (hl.1.df.trans rfl).trans hk.df, l3, l1⟩ l2 (hl.1.regs .r14 _ r2) (hl.1.regs .r12 _ r3) ?_ hr'
  rcases hv' with ⟨c, S0, rfl⟩ | ⟨c, S0, rfl, hT⟩
  · exact .inr hl.2.2
  · exact .inl ⟨hl.2.2, hT (env := (atS i).envAt k (gS m0 tb perf eff t) st.data) (st := st') e1 hl⟩

/-- **The body calls the closure itself** (directive `i`), from a state that the code reaches from the cut's state `m1` with writes to its frame and `IN_TASK` only. -/
theorem job_go {m1 : MachineData} {i ret t0 : Nat} {l : Label} {jt : List (Nat × Nat)} {cuts : List Nat} {lv : List Leaf} (hw : run recCode jt cuts (atC i ret).i (atC i ret).S = some lv)
    (hv : ∀ lf ∈ lv, (∃ j, lf.stop = .at j ∧ ∀ {env : Env} {st : MachineState}, env.vars 20 = BitVec.ofNat 64 t0 → ¬ lf.Holds env k st) ∨ ∃ c S0 x, lf = ⟨c, S0, .call l ret⟩ ∧ cOk S0 = true ∧ S0.reg .rdx = some x ∧ ∀ {env : Env}, env.vars 20 = BitVec.ofNat 64 t0 → x.eval env = BitVec.ofNat 64 t)
    (hp : Placed recCode k) (hk : CallKept rt S σ T pool wp tb cell sc recFrame blocks ps m0 σ' lines' own m1) (L : Lead m0 recFrame tb m1 st.data) (ht : t < 2 ^ 64)
    (r14 : reg st.data .r14 = BitVec.ofNat 64 t0) (hpc : st.pc = Host.addrOf (k + i)) (hr : Reaches s0 st)
    (cont : ∀ c, Lead m0 (recFrame + 8) tb m1 { c.data with regs := m1.regs } → FrSame m0 recFrame frN [] st.data.dmem c.data.dmem → SameOutside st.data.dmem c.data.dmem (fun q ↦ FrLow m0 (recFrame + 8) q ∨ q = itAt tb) →
      c.data.df = false → rspOf c.data = rspOf m0 - BitVec.ofNat 64 (recFrame + 8) → reg c.data .rdi = fr m0 3136 → (reg c.data .rsi).toNat = 0 → (reg c.data .rdx).toNat = t → reg c.data .r12 = reg st.data .r12 →
      c.pc = Kraken.label! l → retOf c.data = Host.addrOf (k + ret) → Reaches s0 c → Eventually (step1 Host.exe) R c) : Eventually (step1 Host.exe) R st := by
  let g := gS m0 tb 0 0 t0
  have hA1 : Reads (atC i ret) recFrame 8 S m0 m1.dmem g [] := ⟨rfl, fun _ h ↦ absurd h List.not_mem_nil, .nil, by decide⟩
  have hA : Reads (atC i ret) recFrame 8 S m0 st.data.dmem g [] := ⟨rfl, fun _ h ↦ absurd h List.not_mem_nil, .nil, by decide⟩
  have hwf1 := Reads.wf (k := k) (st := { st with data := m1 }) H hAr hA1 hk hS
  have hwf : ((atC i ret).envAt k g st.data).WFRo := wf_of (fun r hr ↦ by
    obtain rfl := List.mem_singleton.mp hr
    exact ⟨fun i hi ↦ L.kept _ (hwf1.mapped 0 _ _ rfl i hi), hwf1.noWrap 0 _ _ rfl⟩) (List.pairwise_singleton _ _)
  have hrsp : rspOf st.data = slot m0 recFrame 0 := (L.rsp.trans hk.rsp).trans (by unfold slot; simp)
  refine walk_step hp hw hpc hwf (Cut2.match_of (fun q hq ↦ ?_) (fun w hw ↦ absurd hw List.not_mem_nil) (fun p hp' ↦ absurd hp' List.not_mem_nil) (fun p hp' ↦ absurd hp' List.not_mem_nil) (fun p hp' ↦ absurd hp' List.not_mem_nil)
    (fun p hp' ↦ absurd hp' List.not_mem_nil)) (allOf_of_forall fun lf hlf ↦ ?_) hr (allOf_of_forall fun lf hlf c hl hr' ↦ ?_)
  · simp only [atC, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact hrsp.trans (hA.eval_ptr (k := k) 0).symm
    · exact r14
  · rcases hv lf hlf with ⟨j, e, -⟩ | ⟨c, S0, x, rfl, -⟩
    · rw [e]; exact trivial
    · exact rfl
  rcases hv lf hlf with ⟨j, -, hno⟩ | ⟨cs, S0, x, rfl, hok, r4, hx⟩
  · exact absurd hl (hno rfl)
  simp only [cOk, Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨⟨⟨hw, r1⟩, r2⟩, r3⟩, r5⟩ := hok
  obtain ⟨l1, l2, l3⟩ := lead_leaf H hAr hS hA hwf hl (F' := recFrame + 8) (b := 0) rfl (lim := [(0, 0, 8)]) hw (fun p hp ↦ by
    obtain rfl := List.mem_singleton.mp hp
    exact .inl (by decide))
  have hpc' : c.pc = Kraken.label! l ∧ retOf c.data = Host.addrOf (k + ret) := hl.2.2
  have rs : rspOf c.data = rspOf m0 - BitVec.ofNat 64 (recFrame + 8) := by
    refine (hl.1.regs .rsp _ r1).trans ?_
    show (rspOf m0 - BitVec.ofNat 64 (recFrame + 8)) + BitVec.ofInt 64 0 = _
    rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
  have df : c.data.df = false := (hl.1.df.trans rfl).trans L.df
  exact cont c ⟨rfl, df, fun q hq ↦ l3 q (L.kept q hq), fun q hq ↦ (l1 q hq).trans (L.same q fun hx ↦ hq (hx.imp_left fun hx ↦ ⟨Nat.le_trans (Nat.sub_le_sub_left (Nat.le_add_right _ _) _) hx.1, hx.2⟩))⟩ (l2.mono (by decide)) l1 df rs
    ((hl.1.regs .rdi _ r2).trans (hA.eval_ptr (k := k) 3136)) (by rw [show reg c.data .rsi = _ from hl.1.regs .rsi _ r3]; rfl) ((congrArg BitVec.toNat (hl.1.regs .rdx _ r4)).trans (by
      rw [hx rfl, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ht])) (hl.1.regs .r12 _ r5) hpc'.1 hpc'.2 hr'

/-- **`IN_TASK` is clear**, from directive `i0` to `j`. -/
theorem job_leave {i0 j : Nat} {jt : List (Nat × Nat)} {cuts : List Nat} {S0 : SState} (hw : run recCode jt cuts (atE i0).i (atE i0).S = some [⟨[], S0, .at j⟩]) (hok : eOk S0 = true) (hp : Placed recCode k) (hsp : rspOf st.data = rspOf m0 - BitVec.ofNat 64 recFrame) (hm : Mapped st.data.dmem (rspOf m0 - BitVec.ofNat 64 (recFrame + 8)) (recFrame + 16)) (w8 : FrWord m0 8 (itAt tb).toNat st.data)
    (hit : (st.data.dmem.get? (itAt tb)).isSome) (hpc : st.pc = Host.addrOf (k + i0)) (hr : Reaches s0 st)
    (cont : ∀ st', rspOf st'.data = rspOf st.data → st'.data.df = st.data.df → Kept st.data.dmem st'.data.dmem → (∀ q, q ≠ itAt tb → st'.data.dmem.get? q = st.data.dmem.get? q) → st'.data.dmem.get? (itAt tb) = some 0 → reg st'.data .r12 = reg st.data .r12 →
      st'.pc = Host.addrOf (k + j) → Reaches s0 st' → Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  simp only [eOk, Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨⟨o1, o2⟩, o3⟩, o4⟩ := hok
  let g := gS m0 tb 0 0 0
  have hr1 := H.rsp
  have h3 := H.sub hS
  have hnw : NoWrap (rspOf m0 - BitVec.ofNat 64 (recFrame + 8)) (recFrame + 16) := by unfold NoWrap; rw [h3]; omega
  have hitw : NoWrap (itAt tb) 1 := by unfold NoWrap; have := (itAt tb).isLt; omega
  have hwf : ((atE i0).envAt k g st.data).WFRo := by
    have hap : Apart (rspOf m0 - BitVec.ofNat 64 (recFrame + 8)) (recFrame + 16) (itAt tb) 1 := Fragment.apart_of_disjoint (by decide) (by decide) hnw hitw fun q h1 h2 ↦ by
      rw [one_eq h2, inRange_iff hnw, h3] at h1
      exact H.taskOff.1 (show scratchRet m0 S (itAt tb) from H.stkR.mpr (by omega))
    refine wf_of (fun r hr ↦ ?_) (List.pairwise_pair.mpr hap)
    rcases List.mem_cons.mp hr with rfl | hr
    · exact ⟨hm, hnw⟩
    · obtain rfl := List.mem_singleton.mp hr
      refine ⟨fun i hi ↦ ?_, hitw⟩
      have hi : i < 1 := hi
      obtain rfl : i = 0 := by omega
      show (st.data.dmem.get? (itAt tb + 0#64)).isSome
      rwa [BitVec.add_zero]
  have e0 : (Sym.ptr 1 0).eval ((atE i0).envAt k g st.data) = itAt tb := by
    show itAt tb + BitVec.ofInt 64 0 = _
    rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
  have hsl : ∀ o, (rspOf m0 - BitVec.ofNat 64 (recFrame + 8)) + BitVec.ofNat 64 (o + 8) = fr m0 o := fun o ↦ by
    unfold fr
    rw [BitVec.ofNat_add recFrame 8, BitVec.ofNat_add o 8]
    generalize BitVec.ofNat 64 recFrame = x
    generalize BitVec.ofNat 64 o = y
    bv_omega
  refine walk_step hp hw hpc hwf (Cut2.match_of (fun q hq ↦ ?_) (fun w hw i hi ↦ ?_) (fun p hp' ↦ absurd hp' List.not_mem_nil) (fun p hp' ↦ absurd hp' List.not_mem_nil) (fun p hp' ↦ absurd hp' List.not_mem_nil)
    (fun p hp' ↦ absurd hp' List.not_mem_nil)) ⟨trivial, trivial⟩ hr ⟨fun st' hl hr' ↦ ?_, trivial⟩
  · obtain rfl := List.mem_singleton.mp hq
    refine hsp.trans ?_
    show _ = (rspOf m0 - BitVec.ofNat 64 (recFrame + 8)) + BitVec.ofNat 64 (0 + 8)
    rw [hsl 0]
    unfold fr
    simp
  · obtain rfl := List.mem_singleton.mp hw
    have hx := known_word (d := st.data) (v := itAt tb) w8 hi
    show st.data.dmem.get? ((rspOf m0 - BitVec.ofNat 64 (recFrame + 8)) + BitVec.ofNat 64 ((8 + 8) + i)) = some (Sym.byteOf ((Sym.ptr 1 0).eval ((atE i0).envAt k g st.data)) i)
    have e : (rspOf m0 - BitVec.ofNat 64 (recFrame + 8)) + BitVec.ofNat 64 ((8 + 8) + i) = fr m0 8 + BitVec.ofNat 64 i := by rw [← hsl 8, BitVec.add_assoc, ← BitVec.ofNat_add]
    rw [e, e0]
    exact hx
  have hs := hl.1.sameOutside_within hwf (lim := [(1, 0, 1)]) o1
  have hb : ((atE i0).envAt k g st.data).regions[1]? = some (itAt tb, 1) := rfl
  refine cont st' ?_ (hl.1.df.trans rfl) (hl.1.kept_ro hwf) (fun q hq ↦ hs q fun ⟨p, hp, b, sz, e, l1, l2⟩ ↦ hq ?_) ?_ (hl.1.regs .r12 _ o4) hl.2.2 hr'
  · refine (hl.1.regs .rsp _ o2).trans (Eq.trans ?_ hsp.symm)
    show (rspOf m0 - BitVec.ofNat 64 (recFrame + 8)) + BitVec.ofNat 64 (0 + 8) = _
    rw [hsl 0]
    unfold fr
    simp
  · obtain rfl := List.mem_singleton.mp hp
    obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj (e.symm.trans hb))
    simp only at l1 l2
    exact BitVec.eq_of_toNat_eq (by omega)
  · have h := hl.1.mem 1 _ 1 hb 0 (by decide)
    rw [show itAt tb + BitVec.ofNat 64 0 = itAt tb from BitVec.add_zero _] at h
    rw [h]
    unfold memByte
    rw [o3]
    show some (Sym.byteOf (BitVec.ofNat 64 0) 0) = some 0
    decide

omit H hAr hS in
/-- **The job is done and `IN_TASK` is clear**: what stays from the state `m1` before it, and its bytes. `own2`: the blocks that are followed; the job writes none of them. -/
theorem job_end {m1 x e e' : MachineData} {own2 : List (BitVec 64 × Nat)} {F' : Nat} {Lf : List (Nat × Nat)} {C : SiteC} {job : Job} {J Wr : BitVec 64 → Prop} {eff : Claim → DataMem → DataMem} {a : RecArgs}
    (H : Home rt S σ T pool wp tb cell sc (a.owned ++ a.psBufs.blocks) a.ps m0) (hAr : Args σ T pool wp tb cell sc (a.owned ++ a.psBufs.blocks) a.ps m0 8)
    (hS : recFrame + 8 ≤ S)
    (h : CallKept rt S σ T pool wp tb cell sc recFrame (a.owned ++ a.psBufs.blocks) a.ps m0 σ' lines' own m1) (hF : F' ≤ S) (hL : Lead m0 F' tb m1 x) (hf : FrSame m0 recFrame frN Lf m1.dmem x.dmem)
    (D : Dispatched rt S σ T pool wp tb cell sc (a.owned ++ a.psBufs.blocks) a.ps m0 own recFrame 8 C job J eff Wr x e) (h2 : ∀ b ∈ own2, b ∈ own) (hoff : ∀ b ∈ own2, ∀ q, InRange b.1 b.2 q → ¬ Wr q)
    (r1 : rspOf e' = rspOf e) (r2 : e'.df = e.df) (r3 : Kept e.dmem e'.dmem) (r4 : ∀ q, q ≠ itAt tb → e'.dmem.get? q = e.dmem.get? q) (r5 : e'.dmem.get? (itAt tb) = some 0) :
    (∃ σ2 l2, Mid rt S σ T pool wp tb cell sc (a.owned ++ a.psBufs.blocks) a.ps m0 m1.dmem own2 recFrame σ2 l2 own (Lf ++ C.frW.map fun x ↦ (x.1, x.1 + x.2)) e') ∧
      ∃ cs d, Tiles T 0 job.tasks cs ∧ (∀ q, InRegions own q → J q → d.get? q = m1.dmem.get? q) ∧ ∀ q, InRegions own q → J q → e'.dmem.get? q = (runClaims eff cs d).get? q := by
  obtain ⟨σ2, l2, hk⟩ := D.kept
  have hk := hk e' r1 (r2.trans D.df) r3 r4 r5
  have hr1 := H.rsp
  have hrf : recFrame = 7816 := rfl
  have hne : ∀ i < frN, slot m0 recFrame i ≠ itAt tb := fun i hi ↦ (slot_cases H hAr (F := recFrame) (by omega) hi).2.1
  have hnt : ∀ {q}, InRange a.ps proverStateBytes q → q ≠ itAt tb := fun hq he ↦ by
    rw [he] at hq
    exact H.task_blocks ⟨_, List.mem_cons_self, hq⟩
  have f3 : FrSame m0 recFrame frN [] e.dmem e'.dmem := fun i hi _ ↦ r4 _ (hne i hi)
  have fr : FrSame m0 recFrame frN (Lf ++ C.frW.map fun x ↦ (x.1, x.1 + x.2)) m1.dmem e'.dmem := by
    have := (hf.trans D.frame).trans f3
    rwa [List.append_nil] at this
  have same : ∀ q, InRegions own q → ¬ Wr q → e'.dmem.get? q = m1.dmem.get? q := fun q hq hw ↦
    ((r4 q fun he ↦ own_off H h hF hq (.inr he)).trans (D.held q hq hw)).trans (hL.same q (own_off H h hF hq))
  obtain ⟨cs, d, t1, t2, t3⟩ := D.run
  exact ⟨⟨σ2, l2, ⟨⟨hk, fr, fun b hb q hq ↦ same q ⟨b, h2 b hb, hq⟩ (hoff b hb q hq), h2⟩, fun q hq ↦ ((r4 q (hnt hq)).trans (D.state q hq)).trans (hL.same q fun hx ↦ hx.elim (fun hx ↦
    ps_stk H hq (H.stkR.mpr (by unfold FrLow at hx; omega))) (hnt hq))⟩⟩, cs, d, t1, fun q hq hj ↦ (t2 q hj).trans (hL.same q (own_off H h hF hq)), fun q hq hj ↦ (r4 q fun he ↦ own_off H h hF hq (.inr he)).trans (t3 q hj)⟩

end

#guard_axioms job_enter
#guard_axioms job_go
#guard_axioms job_leave
#guard_axioms job_end

end

end ProverAsm.Whir.Rec.Sparse

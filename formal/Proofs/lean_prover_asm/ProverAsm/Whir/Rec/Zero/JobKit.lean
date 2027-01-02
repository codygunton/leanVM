module

public import ProverAsm.Whir.Rec.Zero.Lone
public import ProverAsm.Whir.Rec.Zero.SetupKit
public import ProverAsm.Whir.Rec.Weights.ChunkEnd
public import ProverAsm.Whir.Rec.Weights.FoldKit
public import ProverAsm.Runtime.X64.DispSite.Cfg
import ProverAsm.Whir.Open.Free
import ProverAsm.Whir.Open.Calls.Body
import ProverAsm.Whir.Rec.Commit.SlotsNew
import ProverAsm.Commit.X64.Keep.PlanArith
import ProverAsm.Heavy

/-!
# A chunk job of the recursive prover before its level 0 has a weight: from its layout to its end (x86-64)

The code sets `IN_TASK`, reads the number of the threads, and then publishes the job at a dispatch that the compiler inlined, or calls the job's trampoline itself on all tasks; then it clears `IN_TASK`.

- `start_step`: from the layout to the test of `POOL` or to the body's own call. `lone_step`: that call. `tail_step`: `IN_TASK` is clear again.
- `job_go`: the three, with the job by either way: the buffer holds the job's elements, and no other followed block has changed.
-/

namespace ProverAsm.Whir.Rec.Zero

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Whir
open ProverAsm.Whir.Rec.Kit ProverAsm.Whir.Rec.Commit ProverAsm.Whir.Rec.Weights ProverAsm.Statement.Whir
open ProverAsm.Whir.Open (FrLow itAt Lead AloneAt ChunkBody ChunkLeft SiteRo one_eq chunks_pool_got GotRun chunks_lone_at own_live own_eq)
open ProverAsm.Runtime.X64.DispSite
open ProverX64V3Clmul.Whir.Chunks (ChunkJob)
open ProverX64V3Clmul.Whir.FnDisp (tasks tasks_pos)

set_option linter.unusedSectionVars false

@[expose] public section

/-- The ghosts of the code around a job: 17 the frame's region, 30 `TOPOLOGY` with its two numbers 23 and 24, 31 `IN_TASK`, the others `x`. -/
def gZ [Kraken.Labels] (m0 : MachineData) (tb : BitVec 64) (perf eff : Nat) (x : Nat → BitVec 64) (j : Nat) : BitVec 64 :=
  if j = 17 then rspOf m0 - BitVec.ofNat 64 (recFrame + 8) else if j = 30 then addrOf topologyLabel else if j = 31 then itAt tb else if j = 23 then BitVec.ofNat 64 perf else if j = 24 then BitVec.ofNat 64 eff else x j

/-- The registers that a call keeps. -/
def calleeRegs : List Reg64 := [.rbx, .rbp, .r12, .r13, .r14, .r15]

/-- The leaf before the body's own call: the return address is pushed, RDI is the environment at `env`, RSI `0`, RDX the number of the tasks. -/
def callOk (env : Nat) (S : SState) : Bool :=
  writesWithin S [(0, 0, 8)] && S.reg .rsp == some (.ptr 0 (0 : Nat)) && S.reg .rdi == some (.ptr 0 ((env + 8 : Nat) : Int)) && S.reg .rsi == some (.lit 0) && S.reg .rdx == some (.var 20) && calleeRegs.all fun r ↦ S.reg r == some (.reg r) || (r == .r14 && S.reg r == some (.var 20))

/-- The leaf after `IN_TASK` is clear, in a walk from the registers `rs`. -/
def tailOk (rs : List (Reg64 × Sym)) (S : SState) : Bool :=
  writesWithin S [(1, 0, 1)] && S.reg .rsp == some (.ptr 0 (8 : Nat)) && findWrite 1 0 S.mem == some (.lit 0, 0) && calleeRegs.all fun r ↦ S.reg r == some (.reg r) || (rs.any (fun p ↦ p.1 == r && p.2 == .ptr 1 0) && S.reg r == some (.ptr 1 0))

end

public section

/-- Equal by the test. -/
theorem reg_eq {r r' : Reg64} (h : (r == r') = true) : r = r' := by cases r <;> cases r' <;> first | rfl | exact absurd h (by decide)

section
variable [Host] {rt : Runtime} {S : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {blocks : List (BitVec 64 × Nat)} {ps : BitVec 64}
  {m0 : MachineData} {lines' : Nat → BitVec 64 × Nat} {own : List (BitVec 64 × Nat)} {k t : Nat} {s0 st : MachineState} {R : MachineState → Prop} {x : Nat → BitVec 64} {jt : List (Nat × Nat)} {cuts : List Nat}

variable (H : Home rt S σ T pool wp tb cell sc blocks ps m0) (hAr : Args σ T pool wp tb cell sc blocks ps m0 8) (hS : recFrame + 8 ≤ S)
include H hAr hS

/-- **`IN_TASK` is set and the number of the threads is read.** The walk from `A` ends at the body's own call (`a`, twice) or at the test of `POOL` (`b`). -/
theorem start_step (hto : ¬ InRange (addrOf topologyLabel) topoBytes (itAt tb)) (hp : Placed recCode k) (hk : CallKept rt S σ T pool wp tb cell sc recFrame blocks ps m0 σ' lines' own st.data)
    {A : Cut2} {lim : List (Nat × Nat × Nat)} {S0 S1 S2 : SState} {c0 c1 c2 : List (SBool × Bool)} {a b : Nat} {ws : List Write} {ok : SState → Prop}
    (hw : run recCode jt cuts A.i A.S = some [⟨c0, S0, .at a⟩, ⟨c1, S1, .at a⟩, ⟨c2, S2, .at b⟩]) (hrs : A.rs = [(17, recFrame + 16 + 8), (30, 20), (31, 1)]) (hlab : A.labels = [(topoL, 1)]) (hal : A.aliases = []) (hvr : A.vregs = [])
    (hbd : A.bounds = []) (hwd : A.words = (⟨2, 0, 1, .lit 0⟩ :: topoW) ++ ws)
    (hws : ∀ perf eff, ∀ w ∈ ws, w.r = 0 ∧ w.n = 8 ∧ 8 ≤ w.off ∧ FrWord m0 (w.off - 8) (w.v.eval (A.envAt k (gZ m0 tb perf eff x) st.data)).toNat st.data)
    (hregs : ∀ perf eff, ∀ p ∈ A.regs, p = (.rsp, .ptr 0 8) ∨ reg st.data p.1 = p.2.eval (A.envAt k (gZ m0 tb perf eff x) st.data))
    (hlim : ∀ p ∈ lim, (p.1 = 0 ∧ 8 ≤ p.2.1 ∧ p.2.2 + 40 ≤ recFrame) ∨ p = (2, 0, 1)) (hl : ∀ S' ∈ [S0, S1, S2], ok S' ∧ writesWithin S' lim = true ∧ S'.reg .rsp = some (.ptr 0 (8 : Nat)))
    (h2 : ∀ perf eff, T = perf + eff → CondsOk (A.envAt k (gZ m0 tb perf eff x) st.data) c2 → 2 ≤ T) (hpc : st.pc = Host.addrOf (k + A.i)) (hr : Reaches s0 st)
    (cont : ∀ st' S' perf eff, ok S' → Lead m0 recFrame tb st.data st'.data → FrSame m0 recFrame frN (frOf lim) st.data.dmem st'.data.dmem →
      (∀ r {v : Sym}, S'.reg r = some v → reg st'.data r = v.eval (A.envAt k (gZ m0 tb perf eff x) st.data)) →
      (∀ {o : Nat} {v : Sym}, hasWord A S' 0 (o + 8) v = true → FrWord m0 o (v.eval (A.envAt k (gZ m0 tb perf eff x) st.data)).toNat st'.data) →
      (st'.pc = Host.addrOf (k + b) ∧ 2 ≤ T ∨ st'.pc = Host.addrOf (k + a)) → Reaches s0 st' → Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  obtain ⟨⟨perf, eff, t1, t2, t3, t4, t5⟩, hro1, -⟩ := topo_readOk H hAr hk
  have hro2 := task_readOk H hAr hS hAr.task hk
  have hap : Apart (addrOf topologyLabel) 20 (itAt tb) 1 := Fragment.apart_of_disjoint (by decide) (by decide) hro1.wrap hro2.wrap fun q h1 h2 ↦ hto (one_eq h2 ▸ h1)
  have hA : Reads A recFrame 8 S m0 st.data.dmem (gZ m0 tb perf eff x) [(addrOf topologyLabel, 20), (itAt tb, 1)] := by
    refine ⟨?_, fun r hr ↦ ?_, List.pairwise_pair.mpr hap, by decide⟩
    · show A.rs.map (fun r ↦ (gZ m0 tb perf eff x r.1, r.2)) = _
      rw [hrs]
      rfl
    · rcases List.mem_cons.mp hr with rfl | hr
      · exact hro1
      · obtain rfl := List.mem_singleton.mp hr
        exact hro2
  have b1 : (A.envAt k (gZ m0 tb perf eff x) st.data).base 1 = addrOf topologyLabel := reads_base hA (i := 0) rfl
  have b2 : (A.envAt k (gZ m0 tb perf eff x) st.data).base 2 = itAt tb := reads_base hA (i := 1) rfl
  refine ro_walk H hAr hA hk hS hp hw hpc ?_ ?_ ?_ ?_ ?_ hvr hbd ⟨trivial, trivial, trivial, trivial⟩ hr ?_
  · intro q hq
    rcases hregs perf eff q hq with rfl | h
    · rw [show (Sym.ptr 0 8) = Sym.ptr 0 ((0 + 8 : Nat) : Int) from rfl, hA.eval_ptr (k := k) 0]
      exact hk.rsp.trans (by unfold slot; simp)
    · exact h
  · intro w hw' hw0
    rw [hwd] at hw'
    rcases List.mem_append.mp hw' with hw' | hw'
    · simp only [topoW, List.mem_cons, List.not_mem_nil, or_false] at hw'
      rcases hw' with rfl | rfl | rfl | rfl <;> exact absurd hw0 (by decide)
    · exact (hws perf eff w hw').2
  · intro w hw' hw0
    rw [hwd] at hw'
    rcases List.mem_append.mp hw' with hw' | hw'
    swap
    · exact absurd (hws perf eff w hw').1 hw0
    simp only [topoW, List.mem_cons, List.not_mem_nil, or_false] at hw'
    rcases hw' with rfl | rfl | rfl | rfl
    · intro i hi
      have hi : i < 1 := hi
      obtain rfl : i = 0 := by omega
      rw [b2]
      exact (hk.inTask.byte (i := 0) (by decide)).trans rfl
    · intro i hi
      have := known_word (d := st.data) (word_nat t1) hi
      rw [b1]
      show st.data.dmem.get? (addrOf topologyLabel + BitVec.ofNat 64 (0 + i)) = _
      rw [Nat.zero_add]
      exact this
    · intro i hi
      have := known_word (d := st.data) (word_nat t2) hi
      rw [b1]
      show st.data.dmem.get? (addrOf topologyLabel + BitVec.ofNat 64 (8 + i)) = _
      rw [BitVec.ofNat_add, ← BitVec.add_assoc]
      exact this
    · intro i hi
      have hi : i < 4 := hi
      have := t3.byte hi
      rw [b1]
      show st.data.dmem.get? (addrOf topologyLabel + BitVec.ofNat 64 (16 + i)) = _
      rw [BitVec.ofNat_add, ← BitVec.add_assoc]
      refine this.trans ?_
      have h4 : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
      rcases h4 with rfl | rfl | rfl | rfl <;> rfl
  · intro q hq
    rw [hlab] at hq
    obtain rfl := List.mem_singleton.mp hq
    exact b1
  · rw [hal]
    exact fun p hp' ↦ absurd hp' List.not_mem_nil
  have hwf := hA.wf (k := k) H hAr hk hS
  have key : ∀ {lf : Leaf} {st' : MachineState}, lf.Holds (A.envAt k (gZ m0 tb perf eff x) st.data) k st' → (ok lf.S ∧ writesWithin lf.S lim = true ∧ lf.S.reg .rsp = some (.ptr 0 (8 : Nat))) →
      (st'.pc = Host.addrOf (k + b) ∧ 2 ≤ T ∨ st'.pc = Host.addrOf (k + a)) → Reaches s0 st' → Eventually (step1 Host.exe) R st' := by
    intro lf st' hl ⟨hok, hw, r1⟩ hpc' hr'
    obtain ⟨l1, l2, l3⟩ := lead_leaf H hAr hS hA hwf hl (F' := recFrame) (b := 8) rfl hw (fun p hp ↦ (hlim p hp).imp_right fun e ↦ by rw [e]; exact ⟨1, rfl, rfl, Nat.le_refl _⟩)
    have rs : rspOf st'.data = rspOf st.data := by
      refine ((hl.1.regs .rsp _ r1).trans ((hA.eval_ptr (k := k) 0).trans ?_)).trans hk.rsp.symm
      unfold slot; simp
    exact cont st' lf.S perf eff hok ⟨rs, (hl.1.df.trans rfl).trans hk.df, l3, l1⟩ l2 (fun r v h ↦ hl.1.regs r v h) (fun h ↦ ro_fr hA hl h) hpc' hr'
  exact ⟨fun st' hh hr' ↦ key hh (hl S0 (by simp)) (.inr hh.2.2) hr', fun st' hh hr' ↦ key hh (hl S1 (by simp)) (.inr hh.2.2) hr',
    fun st' hh hr' ↦ key hh (hl S2 (by simp)) (.inl ⟨hh.2.2, h2 perf eff t4 hh.2.1⟩) hr', trivial⟩

/-- **The body calls the trampoline itself**, from a state that the code reaches from the cut's state `m1` with writes to its frame and `IN_TASK` only. `zs`: a leaf for no task, which no run takes. -/
theorem lone_step {m1 : MachineData} (hp : Placed recCode k) (hk : CallKept rt S σ T pool wp tb cell sc recFrame blocks ps m0 σ' lines' own m1) (L : Lead m0 recFrame tb m1 st.data) (ht : t < 2 ^ 64)
    {A : Cut2} {zs : List Leaf} {cc : List (SBool × Bool)} {SC : SState} {l : Label} {i1 env : Nat} (hw : run recCode jt cuts A.i A.S = some (zs ++ [⟨cc, SC, .call l i1⟩]))
    (hA0 : A.rs = [(17, recFrame + 16 + 8)] ∧ A.regs = [(.rsp, .ptr 0 8), (.r14, .var 20)] ∧ A.words = [] ∧ A.labels = [] ∧ A.aliases = [] ∧ A.vregs = [] ∧ A.bounds = [] ∧ A.ret = i1)
    (hzs : zs = [] ∨ ∃ c S' i, zs = [⟨c, S', .at i⟩] ∧ ¬ CondsOk (A.envAt k (gZ m0 tb 0 0 fun _ ↦ BitVec.ofNat 64 t) st.data) c) (hok : callOk env SC = true)
    (r14 : reg st.data .r14 = BitVec.ofNat 64 t) (hpc : st.pc = Host.addrOf (k + A.i)) (hr : Reaches s0 st)
    (cont : ∀ c, Lead m0 (recFrame + 8) tb m1 { c.data with regs := m1.regs } → FrSame m0 recFrame frN [] st.data.dmem c.data.dmem →
      c.data.df = false → rspOf c.data = rspOf m0 - BitVec.ofNat 64 (recFrame + 8) → reg c.data .rdi = fr m0 env → (reg c.data .rsi).toNat = 0 → (reg c.data .rdx).toNat = t → (∀ r ∈ calleeRegs, reg c.data r = reg st.data r) →
      c.pc = Kraken.label! l → retOf c.data = Host.addrOf (k + i1) → Reaches s0 c → Eventually (step1 Host.exe) R c) : Eventually (step1 Host.exe) R st := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ := hA0
  let g := gZ m0 tb 0 0 fun _ ↦ BitVec.ofNat 64 t
  have hA1 : Reads A recFrame 8 S m0 m1.dmem g [] := ⟨by show A.rs.map _ = _; rw [a1]; rfl, fun _ h ↦ absurd h List.not_mem_nil, .nil, by decide⟩
  have hA : Reads A recFrame 8 S m0 st.data.dmem g [] := ⟨hA1.rs, fun _ h ↦ absurd h List.not_mem_nil, .nil, by decide⟩
  have hwf1 := Reads.wf (k := k) (st := { st with data := m1 }) H hAr hA1 hk hS
  have hwf : (A.envAt k g st.data).WFRo := wf_of (fun r hr ↦ by
    have hr := hr
    rw [hA.rs] at hr
    obtain rfl := List.mem_singleton.mp hr
    have e : (A.envAt k g m1).regions[0]? = some (rspOf m0 - BitVec.ofNat 64 (recFrame + 8), recFrame + 16 + 8) := by show (A.regions g)[0]? = _; rw [hA1.rs]; rfl
    exact ⟨fun i hi ↦ L.kept _ (hwf1.mapped 0 _ _ e i hi), hwf1.noWrap 0 _ _ e⟩) (by rw [hA.rs]; exact List.pairwise_singleton _ _)
  have hrsp : rspOf st.data = slot m0 recFrame 0 := (L.rsp.trans hk.rsp).trans (by unfold slot; simp)
  have ev : (Sym.var 20).eval (A.envAt k g st.data) = BitVec.ofNat 64 t := rfl
  simp only [callOk, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, Bool.or_eq_true] at hok
  obtain ⟨⟨⟨⟨⟨o1, o2⟩, o3⟩, o4⟩, o5⟩, o6⟩ := hok
  have key : ∀ c, (⟨cc, SC, .call l i1⟩ : Leaf).Holds (A.envAt k g st.data) k c → Reaches s0 c → Eventually (step1 Host.exe) R c := fun c hl hr' ↦ by
    obtain ⟨l1, l2, l3⟩ := lead_leaf H hAr hS hA hwf hl (F' := recFrame + 8) (b := 0) rfl o1 (fun p hp ↦ by
      obtain rfl := List.mem_singleton.mp hp
      exact .inl (by decide))
    have hpc' : c.pc = Kraken.label! l ∧ retOf c.data = Host.addrOf (k + i1) := hl.2.2
    have rs : rspOf c.data = rspOf m0 - BitVec.ofNat 64 (recFrame + 8) := by
      refine (hl.1.regs .rsp _ o2).trans ?_
      show (A.envAt k g st.data).base 0 + BitVec.ofInt 64 0 = _
      rw [show (A.envAt k g st.data).base 0 = rspOf m0 - BitVec.ofNat 64 (recFrame + 8) by show (((A.regions g)[0]?).map (·.1)).getD 0 = _; rw [hA.rs]; rfl, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
    have df : c.data.df = false := (hl.1.df.trans rfl).trans L.df
    exact cont c ⟨rfl, df, fun q hq ↦ l3 q (L.kept q hq), fun q hq ↦ (l1 q hq).trans (L.same q fun hx ↦ hq (hx.imp_left fun hx ↦ ⟨Nat.le_trans (Nat.sub_le_sub_left (Nat.le_add_right _ _) _) hx.1, hx.2⟩))⟩ (l2.mono (by decide)) df rs
      ((hl.1.regs .rdi _ o3).trans (hA.eval_ptr (k := k) env)) (by rw [show reg c.data .rsi = _ from hl.1.regs .rsi _ o4]; rfl) ((congrArg BitVec.toNat (hl.1.regs .rdx _ o5)).trans (by
        rw [ev, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ht])) (fun r hr ↦ (o6 r hr).elim (fun h ↦ hl.1.regs r _ h) fun ⟨e, h⟩ ↦ by obtain rfl := reg_eq e; exact (hl.1.regs _ _ h).trans (ev.trans r14.symm)) hpc'.1 hpc'.2 hr'
  have hm : Match (A.envAt k g st.data) A.S st.data := Cut2.match_of (fun q hq ↦ by
      rw [a2] at hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      · exact hrsp.trans (hA.eval_ptr (k := k) 0).symm
      · exact r14) (fun w hw ↦ absurd (a3 ▸ hw) List.not_mem_nil) (fun p hp' ↦ absurd (a4 ▸ hp') List.not_mem_nil) (fun p hp' ↦ absurd (a5 ▸ hp') List.not_mem_nil) (fun p hp' ↦ absurd (a6 ▸ hp') List.not_mem_nil)
      (fun p hp' ↦ absurd (a7 ▸ hp') List.not_mem_nil)
  have hret : (Stop.call l i1).RetOk (A.envAt k g st.data) k := by show (Host.addrOf (k + A.ret)).toBitVec = _; rw [a8]
  rcases hzs with rfl | ⟨c, S', i, rfl, hz⟩
  · exact walk_step hp hw hpc hwf hm ⟨hret, trivial⟩ hr ⟨key, trivial⟩
  · exact walk_step hp hw hpc hwf hm ⟨trivial, hret, trivial⟩ hr ⟨fun st' hl _ ↦ absurd hl.2.1 hz, key, trivial⟩

/-- **`IN_TASK` is clear.** -/
theorem tail_step (hp : Placed recCode k) (hsp : rspOf st.data = rspOf m0 - BitVec.ofNat 64 recFrame) (hm : Mapped st.data.dmem (rspOf m0 - BitVec.ofNat 64 (recFrame + 8)) (recFrame + 16)) {A : Cut2} {SX : SState} {c : List (SBool × Bool)}
    {i2 : Nat} (hw : run recCode jt cuts A.i A.S = some [⟨c, SX, .at i2⟩]) (hok : tailOk A.regs SX = true) (hA0 : A.rs = [(17, recFrame + 16), (31, 1)] ∧ A.labels = [] ∧ A.aliases = [] ∧ A.vregs = [] ∧ A.bounds = [])
    (hregs : ∀ p ∈ A.regs, p = (.rsp, .ptr 0 8) ∨ (p.2 = .ptr 1 0 ∧ reg st.data p.1 = itAt tb)) (hwords : ∀ w ∈ A.words, w = fw 8 (.ptr 1 0) ∧ FrWord m0 8 (itAt tb).toNat st.data)
    (hit : (st.data.dmem.get? (itAt tb)).isSome) (hpc : st.pc = Host.addrOf (k + A.i)) (hr : Reaches s0 st)
    (cont : ∀ st', rspOf st'.data = rspOf st.data → st'.data.df = st.data.df → Kept st.data.dmem st'.data.dmem → (∀ q, q ≠ itAt tb → st'.data.dmem.get? q = st.data.dmem.get? q) → st'.data.dmem.get? (itAt tb) = some 0 →
      (∀ r ∈ calleeRegs, reg st'.data r = reg st.data r) → st'.pc = Host.addrOf (k + i2) → Reaches s0 st' → Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  obtain ⟨a1, a4, a5, a6, a7⟩ := hA0
  let g := gZ m0 tb 0 0 fun _ ↦ 0
  have hA : A.regions g = [(rspOf m0 - BitVec.ofNat 64 (recFrame + 8), recFrame + 16), (itAt tb, 1)] := by show A.rs.map _ = _; rw [a1]; rfl
  have hr1 := H.rsp
  have h3 := H.sub hS
  have hnw : NoWrap (rspOf m0 - BitVec.ofNat 64 (recFrame + 8)) (recFrame + 16) := by unfold NoWrap; rw [h3]; omega
  have hitw : NoWrap (itAt tb) 1 := by unfold NoWrap; have := (itAt tb).isLt; omega
  have hwf : (A.envAt k g st.data).WFRo := by
    have hap : Apart (rspOf m0 - BitVec.ofNat 64 (recFrame + 8)) (recFrame + 16) (itAt tb) 1 := Fragment.apart_of_disjoint (by decide) (by decide) hnw hitw fun q h1 h2 ↦ by
      rw [one_eq h2, inRange_iff hnw, h3] at h1
      exact H.taskOff.1 (show scratchRet m0 S (itAt tb) from H.stkR.mpr (by omega))
    refine wf_of (fun r hr ↦ ?_) (by rw [hA]; exact List.pairwise_pair.mpr hap)
    rw [hA] at hr
    rcases List.mem_cons.mp hr with rfl | hr
    · exact ⟨hm, hnw⟩
    · obtain rfl := List.mem_singleton.mp hr
      refine ⟨fun i hi ↦ ?_, hitw⟩
      have hi : i < 1 := hi
      obtain rfl : i = 0 := by omega
      show (st.data.dmem.get? (itAt tb + 0#64)).isSome
      rwa [BitVec.add_zero]
  have b0 : (A.envAt k g st.data).base 0 = rspOf m0 - BitVec.ofNat 64 (recFrame + 8) := by show (((A.regions g)[0]?).map (·.1)).getD 0 = _; rw [hA]; rfl
  have b1 : (A.envAt k g st.data).base 1 = itAt tb := by show (((A.regions g)[1]?).map (·.1)).getD 0 = _; rw [hA]; rfl
  have e0 : (Sym.ptr 1 0).eval (A.envAt k g st.data) = itAt tb := by
    show (A.envAt k g st.data).base 1 + BitVec.ofInt 64 0 = _
    rw [b1, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
  have hsl : ∀ o, (rspOf m0 - BitVec.ofNat 64 (recFrame + 8)) + BitVec.ofNat 64 (o + 8) = fr m0 o := fun o ↦ by
    unfold fr
    rw [BitVec.ofNat_add recFrame 8, BitVec.ofNat_add o 8]
    generalize BitVec.ofNat 64 recFrame = x
    generalize BitVec.ofNat 64 o = y
    bv_omega
  have e8 : (Sym.ptr 0 8).eval (A.envAt k g st.data) = rspOf st.data := by
    show (A.envAt k g st.data).base 0 + BitVec.ofNat 64 (0 + 8) = _
    rw [b0, hsl 0, hsp]
    unfold fr
    simp
  simp only [tailOk, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, Bool.or_eq_true, List.any_eq_true] at hok
  obtain ⟨⟨⟨o1, o2⟩, o3⟩, o4⟩ := hok
  refine walk_step hp hw hpc hwf (Cut2.match_of (fun q hq ↦ ?_) (fun w hw i hi ↦ ?_) (fun p hp' ↦ absurd (a4 ▸ hp') List.not_mem_nil) (fun p hp' ↦ absurd (a5 ▸ hp') List.not_mem_nil) (fun p hp' ↦ absurd (a6 ▸ hp') List.not_mem_nil)
    (fun p hp' ↦ absurd (a7 ▸ hp') List.not_mem_nil)) ⟨trivial, trivial⟩ hr ⟨fun st' hl hr' ↦ ?_, trivial⟩
  · rcases hregs q hq with rfl | ⟨h1, h2⟩
    · exact e8.symm
    · rw [h1]
      exact h2.trans e0.symm
  · obtain ⟨rfl, w8⟩ := hwords w hw
    have hx := known_word (d := st.data) (v := itAt tb) w8 hi
    show st.data.dmem.get? ((A.envAt k g st.data).base 0 + BitVec.ofNat 64 ((8 + 8) + i)) = some (Sym.byteOf ((Sym.ptr 1 0).eval (A.envAt k g st.data)) i)
    have e : (rspOf m0 - BitVec.ofNat 64 (recFrame + 8)) + BitVec.ofNat 64 ((8 + 8) + i) = fr m0 8 + BitVec.ofNat 64 i := by rw [← hsl 8, BitVec.add_assoc, ← BitVec.ofNat_add]
    rw [b0, e, e0]
    exact hx
  have hs := hl.1.sameOutside_within hwf o1
  have hb : (A.envAt k g st.data).regions[1]? = some (itAt tb, 1) := by show (A.regions g)[1]? = _; rw [hA]; rfl
  refine cont st' ((hl.1.regs .rsp _ o2).trans e8) (hl.1.df.trans rfl) (hl.1.kept_ro hwf) (fun q hq ↦ hs q fun ⟨p, hp, b, sz, e, l1, l2⟩ ↦ hq ?_) ?_ (fun r hr ↦ (o4 r hr).elim (fun h ↦ hl.1.regs r _ h) fun ⟨⟨p, hp, e⟩, h⟩ ↦ by
    have e1 : p.1 = r := reg_eq e.1
    have e2 : p.2 = .ptr 1 0 := e.2
    subst e1
    exact (hl.1.regs _ _ h).trans (e0.trans ((hregs _ hp).elim (fun h ↦ absurd (e2.symm.trans (congrArg Prod.snd h)) (by simp)) fun h ↦ h.2.symm))) hl.2.2 hr'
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

end

section
variable [Host] {rt : Runtime} {S Sd : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {a : RecArgs}
  {m0 m1 : MachineData} {lines' : Nat → BitVec 64 × Nat} {own own2 ts : List (BitVec 64 × Nat)} {k : Nat} {s0 st : MachineState} {R : MachineState → Prop} {jt : List (Nat × Nat)} {cuts : List Nat}

local notation "taken" => a.owned ++ a.psBufs.blocks

/-- **The job by either way**, from the test of `POOL` or the body's own call to the clear `IN_TASK`. `kr`: registers that the site restores; `own2`: the blocks that are followed, none of them the job's buffer. -/
theorem job_go (H : Home rt S σ T pool wp tb cell sc taken a.ps m0) (hAr : Args σ T pool wp tb cell sc taken a.ps m0 8) (hp : Placed recCode k) {C : SiteC} {entry : Int64} {J : ChunkJob} (hC : C.Ok) (hcode : C.code = recCode)
    (Ro : SiteRo S σ T pool wp tb cell sc taken a.ps m0 C.vt entry) (hro : RoAt S σ T pool wp tb cell sc taken a.ps m0 ts) (hd : DrainSpecMachine rt Sd cell sc.off) (hbud : rt.budget ≤ Sd + drainFrame)
    (hS : Sd + drainFrame + 8 + recFrame ≤ S) (hT0 : 0 < T) (hmem : MemSpecs rt rt.budget) (hrun : ∀ T cell, GotRun J rt Sd T (addrOf C.vt) cell entry fun _ ↦ False)
    (hk : CallKept rt S σ T pool wp tb cell sc recFrame taken a.ps m0 σ' lines' own m1) {Lf : List (Nat × Nat)} (hL : Lead m0 recFrame tb m1 st.data) (hf : FrSame m0 recFrame frN Lf m1.dmem st.data.dmem)
    (hCn : C.N + 8 ≤ recFrame ∧ (∀ x ∈ C.frW, x.1 + x.2 + 48 ≤ recFrame) ∧ C.kn = [] ∧ C.tk = .r14)
    (hbody : ∀ {m : MachineData} {F' : Nat}, F' ≤ S → recFrame ≤ F' → Lead m0 F' tb m1 m → FrSame m0 recFrame frN [] st.data.dmem m.dmem → ChunkBody C m0 recFrame own ts J m) (hw0 : 0 < J.w)
    (hnew : ∀ d d' j i, J.new d j i = J.new d' j i) (r14 : reg st.data .r14 = BitVec.ofNat 64 (tasks J)) {AL AX : Cut2} (hpc : st.pc = Host.addrOf (k + C.start) ∧ 2 ≤ T ∨ st.pc = Host.addrOf (k + AL.i)) (hr : Reaches s0 st)
    {kr : List Reg64} (hkr : ∀ r ∈ kr, r ∈ calleeRegs ∧ ∃ v, (r, v) ∈ C.regs ∧ v.val C.slots st.data (rspOf m0 - BitVec.ofNat 64 recFrame) r = reg st.data r)
    {zs : List Leaf} {cc cx : List (SBool × Bool)} {SC SX : SState} {l : Label} {i2 : Nat} (hwL : run recCode jt cuts AL.i AL.S = some (zs ++ [⟨cc, SC, .call l C.fin⟩])) (hlab : Kraken.label! l = entry)
    (hAL : AL.rs = [(17, recFrame + 16 + 8)] ∧ AL.regs = [(.rsp, .ptr 0 8), (.r14, .var 20)] ∧ AL.words = [] ∧ AL.labels = [] ∧ AL.aliases = [] ∧ AL.vregs = [] ∧ AL.bounds = [] ∧ AL.ret = C.fin)
    (hzs : zs = [] ∨ ∃ c S' i, zs = [⟨c, S', .at i⟩] ∧ ¬ CondsOk (AL.envAt k (gZ m0 tb 0 0 fun _ ↦ BitVec.ofNat 64 (tasks J)) st.data) c) (hokL : callOk C.env SC = true)
    (hwX : run recCode jt cuts AX.i AX.S = some [⟨cx, SX, .at i2⟩]) (hokX : tailOk AX.regs SX = true) (hAX : AX.rs = [(17, recFrame + 16), (31, 1)] ∧ AX.labels = [] ∧ AX.aliases = [] ∧ AX.vregs = [] ∧ AX.bounds = []) (hXi : AX.i = C.fin)
    (hregs : ∀ p ∈ AX.regs, p = (.rsp, .ptr 0 8) ∨ (p.2 = .ptr 1 0 ∧ p.1 ∈ kr ∧ reg st.data p.1 = itAt tb)) (hwords : ∀ w ∈ AX.words, w = fw 8 (.ptr 1 0)) (w8 : FrWord m0 8 (itAt tb).toNat m1)
    (hclr : clear (Lf ++ C.frW.map fun x ↦ (x.1, x.1 + x.2)) 8 = true) (h2 : ∀ x ∈ own2, x ∈ own) (hoff : ∀ x ∈ own2, ∀ q, InRange x.1 x.2 q → ¬ J.Out q)
    (cont : ∀ st' σ2 l2, Mid rt S σ T pool wp tb cell sc taken a.ps m0 m1.dmem own2 recFrame σ2 l2 own (Lf ++ C.frW.map fun x ↦ (x.1, x.1 + x.2)) st'.data →
      (∀ j < J.n, ∀ i < J.sz, st'.data.dmem.get? (J.base + BitVec.ofNat 64 (J.sz * j + i)) = some (J.new st.data.dmem j i)) →
      (∀ {o v : Nat}, FrWord m0 o v st.data → clear (C.frW.map fun x ↦ (x.1, x.1 + x.2)) o = true → o + 8 ≤ recFrame → FrWord m0 o v st'.data) → (∀ r ∈ kr, reg st'.data r = reg st.data r) → st'.pc = Host.addrOf (k + i2) → Reaches s0 st' →
      Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  have hrf : recFrame = 7816 := rfl
  have hdr : drainFrame = 128 := rfl
  have hS8 : recFrame + 8 ≤ S := by omega
  obtain ⟨hN, hfw, hkn, htk⟩ := hCn
  have hB := hbody (F' := recFrame) (by omega) (Nat.le_refl _) hL fun _ _ _ ↦ rfl
  have more : ∀ {L L' : List (Nat × Nat)} {d d' : DataMem}, FrSame m0 recFrame frN L d d' → FrSame m0 recFrame frN (L ++ L') d d' := fun h i hi hr ↦ h i hi fun r hr' ↦ hr r (List.mem_append_left _ hr')
  set Lc := C.frW.map fun x ↦ (x.1, x.1 + x.2) with hLc
  -- From the job's end on.
  have fin : ∀ {e : MachineState} {m : MachineData} {F' : Nat}, F' ≤ S → recFrame ≤ F' → Lead m0 F' tb m1 m → FrSame m0 recFrame frN [] st.data.dmem m.dmem → (D : ∃ L0, (L0 = [] ∨ L0 = Lc) ∧
      ChunkLeft rt S σ T pool wp tb cell sc taken a.ps m0 own recFrame 8 L0 J m e.data) → (∀ r ∈ kr, reg e.data r = reg st.data r) → e.pc = Host.addrOf (k + C.fin) → Reaches s0 e → Eventually (step1 Host.exe) R e := by
    intro e m F' hF hFF hLm hfm ⟨L0, h0, D⟩ hkre hpe hre
    have hfm' : FrSame m0 recFrame frN Lf m1.dmem m.dmem := by have := hf.trans hfm; rwa [List.append_nil] at this
    have hfe : FrSame m0 recFrame frN (Lf ++ Lc) m1.dmem e.data.dmem := by
      rcases h0 with rfl | rfl
      · have := hfm'.trans D.frame
        rw [List.append_nil] at this
        exact more this
      · exact hfm'.trans D.frame
    have hmp : Mapped e.data.dmem (rspOf m0 - BitVec.ofNat 64 (recFrame + 8)) (recFrame + 16) := by
      obtain ⟨σ2, l2, hkk⟩ := D.kept
      have hz := hkk (ProverAsm.Whir.Open.Clr tb e.data) rfl D.df (fun q hq ↦ ?_) (fun q hq ↦ ProverAsm.Whir.Open.clr_ne hq) (by rw [ProverAsm.Whir.Open.clr_get, ite_eq_left rfl])
      · intro i hi
        have hr1 := H.rsp
        have h3 := H.sub hS8
        have hin : scratchRet m0 S ((rspOf m0 - BitVec.ofNat 64 (recFrame + 8)) + BitVec.ofNat 64 i) := H.stkR.mpr (by rw [toNat_add_ofNat _ _ (by rw [h3]; omega), h3]; omega)
        have := hz.stk_map H hin
        by_cases hq : (rspOf m0 - BitVec.ofNat 64 (recFrame + 8)) + BitVec.ofNat 64 i = itAt tb
        · rw [hq]; exact D.map
        · rwa [ProverAsm.Whir.Open.clr_ne hq] at this
      · rw [ProverAsm.Whir.Open.clr_get]
        by_cases hx : q = itAt tb
        · rw [ite_eq_left hx]; rfl
        · rwa [ite_eq_right hx]
    refine tail_step H hAr hS8 hp D.rsp hmp hwX hokX hAX (fun p hp' ↦ (hregs p hp').imp_right fun ⟨h1, h2, h3⟩ ↦ ⟨h1, (hkre _ h2).trans h3⟩) (fun w hw ↦ ⟨hwords w hw, hfe.frWord w8 hclr (by decide)⟩) D.map (by rw [hXi]; exact hpe) hre
      fun e' r1 r2 r3 r4 r5 r6 hpc2 hr2 ↦ ?_
    obtain ⟨⟨σ2, l2, hM⟩, hn⟩ := chunks_end H hAr hS8 hk hF hLm hfm' D hB.out h2 hoff r1 r2 r3 r4 r5
    have h1 : FrSame m0 recFrame frN Lc st.data.dmem e.data.dmem := by
      rcases h0 with rfl | rfl
      · exact more (L' := Lc) (hfm.trans D.frame)
      · exact hfm.trans D.frame
    have wd : ∀ {o v : Nat}, FrWord m0 o v st.data → clear Lc o = true → o + 8 ≤ recFrame → FrWord m0 o v e'.data := fun {o v} hw hc ho ↦ by
      have hfrN : frN = 7832 := rfl
      refine (h1.frWord hw hc (by omega)).of_agree fun i hi ↦ r4 _ fun hx ↦ ?_
      have h2 := (slot_cases H hAr (F := recFrame) (by omega) (o := o + i) (by omega)).2.2 (by omega)
      rw [slot, BitVec.ofNat_add, ← BitVec.add_assoc] at h2
      have h3 : scratchRet m0 S (fr m0 o + BitVec.ofNat 64 i) := h2
      rw [hx] at h3
      exact H.taskOff.1 h3
    refine cont e' σ2 l2 ⟨⟨hM.kept, ?_, hM.same, hM.sub⟩, hM.state⟩ (fun j hj i hi ↦ (hn j hj i hi).trans (congrArg some (hnew _ _ _ _))) wd (fun r hr ↦ (r6 r (hkr r hr).1).trans (hkre r hr)) hpc2 hr2
    rcases h0 with rfl | rfl
    · have := hM.frame
      rw [List.append_nil] at this
      exact more this
    · exact hM.frame
  have hsmall : tasks J < 2 ^ 62 := hB.small
  rcases hpc with ⟨hpc', hT⟩ | hpc'
  · refine (eventually_reaches (chunks_pool_got H hk hAr hC (by rw [hcode]; exact hp) Ro hro hL (by decide) (by decide) hS hT hN hfw (by rw [hkn]; exact fun _ hx ↦ (nomatch hx)) hbud hd hB (by rw [htk, r14, nat64 (by omega)]) (hrun T cell) hpc')).bind
      fun e ⟨⟨e1, e2, D⟩, hr2⟩ ↦ fin (by omega) (Nat.le_refl _) hL (fun _ _ _ ↦ rfl) ⟨Lc, .inr rfl, D⟩ (fun r hr ↦ ?_) e1 (hr.trans hr2)
    obtain ⟨-, v, hv, he⟩ := hkr r ‹r ∈ kr›
    exact (e2 _ hv).trans he
  · refine lone_step H hAr hS8 hp hk hL (t := tasks J) (by omega) hwL hAL hzs hokL r14 hpc' hr fun c l1 l2 l4 l5 l6 l7 l8 l9 l10 l11 hr2 ↦ ?_
    have B := hbody hS8 (Nat.le_add_right _ _) l1 (m := { c.data with regs := m1.regs }) l2
    have B' : ChunkBody C m0 recFrame own ts J c.data := ⟨B.data, B.bytes, B.out, B.ok, B.inv, B.pos, B.small⟩
    obtain ⟨g1, g2⟩ := lone_data (Sd := Sd) H hk hro Ro.taskGot l1 (by decide) (by omega) B' l5
    refine (eventually_reaches (chunks_lone_at H hk hAr hro l1 hT0 (by decide) (by decide) (by omega) B' (aloneAt_of_run hrun hmem hw0 B.pos g1 g2) l5 l4 (l6.trans B.data.symm) l7 l8 (l10.trans hlab))).bind
      fun e ⟨⟨e1, e2, D⟩, hr3⟩ ↦ fin (m := { c.data with regs := m1.regs }) hS8 (Nat.le_add_right _ _) l1 l2 ⟨[], .inl rfl, D.rsp, D.df, D.kept, D.frame, D.held, D.state, D.map, D.new⟩ (fun r hr ↦ ?_) (e1.trans l11) (hr2.trans hr3)
    have hc := (hkr r ‹r ∈ kr›).1
    exact (e2 r ((show ∀ r ∈ calleeRegs, calleeSaved r = true by decide) r hc)).trans (l9 r hc)

end

#guard_axioms start_step
#guard_axioms lone_step
#guard_axioms tail_step
#guard_axioms job_go

end

end ProverAsm.Whir.Rec.Zero

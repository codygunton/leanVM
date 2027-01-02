module

public import ProverAsm.Whir.Rec.Weights.GlueChunks
public import ProverAsm.Whir.Rec.Weights.ChunkEnd
public import ProverAsm.Whir.Rec.Weights.FoldPair
import ProverAsm.Whir.Rec.Commit.SlotsNew
import ProverAsm.Whir.Rec.Commit.Sum58Walk
import ProverAsm.Whir.Open.Calls.Body
import ProverAsm.Commit.X64.Keep.PlanArith
import ProverAsm.Heavy

/-!
# A chunk job of the recursive prover: the code around its dispatch (x86-64)

The lemmas take the walks as hypotheses, so they serve any site.

- `task_walk`: a walk over the frame that also reads the number of the threads and sets `IN_TASK`. `task_leaf`: what its leaves keep.
- `lone_call`: the body calls the trampoline itself. `task_clear`: `IN_TASK` is clear again.
- `job_done`: a chunk job from there to the clear flag, on the pool's threads or by the body itself.
-/

namespace ProverAsm.Whir.Rec.Weights

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Whir
open ProverAsm.Statement.Whir ProverAsm.Statement.Whir.X64 ProverAsm.Whir.Rec.Kit ProverAsm.Whir.Rec.Commit
open ProverAsm.Whir.Open (FrLow itAt Lead one_eq chunks_pool chunks_lone own_live own_eq SiteRo ChunkBody ChunkLeft)
open ProverAsm.Runtime.X64.DispSite
open ProverX64V3Clmul.Whir.Chunks (ChunkJob)
open ProverX64V3Clmul.Whir.FnDisp (tasks)
open ProverAsm.Commit.X64.Keep (add_nat ult_nat)
open LeanVM.Parameters

set_option linter.unusedSectionVars false

@[expose] public section

/-- The ghosts of the code around a job: the frame, the number of the threads, `IN_TASK`; the others are `x`. -/
def gT [Kraken.Labels] (m0 : MachineData) (tb : BitVec 64) (perf eff : Nat) (x : Nat → BitVec 64) : Nat → BitVec 64
  | 17 => rspOf m0 - BitVec.ofNat 64 (recFrame + 8)
  | 30 => addrOf topologyLabel
  | 31 => itAt tb
  | 23 => BitVec.ofNat 64 perf
  | 24 => BitVec.ofNat 64 eff
  | j => x j

/-- The regions of a template around a job: the frame, the number of the threads, `IN_TASK`. -/
def taskRs : List (Nat × Nat) := [(17, 7840), (30, 20), (31, 1)]

/-- The words of such a template besides those of the frame. -/
def taskW : List Write := [fw 8 (.ptr 2 0), ⟨2, 0, 1, .lit 0⟩] ++ topoW

/-- What a walk may write: the frame's own words, and `IN_TASK`. -/
def taskLim (lim : List (Nat × Nat × Nat)) : Bool := lim.all fun p ↦ (p.1 == 0 && Nat.ble 8 p.2.1 && Nat.ble (p.2.2 + 40) recFrame) || p == (2, 0, 1)

/-- The call of a trampoline with the environment at `o`, all tasks as one claim; the number of the tasks is in `r`, and the registers `kr` are kept. -/
def callOk (o : Nat) (kr : List Reg64) (S : SState) : Bool := (kr.all fun r ↦ S.reg r == some (.reg r)) && (writesWithin S [(0, 0, 8)] && S.reg .rsp == some (.ptr 0 0) && S.reg .rdi == some (.ptr 0 ((o + 8 : Nat) : Int)) && S.reg .rsi == some (.lit 0) && S.reg .rdx == some (.var 20))

/-- The flag is cleared. -/
def clearOk (S : SState) : Bool := writesWithin S [(1, 0, 1)] && S.reg .rsp == some (.ptr 0 8) && findWrite 1 0 S.mem == some (.lit 0, 0)

end

public section

section
variable [Host] {rt : Runtime} {S : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {blocks : List (BitVec 64 × Nat)} {ps : BitVec 64}
  {m0 : MachineData} {lines' : Nat → BitVec 64 × Nat} {own : List (BitVec 64 × Nat)} {k t : Nat} {s0 st : MachineState} {R : MachineState → Prop}

/-- The ranges of the frame of a smaller list are ranges of a larger one. -/
theorem _root_.ProverAsm.Whir.Rec.Commit.Mid.widen {d1 : DataMem} {own1 : List (BitVec 64 × Nat)} {f : Nat} {L L' : List (Nat × Nat)} {m : MachineData}
    (h : Mid rt S σ T pool wp tb cell sc blocks ps m0 d1 own1 f σ' lines' own L m) (hs : ∀ r ∈ L, r ∈ L') : Mid rt S σ T pool wp tb cell sc blocks ps m0 d1 own1 f σ' lines' own L' m :=
  ⟨⟨h.kept, fun i hi hr ↦ h.frame i hi fun r hr' ↦ hr r (hs r hr'), h.same, h.sub⟩, h.state⟩

variable (H : Home rt S σ T pool wp tb cell sc blocks ps m0) (hAr : Args σ T pool wp tb cell sc blocks ps m0 8) (hS : recFrame + 8 ≤ S)
include H hAr hS

/-- **A walk that sets `IN_TASK`** and reads the number of the threads; `ws` are the template's words of the frame, `x` its free ghosts. -/
theorem task_walk {A : Cut2} {ws : List Write} {jt : List (Nat × Nat)} {cuts : List Nat} {lv : List Leaf} (hw : run recCode jt cuts A.i A.S = some lv) (hrs : A.rs = taskRs) (hws : A.words = ws ++ taskW) (hlb : A.labels = [(topoL, 1)])
    (hz : A.aliases = [] ∧ A.vregs = [] ∧ A.bounds = []) (hto : ¬ InRange (addrOf topologyLabel) topoBytes (itAt tb)) (hp : Placed recCode k)
    (hk : CallKept rt S σ T pool wp tb cell sc recFrame blocks ps m0 σ' lines' own st.data) {x : Nat → BitVec 64}
    (hregs : ∀ perf eff, ∀ p ∈ A.regs, p = (.rsp, .ptr 0 8) ∨ reg st.data p.1 = p.2.eval (A.envAt k (gT m0 tb perf eff x) st.data))
    (hwords : ∀ perf eff, ∀ w ∈ ws, w.r = 0 ∧ w.n = 8 ∧ 8 ≤ w.off ∧ FrWord m0 (w.off - 8) (w.v.eval (A.envAt k (gT m0 tb perf eff x) st.data)).toNat st.data)
    (w8 : FrWord m0 8 (itAt tb).toNat st.data) (hpc : st.pc = Host.addrOf (k + A.i)) (hr : Reaches s0 st) (hret : ∀ lf ∈ lv, ∃ j, lf.stop = .at j)
    (cont : ∀ perf eff, T = perf + eff → Reads A recFrame 8 S m0 st.data.dmem (gT m0 tb perf eff x) [(addrOf topologyLabel, 20), (itAt tb, 1)] →
      AllOf (fun lf ↦ ∀ st', lf.Holds (A.envAt k (gT m0 tb perf eff x) st.data) k st' → Reaches s0 st' → Eventually (step1 Host.exe) R st') lv) : Eventually (step1 Host.exe) R st := by
  obtain ⟨⟨perf, eff, t1, t2, t3, t4, t5⟩, hro1, -⟩ := topo_readOk H hAr hk
  have hro2 := task_readOk H hAr hS hAr.task hk
  have hap : Apart (addrOf topologyLabel) 20 (itAt tb) 1 := Fragment.apart_of_disjoint (by decide) (by decide) hro1.wrap hro2.wrap fun q h1 h2 ↦ hto (one_eq h2 ▸ h1)
  have hrg : A.regions (gT m0 tb perf eff x) = [(rspOf m0 - BitVec.ofNat 64 (recFrame + 8), recFrame + 16 + 8), (addrOf topologyLabel, 20), (itAt tb, 1)] := by
    show A.rs.map _ = _
    rw [hrs]
    rfl
  have hA : Reads A recFrame 8 S m0 st.data.dmem (gT m0 tb perf eff x) [(addrOf topologyLabel, 20), (itAt tb, 1)] := by
    refine ⟨hrg, fun r hr ↦ ?_, List.pairwise_pair.mpr hap, by decide⟩
    rcases List.mem_cons.mp hr with rfl | hr
    · exact hro1
    · obtain rfl := List.mem_singleton.mp hr
      exact hro2
  have b1 : (A.envAt k (gT m0 tb perf eff x) st.data).base 1 = addrOf topologyLabel := by
    show (((A.regions _)[1]?).map (·.1)).getD 0 = _
    rw [hrg]; rfl
  have b2 : (A.envAt k (gT m0 tb perf eff x) st.data).base 2 = itAt tb := by
    show (((A.regions _)[2]?).map (·.1)).getD 0 = _
    rw [hrg]; rfl
  refine ro_walk H hAr hA hk hS hp hw hpc (fun q hq ↦ ?_) (fun w hw hw0 ↦ ?_) (fun w hw hw0 ↦ ?_) (fun q hq ↦ ?_) (fun p hp' ↦ absurd (hz.1 ▸ hp') List.not_mem_nil) hz.2.1 hz.2.2 (allOf_of_forall fun lf hl ↦ ?_) hr (cont perf eff t4 hA)
  · rcases hregs perf eff q hq with rfl | h
    · rw [show (Sym.ptr 0 8) = Sym.ptr 0 ((0 + 8 : Nat) : Int) from rfl, hA.eval_ptr (k := k) 0]
      exact hk.rsp.trans (by unfold slot; simp)
    · exact h
  · rw [hws] at hw
    rcases List.mem_append.mp hw with hw | hw
    · exact (hwords perf eff w hw).2
    simp only [taskW, topoW, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with (rfl | rfl) | rfl | rfl | rfl
    · refine ⟨rfl, by decide, ?_⟩
      have e : (Sym.ptr 2 0).eval (A.envAt k (gT m0 tb perf eff x) st.data) = itAt tb := by
        show (A.envAt k (gT m0 tb perf eff x) st.data).base 2 + BitVec.ofInt 64 0 = _
        rw [b2, ofInt0]
      rw [e]
      exact w8
    all_goals exact absurd hw0 (by decide)
  · rw [hws] at hw
    rcases List.mem_append.mp hw with hw | hw
    · exact absurd (hwords perf eff w hw).1 hw0
    simp only [taskW, topoW, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with (rfl | rfl) | rfl | rfl | rfl
    · exact absurd rfl hw0
    · intro i hi
      have hi : i < 1 := hi
      obtain rfl : i = 0 := by omega
      show st.data.dmem.get? ((A.envAt k (gT m0 tb perf eff x) st.data).base 2 + BitVec.ofNat 64 (0 + 0)) = _
      rw [b2]
      exact (hk.inTask.byte (i := 0) (by decide)).trans rfl
    · intro i hi
      have := known_word (d := st.data) (word_nat t1) hi
      show st.data.dmem.get? ((A.envAt k (gT m0 tb perf eff x) st.data).base 1 + BitVec.ofNat 64 (0 + i)) = _
      rw [b1, Nat.zero_add]
      exact this
    · intro i hi
      have := known_word (d := st.data) (word_nat t2) hi
      show st.data.dmem.get? ((A.envAt k (gT m0 tb perf eff x) st.data).base 1 + BitVec.ofNat 64 (8 + i)) = _
      rw [b1, BitVec.ofNat_add, ← BitVec.add_assoc]
      exact this
    · intro i hi
      have hi : i < 4 := hi
      have := t3.byte hi
      show st.data.dmem.get? ((A.envAt k (gT m0 tb perf eff x) st.data).base 1 + BitVec.ofNat 64 (16 + i)) = _
      rw [b1, BitVec.ofNat_add, ← BitVec.add_assoc]
      refine this.trans ?_
      have h4 : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
      rcases h4 with rfl | rfl | rfl | rfl <;> rfl
  · rw [hlb] at hq
    obtain rfl := List.mem_singleton.mp hq
    exact b1
  · obtain ⟨j, hj⟩ := hret lf hl
    rw [hj]
    exact trivial

/-- **A leaf of such a walk.** -/
theorem task_leaf {A : Cut2} {perf eff : Nat} {x : Nat → BitVec 64} (hA : Reads A recFrame 8 S m0 st.data.dmem (gT m0 tb perf eff x) [(addrOf topologyLabel, 20), (itAt tb, 1)])
    (hk : CallKept rt S σ T pool wp tb cell sc recFrame blocks ps m0 σ' lines' own st.data) {lf : Leaf} {st' : MachineState} (hl : lf.Holds (A.envAt k (gT m0 tb perf eff x) st.data) k st')
    (h1 : lf.S.reg .rsp = some (.ptr 0 ((0 + 8 : Nat) : Int))) {lim : List (Nat × Nat × Nat)} (h2 : writesWithin lf.S lim = true) (h3 : taskLim lim = true) :
    Lead m0 recFrame tb st.data st'.data ∧ FrSame m0 recFrame frN (frOf lim) st.data.dmem st'.data.dmem ∧
      (∀ {o : Nat} {v : Sym}, hasWord A lf.S 0 (o + 8) v = true → FrWord m0 o (v.eval (A.envAt k (gT m0 tb perf eff x) st.data)).toNat st'.data) ∧
      ∀ {o p : Nat}, hasWord A lf.S 0 (o + 8) (.ptr 0 ((p + 8 : Nat) : Int)) = true → FrWord m0 o (fr m0 p).toNat st'.data := by
  have hwf := hA.wf (k := k) H hAr hk hS
  obtain ⟨l1, l2, l3⟩ := lead_leaf H hAr hS hA hwf hl (F' := recFrame) (b := 8) rfl h2 (fun p hp ↦ by
    have := List.all_eq_true.mp h3 p hp
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, Nat.ble_eq] at this
    rcases this with ⟨⟨a, b⟩, c⟩ | rfl
    · exact .inl ⟨a, b, c⟩
    · exact .inr ⟨1, rfl, rfl, Nat.le_refl _⟩)
  have rs : rspOf st'.data = rspOf st.data := by
    refine ((hl.1.regs .rsp _ h1).trans ((hA.eval_ptr (k := k) 0).trans ?_)).trans hk.rsp.symm
    unfold slot; simp
  refine ⟨⟨rs, (hl.1.df.trans rfl).trans hk.df, l3, l1⟩, l2, fun h ↦ ro_fr hA hl h, fun {o p} h ↦ ?_⟩
  have := ro_fr hA hl h
  rwa [hA.eval_ptr (k := k) p] at this

/-- **The body calls the trampoline itself** (directive `A.i`), from a state that the code reaches from the cut's state `m1` with writes to its frame and `IN_TASK` only. -/
theorem lone_call {m1 : MachineData} {A : Cut2} {r : Reg64} {kr : List Reg64} {o ret : Nat} {l : Label} {jt : List (Nat × Nat)} {cuts : List Nat} {lv : List Leaf} (hw : run recCode jt cuts A.i A.S = some lv)
    (hA0 : A.rs = [(17, 7840)] ∧ A.regs = [(.rsp, .ptr 0 8), (r, .var 20)] ∧ A.words = [] ∧ A.labels = [] ∧ A.aliases = [] ∧ A.vregs = [] ∧ A.bounds = [] ∧ A.ret = ret)
    (hv : ∀ lf ∈ lv, (∃ j, lf.stop = .at j ∧ ∀ {env : Env} {st : MachineState}, env.vars 20 = BitVec.ofNat 64 t → ¬ lf.Holds env k st) ∨ ∃ c S0, lf = ⟨c, S0, .call l ret⟩ ∧ callOk o kr S0 = true)
    (hp : Placed recCode k) (hk : CallKept rt S σ T pool wp tb cell sc recFrame blocks ps m0 σ' lines' own m1) (L : Lead m0 recFrame tb m1 st.data) (ht : t < 2 ^ 64)
    (r14 : reg st.data r = BitVec.ofNat 64 t) (hpc : st.pc = Host.addrOf (k + A.i)) (hr : Reaches s0 st)
    (cont : ∀ c, Lead m0 (recFrame + 8) tb m1 { c.data with regs := m1.regs } → FrSame m0 recFrame frN [] st.data.dmem c.data.dmem →
      c.data.df = false → rspOf c.data = rspOf m0 - BitVec.ofNat 64 (recFrame + 8) → reg c.data .rdi = fr m0 o → (reg c.data .rsi).toNat = 0 → (reg c.data .rdx).toNat = t →
      c.pc = Kraken.label! l → retOf c.data = Host.addrOf (k + ret) → (∀ r' ∈ kr, reg c.data r' = reg st.data r') → Reaches s0 c → Eventually (step1 Host.exe) R c) :
    Eventually (step1 Host.exe) R st := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ := hA0
  let g := gT m0 tb 0 0 fun _ ↦ BitVec.ofNat 64 t
  have hrg : A.regions g = (rspOf m0 - BitVec.ofNat 64 (recFrame + 8), recFrame + 16 + 8) :: [] := by
    show A.rs.map _ = _
    rw [a1]; rfl
  have hA1 : Reads A recFrame 8 S m0 m1.dmem g [] := ⟨hrg, fun _ h ↦ absurd h List.not_mem_nil, .nil, by decide⟩
  have hA : Reads A recFrame 8 S m0 st.data.dmem g [] := ⟨hrg, fun _ h ↦ absurd h List.not_mem_nil, .nil, by decide⟩
  have hwf1 := Reads.wf (k := k) (st := { st with data := m1 }) H hAr hA1 hk hS
  have hb1 : (A.envAt k g m1).regions[0]? = some (rspOf m0 - BitVec.ofNat 64 (recFrame + 8), recFrame + 16 + 8) := by show (A.regions g)[0]? = _; rw [hrg]; rfl
  have hwf : (A.envAt k g st.data).WFRo := wf_of (fun r hr ↦ by
    rw [hrg] at hr
    obtain rfl := List.mem_singleton.mp hr
    exact ⟨fun i hi ↦ L.kept _ (hwf1.mapped 0 _ _ hb1 i hi), hwf1.noWrap 0 _ _ hb1⟩) (by rw [hrg]; exact List.pairwise_singleton _ _)
  have hrsp : rspOf st.data = slot m0 recFrame 0 := (L.rsp.trans hk.rsp).trans (by unfold slot; simp)
  refine walk_step hp hw hpc hwf (Cut2.match_of (fun q hq ↦ ?_) (fun w hw ↦ absurd (a3 ▸ hw) List.not_mem_nil) (fun p hp' ↦ absurd (a4 ▸ hp') List.not_mem_nil) (fun p hp' ↦ absurd (a5 ▸ hp') List.not_mem_nil) (fun p hp' ↦ absurd (a6 ▸ hp') List.not_mem_nil)
    (fun p hp' ↦ absurd (a7 ▸ hp') List.not_mem_nil)) (allOf_of_forall fun lf hlf ↦ ?_) hr (allOf_of_forall fun lf hlf c hl hr' ↦ ?_)
  · rw [a2] at hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact hrsp.trans (hA.eval_ptr (k := k) 0).symm
    · exact r14
  · rcases hv lf hlf with ⟨j, e, -⟩ | ⟨c, S0, rfl, -⟩
    · rw [e]; exact trivial
    · show (Host.addrOf (k + A.ret)).toBitVec = _
      rw [a8]
  rcases hv lf hlf with ⟨j, -, hno⟩ | ⟨cs, S0, rfl, hok⟩
  · exact absurd hl (hno rfl)
  simp only [callOk, Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨r5, ⟨⟨⟨hw', r1⟩, r2⟩, r3⟩, r4⟩ := hok
  obtain ⟨l1, l2, l3⟩ := lead_leaf H hAr hS hA hwf hl (F' := recFrame + 8) (b := 0) rfl (lim := [(0, 0, 8)]) hw' (fun p hp ↦ by
    obtain rfl := List.mem_singleton.mp hp
    exact .inl (by decide))
  have hpc' : c.pc = Kraken.label! l ∧ retOf c.data = Host.addrOf (k + ret) := hl.2.2
  have rs : rspOf c.data = rspOf m0 - BitVec.ofNat 64 (recFrame + 8) := by
    refine (hl.1.regs .rsp _ r1).trans ?_
    show (A.envAt k g st.data).base 0 + BitVec.ofInt 64 0 = _
    rw [ofInt0]
    show (((A.regions g)[0]?).map (·.1)).getD 0 = _
    rw [hrg]; rfl
  have df : c.data.df = false := (hl.1.df.trans rfl).trans L.df
  refine cont c ⟨rfl, df, fun q hq ↦ l3 q (L.kept q hq), fun q hq ↦ (l1 q hq).trans (L.same q fun hx ↦ hq (hx.imp_left fun hx ↦ ⟨Nat.le_trans (Nat.sub_le_sub_left (Nat.le_add_right _ _) _) hx.1, hx.2⟩))⟩ (l2.mono (by decide)) df rs
    ((hl.1.regs .rdi _ r2).trans (hA.eval_ptr (k := k) o)) (by rw [show reg c.data .rsi = _ from hl.1.regs .rsi _ r3]; rfl) ((congrArg BitVec.toNat (hl.1.regs .rdx _ r4)).trans (by
      rw [show (Sym.var 20).eval (A.envAt k g st.data) = BitVec.ofNat 64 t from rfl, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ht])) hpc'.1 hpc'.2 (fun r' hr2 ↦ hl.1.regs r' (.reg r') (eq_of_beq (List.all_eq_true.mp r5 r' hr2))) hr'

/-- **`IN_TASK` is clear**, from directive `B.i` to `j`. -/
theorem task_clear {B : Cut2} {j : Nat} {jt : List (Nat × Nat)} {cuts : List Nat} {S0 : SState} (hw : run recCode jt cuts B.i B.S = some [⟨[], S0, .at j⟩])
    (hB : B.rs = [(17, 7832), (31, 1)] ∧ B.regs = [(.rsp, .ptr 0 8)] ∧ B.words = [fw 8 (.ptr 1 0)] ∧ B.labels = [] ∧ B.aliases = [] ∧ B.vregs = [] ∧ B.bounds = []) (hok : clearOk S0 = true)
    (hp : Placed recCode k) (hsp : rspOf st.data = rspOf m0 - BitVec.ofNat 64 recFrame) (hm : Mapped st.data.dmem (rspOf m0 - BitVec.ofNat 64 (recFrame + 8)) (recFrame + 16)) (w8 : FrWord m0 8 (itAt tb).toNat st.data)
    (hit : (st.data.dmem.get? (itAt tb)).isSome) (hpc : st.pc = Host.addrOf (k + B.i)) (hr : Reaches s0 st)
    (cont : ∀ st', rspOf st'.data = rspOf st.data → st'.data.df = st.data.df → Kept st.data.dmem st'.data.dmem → (∀ q, q ≠ itAt tb → st'.data.dmem.get? q = st.data.dmem.get? q) → st'.data.dmem.get? (itAt tb) = some 0 →
      st'.pc = Host.addrOf (k + j) → (∀ r, S0.reg r = some (.reg r) → reg st'.data r = reg st.data r) → Reaches s0 st' → Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := hB
  simp only [clearOk, Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨o1, o2⟩, o3⟩ := hok
  let g := gT m0 tb 0 0 fun _ ↦ 0
  have hrg : B.regions g = [(rspOf m0 - BitVec.ofNat 64 (recFrame + 8), recFrame + 16), (itAt tb, 1)] := by
    show B.rs.map _ = _
    rw [a1]; rfl
  have b0 : (B.envAt k g st.data).base 0 = rspOf m0 - BitVec.ofNat 64 (recFrame + 8) := by
    show (((B.regions g)[0]?).map (·.1)).getD 0 = _
    rw [hrg]; rfl
  have b1 : (B.envAt k g st.data).base 1 = itAt tb := by
    show (((B.regions g)[1]?).map (·.1)).getD 0 = _
    rw [hrg]; rfl
  have hr1 := H.rsp
  have h3 := H.sub hS
  have hnw : NoWrap (rspOf m0 - BitVec.ofNat 64 (recFrame + 8)) (recFrame + 16) := by unfold NoWrap; rw [h3]; omega
  have hitw : NoWrap (itAt tb) 1 := by unfold NoWrap; have := (itAt tb).isLt; omega
  have hwf : (B.envAt k g st.data).WFRo := by
    have hap : Apart (rspOf m0 - BitVec.ofNat 64 (recFrame + 8)) (recFrame + 16) (itAt tb) 1 := Fragment.apart_of_disjoint (by decide) (by decide) hnw hitw fun q h1 h2 ↦ by
      rw [one_eq h2, inRange_iff hnw, h3] at h1
      exact H.taskOff.1 (show scratchRet m0 S (itAt tb) from H.stkR.mpr (by omega))
    refine wf_of (fun r hr ↦ ?_) (by rw [hrg]; exact List.pairwise_pair.mpr hap)
    rw [hrg] at hr
    rcases List.mem_cons.mp hr with rfl | hr
    · exact ⟨hm, hnw⟩
    · obtain rfl := List.mem_singleton.mp hr
      refine ⟨fun i hi ↦ ?_, hitw⟩
      have hi : i < 1 := hi
      obtain rfl : i = 0 := by omega
      show (st.data.dmem.get? (itAt tb + 0#64)).isSome
      rwa [BitVec.add_zero]
  have hsl : ∀ o, (rspOf m0 - BitVec.ofNat 64 (recFrame + 8)) + BitVec.ofNat 64 (o + 8) = fr m0 o := fun o ↦ base_slot recFrame o
  have e8 : (rspOf m0 - BitVec.ofNat 64 (recFrame + 8)) + BitVec.ofInt 64 8 = rspOf m0 - BitVec.ofNat 64 recFrame := by
    refine (hsl 0).trans ?_
    unfold fr
    simp
  refine walk_step hp hw hpc hwf (Cut2.match_of (fun q hq ↦ ?_) (fun w hw i hi ↦ ?_) (fun p hp' ↦ absurd (a4 ▸ hp') List.not_mem_nil) (fun p hp' ↦ absurd (a5 ▸ hp') List.not_mem_nil) (fun p hp' ↦ absurd (a6 ▸ hp') List.not_mem_nil)
    (fun p hp' ↦ absurd (a7 ▸ hp') List.not_mem_nil)) ⟨trivial, trivial⟩ hr ⟨fun st' hl hr' ↦ ?_, trivial⟩
  · rw [a2] at hq
    obtain rfl := List.mem_singleton.mp hq
    refine hsp.trans ?_
    show _ = (B.envAt k g st.data).base 0 + BitVec.ofInt 64 8
    rw [b0, e8]
  · rw [a3] at hw
    obtain rfl := List.mem_singleton.mp hw
    have hx := known_word (d := st.data) (v := itAt tb) w8 hi
    show st.data.dmem.get? ((B.envAt k g st.data).base 0 + BitVec.ofNat 64 ((8 + 8) + i)) = some (Sym.byteOf ((B.envAt k g st.data).base 1 + BitVec.ofInt 64 0) i)
    have e : (rspOf m0 - BitVec.ofNat 64 (recFrame + 8)) + BitVec.ofNat 64 ((8 + 8) + i) = fr m0 8 + BitVec.ofNat 64 i := by rw [← hsl 8, BitVec.add_assoc, ← BitVec.ofNat_add]
    rw [b0, b1, ofInt0, e]
    exact hx
  have hs := hl.1.sameOutside_within hwf (lim := [(1, 0, 1)]) o1
  have hb : (B.envAt k g st.data).regions[1]? = some (itAt tb, 1) := by show (B.regions g)[1]? = _; rw [hrg]; rfl
  refine cont st' ?_ (hl.1.df.trans rfl) (hl.1.kept_ro hwf) (fun q hq ↦ hs q fun ⟨p, hp, b, sz, e, l1, l2⟩ ↦ hq ?_) ?_ hl.2.2 (fun r h ↦ hl.1.regs r _ h) hr'
  · refine (hl.1.regs .rsp _ o2).trans (Eq.trans ?_ hsp.symm)
    show (B.envAt k g st.data).base 0 + BitVec.ofInt 64 8 = _
    rw [b0, e8]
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
  {m0 m1 : MachineData} {lines' : Nat → BitVec 64 × Nat} {own own2 ts : List (BitVec 64 × Nat)} {k : Nat} {s0 st : MachineState} {R : MachineState → Prop}

local notation "taken" => a.owned ++ a.psBufs.blocks

/-- **A chunk job of the body**, from the published environment to the clear `IN_TASK`: on the pool's threads from directive `C.start`, or by the body itself from `A.i`. `own2`: the blocks that are followed; the job writes none. -/
theorem job_done (H : Home rt S σ T pool wp tb cell sc taken a.ps m0) (hAr : Args σ T pool wp tb cell sc taken a.ps m0 8) (hp : Placed recCode k)
    {C : SiteC} (hC : C.Ok) (hcode : C.code = recCode) (hCN : C.N + 8 ≤ recFrame) (hfw : ∀ x ∈ C.frW, x.1 + x.2 + 48 ≤ recFrame) (hkn : C.kn = []) {l : Label}
    (Ro : SiteRo S σ T pool wp tb cell sc taken a.ps m0 C.vt (Kraken.label! l)) (hro : RoAt S σ T pool wp tb cell sc taken a.ps m0 ts) (hd : DrainSpecMachine rt Sd cell sc.off) (hbud : rt.budget ≤ Sd + drainFrame)
    (hS : Sd + drainFrame + 8 + recFrame ≤ S) (hT0 : 0 < T) (hk : CallKept rt S σ T pool wp tb cell sc recFrame taken a.ps m0 σ' lines' own m1) (L : Lead m0 recFrame tb m1 st.data) {Lf : List (Nat × Nat)}
    (hf : FrSame m0 recFrame frN Lf m1.dmem st.data.dmem) (w8 : FrWord m0 8 (itAt tb).toNat m1) (hcl : clear (Lf ++ C.frW.map fun x ↦ (x.1, x.1 + x.2)) 8 = true) {J : ChunkJob}
    (body : ∀ {m : MachineData} {F' : Nat}, F' ≤ S → recFrame ≤ F' → Lead m0 F' tb m1 m → FrSame m0 recFrame frN [] st.data.dmem m.dmem → ChunkBody C m0 recFrame own ts J m)
    (hrun : J.ChunksRun rt Sd T (addrOf C.vt) cell (Kraken.label! l) fun _ ↦ False) (halone : J.Alone Sd (Kraken.label! l))
    {A : Cut2} {r : Reg64} {kr : List Reg64} (hkO : C.tkO = none) (htk : reg st.data C.tk = BitVec.ofNat 64 (tasks J)) (htr : C.tk = r) (hpc : st.pc = Host.addrOf (k + C.start) ∧ 2 ≤ T ∨ st.pc = Host.addrOf (k + A.i))
    {jt : List (Nat × Nat)} {cuts : List Nat} {lv : List Leaf} (hw : run recCode jt cuts A.i A.S = some lv)
    (hA0 : A.rs = [(17, 7840)] ∧ A.regs = [(.rsp, .ptr 0 8), (r, .var 20)] ∧ A.words = [] ∧ A.labels = [] ∧ A.aliases = [] ∧ A.vregs = [] ∧ A.bounds = [] ∧ A.ret = C.fin)
    (hv : ∀ lf ∈ lv, (∃ j, lf.stop = .at j ∧ ∀ {env : Env} {st : MachineState}, env.vars 20 = BitVec.ofNat 64 (tasks J) → ¬ lf.Holds env k st) ∨ ∃ c S0, lf = ⟨c, S0, .call l C.fin⟩ ∧ callOk C.env kr S0 = true)
    {B : Cut2} {j : Nat} {jt' : List (Nat × Nat)} {cuts' : List Nat} {S0 : SState} (hwB : run recCode jt' cuts' B.i B.S = some [⟨[], S0, .at j⟩]) (hBi : B.i = C.fin)
    (hB : B.rs = [(17, 7832), (31, 1)] ∧ B.regs = [(.rsp, .ptr 0 8)] ∧ B.words = [fw 8 (.ptr 1 0)] ∧ B.labels = [] ∧ B.aliases = [] ∧ B.vregs = [] ∧ B.bounds = []) (hok : clearOk S0 = true)
    (hkr : ∀ r ∈ kr, (r, RV.kept) ∈ C.regs ∧ calleeSaved r = true ∧ S0.reg r = some (.reg r)) (h2 : ∀ x ∈ own2, x ∈ own) (hoff : ∀ x ∈ own2, ∀ q, InRange x.1 x.2 q → ¬ J.Out q) (hr : Reaches s0 st)
    (cont : ∀ st' σ2 l2 d, Mid rt S σ T pool wp tb cell sc taken a.ps m0 m1.dmem own2 recFrame σ2 l2 own (Lf ++ C.frW.map fun x ↦ (x.1, x.1 + x.2)) st'.data → st'.pc = Host.addrOf (k + j) → (∀ r ∈ kr, reg st'.data r = reg st.data r) →
      (∀ j < J.n, ∀ i < J.sz, st'.data.dmem.get? (J.base + BitVec.ofNat 64 (J.sz * j + i)) = some (J.new d j i)) → Reaches s0 st' → Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  have hrf : recFrame = 7816 := rfl
  have hdr : drainFrame = 128 := rfl
  have hS8 : recFrame + 8 ≤ S := by omega
  subst htr
  -- From the job's end on.
  have fin : ∀ {e : MachineState} {m : MachineData} {F' : Nat} {Lc : List (Nat × Nat)}, F' ≤ S → recFrame ≤ F' → Lead m0 F' tb m1 m → FrSame m0 recFrame frN Lf m1.dmem m.dmem → (∀ r ∈ Lc, r ∈ C.frW.map fun x ↦ (x.1, x.1 + x.2)) →
      ChunkBody C m0 recFrame own ts J m → ChunkLeft rt S σ T pool wp tb cell sc taken a.ps m0 own recFrame 8 Lc J m e.data → (∀ r ∈ kr, reg e.data r = reg st.data r) →
      e.pc = Host.addrOf (k + C.fin) → Reaches s0 e → Eventually (step1 Host.exe) R e := by
    intro e m F' Lc hF hFF hLm hfm hLc hb D hreg hpe hre
    have hfe := hfm.trans D.frame
    have hcl' : clear (Lf ++ Lc) 8 = true := List.all_eq_true.mpr fun r hr ↦ List.all_eq_true.mp hcl r ((List.mem_append.mp hr).elim (fun h ↦ List.mem_append_left _ h) fun h ↦ List.mem_append_right _ (hLc r h))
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
    refine task_clear H hAr hS8 hwB hB hok hp D.rsp hmp (hfe.frWord w8 hcl' (by decide)) D.map (hpe.trans (by rw [hBi])) hre fun e' r1 r2 r3 r4 r5 hpc2 hr3 hr2 ↦ ?_
    obtain ⟨⟨σ2, l2, hM⟩, hnew⟩ := chunks_end H hAr hS8 hk hF hLm hfm D hb.out h2 hoff r1 r2 r3 r4 r5
    exact cont e' σ2 l2 _ (hM.widen fun r hr ↦ (List.mem_append.mp hr).elim (fun h ↦ List.mem_append_left _ h) fun h ↦ List.mem_append_right _ (hLc r h)) hpc2
      (fun r hr ↦ (hr3 r (hkr r hr).2.2).trans (hreg r hr)) hnew hr2
  have hts : tasks J < 2 ^ 64 := Nat.lt_trans (body (by omega) (Nat.le_refl _) L (fun _ _ _ ↦ rfl)).small (by decide)
  rcases hpc with ⟨hpc', hT⟩ | hpc'
  · have B := body (by omega) (Nat.le_refl _) L (fun _ _ _ ↦ rfl)
    refine (eventually_reaches (chunks_pool H hk hAr hC (hcode ▸ hp) Ro hro L (by decide) (by decide) hS hT hCN hfw (fun _ hx ↦ by rw [hkn] at hx; nomatch hx) hbud hd B (by simp only [SiteC.tkVal, hkO]; rw [htk, nat64 hts]) hrun hpc')).bind
      fun e ⟨⟨e1, e2, D⟩, hr2⟩ ↦ fin (by omega) (Nat.le_refl _) L hf (fun _ h ↦ h) B D (fun r hr ↦ e2 _ (hkr r hr).1) e1 (hr.trans hr2)
  · refine lone_call H hAr hS8 hw hA0 hv hp hk L hts htk hpc' hr fun c l1 l2 l4 l5 l6 l7 l8 l9 l10 l11 hr2 ↦ ?_
    have hfc := hf.trans l2
    rw [List.append_nil] at hfc
    have B := body hS8 (Nat.le_add_right _ _) l1 l2
    refine (eventually_reaches (chunks_lone H hk hAr hro l1 hT0 (by decide) (by decide) (by omega) (C := C) ⟨B.data, B.bytes, B.out, B.ok, B.inv, B.pos, B.small⟩ halone l5 l4 (l6.trans B.data.symm) l7 l8 l9)).bind
      fun e ⟨⟨e1, e2, D⟩, hr3⟩ ↦ fin (m := { c.data with regs := m1.regs }) hS8 (Nat.le_add_right _ _) l1 hfc (fun _ h ↦ absurd h List.not_mem_nil) B ⟨D.rsp, D.df, D.kept, D.frame, D.held, D.state, D.map, D.new⟩
        (fun r hr ↦ (e2 r (hkr r hr).2.1).trans (l11 r hr)) (e1.trans l10) (hr2.trans hr3)

end

#guard_axioms task_walk
#guard_axioms task_leaf
#guard_axioms job_done

end

end ProverAsm.Whir.Rec.Weights

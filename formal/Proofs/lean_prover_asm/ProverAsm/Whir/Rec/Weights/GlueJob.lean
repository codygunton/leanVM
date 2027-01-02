module

public import ProverAsm.Whir.Rec.Weights.GlueChunks
public import ProverAsm.Whir.Rec.Weights.ChunkEnd
import all ProverAsm.Whir.Rec.Weights.GlueWalks
import ProverAsm.Whir.Rec.Commit.SlotsNew
import ProverAsm.Whir.Rec.Commit.Sum58Walk
import ProverAsm.Whir.Open.Free
import ProverAsm.Whir.Open.Calls.Body
import ProverX64V3Clmul.Whir.Glue.Run
import ProverAsm.Commit.X64.Keep.PlanArith
import ProverAsm.Heavy

/-!
# The glue: the job (x86-64)

- `job_start` (6380): the closure's words are stored, `IN_TASK` is set; then the pool's way (6402) or the body's own (6503). `job_call` (6503): the call of the trampoline. `job_tail` (6508): `IN_TASK` is clear again.
- `glue_job`: from 6380 to 6511 by either way: the weight's buffer holds the glued weight, and no other followed block has changed.
-/

namespace ProverAsm.Whir.Rec.Weights

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Whir
open ProverAsm.Statement.Whir ProverAsm.Statement.Whir.X64 ProverAsm.Whir.Rec.Kit ProverAsm.Whir.Rec.Commit
open ProverAsm.Whir.Open (FrLow itAt Lead one_eq chunks_pool chunks_lone own_live own_eq)
open ProverAsm.Commit.X64.Keep (add_nat ult_nat)
open ProverX64V3Clmul.Whir.Chunks (glueLabel)
open LeanVM.Parameters LeanVM.Protocol.Verifier LeanVM.Prover

set_option linter.unusedSectionVars false

@[expose] public section

/-- What the code stores before the job. -/
def limJ : List (Nat × Nat × Nat) := [(0, 344, 360), (0, 616, 624), (2, 0, 1)]

/-- The ghosts of the code around the job. -/
def gJ [Kraken.Labels] (m0 : MachineData) (tb : BitVec 64) (perf eff t : Nat) : Nat → BitVec 64
  | 17 => rspOf m0 - BitVec.ofNat 64 (recFrame + 8)
  | 30 => addrOf topologyLabel
  | 31 => itAt tb
  | 23 => BitVec.ofNat 64 perf
  | 24 => BitVec.ofNat 64 eff
  | 20 => BitVec.ofNat 64 t
  | _ => 0

/-- What the leaves of `wR` are. -/
def rOk (S : SState) : Bool :=
  writesWithin S limJ && S.reg .rsp == some (.ptr 0 8) && S.reg .r14 == some (.var 20) && hasWord atR S 0 616 (.ptr 0 344) && hasWord atR S 0 344 (.ptr 0 648) && hasWord atR S 0 352 (.ptr 0 968)

/-- The ranges of the frame that the code writes from 6380 to 6511. -/
def wroteJ : List (Nat × Nat) := [(336, 352), (608, 616)]

end

public section

theorem r_ok : rOk wR.S0 = true ∧ rOk wR.S1 = true := by decide +kernel

section
variable [Host] {rt : Runtime} {S : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {blocks : List (BitVec 64 × Nat)} {ps : BitVec 64}
  {m0 : MachineData} {lines' : Nat → BitVec 64 × Nat} {own : List (BitVec 64 × Nat)} {k t : Nat} {s0 st : MachineState} {R : MachineState → Prop}

variable (H : Home rt S σ T pool wp tb cell sc blocks ps m0) (hAr : Args σ T pool wp tb cell sc blocks ps m0 8) (hS : recFrame + 8 ≤ S)
include H hAr hS

/-- **The closure's words are stored and `IN_TASK` is set.** -/
theorem job_start (hto : ¬ InRange (addrOf topologyLabel) topoBytes (itAt tb)) (hp : Placed recCode k) (hk : CallKept rt S σ T pool wp tb cell sc recFrame blocks ps m0 σ' lines' own st.data)
    (r14 : reg st.data .r14 = BitVec.ofNat 64 t) (w8 : FrWord m0 8 (itAt tb).toNat st.data) (hT : T < 2 ^ 56) (hpc : st.pc = Host.addrOf (k + 6380)) (hr : Reaches s0 st)
    (cont : ∀ st', Lead m0 recFrame tb st.data st'.data → FrSame m0 recFrame frN wroteJ st.data.dmem st'.data.dmem → reg st'.data .r14 = BitVec.ofNat 64 t → FrWord m0 608 (fr m0 336).toNat st'.data → FrWord m0 336 (fr m0 640).toNat st'.data →
      FrWord m0 344 (fr m0 960).toNat st'.data → (st'.pc = Host.addrOf (k + 6402) ∧ 2 ≤ T ∨ st'.pc = Host.addrOf (k + 6503)) → Reaches s0 st' → Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  obtain ⟨⟨perf, eff, t1, t2, t3, t4, t5⟩, hro1, -⟩ := topo_readOk H hAr hk
  have hro2 := task_readOk H hAr hS hAr.task hk
  have hap : Apart (addrOf topologyLabel) 20 (itAt tb) 1 := Fragment.apart_of_disjoint (by decide) (by decide) hro1.wrap hro2.wrap fun q h1 h2 ↦ hto (one_eq h2 ▸ h1)
  have hA : Reads atR recFrame 8 S m0 st.data.dmem (gJ m0 tb perf eff t) [(addrOf topologyLabel, 20), (itAt tb, 1)] := by
    refine ⟨rfl, fun r hr ↦ ?_, List.pairwise_pair.mpr hap, by decide⟩
    rcases List.mem_cons.mp hr with rfl | hr
    · exact hro1
    · obtain rfl := List.mem_singleton.mp hr
      exact hro2
  have e1 : BinOp.apply .add .W64 (BitVec.ofNat 64 eff) (BitVec.ofNat 64 perf) = BitVec.ofNat 64 T := by rw [add_nat, t4, Nat.add_comm]
  refine ro_walk H hAr hA hk hS hp wR hpc ?_ ?_ ?_ ?_ ?_ rfl rfl ⟨trivial, trivial, trivial, trivial⟩ hr ?_
  · intro q hq
    simp only [atR, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · rw [show (Sym.ptr 0 8) = Sym.ptr 0 ((0 + 8 : Nat) : Int) from rfl, hA.eval_ptr (k := k) 0]
      exact hk.rsp.trans (by unfold slot; simp)
    · exact r14
  · intro w hw hw0
    simp only [atR, topoW, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with (rfl | rfl) | rfl | rfl | rfl
    · refine ⟨rfl, by decide, ?_⟩
      have e : (Sym.ptr 2 0).eval (atR.envAt k (gJ m0 tb perf eff t) st.data) = itAt tb := by
        show itAt tb + BitVec.ofInt 64 0 = _
        rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
      rw [e]
      exact w8
    all_goals exact absurd hw0 (by decide)
  · intro w hw hw0
    simp only [atR, topoW, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hw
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
    simp only [atR, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl
    rfl
  · exact fun p hp' ↦ absurd hp' List.not_mem_nil
  have hwf := hA.wf (k := k) H hAr hk hS
  have key : ∀ {lf : Leaf} {st' : MachineState}, lf.Holds (atR.envAt k (gJ m0 tb perf eff t) st.data) k st' → rOk lf.S = true → (st'.pc = Host.addrOf (k + 6402) ∧ 2 ≤ T ∨ st'.pc = Host.addrOf (k + 6503)) → Reaches s0 st' →
      Eventually (step1 Host.exe) R st' := by
    intro lf st' hl hok hpc' hr'
    simp only [rOk, Bool.and_eq_true, beq_iff_eq] at hok
    obtain ⟨⟨⟨⟨⟨hw, r1⟩, r2⟩, w1⟩, w2⟩, w3⟩ := hok
    obtain ⟨l1, l2, l3⟩ := lead_leaf H hAr hS hA hwf hl (F' := recFrame) (b := 8) rfl hw (fun p hp ↦ by
      simp only [limJ, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl
      · exact .inl (by decide)
      · exact .inl (by decide)
      · exact .inr ⟨1, rfl, rfl, Nat.le_refl _⟩)
    have rs : rspOf st'.data = rspOf st.data := by
      refine ((hl.1.regs .rsp _ r1).trans ((hA.eval_ptr (k := k) 0).trans ?_)).trans hk.rsp.symm
      unfold slot; simp
    have ptr : ∀ {o p : Nat}, hasWord atR lf.S 0 (o + 8) (.ptr 0 ((p + 8 : Nat) : Int)) = true → FrWord m0 o (fr m0 p).toNat st'.data := fun {o p} h ↦ by
      have := ro_fr hA hl h
      rwa [hA.eval_ptr (k := k) p] at this
    exact cont st' ⟨rs, (hl.1.df.trans rfl).trans hk.df, l3, l1⟩ l2 (hl.1.regs .r14 _ r2) (ptr (o := 608) (p := 336) w1) (ptr (o := 336) (p := 640) w2) (ptr (o := 344) (p := 960) w3) hpc' hr'
  refine ⟨fun st' hl hr' ↦ key hl r_ok.1 (.inr hl.2.2) hr', fun st' hl hr' ↦ key hl r_ok.2 (.inr hl.2.2) hr', fun st' hl hr' ↦ key hl r_ok.2 (.inl ⟨hl.2.2, ?_⟩) hr', trivial⟩
  have h : CmpOp.apply .ult .W64 (BinOp.apply .add .W64 (BitVec.ofNat 64 eff) (BitVec.ofNat 64 perf)) (BitVec.ofNat 64 2) = false := hl.2.1.1
  rw [e1, ult_nat (by omega) (by decide), decide_eq_false_iff_not] at h
  omega

/-- **The body calls the trampoline itself**, from a state that the code reaches from the cut's state `m1` with writes to its frame and `IN_TASK` only. -/
theorem job_call {m1 : MachineData} (hp : Placed recCode k) (hk : CallKept rt S σ T pool wp tb cell sc recFrame blocks ps m0 σ' lines' own m1) (L : Lead m0 recFrame tb m1 st.data) (ht : t < 2 ^ 64)
    (r14 : reg st.data .r14 = BitVec.ofNat 64 t) (hpc : st.pc = Host.addrOf (k + 6503)) (hr : Reaches s0 st)
    (cont : ∀ c, Lead m0 (recFrame + 8) tb m1 { c.data with regs := m1.regs } → FrSame m0 recFrame frN [] st.data.dmem c.data.dmem → SameOutside st.data.dmem c.data.dmem (fun q ↦ FrLow m0 (recFrame + 8) q ∨ q = itAt tb) →
      c.data.df = false → rspOf c.data = rspOf m0 - BitVec.ofNat 64 (recFrame + 8) → reg c.data .rdi = fr m0 608 → (reg c.data .rsi).toNat = 0 → (reg c.data .rdx).toNat = t →
      c.pc = Kraken.label! glueLabel → retOf c.data = Host.addrOf (k + 6508) → Reaches s0 c → Eventually (step1 Host.exe) R c) : Eventually (step1 Host.exe) R st := by
  let g := gJ m0 tb 0 0 t
  have hA1 : Reads atL recFrame 8 S m0 m1.dmem g [] := ⟨rfl, fun _ h ↦ absurd h List.not_mem_nil, .nil, by decide⟩
  have hA : Reads atL recFrame 8 S m0 st.data.dmem g [] := ⟨rfl, fun _ h ↦ absurd h List.not_mem_nil, .nil, by decide⟩
  have hwf1 := Reads.wf (k := k) (st := { st with data := m1 }) H hAr hA1 hk hS
  have hwf : (atL.envAt k g st.data).WFRo := wf_of (fun r hr ↦ by
    obtain rfl := List.mem_singleton.mp hr
    exact ⟨fun i hi ↦ L.kept _ (hwf1.mapped 0 _ _ rfl i hi), hwf1.noWrap 0 _ _ rfl⟩) (List.pairwise_singleton _ _)
  have hrsp : rspOf st.data = slot m0 recFrame 0 := (L.rsp.trans hk.rsp).trans (by unfold slot; simp)
  refine walk_step hp wL hpc hwf (Cut2.match_of (fun q hq ↦ ?_) (fun w hw ↦ absurd hw List.not_mem_nil) (fun p hp' ↦ absurd hp' List.not_mem_nil) (fun p hp' ↦ absurd hp' List.not_mem_nil) (fun p hp' ↦ absurd hp' List.not_mem_nil)
    (fun p hp' ↦ absurd hp' List.not_mem_nil)) ⟨rfl, trivial⟩ hr ⟨fun c hl hr' ↦ ?_, trivial⟩
  · simp only [atL, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact hrsp.trans (hA.eval_ptr (k := k) 0).symm
    · exact r14
  obtain ⟨l1, l2, l3⟩ := lead_leaf H hAr hS hA hwf hl (F' := recFrame + 8) (b := 0) rfl (lim := [(0, 0, 8)]) (by decide +kernel) (fun p hp ↦ by
    obtain rfl := List.mem_singleton.mp hp
    exact .inl (by decide))
  have hpc' : c.pc = Kraken.label! glueLabel ∧ retOf c.data = Host.addrOf (k + 6508) := hl.2.2
  have rs : rspOf c.data = rspOf m0 - BitVec.ofNat 64 (recFrame + 8) := by
    refine (hl.1.regs .rsp _ rfl).trans ?_
    show (rspOf m0 - BitVec.ofNat 64 (recFrame + 8)) + BitVec.ofInt 64 0 = _
    rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
  have df : c.data.df = false := (hl.1.df.trans rfl).trans L.df
  exact cont c ⟨rfl, df, fun q hq ↦ l3 q (L.kept q hq), fun q hq ↦ (l1 q hq).trans (L.same q fun hx ↦ hq (hx.imp_left fun hx ↦ ⟨Nat.le_trans (Nat.sub_le_sub_left (Nat.le_add_right _ _) _) hx.1, hx.2⟩))⟩ (l2.mono (by decide)) l1 df rs
    ((hl.1.regs .rdi _ rfl).trans (hA.eval_ptr (k := k) 608)) (by rw [show reg c.data .rsi = _ from hl.1.regs .rsi _ rfl]; rfl) ((congrArg BitVec.toNat (hl.1.regs .rdx _ rfl)).trans (by
      rw [show (Sym.var 20).eval (atL.envAt k g st.data) = BitVec.ofNat 64 t from rfl, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ht])) hpc'.1 hpc'.2 hr'

/-- **`IN_TASK` is clear** (directive 6511). -/
theorem job_tail (hp : Placed recCode k) (hsp : rspOf st.data = rspOf m0 - BitVec.ofNat 64 recFrame) (hm : Mapped st.data.dmem (rspOf m0 - BitVec.ofNat 64 (recFrame + 8)) (recFrame + 16)) (w8 : FrWord m0 8 (itAt tb).toNat st.data)
    (hit : (st.data.dmem.get? (itAt tb)).isSome) (hpc : st.pc = Host.addrOf (k + 6508)) (hr : Reaches s0 st)
    (cont : ∀ st', rspOf st'.data = rspOf st.data → st'.data.df = st.data.df → Kept st.data.dmem st'.data.dmem → (∀ q, q ≠ itAt tb → st'.data.dmem.get? q = st.data.dmem.get? q) → st'.data.dmem.get? (itAt tb) = some 0 →
      st'.pc = Host.addrOf (k + 6511) → Reaches s0 st' → Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  let g := gJ m0 tb 0 0 0
  have hr1 := H.rsp
  have h3 := H.sub hS
  have hnw : NoWrap (rspOf m0 - BitVec.ofNat 64 (recFrame + 8)) (recFrame + 16) := by unfold NoWrap; rw [h3]; omega
  have hitw : NoWrap (itAt tb) 1 := by unfold NoWrap; have := (itAt tb).isLt; omega
  have hwf : (atX.envAt k g st.data).WFRo := by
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
  have e0 : (Sym.ptr 1 0).eval (atX.envAt k g st.data) = itAt tb := by
    show itAt tb + BitVec.ofInt 64 0 = _
    rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
  have hsl : ∀ o, (rspOf m0 - BitVec.ofNat 64 (recFrame + 8)) + BitVec.ofNat 64 (o + 8) = fr m0 o := fun o ↦ by
    unfold fr
    rw [BitVec.ofNat_add recFrame 8, BitVec.ofNat_add o 8]
    generalize BitVec.ofNat 64 recFrame = x
    generalize BitVec.ofNat 64 o = y
    bv_omega
  refine walk_step hp wX hpc hwf (Cut2.match_of (fun q hq ↦ ?_) (fun w hw i hi ↦ ?_) (fun p hp' ↦ absurd hp' List.not_mem_nil) (fun p hp' ↦ absurd hp' List.not_mem_nil) (fun p hp' ↦ absurd hp' List.not_mem_nil)
    (fun p hp' ↦ absurd hp' List.not_mem_nil)) ⟨trivial, trivial⟩ hr ⟨fun st' hl hr' ↦ ?_, trivial⟩
  · obtain rfl := List.mem_singleton.mp hq
    refine hsp.trans ?_
    show _ = (rspOf m0 - BitVec.ofNat 64 (recFrame + 8)) + BitVec.ofNat 64 (0 + 8)
    rw [hsl 0]
    unfold fr
    simp
  · obtain rfl := List.mem_singleton.mp hw
    have hx := known_word (d := st.data) (v := itAt tb) w8 hi
    show st.data.dmem.get? ((rspOf m0 - BitVec.ofNat 64 (recFrame + 8)) + BitVec.ofNat 64 ((8 + 8) + i)) = some (Sym.byteOf ((Sym.ptr 1 0).eval (atX.envAt k g st.data)) i)
    have e : (rspOf m0 - BitVec.ofNat 64 (recFrame + 8)) + BitVec.ofNat 64 ((8 + 8) + i) = fr m0 8 + BitVec.ofNat 64 i := by rw [← hsl 8, BitVec.add_assoc, ← BitVec.ofNat_add]
    rw [e, e0]
    exact hx
  have hs := hl.1.sameOutside_within hwf (lim := [(1, 0, 1)]) (by decide +kernel)
  have hb : (atX.envAt k g st.data).regions[1]? = some (itAt tb, 1) := rfl
  refine cont st' ?_ (hl.1.df.trans rfl) (hl.1.kept_ro hwf) (fun q hq ↦ hs q fun ⟨p, hp, b, sz, e, l1, l2⟩ ↦ hq ?_) ?_ hl.2.2 hr'
  · refine (hl.1.regs .rsp _ rfl).trans (Eq.trans ?_ hsp.symm)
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
    rw [show findWrite 1 0 wX.S0.mem = some (.lit 0, 0) by decide +kernel]
    show some (Sym.byteOf (BitVec.ofNat 64 0) 0) = some 0
    decide

/-- **The glue's job**, from 6380 to 6511, on the pool's threads or by the body itself. `own2`: the blocks that are followed; none is the weight's. -/
theorem glue_job {Sd kg w : Nat} {a : RecArgs} {W' : Array E} {W t0 t1 : Array E} {lam : E} {b pw e0 e1 : BitVec 64} {c0 : Nat} {own2 : List (BitVec 64 × Nat)}
    (hE : RecEntry rt S σ T pool wp tb cell sc a W' m0) (hI : RecImage S σ T pool wp tb cell sc a m0) (htb : sc.tbs 0 = tb) (hp : Placed recCode k) (hpg : Placed ProverX64V3Clmul.Whir.WhirGlueClosure0.code kg)
    (hd : DrainSpecMachine rt Sd cell sc.off) (hbud : rt.budget ≤ Sd + drainFrame) (hSd : 904 ≤ Sd) (hS : Sd + drainFrame + 8 + recFrame ≤ S) (hT0 : 0 < T)
    (hk : CallKept rt S σ T pool wp tb cell sc recFrame (a.owned ++ a.psBufs.blocks) a.ps m0 σ' lines' own st.data)
    (w8 : FrWord m0 8 (itAt tb).toNat st.data) (G : GlueLay m0 e0 e1 pw c0 W.size lam st.data) (hg : GlueReady m0 b pw w W.size st.data) (hw0 : 0 < w) (hwn : w ≤ W.size) (hn : W.size < 2 ^ 31)
    (hW : EsAt st.data.dmem b W.toList) (hb : Held own b (24 * W.size)) (hpw : (pw, 72) ∈ own) (h0 : EsAt st.data.dmem e0 t0.toList) (s0' : t0.size = W.size) (hh0 : Held own e0 (24 * W.size))
    (h1 : EsAt st.data.dmem e1 t1.toList) (s1 : t1.size = W.size) (hh1 : Held own e1 (24 * W.size)) (hne : b ≠ pw ∧ b ≠ e0 ∧ b ≠ e1) (h2 : ∀ x ∈ own2, x ∈ own) (hnb : ∀ x ∈ own2, x.1 ≠ b)
    (hpc : st.pc = Host.addrOf (k + 6380)) (hr : Reaches s0 st)
    (cont : ∀ st' σ2 l2, Mid rt S σ T pool wp tb cell sc (a.owned ++ a.psBufs.blocks) a.ps m0 st.data.dmem own2 recFrame σ2 l2 own wroteJ st'.data → EsAt st'.data.dmem b (glueTablesA lam W [t0, t1]).toList → st'.pc = Host.addrOf (k + 6511) →
      Reaches s0 st' → Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  have H := home_of hE hI htb
  have hAr := args_of hE hI
  have hrf : recFrame = 7816 := rfl
  have hdr : drainFrame = 128 := rfl
  have hS8 : recFrame + 8 ≤ S := by omega
  have Ro := siteRoG (sc := sc) hE hI
  have hn0 : 0 < W.size := by omega
  have hto : ¬ InRange (addrOf topologyLabel) topoBytes (itAt tb) := fun hx ↦ Ro.off H (.inl (.inr (.inl hx)))
  refine job_start H hAr hS8 hto hp hk hg.r14 w8 hE.few.2.2 hpc hr fun s hL hf r14 w608 w336 w344 hpc' hr' ↦ ?_
  have inO : ∀ {q m x}, Held own q m → InRange q m x → InRegions own x := fun hq hx ↦ by
    rcases hq with rfl | ⟨b, hb, rfl, hn⟩
    · exact absurd hx (Nat.not_lt_zero _)
    · exact ⟨b, hb, Nat.lt_of_lt_of_le hx hn⟩
  have kp : ∀ {o v}, FrWord m0 o v st.data → clear wroteJ o = true → o + 8 ≤ frN → FrWord m0 o v s.data := fun hw hc ho ↦ hf.frWord hw hc ho
  -- The job's data, in a state that the code reaches with writes to its frame and `IN_TASK` only.
  have data : ∀ {m : MachineData} {F' : Nat}, F' ≤ S → SameOutside st.data.dmem m.dmem (fun q ↦ FrLow m0 F' q ∨ q = itAt tb) → (∀ x ∈ gluePtrs m0 b (off pw 24) e0 e1 w W.size, FrWord m0 x.1 x.2 m) →
      GlueWords m0 b (off pw 24) e0 e1 t0.toList t1.toList lam w W.size m ∧ EsAt m.dmem b W.toList := fun {m F'} hF hs hws ↦ by
    have same : ∀ {x}, InRegions own x → m.dmem.get? x = st.data.dmem.get? x := fun hx ↦ hs _ (own_off H hk hF hx)
    have es : ∀ {q : BitVec 64} {xs : List E}, EsAt st.data.dmem q xs → Held own q (24 * xs.length) → EsAt m.dmem q xs := fun {q xs} he hh ↦
      ProverX64V3Clmul.Whir.Chunks.es_agree (fun p hp ↦ same (inO hh hp)) he
    have hpp := es G.pows (.inr ⟨_, hpw, rfl, Nat.le_refl _⟩)
    have hpl := (own_live hk hpw).2.1
    unfold NoWrap at hpl
    simp only at hpl
    refine ⟨⟨hws, es_of ?_ fun j hj i hi ↦ ?_, ⟨es h0 (by rw [Array.length_toList, s0']; exact hh0), by rw [Array.length_toList, s0']⟩, ⟨es h1 (by rw [Array.length_toList, s1]; exact hh1), by rw [Array.length_toList, s1]⟩⟩,
      es hW (by rw [Array.length_toList]; exact hb)⟩
    · show (off pw 24).toNat + 48 ≤ _
      rw [show (off pw 24).toNat = pw.toNat + 24 from toNat_add_ofNat _ _ (by omega)]
      omega
    · have := es_byte hpp (j := j + 1) (i := i) (by show j + 1 < 3; exact Nat.succ_lt_succ hj) hi
      have e : off pw 24 + BitVec.ofNat 64 (24 * j + i) = pw + BitVec.ofNat 64 (24 * (j + 1) + i) := by
        unfold off
        rw [BitVec.add_assoc, ← BitVec.ofNat_add]
        congr 2
        omega
      rw [e, this]
      have hj : j = 0 ∨ j = 1 := by have : j < 2 := hj; omega
      rcases hj with rfl | rfl
      · show some ((1 * lam : E).toBytes.getD i 0) = some (lam.toBytes.getD i 0)
        rw [one_mul]
      · show some ((1 * lam * lam : E).toBytes.getD i 0) = some ((lam * lam).toBytes.getD i 0)
        rw [one_mul]
  have ptrs : ∀ x ∈ gluePtrs m0 b (off pw 24) e0 e1 w W.size, FrWord m0 x.1 x.2 s.data := by
    simp only [gluePtrs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨w608, w336, w344, kp hg.w640 (by decide) (by decide), kp hg.w288 (by decide) (by decide), kp hg.w296 (by decide) (by decide), kp hg.w304 (by decide) (by decide), kp hg.w744 (by decide) (by decide), kp hg.w960 (by decide) (by decide),
      kp hg.w968 (by decide) (by decide), kp hg.w976 (by decide) (by decide), kp hg.w376 (by decide) (by decide), kp hg.w384 (by decide) (by decide), kp G.w3144 (by decide) (by decide), kp G.w3152 (by decide) (by decide), kp G.w3192 (by decide) (by decide),
      kp G.w3200 (by decide) (by decide)⟩
  have body : ∀ {m : MachineData} {F' : Nat}, F' ≤ S → recFrame ≤ F' → Lead m0 F' tb st.data m → GlueWords m0 b (off pw 24) e0 e1 t0.toList t1.toList lam w W.size m →
      ProverAsm.Whir.Open.ChunkBody siteG m0 recFrame own glueRo (glueR m0 b (off pw 24) e0 e1 t0.toList t1.toList lam w W.size) m := fun hF hFF L hws ↦
    glue_body hE hI htb hk L hF hFF hws hb hpw (by rw [Array.length_toList, s0']; exact hh0) (by rw [Array.length_toList, s1]; exact hh1) hne hw0 hwn (by omega)
  have hoff : ∀ x ∈ own2, ∀ q, InRange x.1 x.2 q → ¬ (glueR m0 b (off pw 24) e0 e1 t0.toList t1.toList lam w W.size).Out q := fun x hx q hq ho ↦ by
    obtain ⟨bb, hbb, he, hbn⟩ := hb.resolve_left (by omega)
    refine hnb x hx ?_
    rw [own_eq hk (h2 x hx) hbb hq (by rw [he]; exact Nat.lt_of_lt_of_le ho hbn), he]
  -- From the job's end on.
  have fin : ∀ {e : MachineState} {m : MachineData} {F' : Nat}, F' ≤ S → recFrame ≤ F' → Lead m0 F' tb st.data m → FrSame m0 recFrame frN wroteJ st.data.dmem m.dmem → GlueWords m0 b (off pw 24) e0 e1 t0.toList t1.toList lam w W.size m →
      EsAt m.dmem b W.toList → ProverAsm.Whir.Open.ChunkLeft rt S σ T pool wp tb cell sc (a.owned ++ a.psBufs.blocks) a.ps m0 own recFrame 8 [] (glueR m0 b (off pw 24) e0 e1 t0.toList t1.toList lam w W.size) m e.data →
      e.pc = Host.addrOf (k + 6508) → Reaches s0 e → Eventually (step1 Host.exe) R e := by
    intro e m F' hF hFF hLm hfm hws hWm D hpe hre
    have hfe := hfm.trans D.frame
    rw [List.append_nil] at hfe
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
    refine job_tail H hAr hS8 hp D.rsp hmp (hfe.frWord w8 (by decide) (by decide)) D.map hpe hre fun e' r1 r2 r3 r4 r5 hpc2 hr2 ↦ ?_
    obtain ⟨⟨σ2, l2, hM⟩, hnew⟩ := chunks_end H hAr hS8 hk hF hLm hfm D (body hF hFF hLm hws).out h2 hoff r1 r2 r3 r4 r5
    rw [List.append_nil] at hM
    exact cont e' σ2 l2 hM (glue_done hWm s0' s1 hnew) hpc2 hr2
  rcases hpc' with ⟨hpc', hT⟩ | hpc'
  · obtain ⟨hws, hWm⟩ := data (F' := recFrame) (by omega) hL.same ptrs
    refine (eventually_reaches (chunks_pool H hk hAr siteG_ok hp Ro ((ro_of hE hI).sub glueRo_sub) hL (by decide) (by decide) hS hT (by decide) (by decide) (fun _ hx ↦ (nomatch hx)) hbud hd (body (by omega) (Nat.le_refl _) hL hws) ?_
      (ProverX64V3Clmul.Whir.Glue.glue_run kg hpg rt Sd T _ cell _ _ _ _ _ _ hSd) hpc')).bind fun e ⟨⟨e1, _, D⟩, hr2⟩ ↦ fin (by omega) (Nat.le_refl _) hL hf hws hWm D e1 (hr'.trans hr2)
    show (reg s.data .r14).toNat = (W.size + w - 1) / w
    rw [r14, nat64 (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (by omega))]
  · refine job_call H hAr hS8 hp hk hL (t := (W.size + w - 1) / w) (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (by omega)) r14 hpc' hr' fun c l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 hr2 ↦ ?_
    have hfc := hf.trans l2
    rw [List.append_nil] at hfc
    obtain ⟨hws, hWm⟩ := data (F' := recFrame + 8) hS8 l1.same fun x hx ↦ l2.frWord (ptrs x hx) rfl (by
      have : ∀ x ∈ gluePtrs m0 b (off pw 24) e0 e1 w W.size, x.1 + 8 ≤ frN := by simp [gluePtrs]
      exact this x hx)
    have hws' : GlueWords m0 b (off pw 24) e0 e1 t0.toList t1.toList lam w W.size c.data := ⟨hws.words, hws.scalars, hws.first, hws.second⟩
    have B := body hS8 (Nat.le_add_right _ _) l1 (m := { c.data with regs := st.data.regs }) ⟨hws.words, hws.scalars, hws.first, hws.second⟩
    refine (eventually_reaches (chunks_lone H hk hAr ((ro_of hE hI).sub glueRo_sub) l1 hT0 (by decide) (by decide) (by omega) (C := siteG) ⟨B.data, B.bytes, B.out, B.ok, B.inv, B.pos, B.small⟩ (glue_alone hpg hSd hw0 hn0) l5 l4 l6 l7 l8 l9)).bind
      fun e ⟨⟨e1, _, D⟩, hr3⟩ ↦ fin (m := { c.data with regs := st.data.regs }) hS8 (Nat.le_add_right _ _) l1 hfc ⟨hws.words, hws.scalars, hws.first, hws.second⟩ hWm ⟨D.rsp, D.df, D.kept, D.frame, D.held, D.state, D.map, D.new⟩ (e1.trans l10) (hr2.trans hr3)

end

#guard_axioms job_start
#guard_axioms job_call
#guard_axioms job_tail
#guard_axioms glue_job

end

end ProverAsm.Whir.Rec.Weights

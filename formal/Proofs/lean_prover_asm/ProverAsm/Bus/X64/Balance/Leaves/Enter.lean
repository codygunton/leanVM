module

public import ProverAsm.Bus.X64.Balance.Leaves.Parts
public import ProverAsm.Whir.Rec.Kit.FrameWalk
import ProverAsm.Commit.X64.Finish.Kit
import ProverAsm.Runtime.Fragment
import ProverAsm.Heavy

/-!
# The dispatch of the leaves: from the cut to one of its two paths

`tls_step`: `__tls_get_addr` gives the thread's block (2457 to 2459). `head_step`: `IN_TASK` is set; with two tasks and two threads the machine is at the pool's path (2473), else at the other (2578). `lone_step`: the other path, to
the end of the dispatch (2586). `clear_step`: `IN_TASK` is cleared (2588).
-/

namespace ProverAsm.Bus.X64.Balance.Leaves

open LeanVM LeanVM.Parameters LeanVM.Protocol.Verifier
open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64
open ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Bus.Balance ProverAsm.Contract.Bus.Rows ProverAsm.Bus.X64.Balance.CutState ProverAsm.Whir.Rec.Kit
open ProverAsm.Model.Bus.Stages (BusState)
open LeanVM.Protocol.Compile (Sponge)
open ProverAsm.Contract.Whir (CallKept)
open ProverAsm.Contract.Bus.BalanceCallees
open ProverX64V3Clmul.Bus.LeafProveBalance (code)

/-! ## The walks' results -/

theorem oneTls : OneRegion atTls 2456 64 := ⟨rfl, rfl, rfl, ⟨[], rfl, fun _ h ↦ absurd h List.not_mem_nil⟩, rfl, rfl, by decide⟩
theorem oneInl : OneRegion atInl 2456 64 := ⟨rfl, rfl, rfl, ⟨[], rfl, fun _ h ↦ absurd h List.not_mem_nil⟩, rfl, rfl, by decide⟩

@[expose] public section

/-- **The start of a path of the dispatch**, from the cut `m`: `IN_TASK` is set, its address in R14; the tasks' number in R12 as at the cut. -/
structure Opened [Kraken.Labels] (c : Call) (Sr : Nat) (m e : MachineData) : Prop where
  begun : Begun Sr 2456 c.tb c.m0 m e
  rsp : rspOf e = rspOf c.m0 - BitVec.ofNat 64 2456
  r12 : reg e .r12 = reg m .r12
  r14 : reg e .r14 = c.tb + addrOf inTaskDtpoffLabel
  df : e.df = false

/-- **The end of a path**: the job is done, `IN_TASK`'s address still in R14. -/
structure Ended [Host] (k : Nat) (c : Call) (Sr : Nat) (σ' : RtState) (lines : Nat → BitVec 64 × Nat) (w : Work) (m e : MachineData) (σ2 : RtState) (l2 : Nat → BitVec 64 × Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 2586)
  begun : Begun Sr 2456 c.tb c.m0 m e
  done : Done c.rt Sr 2456 σ' c.T c.pool c.wp c.cell { c.sc with lines := lines } c.m0 site.frW w m e σ2 l2 st.data
  rsp : rspOf st.data = rspOf c.m0 - BitVec.ofNat 64 2456
  r14 : reg st.data .r14 = c.tb + addrOf inTaskDtpoffLabel
  df : st.data.df = false

/-- The regions of the walks: the frame, `IN_TASK`, `TOPOLOGY`. -/
def siteRs [Kraken.Labels] (c : Call) : List (BitVec 64 × Nat) := [(rspOf c.m0 - BitVec.ofNat 64 2464, 2536), (c.tb + addrOf inTaskDtpoffLabel, 1), (addrOf topologyLabel, 20)]

/-- The values of the templates' variables. -/
def siteG [Kraken.Labels] (c : Call) (x y : BitVec 64) (j : Nat) : BitVec 64 :=
  if j = 17 then rspOf c.m0 - BitVec.ofNat 64 2464 else if j = 18 then c.tb + addrOf inTaskDtpoffLabel else if j = 19 then addrOf topologyLabel else if j = 20 then x else y

end

public section

section
variable [Host] {c : Call} {F : Fix} {B : Blk} {V : Lev} {G : Grp} {ts : BitVec 64 × Nat} {s : BusState} {sp : Sponge} {σ' : RtState} {lines : Nat → BitVec 64 × Nat} {own : List (BitVec 64 × Nat)} {m e : MachineData}
  {st s0 : MachineState} {k Sr S1 : Nat} {w : Work}

/-! ## `__tls_get_addr` -/

/-- **The thread's block** (directives 2457 to 2459). -/
theorem tls_step (hp : Placed code k) (hE : AtEntry c) (hA : AtTasks c F B V G ts s sp σ' lines st.data) (hpc : st.pc = Host.addrOf (k + 2457)) (htls : TlsGetAddrSpec c.rt Sr c.tb) (hplt : PltJmp "__tls_get_addr") (hSr : Sr + 2464 ≤ c.S)
    (hr : Reaches s0 st) :
    Eventually (step1 Host.exe) (fun st' ↦ st'.pc = Host.addrOf (k + 2459) ∧ reg st'.data .rax = c.tb ∧ ∃ σ'', AtTasks c F B V G ts s sp σ'' lines st'.data) st := by
  have H := hE.home
  have h1 := H.rsp
  have b := hA.base.body
  have hk : CallKept c.rt c.S c.σ c.T c.pool c.wp c.tb c.cell c.sc 2456 c.a.ps.heap.blocks (balancePs c.m0) c.m0 σ' lines _ st.data := b.call
  let g : Nat → BitVec 64 := siteG c 0 0
  have hg : g 17 = rspOf c.m0 - BitVec.ofNat 64 (2456 + 8) := rfl
  refine frame_walk H hE.args hk (by omega) hp wTls oneTls hg hpc (fun p hp' ↦ ?_) (fun _ hw ↦ absurd hw List.not_mem_nil) ⟨rfl, trivial⟩ hr ⟨fun st1 hl1 _ ↦ ?_, trivial⟩
  · simp only [atTls, List.mem_cons, List.not_mem_nil, or_false] at hp'
    subst hp'
    refine hk.rsp.trans ((ptr_slot oneTls hg 0).trans ?_).symm
    simp [slot]
  obtain ⟨o1, o2, o3, o4⟩ := wTls_ok
  obtain ⟨hk1, hf1, hx1⟩ := frame_leaf (f' := 2456 + 8) (o := 0) H hE.args hk (by omega) (by omega) oneTls hg hl1 o2 (by omega) o1 (by decide)
  have b1 : Body c σ' lines _ 8 st1.data := ⟨hk1, holeKept_trans b.hole fun q _ hn ↦ by
    by_cases hs : scratchRet c.m0 c.S q
    · exact absurd hn (not_none_of_some (hk.stk_map H hs))
    · rw [hx1 q hs]; exact hn⟩
  have hbs : ∀ x ∈ psRegion c :: (c.a.ps.heap.blocks ++ F.blocks c.a ++ (B.blocks c.a s ++ levBlocks V (levels0 c.a s) ++ G.blocks (groupsM c.a s) ++ vb 24 ts)), x = psRegion c ∨
      x ∈ c.a.ps.heap.blocks ++ F.blocks c.a ++ (B.blocks c.a s ++ levBlocks V (levels0 c.a s) ++ G.blocks (groupsM c.a s) ++ vb 24 ts) := fun x hx ↦ List.mem_cons.mp hx
  have s1 : Stay c [] (psRegion c :: (c.a.ps.heap.blocks ++ F.blocks c.a ++ (B.blocks c.a s ++ levBlocks V (levels0 c.a s) ++ G.blocks (groupsM c.a s) ++ vb 24 ts))) st.data st1.data :=
    ⟨hf1.mono (by decide), ownSame_off hx1 fun x hx q hq ↦ mine_stk hE b hbs hx hq⟩
  have hdi : reg st1.data .rdi = addrOf inTaskTlsIndexLabel := leaf_reg hl1 o3
  have h12 : reg st1.data .r12 = reg st.data .r12 := leaf_reg hl1 o4
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, htl, -⟩ := hE.call.pre
  have hti := (roAt_entry hE).tlsIndexAt H hk1 (t := addrOf inTaskTlsIndexLabel) (by simp [roRs, constRs, tlsIndexRegions]) htl
  have hrt := hk1.rtPre (Sr := Sr) H (by omega) (by omega)
  have hgot : WordAt st1.data.dmem (gotAddr "__tls_get_addr") 8 (Kraken.label! "__tls_get_addr").toBitVec.toNat := by
    obtain ⟨freed, -, hD, -⟩ := hk1.run
    exact (hD.1.2.2.1 "__tls_get_addr" (by decide)).1
  have hst : st1 = ⟨st1.data, Kraken.label! ("__tls_get_addr" ++ "@PLT")⟩ := by
    have := hl1.2.2.1
    cases st1
    simp only at this ⊢
    rw [this]
    rfl
  rw [hst]
  refine (hplt st1.data hgot).bind fun st2 he ↦ ?_
  subst he
  refine (htls σ' st1.data ⟨hrt, by rw [hdi]; exact hti.1, by rw [hdi]; exact hti.2.1, hk1.rule H (by decide) (by omega)⟩).mono fun st3 ⟨hpc3, hsp3, ⟨σ'', hpost, hlive, hax, hhole⟩, hdf⟩ ↦ ?_
  rw [hl1.2.2.2] at hpc3
  have b3 : Body c σ'' lines (c.a.ps.heap.blocks ++ F.blocks c.a ++ (B.blocks c.a s ++ levBlocks V (levels0 c.a s) ++ G.blocks (groupsM c.a s) ++ vb 24 ts)) 0 st3.data := by
    refine b1.rtCall (Sr := Sr) (old := []) (new := []) hE (by omega) hpost hhole ?_ hdf (fun x ↦ by rw [hlive]; simp) (fun _ h ↦ absurd h List.not_mem_nil) (fun _ h ↦ h.elim) (fun _ h ↦ h.elim) (fun _ h ↦ h.elim) (fun _ h ↦ absurd h List.not_mem_nil)
      (fun x hx ↦ .inl ⟨hx, List.not_mem_nil⟩) (own_nodup hk.own hk.la)
    rw [hsp3, hk1.rsp]
    bv_omega
  refine ⟨hpc3, ?_, σ'', atTasks_keep hE hA b3 (stay_trans0 s1 (stay_rt hE b1 hSr hpost hbs)) ?_⟩
  · rw [hax, hdi, hti.2.2.2]
    exact BitVec.add_zero _
  · exact (hpost.1.1 .r12 rfl).trans h12

/-! ## The regions -/

/-- **The walks' regions** in a memory `e` that has the cut's mapped bytes there. -/
theorem siteRs_ok (hE : AtEntry c) (hb : Body c σ' lines own 0 m) (hS : 2464 ≤ c.S) (hk : ∀ q, InRegions (siteRs c) q → (m.dmem.get? q).isSome → (e.dmem.get? q).isSome) :
    (∀ r ∈ siteRs c, Mapped e.dmem r.1 r.2 ∧ NoWrap r.1 r.2) ∧ (siteRs c).Pairwise fun r r' ↦ Apart r.1 r.2 r'.1 r'.2 := by
  have H := hE.home
  have h1 := H.rsp
  have h2 := hE.args.wrap
  have hk0 : CallKept c.rt c.S c.σ c.T c.pool c.wp c.tb c.cell c.sc 2456 c.a.ps.heap.blocks (balancePs c.m0) c.m0 σ' lines own m := hb.call
  have e0 : (rspOf c.m0 - BitVec.ofNat 64 2464).toNat = (rspOf c.m0).toNat - 2464 := H.sub hS
  have t := taskOff_entry hE
  have hready := hk0.ready
  obtain ⟨perf, eff, w1, w2, w3, -, -⟩ := hready.1.1
  have n0 : NoWrap (rspOf c.m0 - BitVec.ofNat 64 2464) 2536 := by unfold NoWrap; rw [e0]; omega
  have n1 : NoWrap (c.tb + addrOf inTaskDtpoffLabel) 1 := by unfold NoWrap; have := (c.tb + addrOf inTaskDtpoffLabel).isLt; omega
  have n2 : NoWrap (addrOf topologyLabel) 20 := H.wraps.1
  have tread : ∀ {q}, InRange (addrOf topologyLabel) 20 q → DispatchReads c.pool c.wp c.T c.cell c.m0.dmem q := fun hq ↦ .inr (.inl hq)
  have m0' := frame_wf (A := atInl) (k := 0) (g := siteG c 0 0) (st := ⟨m, 0⟩) (n := 64) H hE.args hk0 (by omega) oneInl rfl
  -- a byte of the frame is off all that the call writes besides
  have frame : ∀ {q}, InRange (rspOf c.m0 - BitVec.ofNat 64 2464) 2536 q → ¬ PoolByte c.σ c.T c.pool c.wp c.cell c.sc c.m0 q ∧ q ≠ c.tb + addrOf inTaskDtpoffLabel := fun {q} hq ↦ by
    have hq := (inRange_iff n0).mp hq
    rw [e0] at hq
    by_cases hs : q.toNat < (rspOf c.m0).toNat + 8
    · have := slot_cases H hE.args (F := 2464) hS (o := q.toNat - ((rspOf c.m0).toNat - 2464)) (by omega)
      have e : slot c.m0 2464 (q.toNat - ((rspOf c.m0).toNat - 2464)) = q := BitVec.eq_of_toNat_eq (by rw [H.slot_nat hE.args.wrap hS (by omega)]; omega)
      rw [e] at this
      exact ⟨this.1.2.1, this.2.1⟩
    · have := slot_cases H hE.args (F := 2464) hS (o := q.toNat - ((rspOf c.m0).toNat - 2464)) (by omega)
      have e : slot c.m0 2464 (q.toNat - ((rspOf c.m0).toNat - 2464)) = q := BitVec.eq_of_toNat_eq (by rw [H.slot_nat hE.args.wrap hS (by omega)]; omega)
      rw [e] at this
      exact ⟨this.1.2.1, this.2.1⟩
  have hit : ∀ {q}, InRange (c.tb + addrOf inTaskDtpoffLabel) 1 q → q = c.tb + addrOf inTaskDtpoffLabel := fun {q} hq ↦ by
    have := (inRange_iff n1).mp hq
    exact BitVec.eq_of_toNat_eq (by omega)
  refine ⟨fun r hr ↦ ?_, ?_⟩
  · have nw : NoWrap r.1 r.2 := by
      simp only [siteRs, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl
      exacts [n0, n1, n2]
    refine ⟨fun i hi ↦ hk _ ⟨r, hr, inRange_lt' hi⟩ ?_, nw⟩
    simp only [siteRs, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact m0'.mapped 0 _ _ rfl i hi
    · exact hk0.inTask.1 i hi
    · have hi : i < 20 := hi
      rcases (show i < 8 ∨ (8 ≤ i ∧ i < 16) ∨ 16 ≤ i by omega) with h | ⟨h, h'⟩ | h
      · exact w1.1 i h
      · have := w2.1 (i - 8) (by omega)
        rwa [BitVec.add_assoc, show (8#64 : BitVec 64) + BitVec.ofNat 64 (i - 8) = BitVec.ofNat 64 i by rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, ← BitVec.ofNat_add, show 8 + (i - 8) = i by omega]] at this
      · have := w3.1 (i - 16) (by omega)
        rwa [BitVec.add_assoc, show (16#64 : BitVec 64) + BitVec.ofNat 64 (i - 16) = BitVec.ofNat 64 i by rw [show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, ← BitVec.ofNat_add, show 16 + (i - 16) = i by omega]] at this
  · refine List.pairwise_cons.mpr ⟨fun r hr ↦ ?_, List.pairwise_cons.mpr ⟨fun r hr ↦ ?_, List.pairwise_singleton _ _⟩⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact ProverAsm.Runtime.Fragment.apart_of_disjoint (Nat.zero_lt_succ _) (Nat.zero_lt_succ _) n0 n1 fun q hq hq' ↦ (frame hq).2 (hit hq')
      · exact ProverAsm.Runtime.Fragment.apart_of_disjoint (Nat.zero_lt_succ _) (Nat.zero_lt_succ _) n0 n2 fun q hq hq' ↦ (frame hq).1 (.inl (tread hq'))
    · obtain rfl := List.mem_singleton.mp hr
      exact ProverAsm.Runtime.Fragment.apart_of_disjoint (Nat.zero_lt_succ _) (Nat.zero_lt_succ _) n1 n2 fun q hq hq' ↦ t.reads (hit hq ▸ tread hq')

/-- **A walk's writes at the start of the dispatch**: below the frame, or `IN_TASK`. -/
theorem begun_walk {env : Env} {S : SState} {e' : MachineData} {lim : List (Nat × Nat × Nat)} (hE : AtEntry c) (hS : 2464 ≤ c.S) (b : Begun Sr 2456 c.tb c.m0 m e) (h8 : 8 ≤ Sr) (he : env.mem0 = e.dmem) (hwf : env.WFRo) (hm : Match env S e')
    (hw : writesWithin S lim = true) (h0 : env.regions[0]? = some (rspOf c.m0 - BitVec.ofNat 64 2464, 2536)) (h1 : ∀ b n, env.regions[1]? = some (b, n) → b = c.tb + addrOf inTaskDtpoffLabel)
    (hl : ∀ p ∈ lim, (p.1 = 0 ∧ p.2.2 ≤ 8) ∨ (p.1 = 1 ∧ p.2.2 ≤ 1)) : Begun Sr 2456 c.tb c.m0 m e' := by
  have hk := hm.kept_ro hwf
  have hs := hm.sameOutside_within hwf hw
  rw [he] at hk hs
  have hr := hE.home.rsp
  have e0 : (rspOf c.m0 - BitVec.ofNat 64 2464).toNat = (rspOf c.m0).toNat - 2464 := hE.home.sub hS
  refine ⟨fun q hq ↦ hk q (b.kept q hq), fun q hq ↦ (hs q fun ⟨p, hp, x, n, hb, h3, h4⟩ ↦ hq ?_).trans (b.same q hq)⟩
  rcases hl p hp with ⟨hp0, h5⟩ | ⟨hp0, h5⟩
  · rw [hp0, h0] at hb
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb)
    rw [e0] at h3 h4
    exact .inr (by omega)
  · rw [hp0] at hb
    rw [h1 x n hb] at h3 h4
    exact .inl (BitVec.eq_of_toNat_eq (by omega))

/-- More stack for the callees. -/
theorem opened_more {Sr' : Nat} (O : Opened c Sr m e) (h : Sr ≤ Sr') : Opened c Sr' m e :=
  ⟨⟨O.begun.kept, fun q hq ↦ O.begun.same q fun hx ↦ hq (hx.imp_right fun hx ↦ ⟨by omega, hx.2⟩)⟩, O.rsp, O.r12, O.r14, O.df⟩

theorem begun_refl : Begun Sr 2456 c.tb c.m0 m m := ⟨fun _ h ↦ h, fun _ _ ↦ rfl⟩

/-! ## `IN_TASK` is set -/

/-- **The choice of the path** (directives 2459 to 2473 or 2578). -/
theorem head_step (hp : Placed code k) (hE : AtEntry c) (hb : Body c σ' lines own 0 st.data) (hpc : st.pc = Host.addrOf (k + 2459)) (hax : reg st.data .rax = c.tb) (hS : 2464 ≤ c.S) (h8 : 8 ≤ Sr) (hr : Reaches s0 st) :
    Eventually (step1 Host.exe) (fun st' ↦ Opened c Sr st.data st'.data ∧ (st'.pc = Host.addrOf (k + 2578) ∨ st'.pc = Host.addrOf (k + 2473) ∧ 2 ≤ c.T)) st := by
  have H := hE.home
  have h1 := H.rsp
  have hk0 : CallKept c.rt c.S c.σ c.T c.pool c.wp c.tb c.cell c.sc 2456 c.a.ps.heap.blocks (balancePs c.m0) c.m0 σ' lines own st.data := hb.call
  obtain ⟨r1, r2⟩ := siteRs_ok (e := st.data) hE hb hS fun _ _ h ↦ h
  let g := siteG c (reg st.data .rax) (reg st.data .r12)
  have hwf : (atHead.envAt k g st.data).WFRo := wf_of r1 r2
  have hready := hk0.ready
  obtain ⟨perf, eff, w1, w2, w3, hT, hT1⟩ := hready.1.1
  have l0 : (atHead.envAt k g st.data).load 1 0 1 = BitVec.ofNat 64 0 := ProverAsm.Commit.X64.Finish.load_of_wordAt (by
    show WordAt st.data.dmem (c.tb + addrOf inTaskDtpoffLabel + BitVec.ofNat 64 0) 1 0
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
    exact hk0.inTask)
  have l16 : (atHead.envAt k g st.data).load 2 16 4 = BitVec.ofNat 64 0 := ProverAsm.Commit.X64.Finish.load_of_wordAt w3
  have lp : (atHead.envAt k g st.data).load 2 0 8 = BitVec.ofNat 64 perf := ProverAsm.Commit.X64.Finish.load_of_wordAt (by
    show WordAt st.data.dmem (addrOf topologyLabel + BitVec.ofNat 64 0) 8 perf
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
    exact w1)
  have le : (atHead.envAt k g st.data).load 2 8 8 = BitVec.ofNat 64 eff := ProverAsm.Commit.X64.Finish.load_of_wordAt w2
  have hit : (Sym.bin .add .W64 (.var 20) (.label inTaskDtpoffLabel)).eval (atHead.envAt k g st.data) = c.tb + addrOf inTaskDtpoffLabel := by
    have e : (atHead.envAt k g st.data).vars 20 = c.tb := hax
    simp only [Sym.eval, e, BinOp.apply, ext, low, Width.bits, BitVec.setWidth_eq]
    rfl
  have start : ∀ {lf : Leaf} {st' : MachineState}, startOk lf.S = true → lf.Holds (atHead.envAt k g st.data) k st' → Opened c Sr st.data st'.data := fun {lf st'} hs hl ↦ by
    simp only [startOk, Bool.and_eq_true, beq_iff_eq] at hs
    obtain ⟨⟨⟨hw, hsp⟩, h12⟩, h14⟩ := hs
    refine ⟨begun_walk (lim := [(1, 0, 1)]) hE hS begun_refl h8 rfl hwf hl.1 hw rfl (fun b n h ↦ (Prod.mk.inj (Option.some.inj h)).1.symm) (by decide), ?_, leaf_reg hl h12, (leaf_reg hl h14).trans hit, hl.1.df.trans hk0.df⟩
    exact (leaf_reg hl hsp).trans ((ptr_slot oneInl (g := siteG c 0 0) (k := k) (d := st.data) rfl 0).trans (by simp [slot]))
  obtain ⟨s2, s3⟩ := wHead_ok
  refine walk_step hp wHead hpc hwf (Cut2.match_of (fun p hp' ↦ ?_) (fun _ hw ↦ absurd hw List.not_mem_nil) (fun p hp' ↦ ?_) (fun p hp' ↦ ?_) (fun _ hw ↦ absurd hw List.not_mem_nil) fun _ hw ↦ absurd hw List.not_mem_nil)
    ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩ hr
    ⟨fun st1 hl1 _ ↦ ?_, fun st1 hl1 _ ↦ ?_, fun st1 hl1 _ ↦ .done _ ⟨start s2 hl1, .inl hl1.2.2⟩, fun st1 hl1 _ ↦ .done _ ⟨start s3 hl1, .inl hl1.2.2⟩, fun st1 hl1 _ ↦ .done _ ⟨start s3 hl1, .inr ⟨hl1.2.2, ?_⟩⟩, trivial⟩
  · simp only [atHead, List.mem_cons, List.not_mem_nil, or_false] at hp'
    rcases hp' with rfl | rfl | rfl
    · refine hk0.rsp.trans ((ptr_slot oneInl (g := siteG c 0 0) (k := k) (d := st.data) rfl 0).trans ?_).symm
      simp [slot]
    · rfl
    · rfl
  · obtain rfl := List.mem_singleton.mp hp'
    rfl
  · obtain rfl := List.mem_singleton.mp hp'
    exact hit.trans (BitVec.add_zero _).symm
  · exfalso
    have hc := hl1.2.1.1
    simp only [SBool.eval, Sym.eval, l0] at hc
    revert hc
    decide
  · exfalso
    have hc := hl1.2.1.1
    simp only [SBool.eval, Sym.eval, l16] at hc
    revert hc
    decide
  · have hc := hl1.2.1.1
    have es : BitVec.ofNat 64 eff + BitVec.ofNat 64 perf = BitVec.ofNat 64 c.T := by rw [← BitVec.ofNat_add, hT, Nat.add_comm]
    simp only [SBool.eval, Sym.eval, lp, le, BinOp.apply, ext, low, Width.bits, BitVec.setWidth_eq, es] at hc
    by_contra hlt
    have h1 : c.T = 1 := by omega
    rw [h1] at hc
    revert hc
    decide

/-! ## The path without the pool -/

theorem dispatchRt_refl {rt : Runtime} {σ : RtState} {T : Nat} {pool wp cell : BitVec 64} {sc : Scratches} (hrt : _root_.ProverAsm.Runtime.RtAt rt σ m.dmem) (hP : PoolReady σ T pool wp cell sc m.dmem) :
    DispatchRt rt σ σ pool wp cell T sc [] sc.lines m m :=
  ⟨hrt, fun _ h _ _ ↦ h, hP, fun _ h ↦ .inl h, fun i hi _ h ↦ .inl (.inr (.inr ⟨i, hi, h⟩)), fun _ h hn ↦ absurd h hn, fun _ h ↦ .inl h, rfl, rfl⟩

/-- **All tasks in one claim** (directives 2578 to 2586). -/
theorem lone_step {stop : MachineState → Prop} {N : Claim → Nat} (hp : Placed code k) (hE : AtEntry c) (hS : 2464 ≤ c.S) (hSr : Sr + 2456 ≤ c.S) (hS1 : S1 + 776 ≤ Sr) (hb : Body c σ' lines own 0 m) (hpc : st.pc = Host.addrOf (k + 2578))
    (O : Opened c Sr m st.data) (hOk : w.Ok c.cell m) (U : JobUse c.S 2456 c.σ c.T c.pool c.wp c.tb c.cell c.sc c.a.ps.heap.blocks (balancePs c.m0) own c.m0 site.frW w) (hdata : w.job.data = bf c.m0 2080) (htasks : (reg m .r12).toNat = w.job.tasks)
    (hentry : w.job.entry = Kraken.label! buildLeavesEntryLabel) (hrun : ClaimRunAlloc c.rt S1 1 c.sc.tbs False w.job c.cell w.Inv w.J (loopEff w.task) w.W (fun _ ↦ w.R) N stop) (L : LoneLib c.rt (c.sc.tbs 0)) (hr : Reaches s0 st) :
    Eventually (step1 Host.exe) (fun st' ↦ stop st' ∨ ∃ e σ2 l2, Ended k c Sr σ' lines w m e σ2 l2 st') st := by
  have H := hE.home
  have h1 := H.rsp
  have t := taskOff_entry hE
  have hk0 : CallKept c.rt c.S c.σ c.T c.pool c.wp c.tb c.cell c.sc 2456 c.a.ps.heap.blocks (balancePs c.m0) c.m0 σ' lines own m := hb.call
  obtain ⟨r1, r2⟩ := siteRs_ok (e := st.data) hE hb hS fun q _ h ↦ O.begun.kept q h
  let g := siteG c (reg st.data .r12) 0
  have hg : g 17 = rspOf c.m0 - BitVec.ofNat 64 (2456 + 8) := rfl
  have hwf : (atInl.envAt k g st.data).WFRo := wf_of (fun r hr ↦ r1 r (List.mem_cons.mpr (.inl (List.mem_singleton.mp hr)))) (List.pairwise_singleton _ _)
  obtain ⟨⟨a1, a2, a3⟩, b1, b2, b3, b4, b5, b6⟩ := wInl_ok
  have begun' : ∀ {lf : Leaf} {st' : MachineState} {lim : List (Nat × Nat × Nat)}, writesWithin lf.S lim = true → (∀ p ∈ lim, (p.1 = 0 ∧ p.2.2 ≤ 8) ∨ (p.1 = 1 ∧ p.2.2 ≤ 1)) → lf.Holds (atInl.envAt k g st.data) k st' →
      Begun Sr 2456 c.tb c.m0 m st'.data := fun hw hl h ↦ begun_walk hE hS O.begun (by omega) rfl hwf h.1 hw rfl (fun b n h ↦ by cases h) hl
  have hr12 : (reg st.data .r12).toNat = w.job.tasks := by rw [O.r12]; exact htasks
  refine walk_step hp wInl hpc hwf (Cut2.match_of (fun p hp' ↦ ?_) (fun _ hw ↦ absurd hw List.not_mem_nil) (fun _ hw ↦ absurd hw List.not_mem_nil) (fun _ hw ↦ absurd hw List.not_mem_nil) (fun _ hw ↦ absurd hw List.not_mem_nil)
    fun _ hw ↦ absurd hw List.not_mem_nil) ⟨trivial, rfl, trivial⟩ hr ⟨fun st1 hl1 _ ↦ .done _ (.inr ?_), fun st1 hl1 _ ↦ ?_, trivial⟩
  · simp only [atInl, List.mem_cons, List.not_mem_nil, or_false] at hp'
    rcases hp' with rfl | rfl
    · refine O.rsp.trans ((ptr_slot oneInl hg 0).trans ?_).symm
      simp [slot]
    · rfl
  · -- no task
    have b' := begun' a1 (fun _ h ↦ absurd h List.not_mem_nil) hl1
    have hc := hl1.2.1.1
    have h0 : w.job.tasks = 0 := by
      have e : (atInl.envAt k g st.data).vars 20 = reg st.data .r12 := rfl
      simp only [SBool.eval, Sym.eval, e, BinOp.apply, CmpOp.apply, ext, low, Width.bits, BitVec.setWidth_eq, BitVec.and_self] at hc
      rw [← hr12]
      generalize reg st.data .r12 = x at hc
      have hc : x = 0#64 := by simpa using hc
      rw [hc]; rfl
    obtain ⟨hrt, hP⟩ := begun_ready H hk0 t (by omega) b'
    refine ⟨st1.data, σ', lines, hl1.2.2, b', ⟨dispatchRt_refl hrt hP, fun _ _ h ↦ h, fun _ _ h ↦ h, fun _ _ ↦ rfl, m.dmem, fun _ _ ↦ rfl, fun q hq ↦ ?_⟩, ?_, (leaf_reg hl1 a3).trans O.r14, hl1.1.df.trans O.df⟩
    · have u := (use_byte (Sr := Sr) H hk0 (by omega) (by omega) (by decide) U hq).2.2.2.1
      rw [b'.same q u]
      unfold loopEff Work.all
      rw [h0]
      rfl
    · exact (leaf_reg hl1 a2).trans ((ptr_slot oneInl hg 0).trans (by simp [slot]))
  · -- the trampoline's call
    have b' := begun' b1 (by decide) hl1
    have hc := hl1.2.1.1
    have hpos : 0 < w.job.tasks := by
      have e : (atInl.envAt k g st.data).vars 20 = reg st.data .r12 := rfl
      simp only [SBool.eval, Sym.eval, e, BinOp.apply, CmpOp.apply, ext, low, Width.bits, BitVec.setWidth_eq, BitVec.and_self] at hc
      rw [← hr12]
      generalize reg st.data .r12 = x at hc
      refine Nat.pos_of_ne_zero fun h ↦ ?_
      have : x = 0#64 := BitVec.eq_of_toNat_eq h
      subst this
      exact absurd hc (by decide)
    have hhu : HoleUnmapped m.dmem := fun q hq ↦ hb.hole q hq (hE.call.hole q hq)
    have hst : st1 = ⟨st1.data, w.job.entry⟩ := by
      have := hl1.2.2.1
      cases st1
      simp only at this ⊢
      rw [this, hentry]
      rfl
    have call : Called 2456 c.m0 w st1.data := by
      refine ⟨(leaf_reg hl1 b2).trans ?_, (leaf_reg hl1 b3).trans ?_, leaf_reg hl1 b4, ?_, hl1.1.df.trans O.df⟩
      · show rspOf c.m0 - BitVec.ofNat 64 2464 + BitVec.ofInt 64 0 = _
        exact BitVec.add_zero _
      · exact (ptr_slot oneInl hg 2080).trans hdata.symm
      · exact (congrArg BitVec.toNat (leaf_reg hl1 b5)).trans hr12
    rw [hst]
    refine (lone_done H hk0 t (by omega) hS1 b' (by decide) (by decide) hOk U (by decide) hhu hrun L hpos call).mono fun st2 h2 ↦ h2.imp_right fun ⟨p1, p2, p3, p4, σ2, l2, D⟩ ↦ ⟨st1.data, σ2, l2, ?_, b', D, p2, ?_, p3⟩
    · rw [p1]; exact hl1.2.2.2
    · exact ((p4 .r14 rfl).trans (leaf_reg hl1 b6)).trans O.r14

/-! ## `IN_TASK` is cleared -/

/-- **The end of the dispatch** (directives 2586 to 2588). -/
theorem clear_step {σ2 : RtState} {l2 : Nat → BitVec 64 × Nat} (hp : Placed code k) (hE : AtEntry c) (hS : 2464 ≤ c.S) (hSr : Sr + 2456 ≤ c.S) (hb : Body c σ' lines own 0 m) (D : Ended k c Sr σ' lines w m e σ2 l2 st)
    (U : JobUse c.S 2456 c.σ c.T c.pool c.wp c.tb c.cell c.sc c.a.ps.heap.blocks (balancePs c.m0) own c.m0 site.frW w) (hr : Reaches s0 st) :
    Eventually (step1 Host.exe) (fun st' ↦ st'.pc = Host.addrOf (k + 2588) ∧
      Ran c.rt c.S Sr 2456 c.σ c.T c.pool c.wp c.tb c.cell c.sc c.a.ps.heap.blocks (balancePs c.m0) c.m0 σ' lines own site.frW w m σ2 l2 st'.data) st := by
  have H := hE.home
  have h1 := H.rsp
  have t := taskOff_entry hE
  have hk0 : CallKept c.rt c.S c.σ c.T c.pool c.wp c.tb c.cell c.sc 2456 c.a.ps.heap.blocks (balancePs c.m0) c.m0 σ' lines own m := hb.call
  have rtm := fun {q} ↦ begun_rt (q := q) H hk0 t (by omega) D.begun
  obtain ⟨r1, r2⟩ := siteRs_ok (e := m) hE hb hS fun _ _ h ↦ h
  have e0 : (rspOf c.m0 - BitVec.ofNat 64 2464).toNat = (rspOf c.m0).toNat - 2464 := H.sub hS
  -- the two regions are mapped after the dispatch
  have map : ∀ r ∈ [(rspOf c.m0 - BitVec.ofNat 64 2464, 2536), (c.tb + addrOf inTaskDtpoffLabel, 1)], Mapped st.data.dmem r.1 r.2 ∧ NoWrap r.1 r.2 := fun r hr ↦ by
    obtain ⟨m1, n1⟩ := r1 r (List.mem_append_left [_] hr)
    refine ⟨fun i hi ↦ D.done.kept _ (fun hx ↦ ?_) (D.begun.kept _ (m1 i hi)), n1⟩
    have hx := rtm.mp hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · have hi : i < 2536 := hi
      have := (slot_cases H hE.args (F := 2464) hS (o := i) (by omega)).1
      exact hk0.still_rt this hx
    · have hi : i = 0 := by have hi : i < 1 := hi; omega
      subst hi
      rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at hx
      exact (opens_off (Sr := Sr) H hk0 t (by omega) (.inl rfl)).2.1 hx
  let g := siteG c 0 0
  have hwf : (atEnd.envAt k g st.data).WFRo := wf_of map (List.pairwise_append.mp (show ([(rspOf c.m0 - BitVec.ofNat 64 2464, 2536), (c.tb + addrOf inTaskDtpoffLabel, 1)] ++ [(addrOf topologyLabel, 20)]).Pairwise _ from r2)).1
  obtain ⟨a1, a2, a3⟩ := wClr_ok
  refine walk_step hp wClr D.pc hwf (Cut2.match_of (fun p hp' ↦ ?_) (fun _ hw ↦ absurd hw List.not_mem_nil) (fun _ hw ↦ absurd hw List.not_mem_nil) (fun _ hw ↦ absurd hw List.not_mem_nil) (fun _ hw ↦ absurd hw List.not_mem_nil)
    fun _ hw ↦ absurd hw List.not_mem_nil) ⟨trivial, trivial⟩ hr ⟨fun st1 hl1 _ ↦ .done _ ⟨hl1.2.2, ?_⟩, trivial⟩
  · simp only [atEnd, List.mem_cons, List.not_mem_nil, or_false] at hp'
    rcases hp' with rfl | rfl
    · refine D.rsp.trans ((ptr_slot oneInl (g := g) (k := k) (d := st.data) rfl 0).trans ?_).symm
      simp [slot]
    · exact D.r14.trans (BitVec.add_zero _).symm
  · have hs := hl1.1.sameOutside_within hwf a1
    refine done_clear H hk0 t D.begun (by decide) (by omega) (by decide) U.wr D.done (fun q hq he ↦ (use_byte (Sr := Sr) H hk0 (by omega) (by omega) (by decide) U hq).2.2.2.1 (.inl he)) (hl1.1.kept_ro hwf) (fun q hq ↦ hs q fun hx ↦ hq ?_) ?_
      ((leaf_reg hl1 a2).trans ((ptr_slot oneInl (g := g) (k := k) (d := st.data) rfl 0).trans (by simp [slot]))) (hl1.1.df.trans D.df)
    · obtain ⟨p, hp, x, n, hb, h3, h4⟩ := hx
      obtain rfl := List.mem_singleton.mp hp
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (show some (c.tb + addrOf inTaskDtpoffLabel, 1) = some (x, n) from hb))
      have h3 : (c.tb + addrOf inTaskDtpoffLabel).toNat + 0 ≤ q.toNat := h3
      have h4 : q.toNat < (c.tb + addrOf inTaskDtpoffLabel).toNat + 1 := h4
      exact BitVec.eq_of_toNat_eq (by omega)
    · refine wordAt_of_digits (by decide) fun i hi ↦ ?_
      obtain rfl : i = 0 := by omega
      rw [hl1.1.mem 1 (c.tb + addrOf inTaskDtpoffLabel) 1 rfl 0 (by decide)]
      unfold memByte
      rw [show findWrite 1 0 _ = _ from a3]
      rfl

end

end

#guard_axioms tls_step
#guard_axioms head_step
#guard_axioms lone_step
#guard_axioms clear_step

end ProverAsm.Bus.X64.Balance.Leaves

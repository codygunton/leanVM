module

public import ProverX64V3Clmul.Execute.SegRun.Top.LayoutPre
public import ProverX64V3Clmul.Execute.SegRun.Top.PoolShare
public import ProverX64V3Clmul.Execute.SegRun.Top.Serial.EntryHead
public import ProverX64V3Clmul.Execute.SegRun.Top.Serial.HeadStep
import all ProverX64V3Clmul.Execute.SegRun.Top.Serial.Walks1a
import ProverAsm.Heavy

/-!
# From `segments::run`'s entry to its first call of `walk::<Mem>` (x86-64)

- `SegRunPre.writes`: the precondition for one write set of the dispatches gives it for each that has no byte of the read-only data;
- `head_walk`: from the loop's head (44) the code reaches the entry of `walk::<Mem>` with `Stop::First` and the callee's precondition;
- **`segRun_walk`**: so it does from the entry of `segments::run`, for what `execute_once` leaves there (`CallShare`). No stop is on the way.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Serial

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier (Region InRegions)
open ProverAsm.Model.Execute (WalkState)
open ProverAsm.Model.Hints (GPow)
open ProverX64V3Clmul.Hints (GPowHdr)
open ProverX64V3Clmul.Execute.ExecOnce
open ProverX64V3Clmul.Execute.WalkMem
open ProverX64V3Clmul.Execute.SegmentsRun (code)
open ProverX64V3Clmul.Execute.SegRun.Top.Leave (EntryPre)

public section

variable [Host]

/-- **The precondition for another write set** `W'` of the dispatches: only the read-only data asks something of it. -/
theorem _root_.ProverX64V3Clmul.Execute.ExecOnce.SegRunPre.writes {K : MemWalkKit} {W W' : BitVec 64 → Prop} {rt : Runtime} {S T : Nat} {σ : RtState}
    {plan : ProverAsm.Model.Execute.Plan} {prog : LeanVM.Semantics.LeanIsaProgram} {x : WalkState GPow} {es : List ProverAsm.Model.Trace.Emit} {bl : List Region}
    {tb : Option GPowHdr} {m : MachineData} (h : SegRunPre K (topoEnv W) rt S σ plan prog T x es bl tb m) (hW : ∀ q, W' q → ¬ InRegions segRunImageRegions q) :
    SegRunPre K (topoEnv W') rt S σ plan prog T x es bl tb m :=
  { h with
    runRo := ⟨h.runRo.1, h.runRo.2.1, fun p hp ↦ ⟨(h.runRo.2.2 p hp).1, (h.runRo.2.2 p hp).2.1, fun hw ↦ hW p hw (by
      obtain ⟨r, hr, hx⟩ := hp
      exact ⟨r, List.mem_append_left _ (List.mem_append_right _ hr), hx⟩)⟩⟩
    segRo := ⟨h.segRo.1, fun r hr ↦
      let ⟨h1, h2, h3, h4⟩ := h.segRo.2.1 r hr
      ⟨h1, h2, h3, fun i hi ↦
        let ⟨a1, a2, a3, a4, _, a6⟩ := h4 i hi
        ⟨a1, a2, a3, a4, fun hw ↦ hW _ hw ⟨r, List.mem_append_right _ (List.mem_append_left _ hr), ProverAsm.Runtime.inRange_add hi⟩, a6⟩⟩, h.segRo.2.2⟩
    segPools := ⟨h.segPools.1, fun r hr ↦
      let ⟨h1, h2, h3, h4⟩ := h.segPools.2 r hr
      ⟨h1, h2, h3, fun i hi ↦
        let ⟨a1, a2, a3, a4, _, a6⟩ := h4 i hi
        ⟨a1, a2, a3, a4, fun hw ↦ hW _ hw ⟨r, List.mem_append_right _ (List.mem_append_right _ hr), ProverAsm.Runtime.inRange_add hi⟩, a6⟩⟩⟩ }

/-- **From the loop's head to the first walk's entry**: `walk::<Mem>` with `Stop::First`, its precondition, and the return address of the call (56). -/
theorem head_walk {c : Ctx} {σ : RtState} {bl : List Region} {tb : Option GPowHdr} {s : WalkState GPow} {es' : List ProverAsm.Model.Trace.Emit} {st : MachineState}
    (hp : Placed code c.k) (hpre : EntryPre c) (hL : Layout c) (hH : Head c s es' bl σ tb st) :
    Eventually (step1 Host.exe) (fun st' ↦ st'.pc = Kraken.label! ProverX64V3Clmul.Execute.ExecuteMem.entryLabel ∧ retOf st'.data = Host.addrOf (c.k + 56) ∧
      WalkMemPre c.K c.rt c.S σ c.plan c.prog s (c.es0 ++ es') .first bl tb st'.data) st := by
  obtain ⟨it, hs⟩ := hH.slots
  have hg : BaseG c it (baseGhosts c it fun _ ↦ 0) := baseG_baseGhosts c it _
  set g := baseGhosts c it fun _ ↦ 0
  have hR : head.regions g = baseRegions c := (hg.regions 44 [] [] [] [] [] [] [] 56 [] [] []).trans (List.append_nil _)
  have hA : At2 c.k c.m0 frameSize (Out c) NoH head (fun _ _ ↦ True) g st c.rel :=
    at2_of_base hH.base hL hg hs (C := head) (regs := []) (words := []) (rs := []) (al := [])
      (ro := []) (born := []) (vregs := []) (ret := 56) (labs := []) (bnds := []) (dty := []) rfl
      (fun _ h ↦ absurd h List.not_mem_nil) (fun _ h ↦ absurd h List.not_mem_nil)
      (fun _ h ↦ absurd h List.not_mem_nil) (fun _ h ↦ absurd h List.not_mem_nil)
      (fun _ h ↦ absurd h List.not_mem_nil) (fun _ h ↦ absurd h List.not_mem_nil)
      (fun _ h ↦ absurd h List.not_mem_nil)
      (fun r b n hr h ↦ by
        rw [hR, List.getElem?_eq_none (by rw [baseRegions_length]; exact hr)] at h
        cases h) trivial
  obtain ⟨hregs, hw, hws, -, -⟩ := head_leaf
  refine At2.walk hp hA wHead ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, _, hpc⟩ ↦ ?_, trivial⟩
  have h0 : (head.regions g)[0]? = some (c.R - 8#64, 2456) := by rw [hR]; rfl
  have hso : Sofar c σ (bl ++ []) tb st.data.dmem := by
    rw [List.append_nil]
    exact hH.base.sofar
  have hl := Prep.leaf_of hA h0 hso hm hw limHead_fr
  have h1 := hH.pre.leaf hpre hL (fun _ ↦ Iff.rfl) hso hl
  have hstop : StopAtE st1.data.dmem (Ctx.R c + 1744#64) .first := by
    refine ⟨?_, Nums.mapped_R (Nums.of_stackOk hl.sofar.rtPre.1) hl.sofar.rtPre.1 (o := 1744) (n := 24) (by decide) (by decide)⟩
    have hx := Ends.Match.word_written hm hws (List.mem_singleton_self _)
      (show (head.envAt c.k g st.data).regions[0]? = _ from h0) (show 1752 + 4 ≤ 2456 by decide)
    rwa [Merge.frame_add c 1744, show ((Sym.lit 1).eval (head.envAt c.k g st.data)).toNat % 256 ^ 4 = 1 from rfl] at hx
  -- the call's registers
  have hEr : ∀ r : Nat, (head.envAt c.k g st.data).regions[r]? = (baseRegions c)[r]? := fun r ↦ congrArg (·[r]?) hR
  obtain ⟨s1, s2, s3, s4, s5, s6, s7⟩ := hregs
  have ev : ∀ {r : Reg64} {k o : Nat} {b : Region}, wHead.S0.reg r = some (.ptr k ((o : Nat) : Int)) → (baseRegions c)[k]? = some b →
      reg st1.data r = b.1 + BitVec.ofNat 64 o := fun {_ _ o _} hr hb ↦ (hm.regs _ _ hr).trans (eval_ptr ((hEr _).trans hb) o)
  have hz : ∀ a : BitVec 64, a + BitVec.ofNat 64 0 = a := fun a ↦ BitVec.add_zero a
  have hc : CallAt c st1.data :=
    { rsp := Prep.leaf_rsp h0 hm s1
      rdi := (ev (o := 1032) s2 rfl).trans (Merge.frame_add c 1024)
      rsi := (ev (o := 0) s3 rfl).trans (hz _)
      rdx := (ev (o := 0) s4 rfl).trans (hz _)
      rcx := (ev (o := 0) s5 rfl).trans (hz _)
      r8 := (ev (o := 0) s6 rfl).trans (hz _)
      r9 := (ev (o := 1752) s7 rfl).trans (Merge.frame_add c 1744)
      df := hm.df.trans hH.base.df }
  exact .done _ ⟨hpc.1, hpc.2, walkPre_of hc h1 hstop h1.cnts⟩

/-- **From the entry of `segments::run` to its first call of `walk::<Mem>`**, at the call that `execute_once` makes: `hpre`, `hsh`, what it leaves there. `hal`: the alignment of the
constant pools; `hC`, `hS`: the library. -/
theorem segRun_walk {rt : Runtime} {tb : BitVec 64} {off S S0 T ks : Nat} {σs r : RtState} {ms d : MachineData} {G : BitVec 64 → Prop} {K : MemWalkKit}
    {plan : ProverAsm.Model.Execute.Plan} {prog : LeanVM.Semantics.LeanIsaProgram} {s : WalkState GPow} {t : Option GPowHdr} {bl : List Region}
    (hks : Placed code ks) (hal : ∀ q ∈ runRoData, (addrOf q.1).toNat % 16 = 0) (hC : Contracts rt S0 tb (tb + addrOf workerIdDtpoffLabel) off) (hS : S0 ≤ S)
    (hSd : drainFrame + 232 ≤ S + walkFrame) (hpre : SegRunPre K (topoEnv fun _ ↦ False) rt S r plan prog T s [] bl t d)
    (hsh : CallShare tb (tb + addrOf workerIdDtpoffLabel) off σs ms G S T r t d K.reads bl) (hpl : NoWrap (reg d .rsi) 48) :
    Eventually (step1 Host.exe) (fun st ↦ st.pc = Kraken.label! ProverX64V3Clmul.Execute.ExecuteMem.entryLabel ∧ retOf st.data = Host.addrOf (ks + 56) ∧
      ∃ σ, WalkMemPre K rt S σ plan prog s [] .first bl t st.data) ⟨d, Host.addrOf ks⟩ := by
  obtain ⟨H, hR, hH⟩ := id hsh.pool
  have hsh' : CallShare tb (tb + addrOf workerIdDtpoffLabel) off σs ms H S T r t d K.reads bl :=
    { hsh with pool := ⟨H, hR, fun q hq ↦ ⟨(hH q hq).1, (hH q hq).2.1, (hH q hq).2.2.1, (hH q hq).2.2.2.1, hq⟩⟩ }
  let e0 : Ctx := { K := K, KSreads := K.reads, KSentries := fun _ _ _ ↦ True, E := topoEnv fun _ ↦ False, rt := rt, S := S, σ0 := r, plan := plan, prog := prog,
                    threads := T, x0 := s, es0 := [], bl0 := bl, tb0 := t, m0 := d, k := ks }
  obtain ⟨W, -, hst, -, hrest, -, -, ht, -⟩ := pool_of_call (c := e0) (Sd := 0) hsh'
    (fun W hW ↦ hpre.writes fun q hq hx ↦ (hH q (hW q hq)).2.2.2.1 (.inl hx)) (fun _ h ↦ h) (by show 0 + drainFrame + 232 ≤ S + _; omega)
  have hL : Layout (e0.withW W) := .of_pre hst.toSegRunPre (fun q hq ↦ (hst.planOff q hq).2) hpl hsh.here.noWrap.1 (.of_reads fun q hq ↦ .inr (.inl hq))
    ⟨hal _ (.head _), hal _ (.tail _ (.head _))⟩
  exact (segRun_head (c := e0.withW W) hks.but hst hL hC hS ht.symm hrest).bind fun st ⟨σ, h, _⟩ ↦
    (head_walk (c := e0.withW W) hks hst.entry hL h).mono fun _ h ↦ ⟨h.1, h.2.1, σ, h.2.2⟩

end

end ProverX64V3Clmul.Execute.SegRun.Top.Serial

#guard_axioms ProverX64V3Clmul.Execute.SegRun.Top.Serial.head_walk
#guard_axioms ProverX64V3Clmul.Execute.SegRun.Top.Serial.segRun_walk

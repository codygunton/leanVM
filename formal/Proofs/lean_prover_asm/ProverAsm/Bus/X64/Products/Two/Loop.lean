module

public import ProverAsm.Bus.X64.Products.Two.ScalTurn
public import ProverAsm.Bus.X64.Products.Two.Enter
public import ProverAsm.Bus.X64.Products.Two.EqRun
import ProverAsm.Bus.X64.Products.Two.EndRun
public import ProverAsm.Bus.X64.Products.Two.EndCuts
public import ProverAsm.Bus.X64.Products.Round.Step
import ProverAsm.Bus.X64.Products.Two.Head
import all ProverAsm.Bus.X64.Products.Two.EqRun
import ProverAsm.Bus.X64.Products.Round.Model
import ProverAsm.Bus.X64.Products.Kit.EqEntry
import ProverAsm.Heavy

/-!
# A step of two levels up to its first round

`trees_loop`: the loop over the three trees' first messages (3207 to 5067). `two_part` is `Parts.two`: the levels are taken (`enter`), the weights built (`first_eq`), the three messages computed (`trees_loop`) and moved to the rounds'
words with the weights freed (`first_end`).
-/

namespace ProverAsm.Bus.X64.Products.Two

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Prove.Cut
open ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64 ProverAsm.Bus.X64.Stages ProverAsm.Bus.X64.Products.Kit ProverAsm.Bus.X64.Products.RowText ProverAsm.Bus.X64.Products.Frame ProverAsm.Statement.Transcript
open ProverAsm.Contract.Bus.Callees ProverAsm.Model.Bus.Stages
open ProverAsm.Statement.TranscriptTier (DuplexSpec duplexStack rcSize RcAt VecHdr)
open ProverAsm.Contract.Bus (transcriptRun_bind)
open ProverAsm.Statement.RawVec (coreReserveSym)
open ProverX64V3Clmul.Runtime (AllocAbort ReserveStopFew)
open ProverAsm.Model.Gkr (coarsen LayerState LevelRep treeLevel tbl)
open ProverAsm.Bus.X64.Products.Roots
open ProverX64V3Clmul.Bus.GkrProveProductsWith (jumpTargets)
open LeanVM.Semantics LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Prover
open ProverAsm.Runtime.X64.DispSite
open ProverAsm.Bus.X64.Products.Round (rest_of_run)
open ProverAsm.Bus.X64.Coarsen (CoarsenAbort)
open ProverAsm.Model.Gkr (SplitEq Msg msg4 treeRound tbl)

set_option Elab.async false

public section

/-- **What the callees of the first messages do**: the allocator's functions, the closures, the job, and the room that each needs. -/
structure MsgSpecs [Host] (rt : Runtime) (S off : Nat) (T : Nat) (cell : BitVec 64) (Sr Sd St Sm Sc : Nat) : Prop where
  few : FewThreads T
  free : FreeSpec rt Sr
  memalign : PosixMemalignSpec rt Sr
  heap : Sr + 3184 ≤ S
  vmessage : VMessageSpec rt St ∧ St + 3184 ≤ S
  drain : DrainSpecMachine rt Sd cell off
  run : VMessageRunIn rt Sd cell
  job : VMessageJobSpec rt Sd off cell
  room : rt.budget ≤ Sd + drainFrame ∧ Sd + drainFrame + 3192 ≤ S
  window : RmsSpec Sm ∧ Sm + 3184 ≤ S
  coarsen : CoarsenAbort rt Sc ∧ Sc + 3184 ≤ S

theorem msg_clear : ∀ t < 3, ∀ u < t, clear (LoopW.wrT t) (672 + 96 * u) 96 = true := by decide

theorem eq_clear : clear EqW.wr 72 8 = true ∧ ∀ t < 3, clear EqW.wr (1808 + 104 * t) 104 = true := by decide

theorem first_clear : roundClear (EqW.wr ++ (LoopW.wrA ++ EndW.msgL)) = true := by decide +kernel

section
variable [Host] {rt : Runtime} {S Sr Sd St Sm Sc Se : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {g : ProductsArgs} {m0 h0 : MachineData} {k : Nat} {s0 st : MachineState} {lines : Nat → BitVec 64 × Nat}
  {Q : MachineState → Prop} {l1 l2 hold : List (BitVec 64 × Nat)} {pv : VecHdr} {sp : Sponge} {bytes : List UInt8} {W : EqBufs} {i : Nat} {x : E} {vars : List E} {L : Fin 3 → TreeBufs} {ls : Fin 3 → Layer} {us : Fin 3 → Array E}

local notation "Path'" => Kit.Path rt S σ T pool wp tb cell sc (taken g) (g.regions m0) m0 (reg m0 Reg64.rdx) g.ps
local notation "Home'" => Home rt S σ T pool wp tb cell sc (taken g) (Kit.written g m0) (g.regions m0) m0

set_option maxHeartbeats 1000000 in
/-- **The loop over the three trees** from the turn `t` on, which has `d` turns left. `h0` is the memory at the loop's start. -/
theorem trees_loop (H : Home') (hC : ProductsCall rt S σ T pool wp tb cell sc g m0) (hop : ∀ b ∈ openBlocks g.ps.heap, b ∈ σ.live) (hp : Placed productsCode k) (Rt : RoAt S σ T pool wp tb cell sc (taken g) (Kit.written g m0) m0 readOnly)
    (hT : TablesAt m0 S productsRodata) (hVt : VtablesAt m0.dmem gkrVtables) (hM : MsgSpecs rt S sc.off T cell Sr Sd St Sm Sc) (h13 : reg h0 .r13 = BitVec.ofNat 64 576460752303423488) (w72 : FW m0 h0 72 (tb + addrOf inTaskDtpoffLabel).toNat)
    (A : ∀ t : Fin 3, AtTree m0 W (SplitEq.new vars) t.val (L t) (ls t) (us t) i h0) (hv : vars.length + 1 = i) (hW : ∀ x ∈ W.blocks, x ∈ hold) (hb : ∀ t : Fin 3, ∀ x ∈ (L t).blocks, x ∈ hold) (stop : ∀ st', ProductsRefused k s0 st' → Q st')
    (cont : ∀ st' σ1 lines1, st'.pc = Host.addrOf (k + 5067) → Path' LoopW.wrA hold h0 lines1 (depth m0) l1 l2 σ1 pv sp bytes st'.data → (∀ t : Fin 3, MsgAt st'.data.dmem (gf m0 (672 + 96 * t.val)) (msg4 (treeRound (us t) (x :: vars)))) → Reaches s0 st' →
      Eventually (step1 Host.exe) Q st') :
    ∀ (d t : Nat) (st : MachineState) (σ' : RtState) (lines : Nat → BitVec 64 × Nat), t + d = 3 → st.pc = Host.addrOf (k + if t = 3 then 5067 else 3207) → Path' LoopW.wrA hold h0 lines (depth m0) l1 l2 σ' pv sp bytes st.data →
      reg st.data .rcx = gf m0 (1344 + 8 * t) → reg st.data .rdx = BitVec.ofNat 64 t → reg st.data .r14 = BitVec.ofNat 64 (SplitEq.new vars).loBits → (∀ u : Fin 3, u.val < t → MsgAt st.data.dmem (gf m0 (672 + 96 * u.val)) (msg4 (treeRound (us u) (x :: vars)))) →
      Reaches s0 st → Eventually (step1 Host.exe) Q st := by
  intro d
  induction d with
  | zero =>
    intro t st σ' lines ht hpc P _ _ _ M hs
    rw [ite_eq_left (by omega)] at hpc
    exact cont st σ' lines hpc P (fun u ↦ M u (by omega)) hs
  | succ d ih =>
    intro t st σ' lines ht hpc P hcx hdx h14 M hs
    have h3 : t < 3 := by omega
    rw [ite_eq_right (by omega)] at hpc
    let t' : Fin 3 := ⟨t, h3⟩
    have At : AtTree m0 W (SplitEq.new vars) t (L t') (ls t') (us t') i st.data := (A t').keep h3 P.frame P.own hW (hb t')
    have P0 : Path' LoopW.wr hold st.data lines (depth m0) l1 l2 σ' pv sp bytes st.data := Path.start P.kept P.tr P.sub
    have next : ∀ st' σ1 lines1, st'.pc = Host.addrOf (k + if t = 2 then 5067 else 3207) → Path' (LoopW.wrT t) hold st.data lines1 (depth m0) l1 l2 σ1 pv sp bytes st'.data → reg st'.data .rcx = gf m0 (1344 + 8 * (t + 1)) →
        reg st'.data .rdx = BitVec.ofNat 64 (t + 1) → reg st'.data .r14 = BitVec.ofNat 64 (SplitEq.new vars).loBits → MsgAt st'.data.dmem (gf m0 (672 + 96 * t)) (msg4 (treeRound (us t') (x :: vars))) → Reaches s0 st' → Eventually (step1 Host.exe) Q st' :=
      fun st' σ1 lines1 pc' P' c' d' r' M' s' ↦ by
        refine ih (t + 1) st' σ1 lines1 (by omega) (pc'.trans (by simp only [Nat.reduceEqDiff])) (P.trans P' (LoopW.wr_in t h3).2) c' d' r' (fun u hu ↦ ?_) s'
        by_cases e : u.val = t
        · have e' : u = t' := Fin.ext e
          rw [e']
          exact M'
        · have hlt : u.val < t := by omega
          exact Ag.es (M u hlt) (by rw [List.length_ofFn]; exact P'.frame.ag (msg_clear t h3 u.val hlt) (by omega))
    have h13' : reg st.data .r13 = BitVec.ofNat 64 576460752303423488 := P.r13.trans h13
    have w72' : FW m0 st.data 72 (tb + addrOf inTaskDtpoffLabel).toNat := P.frame.word rfl (by decide) w72
    exact vertical_turn H hC hop hp Rt hT hVt hM.vmessage.1 hM.vmessage.2 hM.memalign hM.free hM.heap hM.drain hM.run hM.job hM.room.1 hM.room.2 P0 h3 At hv hpc hcx hdx h14 w72' hW (hb t') hs stop
      (fun st1 hrows pc1 P1 A1 w1 w2 c1 r1 s1 ↦ scal_turn H hop hp Rt hT hM.few hM.window.1 hM.window.2 hM.coarsen.1 hM.coarsen.2 hM.free hM.heap h13' P1 h3 A1 hv pc1 hrows c1 r1 w1 w2 hW (hb t') s1 stop next) next

set_option maxHeartbeats 2000000 in
/-- **A step of two levels up to its first round** (`Parts.two`): to 5159, or from the root to its children (2689). -/
theorem two_part (hC : ProductsCall rt S σ T pool wp tb cell sc g m0) (hp : Placed productsCode k) (hD : DuplexSpec) (hDS : duplexStack + 3184 ≤ S) (hres : ReserveStopFew AllocAbort (· < 2 ^ 57) coreReserveSym 24 8 rt Sr) (hcpy : MemcpySpec rt Sr)
    (hmal : MallocSpec rt Sr) (hre : ReallocSpec rt Sr) (hre' : RustReallocSpec rt Sr) (heq : EqTableAbort rt Se tb cell sc.off) (hSe : 160 ≤ Se ∧ eqStack Se + 3184 ≤ S) (hM : MsgSpecs rt S sc.off T cell Sr Sd St Sm Sc) (j : Nat) (hj : leftAt g.D j % 2 = 0) :
    Part k 1457 (Step rt S σ T pool wp tb cell sc g m0 j)
      fun st ↦ if leftAt g.D j = g.D then At k 2689 (Child rt S σ T pool wp tb cell sc g m0 j) st else At k 5159 (Frame.Round rt S σ T pool wp tb cell sc g m0 j 0) st := by
  intro m hm
  have H := home_of hC (by have := hM.heap; omega)
  have hD56 := hC.small
  have hps := hC.pre.2.2.2.2.2.2.2.2.1
  have hT := hC.pre.2.2.2.2.2.2.2.2.2.1.1
  have hlv := ProverAsm.Transcript.X64Tier.ProverStateAt.live hps.1
  have hop : ∀ b ∈ openBlocks g.ps.heap, b ∈ σ.live := fun b hb ↦ hlv b (by unfold TranscriptTier.PsHeap.blocks; rw [List.append_assoc]; exact List.mem_append_right _ hb)
  have Rt := ro_of hC ⟨hC.constants.1, hC.constants.2.1⟩
  have hVt : VtablesAt m0.dmem gkrVtables := fun v hv ↦ hC.pre.2.2.2.2.2.2.2.2.2.2.1 v (List.mem_append_left _ hv)
  refine (eventually_reaches (enter hC hp hD hDS hres hcpy hmal hre hre' hM.heap j hj m hm)).bind fun st ⟨hst, hs⟩ ↦ ?_
  rcases hst with hst | hst
  swap
  · exact .done _ (.inr hst)
  by_cases hr : leftAt g.D j = g.D
  · rw [ite_eq_left hr] at hst
    exact .done _ (.inl (by simp only [ite_eq_left hr]; exact hst))
  rw [ite_eq_right hr] at hst
  obtain ⟨hpc, x, sp, bytes, σ1, lines, B, PB, RB, L, ls, h⟩ := hst
  have h0 := h.step
  have hlt := h.lt
  have hpl := h0.point.1
  refine first_eq H hop hp (eqEntry_of hC) heq hSe.1 hSe.2 hM.memalign hM.heap (by omega) h hpc hs (fun _ h ↦ .inr h) fun st1 σ2 lines2 W pc1 P1 F1 c1 d1 r1 s1 ↦ ?_
  obtain ⟨a, vars, hpt⟩ : ∃ a vars, x.s.point = a :: vars := List.exists_cons_of_length_pos (by omega)
  rw [hpt, List.drop_one, List.tail_cons] at F1 r1
  have hvars : vars.length + 1 = g.D - leftAt g.D j - 0 := by rw [← List.length_cons (a := a), ← hpt, hpl]; rfl
  have hrest : x.fold.rest = a :: vars := by rw [(rest_of_run h0.state (Nat.zero_le _)).2, hpt]; rfl
  let hold := treesOf B g ++ (W.blocks ++ stepBlocks PB RB L)
  have hin : ∀ b ∈ treesOf B g ++ stepBlocks PB RB L, b ∈ treesOf B g ++ (W.blocks ++ stepBlocks PB RB L) := fun b hb ↦ (List.mem_append.mp hb).elim (List.mem_append_left _) fun h ↦ List.mem_append_right _ (List.mem_append_right _ h)
  have hL : ∀ t : Fin 3, ∀ y ∈ (L t).blocks, y ∈ treesOf B g ++ stepBlocks PB RB L := fun t y hy ↦ List.mem_append_right _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨t, List.mem_finRange t, hy⟩))
  have P2 : Path' LoopW.wrA hold st1.data lines2 (depth m0) (treesOf B g) (W.blocks ++ stepBlocks PB RB L) σ2 B.proof sp bytes st1.data := Path.start P1.kept P1.tr fun _ h ↦ h
  refine trees_loop (x := a) (us := fun t ↦ tbl x.fold t) H hC hop hp Rt hT hVt hM (P1.r13.trans h0.walking.r13) (P1.frame.word eq_clear.1 (by decide) h0.walking.fixed.inTask)
    (fun t ↦ ⟨F1, (h0.trees t).keep (P1.frame.ag (eq_clear.2 t.val t.isLt) (by omega)) P1.own (hL t), (h.rows t).1, by omega⟩) hvars (fun y hy ↦ List.mem_append_right _ (List.mem_append_left _ hy)) (fun t y hy ↦ hin y (hL t y hy)) (fun _ h ↦ .inr h)
    (fun st2 σ3 lines3 pc2 P3 M2 s2 ↦ ?_) 3 0 st1 σ2 lines2 rfl pc1 P2 c1 d1 r1 (fun u hu ↦ absurd hu (Nat.not_lt_zero _)) s1
  have P4 : Path' EndW.msgL (treesOf B g ++ stepBlocks PB RB L) st2.data lines3 (depth m0) (treesOf B g) (W.blocks ++ stepBlocks PB RB L) σ3 B.proof sp bytes st2.data := Path.start P3.kept P3.tr hin
  refine first_end (f := fun t ↦ msg4 (treeRound (tbl x.fold t) (a :: vars))) H hop hp hM.free hM.heap P4 (fun _ h ↦ h) (by decide) (F1.weights.keep (P3.frame.ag wr_eq.1 (by decide)) P3.own fun y hy ↦ List.mem_append_right _ (List.mem_append_left _ hy)) M2 pc2 s2
    fun st3 σ4 pc3 P5 hbx hmsg _ ↦ ?_
  refine .done _ (.inl ?_)
  simp only [ite_eq_right hr]
  refine ⟨pc3, first_round (ch := EqW.wr ++ (LoopW.wrA ++ EndW.msgL)) h ((kept_body H).mpr P5.kept) (P5.rbp.trans (P3.rbp.trans P1.rbp)) (P5.r13.trans (P3.r13.trans P1.r13)) (P1.frame.trans (P3.frame.trans P5.frame)) first_clear
    (P1.own.trans ((P3.own.sub hin).trans P5.own)) P5.tr hbx ?_⟩
  intro t c l
  rw [hrest]
  exact hmsg t c l

end

end

#guard_axioms two_part

end ProverAsm.Bus.X64.Products.Two

module

public import ProverAsm.Bus.X64.Balance.Leaves.Run
public import ProverAsm.Bus.X64.LeafFill.Spec
public import ProverAsm.Bus.X64.ProductsInto.Spec
public import ProverX64V3Clmul.Pool.Leaves.BlockLoop
public import ProverX64V3Clmul.Runtime.Ghost.Fail
import ProverAsm.Heavy

/-!
# The claims of `build_leaves`' dispatch, proved

`leavesRun`: a claim's run in its ghost memory (`trampoline_run` in the run `claimCfg`) is its confined walk in the machine (`ghost_alloc`). At the return of a
`posix_memalign` that refused, the walk goes on by the code alone to the named exit (`FailAt.lift`), so the claim stops there (`ClaimNull`). The number of segment ends is
one for all entry memories, since the machine has finitely many states (`state_bdd`).
-/

namespace ProverAsm.Bus.X64.Balance.Leaves

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Bus.BalanceCallees ProverX64V3Clmul.Pool.Leaves
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Bus.X64.LeafFill (fillSite fill_fn)
open ProverAsm.Bus.X64.ProductsInto (products_into_fn)

public section

variable [Host] {k kf kpi kk : Nat}

/-- **The refused call of `fill` is one of the job's.** -/
theorem fillSite_mem : fillSite kf ∈ leafCalls kf := by
  have h : ((215, some "posix_memalign@GOTPCREL") : Nat × Option Label) ∈
      callsIn ProverX64V3Clmul.Bus.LeafBlockFill.code 0 ProverX64V3Clmul.Bus.LeafBlockFill.code.length := by decide +kernel
  exact List.mem_filterMap.mpr ⟨(215, "posix_memalign@GOTPCREL"), List.mem_map.mpr ⟨_, h, rfl⟩, rfl⟩

/-- **A claim's walk**, from one entry memory. -/
theorem leaves_go (hp : NativeRustcX64.Placed ProverX64V3Clmul.Bus.BuildLeavesClosure8Closure0.code k) (hpf : NativeRustcX64.Placed ProverX64V3Clmul.Bus.LeafBlockFill.code kf)
    (hpp : NativeRustcX64.Placed ProverX64V3Clmul.Bus.GkrProductsInto.code kpi) (hpk : NativeRustcX64.Placed ProverX64V3Clmul.Bus.ProductsIntoClosure0.code kk)
    {rt : Runtime} {S S' Sr T : Nat} (hb : rt.budget ≤ Sr) (hSr : Sr + 3704 ≤ S') (hSk : 4096 ≤ S') (hS : S' + fsz ≤ S) {y : LeavesJob} {vt cell tb : BitVec 64}
    (hf : LeavesFilled y) (hr : LeavesRoom y) (hgp : runtimeSyms.Pairwise (fun l l' ↦ Apart (gotAddr l) 8 (gotAddr l') 8)) (hga : ∀ q, LeavesJ y q → GotApart q 1)
    {c : Claim} (hc : ClaimOf T (leavesJob y vt).tasks c) {m : MachineData}
    (hpre : ClaimPre S (leavesJob y vt) cell (LeavesInv y) (LeavesJ y) (fun _ _ ↦ True) c m) (hgs : GotSeen m S) (hhu : HoleUnmapped m.dmem) :
    ∃ n, AllocGo rt S tb (RdNum False tb y.inputs) (leavesW y c) m (fun _ _ ↦ True) (ClaimNull (leafCalls kf))
      (fun bs st ↦ bs = [] ∧ ProverAsm.Runtime.ClaimEnd (leavesEff y) (leavesW y) c m st) n [] ⟨m, (leavesJob y vt).entry⟩ := by
  obtain ⟨p1, p2, p3, p4, p5, p6, -, p8, -, p10⟩ := hpre
  set R := RdNum False tb y.inputs with hR
  have hRi : ∀ q, R q → y.inputs q := fun q h ↦ h.resolve_right fun h ↦ h.1
  have hlf : LevelsFit y := levelsFit_of p8
  have wJ : ∀ {q}, leavesW y c q → LeavesJ y q := fun ⟨_, _, _, h⟩ ↦ .inr (taskW_out h)
  have hJm : ∀ q, LeavesJ y q → (m.dmem.get? q).isSome := fun q hq ↦ by
    rcases hq with ⟨r, hr, hin⟩ | ⟨l, hl, s, hs, hin⟩
    · exact (p8.2.2.1 r hr).1.isSome_of_inRange hin
    · exact (p8.2.2.2.2.2.2.2.2.2 l hl s hs).1.isSome_of_inRange hin
  -- The claim's bytes are data memory, so off the hole.
  have gmap : ∀ l ∈ runtimeSyms, Mapped m.dmem (gotAddr l) 8 := fun l hl ↦ (hgs.1 l hl).1.1
  have hb' : ∀ q, GBase S R (leavesW y c) (fun _ ↦ False) m q → (m.dmem.get? q).isSome := fun q hq ↦ by
    rcases hq with (hq | hq | hq | ⟨l, hl, -, hq⟩ | ⟨_, h, -⟩) | ⟨l, hl, hq⟩ | hq
    · exact hJm q (.inl (hRi q hq))
    · exact hJm q (wJ hq)
    · exact mapped_of_scratchRet p4 hq
    · exact (gmap l hl).isSome_of_inRange hq
    · cases h
    · exact (gmap l hl).isSome_of_inRange hq
    · exact hq.elim
  have hh : ∀ q, GBase S R (leavesW y c) (fun _ ↦ False) m q → ¬ InHole q := fun q hq hh ↦ by
    have := hb' q hq
    rw [Option.isNone_iff_eq_none.mp (hhu q hh)] at this
    cases this
  obtain ⟨g, σ, hsim, hrt, hlive, hg⟩ := ghost_start (rt := rt) (S := S) (tb := tb) (R := R) (W := leavesW y c) (X := fun _ ↦ False) (m := m) (H := [])
    (st := ⟨m, (leavesJob y vt).entry⟩) hb' hh hgs.1 hgp (fun _ h ↦ (nomatch h)) .nil (fun _ ⟨_, h, _⟩ ↦ (nomatch h)) fun _ h ↦ (nomatch h)
  have hgi : GInv S tb R (leavesW y c) (fun _ ↦ False) m σ g := hrt.1
  have base : ∀ q, GBase S R (leavesW y c) (fun _ ↦ False) m q → g.get? q = m.dmem.get? q := fun q hq ↦ hg q (.inl hq)
  have bI : ∀ {q}, y.inputs q → GBase S R (leavesW y c) (fun _ ↦ False) m q := fun h ↦ .inl (.inl (.inl h))
  have bW : ∀ {q}, leavesW y c q → GBase S R (leavesW y c) (fun _ ↦ False) m q := fun h ↦ .inl (.inr (.inl h))
  have bS : ∀ {q}, scratchRet m S q → GBase S R (leavesW y c) (fun _ ↦ False) m q := fun h ↦ .inl (.inr (.inr (.inl h)))
  have bmap : ∀ {q}, GBase S R (leavesW y c) (fun _ ↦ False) m q → (g.get? q).isSome := fun h ↦ by rw [base _ h]; exact hb' _ h
  have bown : ∀ {q}, GBase S R (leavesW y c) (fun _ ↦ False) m q → ¬ σ.own q := fun h ho ↦ ((hgi.own _).mp ho).1 h
  have hst : S ≤ (rspOf m).toNat := p4.1
  have hst2 := p4.2.1
  have hag : ∀ q, y.inputs q → g.get? q = m.dmem.get? q := fun q hq ↦ base q (bI hq)
  have hfit := leavesFit_of p8
  let x : Ctx := ⟨{ m with dmem := g }, ghostRt rt S tb R (leavesW y c) (fun _ ↦ False) m, S, S', 0, fun _ ↦ 0, 0, σ, fun _ ↦ (0, 0), c.start, c.stop, y⟩
  have hx : Ok x := {
    rdi := p1
    rsi := p2
    rdx := p3
    claim := hc.1
    stopLe := hc.2.1
    stack := ⟨p4.1, p4.2.1, fun i hi ↦ bmap (bS (inRange_ofNat hi (by omega)))⟩
    align := p5
    big := hS
    apart := fun q hs hq ↦ p6 q hs (hq.elim .inl wJ)
    inv := ⟨p8.2.1 g hag, fun d' h ↦ p8.2.1 d' fun q hq ↦ (h q hq).trans (hag q hq),
      fun r hr ↦ ⟨fun i hi ↦ bmap (bI ⟨r, hr, inRange_ofNat hi (by have := (p8.2.2.1 r hr).2; unfold NoWrap at this; omega)⟩), (p8.2.2.1 r hr).2⟩, hfit.2.2.2⟩
    outMap := fun _ hq ↦ bmap (bW hq)
    filled := hf
    room := hr
    df := p10
    rtAt := hrt
    tls := fun _ h ↦ absurd h (Nat.not_lt_zero _)
    offRt := fun q hq ↦ by
      refine ⟨?_, ?_, fun _ h ↦ absurd h (Nat.not_lt_zero _)⟩
      · exact hq.elim (fun h ↦ h.elim (fun h ↦ bown (bI h)) fun h ↦ bown (bW h)) fun h ↦ bown (bS h)
      · exact hq.elim (fun h ↦ hga q (h.elim .inl wJ)) fun h ↦ hgs.2 q h }
  have hheap := heap_claim (rt := rt) (S := S) (tb := tb) hb hh
  have hρ : InRun (claimCfg rt S tb R (leavesW y c) m) x := {
    acc := hheap.acc
    rtE := rfl
    stk := fun _ h ↦ h
    inp := fun _ _ hq ↦ .inl (.inl (.inl hq))
    out := fun _ q hq ↦ ⟨.inl (.inr (.inl hq)), hh q (bW hq), .inl hq⟩ }
  have hok : (claimCfg rt S tb R (leavesW y c) m).Ok := claim_ok hh
  have hrun := trampoline_run (Stp := FailAt (claimCfg rt S tb R (leavesW y c) m) (fillSite kf)) hρ hp hx (fill_fn hpf hheap (S := S') (by omega))
    (products_into_fn hheap.acc hpp hpk (hok.memcpyFn hb) hSr hSk) (hok.memcpyFn (S := S') (Nat.le_trans hb (by omega)))
  have hentry : (leavesJob y vt).entry = Host.addrOf (k + entry.i) := hp.label (j := 0) ProverX64V3Clmul.Bus.BuildLeavesClosure8Closure0.entry_at
  rw [← hentry] at hrun
  obtain ⟨n, hn⟩ := ghost_alloc (stop := ClaimNull (leafCalls kf)) hrun [] ⟨m, (leavesJob y vt).entry⟩ hsim
  have eR : (fun q ↦ R q ∨ InWords [] q) = R := funext fun q ↦ propext ⟨fun h ↦ h.resolve_right fun ⟨_, h, _⟩ ↦ (nomatch h), .inl⟩
  rw [eR] at hn
  refine ⟨n, AllocGo.ends (fun bs st ⟨g', hs, hq⟩ ↦ ?_) n [] _ hn⟩
  rcases hq with ⟨q1, q2, q3, -, ⟨σ', hrt', -, hl', -⟩, q5, q6⟩ | hfail
  · have hreg : ∀ r, st.data.regs.get64 r = g'.data.regs.get64 r := fun r ↦ by rw [hs.data]
    obtain ⟨σ1, hi1, hla1, hp1⟩ := hs.own
    have hbs : bs = [] := by
      have := hp1.symm.trans (GInv.live_perm hi1 hrt'.1 hla1 hrt'.2.1)
      rw [hl', List.nil_append, show x.σ0.live = [] from hlive, List.append_nil] at this
      exact this.eq_nil
    have hret : retOf { m with dmem := g } = retOf m := ProverX64V3Clmul.Runtime.retOf_congr rfl fun j hj ↦ base _ (bS (by
      refine (scratchRet_nat p4).mpr ?_
      rw [Sym.toNat_add_ofNat _ _ (by omega)]
      omega))
    refine .done _ (.inr ⟨.refl _, hbs, hs.pc.trans (q1.trans hret), (hreg .rsp).trans q2, fun r hr' ↦ (hreg r).trans (q3.1 r hr'), by rw [hs.data]; exact q6, fun q hq ↦ ?_⟩)
    refine (hs.rd q (.inr (.inl hq))).trans ((q5 q hq).trans ?_)
    obtain ⟨t, h1, h2, hw⟩ := hq
    exact foldl_in hlf _ g m.dmem ⟨t, mem_claim.mpr ⟨h1, h2⟩, hw⟩
  · have := FailAt.lift (calls := leafCalls kf) fillSite_mem hs hfail (fun _ _ h ↦ h) fun _ h ↦ h.elim (·.2.2) (·.2)
    rw [eR] at this
    exact this.monoR fun _ h ↦ .inl h

/-- **Each claim of the leaves' job in its own bytes** (`LeavesRun`): the trampoline placed at `k`, `LeafBlock::fill` at `kf`, `products_into` and its kernel at `kpi` and `kk`; the
library has `Sr` bytes of stack, at least the runtime's budget. -/
theorem leavesRunAt (hp : NativeRustcX64.Placed ProverX64V3Clmul.Bus.BuildLeavesClosure8Closure0.code k) (hpf : NativeRustcX64.Placed ProverX64V3Clmul.Bus.LeafBlockFill.code kf)
    (hpp : NativeRustcX64.Placed ProverX64V3Clmul.Bus.GkrProductsInto.code kpi) (hpk : NativeRustcX64.Placed ProverX64V3Clmul.Bus.ProductsIntoClosure0.code kk)
    {rt : Runtime} {S S' Sr : Nat} (hb : rt.budget ≤ Sr) (hSr : Sr + 3704 ≤ S') (hSk : 4096 ≤ S') (hS : S' + fsz ≤ S) (cell : BitVec 64) : LeavesRunAt rt S kf cell := by
  intro T tbs y vt hf hr hgp hga
  have one : ∀ c, ∃ K, ∀ m : MachineData, (ClaimOf T (leavesJob y vt).tasks c ∧ ClaimPre S (leavesJob y vt) cell (LeavesInv y) (LeavesJ y) (fun _ _ ↦ True) c m ∧
      GotSeen m S ∧ HoleUnmapped m.dmem) →
      AllocGo rt S (tbs c.worker) (RdNum False (tbs c.worker) y.inputs) (leavesW y c) m (fun _ _ ↦ True) (ClaimNull (leafCalls kf))
        (fun bs st ↦ bs = [] ∧ ProverAsm.Runtime.ClaimEnd (leavesEff y) (leavesW y) c m st) K [] ⟨m, (leavesJob y vt).entry⟩ := fun c ↦ by
    have hbd : Bdd MachineData := state_bdd.surj (·.data) fun d ↦ ⟨⟨d, 0⟩, rfl⟩
    refine hbd (fun m n ↦ _ → AllocGo rt S (tbs c.worker) (RdNum False (tbs c.worker) y.inputs) (leavesW y c) m (fun _ _ ↦ True) (ClaimNull (leafCalls kf))
      (fun bs st ↦ bs = [] ∧ ProverAsm.Runtime.ClaimEnd (leavesEff y) (leavesW y) c m st) n [] ⟨m, (leavesJob y vt).entry⟩)
      (fun m n j h h' ↦ .more (fun bs st d' he hd ↦ ?_) j n _ _ (h h')) fun m ↦ ?_
    · obtain ⟨e0, e1, e2, e3, e4, e5⟩ := he
      exact ⟨e0, e1, e2, e3, e4, fun q hq ↦ (hd q (.inr (.inl hq))).trans (e5 q hq)⟩
    · by_cases h' : ClaimOf T (leavesJob y vt).tasks c ∧ ClaimPre S (leavesJob y vt) cell (LeavesInv y) (LeavesJ y) (fun _ _ ↦ True) c m ∧ GotSeen m S ∧
        HoleUnmapped m.dmem
      · obtain ⟨h1, h2, h3, h4⟩ := id h'
        exact (leaves_go hp hpf hpp hpk hb hSr hSk hS hf hr hgp hga h1 h2 h3 h4).imp fun _ h _ ↦ h
      · exact ⟨0, fun h ↦ absurd h h'⟩
  choose N hN using one
  exact ⟨N, fun c hc m h1 h2 _ h3 ↦ hN c m ⟨hc, h1, h2, h3⟩⟩

/-- **`leavesRunAt` for each cause of a refused request.** -/
theorem leavesRun (hp : NativeRustcX64.Placed ProverX64V3Clmul.Bus.BuildLeavesClosure8Closure0.code k) (hpf : NativeRustcX64.Placed ProverX64V3Clmul.Bus.LeafBlockFill.code kf)
    (hpp : NativeRustcX64.Placed ProverX64V3Clmul.Bus.GkrProductsInto.code kpi) (hpk : NativeRustcX64.Placed ProverX64V3Clmul.Bus.ProductsIntoClosure0.code kk)
    {rt : Runtime} {S S' Sr : Nat} (hb : rt.budget ≤ Sr) (hSr : Sr + 3704 ≤ S') (hSk : 4096 ≤ S') (hS : S' + fsz ≤ S) (cell : BitVec 64) : LeavesRun rt S kf cell := fun short ↦ by
  have t := @leavesRunAt (Host.because short)
  exact t hp hpf hpp hpk hb hSr hSk hS cell

#guard_axioms leavesRun

end

end ProverAsm.Bus.X64.Balance.Leaves
